# SPDX-License-Identifier: GPL-3.0-or-later
# Memory of the process: the size of the process as the operating system counts it, the limit a container or a scheduler puts on it, and the release of free memory.
# Method: the size of the process as the system counts it (Linux /proc/self/statm, macOS proc_pid_rusage, Windows GetProcessMemoryInfo; see `memory_measure`) and bounded by the cgroup limit
# (memory.max of cgroup v2, memory.limit_in_bytes of v1); ref: Linux kernel documentation, admin-guide/cgroup-v2.rst (memory.max) and v1/memory.rst; proc(5) (statm);
# libproc.h (proc_pid_rusage), sys/resource.h (rusage_info_v2); Windows PROCESS_MEMORY_COUNTERS_EX.

"""
    memory_measure() -> String

Which number `current_rss` and `process_rss` return on this system: `"phys_footprint"` (macOS: `ri_phys_footprint` of `proc_pid_rusage(RUSAGE_INFO_V2)`, the figure Activity Monitor calls Memory and the one the
kernel's memory-pressure killer uses), `"private_usage"` (Windows: `PrivateUsage` of `PROCESS_MEMORY_COUNTERS_EX`, the committed private bytes), `"statm_resident"` (Linux: the resident set of `/proc/<pid>/statm`) or `"none"`.
It is recorded in every result that has a peak size.

The resident size (macOS `pti_resident_size`) and the working set (Windows `WorkingSetSize`) leave out pages that the system has compressed or trimmed under memory pressure, so a budget that reads them fires late
on a small machine; the footprint and the private usage count those pages. Linux has no such compression of anonymous memory in the resident set, so it is unchanged.

**Method.** The measure is chosen by operating system.

**Reference.** proc_info.h (rusage_info_v2, ri_phys_footprint); Microsoft, PROCESS_MEMORY_COUNTERS_EX (PrivateUsage).
"""
memory_measure() = Sys.islinux() ? "statm_resident" : Sys.isapple() ? "phys_footprint" : Sys.iswindows() ? "private_usage" : "none"

# the footprint of process `pid` on macOS: `ri_phys_footprint`, the 10th 8-byte word of `struct rusage_info_v2` (16 bytes of uuid, then ri_user_time, ri_system_time, ri_pkg_idle_wkups,
# ri_interrupt_wkups, ri_pageins, ri_wired_size, ri_resident_size, ri_phys_footprint: byte offset 72). The structure is 160 bytes (the uuid and 18 uint64 fields; checked against
# <sys/resource.h> of the macOS SDK, RUSAGE_INFO_V2 = 2); the buffer has 512 bytes, room for any later flavour (test/budget.jl checks that the call writes words 1..20 only).
const RUSAGE_V2_WORDS = 20
function apple_footprint(pid::Integer; buf::Vector{UInt64} = zeros(UInt64, 64))
    length(buf) >= RUSAGE_V2_WORDS || throw(ArgumentError("apple_footprint: the buffer needs at least $RUSAGE_V2_WORDS words"))
    r = ccall(:proc_pid_rusage, Cint, (Cint, Cint, Ptr{Cvoid}), Int32(pid), 2, buf)                 # RUSAGE_INFO_V2 = 2
    return r == 0 ? Int(buf[10]) : 0
end

# `PrivateUsage` (byte offset 72 of PROCESS_MEMORY_COUNTERS_EX, 80 bytes on 64-bit Windows: cb and PageFaultCount (two DWORDs), then nine SIZE_T fields) of the process behind
# handle `h`; 0 on 32-bit Windows, where the SIZE_T fields are 4 bytes and the offsets differ (not supported, not tested)
function windows_private_usage(h)
    Sys.WORD_SIZE == 64 || return 0
    buf = zeros(UInt64, 10); buf[1] = 80                                                            # cb = 80 in the low half of the first word
    ok = ccall((:K32GetProcessMemoryInfo, "kernel32"), Cint, (Ptr{Cvoid}, Ptr{UInt64}, Cuint), h, buf, 80)
    return ok == 0 ? 0 : Int(buf[10])
end

"""
    current_rss() -> Int

The memory of this process in bytes, as `memory_measure()` says (0 if the system call fails). Linux: the second field of `/proc/self/statm` times the page size (the resident set); macOS: the physical footprint,
`ri_phys_footprint` of `proc_pid_rusage(RUSAGE_INFO_V2)` (not `pti_resident_size`, which omits compressed pages); Windows: `PrivateUsage` of `K32GetProcessMemoryInfo` (not `WorkingSetSize`; on
Windows this is exercised only by continuous integration). The name says resident set for every system; `peak_rss` fields hold this measure.

**Method.** The operating system's own account of the process's memory.

**Reference.** proc(5) statm, proc_info.h rusage_info_v2, PROCESS_MEMORY_COUNTERS_EX.
"""
function current_rss()
    v = read_memory()
    v > PEAK_MEMORY[] && note_peak_memory!(v)
    return v
end

# the largest reading of `current_rss` since the last `reset_peak_memory!` in this process (`Sys.maxrss` is the kernel's resident maximum of the whole life of the process: another measure on macOS and Windows)
const PEAK_MEMORY = Threads.Atomic{Int}(0)
function note_peak_memory!(v::Int)
    while true
        old = PEAK_MEMORY[]
        (v <= old || Threads.atomic_cas!(PEAK_MEMORY, old, v) == old) && return nothing
    end
end
"""
    peak_memory() -> Int

The largest value `current_rss()` returned in this process since `reset_peak_memory!()` (or the start), and the present value if that is larger: the peak of the run in the measure of `memory_measure()`. The checks of a budget read it every few milliseconds.
"""
peak_memory() = max(PEAK_MEMORY[], current_rss())
"Start a new peak: the next `peak_memory()` is at least the present size and no more than what is read from now on (a batch worker does this at the start of a job)."
reset_peak_memory!() = (PEAK_MEMORY[] = 0; nothing)

function read_memory()
    try
        if Sys.islinux()
            f = open("/proc/self/statm")
            try
                parts = split(readline(f))
                return parse(Int, parts[2]) * Int(ccall(:sysconf, Clong, (Cint, ), 30))      # _SC_PAGESIZE
            finally
                close(f)
            end
        elseif Sys.isapple()
            return apple_footprint(getpid())
        elseif Sys.iswindows()
            return windows_private_usage(ccall((:GetCurrentProcess, "kernel32"), Ptr{Cvoid}, ()))
        end
    catch
    end
    return 0
end

"""
    process_rss(pid) -> Int

The memory in bytes of the process `pid`, by the same measure as `current_rss` (0 if it does not exist or cannot be read): how a batch controller watches its workers. Linux: `/proc/<pid>/statm`; macOS:
`proc_pid_rusage` (a process of the same user); Windows: `PrivateUsage` from an `OpenProcess` handle (not `WorkingSetSize`, which reads 0 for another process, so a controller could not kill a worker for memory).

**Method.** As `current_rss`.

**Reference.** proc(5) statm, proc_info.h rusage_info_v2.
"""
function process_rss(pid::Integer)
    pid == getpid() && return current_rss()
    try
        if Sys.islinux()
            parts = split(read("/proc/$(Int(pid))/statm", String))
            return parse(Int, parts[2]) * Int(ccall(:sysconf, Clong, (Cint, ), 30))
        elseif Sys.isapple()
            return apple_footprint(pid)
        elseif Sys.iswindows()
            h = ccall((:OpenProcess, "kernel32"), Ptr{Cvoid}, (Cuint, Cint, Cuint), 0x1010, 0, Cuint(pid))      # PROCESS_QUERY_LIMITED_INFORMATION (0x1000) | PROCESS_VM_READ (0x0010)
            h == C_NULL && return 0
            try
                return windows_private_usage(h)
            finally
                ccall((:CloseHandle, "kernel32"), Cint, (Ptr{Cvoid}, ), h)
            end
        end
    catch
    end
    return 0
end

"""
    trim_memory!()

Ask the C allocator to return free memory to the system (`malloc_trim` on Linux, `malloc_zone_pressure_relief` on macOS; nothing elsewhere). The memory FLINT and the other C libraries
free is otherwise kept by the allocator and counted in the resident size. It never changes a value.

**Method.** Allocator trimming.

**Reference.** malloc_trim(3), malloc/malloc.h.
"""
function trim_memory!()
    try
        if Sys.islinux()
            ccall(:malloc_trim, Cint, (Csize_t, ), 0)
        elseif Sys.isapple()
            ccall(:malloc_zone_pressure_relief, Csize_t, (Ptr{Cvoid}, Csize_t), C_NULL, 0)
        end
    catch
    end
    return nothing
end

# the value of a cgroup limit file: `nothing` for a missing file, `max`, a value that is no limit (above 2^62) or an unreadable text
function read_cgroup_limit(path::AbstractString)
    isfile(path) || return nothing
    txt = try strip(read(path, String)) catch; return nothing end
    (isempty(txt) || txt == "max") && return nothing
    v = tryparse(Int, txt)
    (v === nothing || v <= 0 || v >= 2^62) && return nothing
    return v
end

"""
    cgroup_memory_limit(; root = "/sys/fs/cgroup", proc_cgroup = "/proc/self/cgroup") -> Union{Nothing,Int}

The memory limit in bytes that the control group of this process (or one of its ancestors) puts on it, or `nothing`: no limit, not Linux, or unreadable. Version 2: `memory.max` in the
directory of the group named by the `0::<path>` line of `proc_cgroup`, and in each parent directory up to `root`; version 1: `memory.limit_in_bytes` below `root/memory` for the `memory` controller. The
smallest value found counts. Always read, on every run: a limit that is there only prevents a kill.

**Method.** The cgroup hierarchy of the process.

**Reference.** Linux kernel documentation, admin-guide/cgroup-v2.rst (memory.max) and v1/memory.rst (memory.limit_in_bytes).
"""
function cgroup_memory_limit(; root::AbstractString = "/sys/fs/cgroup", proc_cgroup::AbstractString = "/proc/self/cgroup")
    root == "/sys/fs/cgroup" && !Sys.islinux() && return nothing
    isdir(root) || return nothing
    lines = isfile(proc_cgroup) ? (try readlines(proc_cgroup) catch; String[] end) : String[]
    best = nothing
    better(v) = v === nothing ? nothing : (best = best === nothing ? v : min(best, v))
    for l in lines
        parts = split(l, ':'; limit = 3)
        length(parts) == 3 || continue
        hier, ctrls, path = parts
        if hier == "0" && isempty(ctrls)                                    # version 2
            segs = filter(!isempty, split(path, '/'))
            for k in 0:length(segs)
                better(read_cgroup_limit(joinpath(root, segs[1:k]..., "memory.max")))
            end
        elseif "memory" in split(ctrls, ',')                                  # version 1
            segs = filter(!isempty, split(path, '/'))
            for k in 0:length(segs)
                better(read_cgroup_limit(joinpath(root, "memory", segs[1:k]..., "memory.limit_in_bytes")))
            end
        end
    end
    isempty(lines) && (better(read_cgroup_limit(joinpath(root, "memory.max"))); better(read_cgroup_limit(joinpath(root, "memory", "memory.limit_in_bytes"))))
    return best
end

"""
    effective_memory_limit(; memory = nothing, share = nothing, total = Sys.total_memory(), cgroup = cgroup_memory_limit()) -> Union{Nothing,Int}

The resident-memory limit in bytes: the smallest of `memory` (the configured budget), `share * total` (a share of the physical memory) and `cgroup` (the cgroup limit); `nothing` if none of the
three is given. Each argument may be `nothing`.

**Method.** The smallest of the limits that apply.
"""
function effective_memory_limit(; memory::Union{Nothing,Integer} = nothing, share::Union{Nothing,Real} = nothing, total::Integer = Int(Sys.total_memory()),
                                cgroup::Union{Nothing,Integer} = cgroup_memory_limit())
    vals = Int[]
    memory === nothing || memory > 0 && push!(vals, Int(memory))
    share === nothing || push!(vals, round(Int, share * total))
    cgroup === nothing || push!(vals, Int(cgroup))
    return isempty(vals) ? nothing : minimum(vals)
end

# the resident limit in force for a run whose budget asks for `rss` bytes (0: none): the smaller of that and the cgroup limit
rss_limit_in_force(rss::Integer) = effective_memory_limit(; memory = rss > 0 ? rss : nothing)

# the `time_ns()` at which a deadline falls: a number of seconds from `started_ns`, or a `Dates.DateTime` in UTC; 0 for none
deadline_ns(::Nothing, ::UInt64) = UInt64(0)
deadline_ns(secs::Real, started_ns::UInt64) = started_ns + UInt64(round(UInt64, max(secs, 0.0) * 1e9))
function deadline_ns(at::Dates.DateTime, ::UInt64)
    left = Dates.datetime2unix(at) - Dates.datetime2unix(Dates.now(Dates.UTC))
    return time_ns() + UInt64(round(UInt64, max(left, 0.0) * 1e9))
end
