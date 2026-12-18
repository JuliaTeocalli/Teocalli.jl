# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the cooperative resource budget (time, live heap, resident size, deadline, memo shedding) and the provenance record.
using Test
using Teocalli
using Teocalli: ResourceBudget, OverBudget, with_budget, check_budget, check_dense_bytes, budget_elapsed, budget_peak_live, budget_sheds, shed_memos!, compact_memos!, MemoTable, memo_put!, memo_get, term_combination, homotopy_groups, homotopy_group, sphere, reset_peak_live!, teocalli_provenance,
    simplicial_chain_complex, homology_group, homology, AbelianGroup

@testset "budget" begin
    # the boundary of the 9-simplex: 1023 simplices, H_8 = Z
    facets = [collect(setdiff(0:9, [i])) for i in 0:9]
    C = simplicial_chain_complex(facets)
    plain = homology_group(C, 8)
    @test plain == AbelianGroup(1, Int[])

    @test check_budget() === nothing                                  # no budget: nothing happens
    @test budget_elapsed() == 0.0

    # a generous budget changes nothing
    r = with_budget(() -> homology_group(simplicial_chain_complex(facets), 8), ResourceBudget(seconds = 600.0))
    @test r == plain

    # time: exhausted before the work starts
    e = try
        with_budget(ResourceBudget(seconds = 0.0)) do
            sleep(0.01)
            homology(simplicial_chain_complex(facets), 8)
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :time
    @test occursin("OverBudget(time)", sprint(showerror, e))

    # time counts from `started_ns`: a start in the past is over a short budget at once
    e = try
        with_budget(ResourceBudget(seconds = 1.0); started_ns = time_ns() - UInt64(5_000_000_000)) do
            check_budget("test")
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :time && occursin("test", e.what)

    # memory: a dense allocation that cannot fit
    e = try
        with_budget(ResourceBudget(bytes = 10^6)) do
            check_dense_bytes(10^9, "a test matrix")
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :memory
    @test with_budget(() -> check_dense_bytes(10, "small"), ResourceBudget(bytes = 10^12)) === nothing

    # memory: the live heap itself, polled every 256th call
    keep = Vector{Vector{UInt8}}()
    e = try
        with_budget(ResourceBudget(bytes = Base.gc_live_bytes() + 20 * 2^20)) do
            for _ in 1:4000
                push!(keep, zeros(UInt8, 100_000))
                check_budget("allocation loop")
            end
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :memory
    empty!(keep)

    # the peak of the live-heap readings: 0 without a budget, grows with a held allocation, resets
    @test budget_peak_live() == 0
    with_budget(ResourceBudget(seconds = 600.0)) do
        @test budget_peak_live() == 0
        held = zeros(UInt8, 64 * 2^20)
        check_dense_bytes(1, "a tiny allocation")                      # one reading
        @test budget_peak_live() >= 64 * 2^20
        reset_peak_live!()
        @test budget_peak_live() == 0
        @test length(held) == 64 * 2^20
    end

    # shedding the memo tables: lowest use first, only caches are lost
    let m1 = MemoTable("used"), m2 = MemoTable("unused")
        for i in 1:100; memo_put!(m1, 3, i, term_combination(3, i)); memo_put!(m2, 3, i, term_combination(3, i, 5)); end
        for i in 1:100, _ in 1:3; memo_get(m1, 3, i); end               # m1 is hit, m2 is not
        @test m1.entries == 100 && m1.bytes > 0 && m2.bytes > 0
        old = Teocalli.MEMO_SHED_MIN[]; Teocalli.MEMO_SHED_MIN[] = 0
        freed = shed_memos!(1)                                           # enough for one table: the unused one goes
        @test freed == m2.bytes + freed && m2.entries == 0 && m2.bytes == 0 && isempty(m2.tables)
        @test m1.entries == 100 && memo_get(m1, 3, 7) == term_combination(3, 7)
        @test m1.hits == 1                                                # the counters restarted at the shedding
        Teocalli.MEMO_SHED_MIN[] = old
    end
    # repacking: the results of a table that was not hit are packed into one Memory each; the first hit turns one back into a combination, the next returns the same object
    let m = MemoTable("repacked"), old = Teocalli.MEMO_SHED_MIN[]
        Teocalli.MEMO_SHED_MIN[] = 0
        cs = [Teocalli.combination_from_terms(3, Int32[i, i + 1, i + 5], [2, -1, 7]) for i in 1:50]
        memo_put!(m, 3, 1, cs[1]); memo_get(m, 3, 1)               # one hit: the table now stores combinations (a table never hit packs at once)
        for (i, c) in enumerate(cs); i > 1 && memo_put!(m, 3, i, c); end
        before = m.bytes
        freed = compact_memos!(typemax(Int))
        @test freed >= before - m.bytes && m.bytes < before         # (the other live tables are repacked too)
        @test all(Teocalli.memo_get(m, 3, i) == cs[i] for i in 1:50)
        g1 = Teocalli.memo_get(m, 3, 4); g2 = Teocalli.memo_get(m, 3, 4)
        @test g1 === g2 && m.hits == 53 && m.entries == 50
        @test memo_get(m, 3, 51) === nothing && memo_get(m, 4, 1) === nothing
        Teocalli.MEMO_SHED_MIN[] = old
    end

    # a table that has not paid back stops storing: after MEMO_PROVE entries it needs one hit per MEMO_PAYBACK of them
    let m = MemoTable("proving"), old = (Teocalli.MEMO_PROVE[], Teocalli.MEMO_PAYBACK[])
        Teocalli.MEMO_PROVE[] = 8; Teocalli.MEMO_PAYBACK[] = 4
        for i in 1:8; memo_put!(m, 3, i, term_combination(3, i)); end
        memo_put!(m, 3, 9, term_combination(3, 9))                    # 8 entries, no hit: not stored
        @test m.entries == 8 && m.skipped == 1 && memo_get(m, 3, 9) === nothing
        memo_get(m, 3, 1); memo_get(m, 3, 2)                   # 2 hits: 2 * 4 >= 8, the table has paid back
        memo_put!(m, 3, 9, term_combination(3, 9))
        @test m.entries == 9 && memo_get(m, 3, 9) == term_combination(3, 9)
        Teocalli.MEMO_PROVE[], Teocalli.MEMO_PAYBACK[] = old
    end

    # soft = bytes (the default) never sheds: a live heap over the limit is a memory stop, with no eviction first (shedding at the hard limit can repeat thousands of times without ending the run)
    let mm = MemoTable("not shed at the hard limit"); for i in 1:200; memo_put!(mm, 3, i, term_combination(3, i)); end
        old = Teocalli.MEMO_SHED_MIN[]; Teocalli.MEMO_SHED_MIN[] = 0
        GC.gc()
        r = with_budget(ResourceBudget(bytes = Base.gc_live_bytes() + 8 * 2^20)) do
            held = zeros(UInt8, 128 * 2^20)
            e = try; for _ in 1:3000; check_budget("hard limit test"); end; nothing; catch ex; ex; end
            (e, budget_sheds()[1], held[1])
        end
        Teocalli.MEMO_SHED_MIN[] = old
        @test r[1] isa OverBudget && r[1].limit == :memory && r[2] == 0 && mm.entries == 200
    end
    # the budget sheds the memo tables when the live heap passes the soft limit (a held allocation and enough checks to reach the sampling)
    let old = Teocalli.MEMO_SHED_MIN[]
        Teocalli.MEMO_SHED_MIN[] = 0
        mm = MemoTable("shed by the budget"); for i in 1:200; memo_put!(mm, 3, i, term_combination(3, i)); end
        nsh = with_budget(ResourceBudget(bytes = 2^30, soft = 1)) do
            held = zeros(UInt8, 64 * 2^20)
            for _ in 1:600; check_budget("shedding test"); end
            @test length(held) == 64 * 2^20
            budget_sheds()[1]
        end
        Teocalli.MEMO_SHED_MIN[] = old
        @test nsh >= 1 && mm.entries == 0
    end
    # a tower whose memo tables are emptied between the degrees gives the same groups (a memo is only a cache)
    let old = Teocalli.MEMO_SHED_MIN[]
        Teocalli.MEMO_SHED_MIN[] = 0
        r = homotopy_groups(sphere(3), 4; on_degree = d -> shed_memos!(typemax(Int)))
        Teocalli.MEMO_SHED_MIN[] = old
        @test [homotopy_group(r, k) for k in 2:4] == [homotopy_group(homotopy_groups(sphere(3), 4), k) for k in 2:4]
    end

    # the budget is not left active after the block
    @test Teocalli.ACTIVE_BUDGET[] === nothing

    p = teocalli_provenance()
    @test Set(keys(p)) == Set(["teocalli_commit", "julia", "date", "machine", "memory_measure"])
    @test Set(keys(p["machine"])) == Set(["cpu", "ram", "os"]) && all(v -> v isa String && !isempty(v), values(p["machine"]))
    @test occursin(r"^[0-9]+ GiB$", p["machine"]["ram"]) && p["machine"]["ram"] == string(floor(Int, Sys.total_memory() / 2^30 + 0.5), " GiB")
    @test p["machine"]["cpu"] == strip(Sys.cpu_info()[1].model)
    @test p["julia"] == string(VERSION)
    @test occursin(r"^([0-9a-f]{12}(-dirty)?|unknown)$", p["teocalli_commit"])
end

@testset "machine_info and the os-release parser" begin
    using Teocalli: machine_info, os_release_pretty_name, linux_os_string
    ubuntu = """
    PRETTY_NAME="Ubuntu 24.04.1 LTS"
    NAME="Ubuntu"
    VERSION_ID="24.04"
    VERSION="24.04.1 LTS (Noble Numbat)"
    ID=ubuntu
    ID_LIKE=debian
    """
    @test os_release_pretty_name(ubuntu) == "Ubuntu 24.04.1 LTS"
    @test linux_os_string(ubuntu, "6.8.0") == "Ubuntu 24.04.1 LTS (Linux 6.8.0)"
    @test linux_os_string(ubuntu, "6.8.0-45-generic") == "Ubuntu 24.04.1 LTS (Linux 6.8.0-45-generic)"
    @test os_release_pretty_name("NAME=Alpine\nPRETTY_NAME='Alpine Linux v3.20'\n") == "Alpine Linux v3.20"
    @test os_release_pretty_name("ID=arch\nPRETTY_NAME=Arch Linux\n") == "Arch Linux"                       # unquoted
    @test os_release_pretty_name("PRETTY_NAME=\"Debian GNU/Linux 12 (bookworm)\"\r\nNAME=Debian\r\n") == "Debian GNU/Linux 12 (bookworm)"   # CRLF
    @test os_release_pretty_name("PRETTY_NAME=\"A \\\"quoted\\\" name\"\n") == "A \"quoted\" name"          # escaped quotes
    @test os_release_pretty_name("NAME=x\n") === nothing && os_release_pretty_name("PRETTY_NAME=\n") === nothing && os_release_pretty_name("PRETTY_NAME=\"\"\n") === nothing
    @test os_release_pretty_name("") === nothing
    @test linux_os_string("NAME=x\n", "6.8.0") == "unknown" && linux_os_string(nothing, "6.8.0") == "unknown"        # no PRETTY_NAME, or the file could not be read
    @test linux_os_string(ubuntu, "") == "Ubuntu 24.04.1 LTS (Linux unknown)"                                       # no kernel
    m = machine_info()
    @test Set(keys(m)) == Set(["cpu", "ram", "os"]) && all(v -> v isa String && !isempty(v), values(m))
    if Sys.isapple()
        @test occursin(r"^macOS [0-9.]+ \(Darwin [0-9.]+\)$", m["os"])
    elseif Sys.islinux()
        @test occursin(r" \(Linux .+\)$", m["os"]) || m["os"] == "unknown"
    else
        @test m["os"] == string(Sys.KERNEL)
    end
end

@testset "resident memory and the deadline" begin
    using Teocalli: current_rss, trim_memory!, cgroup_memory_limit, effective_memory_limit, budget_peak_rss, rss_limit_in_force
    import Dates

    # the reading agrees with the system's own report and with the process peak
    rss = current_rss()
    @test rss > 10 * 2^20
    if Sys.isunix()
        ps = parse(Int, strip(read(`ps -o rss= -p $(getpid())`, String))) * 1024
        # Linux: the same number (the resident set). macOS: the physical footprint, which counts compressed and dirty pages and not shared library pages, so it is only of the same order
        Sys.islinux() ? (@test abs(ps - current_rss()) < 0.1 * ps + 100 * 2^20) : (@test ps / 4 < current_rss() < 4 * ps + 500 * 2^20)
    end
    @test current_rss() <= (Sys.islinux() ? 1.05 : 4.0) * Sys.maxrss() + 100 * 2^20
    @test trim_memory!() === nothing
    # macOS: proc_pid_rusage(RUSAGE_INFO_V2) writes the 160 bytes of rusage_info_v2 (words 1..20) and nothing after them; word 9 (ri_resident_size) is the resident size that `ps`
    # reports, so the offsets are right and word 10, the next field, is ri_phys_footprint (a check of the ccall's buffer layout)
    if Sys.isapple()
        sentinel = 0xdeadbeefcafef00d
        buf = fill(sentinel, 64)
        before = Teocalli.apple_footprint(getpid(); buf)
        @test all(==(sentinel), buf[Teocalli.RUSAGE_V2_WORDS + 1:end]) && count(!=(sentinel), buf[1:Teocalli.RUSAGE_V2_WORDS]) >= 10
        @test before == Int(buf[10]) && before > 10 * 2^20
        ps_rss = parse(Int, strip(read(`ps -o rss= -p $(getpid())`, String))) * 1024
        @test abs(Int(buf[9]) - ps_rss) < 0.25 * ps_rss + 64 * 2^20
        @test_throws ArgumentError Teocalli.apple_footprint(getpid(); buf = zeros(UInt64, 19))
    end

    # cgroup limits: version 2 (the group and its parents), version 1, `max`, no limit, the smallest counts
    mktempdir() do root
        mkpath(joinpath(root, "a", "b"))
        write(joinpath(root, "memory.max"), "max\n")
        write(joinpath(root, "a", "memory.max"), "8589934592\n")
        write(joinpath(root, "a", "b", "memory.max"), "17179869184\n")
        proc = joinpath(root, "proc-cgroup")
        write(proc, "0::/a/b\n")
        @test cgroup_memory_limit(; root, proc_cgroup = proc) == 8589934592              # the parent's is smaller
        write(joinpath(root, "a", "b", "memory.max"), "1073741824\n")
        @test cgroup_memory_limit(; root, proc_cgroup = proc) == 1073741824
        write(joinpath(root, "a", "b", "memory.max"), "max\n"); write(joinpath(root, "a", "memory.max"), "max\n")
        @test cgroup_memory_limit(; root, proc_cgroup = proc) === nothing
        write(proc, "garbage\n")
        @test cgroup_memory_limit(; root, proc_cgroup = proc) === nothing
        write(joinpath(root, "memory.max"), "5368709120\n")                              # the root's limit counts for every group below it
        write(proc, "0::/a/b\n")
        @test cgroup_memory_limit(; root, proc_cgroup = proc) == 5368709120
    end
    mktempdir() do root
        mkpath(joinpath(root, "memory", "job"))
        write(joinpath(root, "memory", "memory.limit_in_bytes"), "9223372036854771712\n")      # no limit
        write(joinpath(root, "memory", "job", "memory.limit_in_bytes"), "4294967296\n")
        proc = joinpath(root, "proc-cgroup"); write(proc, "4:memory:/job\n3:cpu,cpuacct:/job\n")
        @test cgroup_memory_limit(; root, proc_cgroup = proc) == 4294967296
    end
    @test cgroup_memory_limit(; root = "/nonexistent/cgroup") === nothing

    # the effective limit is the smallest of the configured memory, the share of physical memory and the cgroup limit
    @test effective_memory_limit(; memory = 12 * 2^30, share = 0.5, total = 16 * 2^30, cgroup = nothing) == 8 * 2^30
    @test effective_memory_limit(; memory = 12 * 2^30, share = 0.5, total = 64 * 2^30, cgroup = 6 * 2^30) == 6 * 2^30
    @test effective_memory_limit(; memory = 4 * 2^30, share = 0.5, total = 64 * 2^30, cgroup = 6 * 2^30) == 4 * 2^30
    @test effective_memory_limit(; cgroup = nothing) === nothing
    @test effective_memory_limit(; memory = 0, cgroup = nothing) === nothing

    # a resident limit under the present size stops the run at a check point, with both sizes in the message
    e = try
        with_budget(ResourceBudget(rss = 2^20, rss_fraction = 1.0)) do
            sleep(0.01); check_budget("the resident test")
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :memory && occursin("resident", e.what) && occursin("live heap", e.what) && occursin("the resident test", e.what)
    # a limit far above it does not; the peak is recorded
    pk = with_budget(ResourceBudget(rss = 10 * current_rss(), rss_fraction = 0.85)) do
        for _ in 1:50; sleep(0.003); check_budget("fine"); end
        budget_peak_rss()
    end
    @test pk > 10 * 2^20
    @test with_budget(() -> budget_peak_rss(), ResourceBudget()) == 0                          # no resident limit: nothing is read
    @test budget_peak_rss() == 0
    # dense allocations count on top of the resident size
    e = try
        with_budget(ResourceBudget(rss = current_rss() + 100 * 2^20, rss_fraction = 1.0)) do
            check_dense_bytes(10^10, "a test matrix")
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :memory && occursin("resident", e.what)
    @test with_budget(() -> check_dense_bytes(1000, "tiny"), ResourceBudget(rss = current_rss() + 2^30, rss_fraction = 1.0)) === nothing

    # the deadline: seconds from the start, or a date in UTC
    for dl in (0.0, Dates.now(Dates.UTC) - Dates.Second(5))
        e = try
            with_budget(ResourceBudget(deadline = dl)) do
                sleep(0.01); check_budget("the deadline test")
            end
            nothing
        catch ex
            ex
        end
        @test e isa OverBudget && e.limit == :time && occursin("deadline", e.what)
    end
    e = try
        with_budget(ResourceBudget(deadline = 0.05)) do
            for _ in 1:200; sleep(0.001); check_budget("a loop"); end
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :time
    @test with_budget(() -> check_budget("later"), ResourceBudget(deadline = Dates.now(Dates.UTC) + Dates.Hour(1))) === nothing
    @test with_budget(() -> check_budget("later"), ResourceBudget(deadline = 3600.0)) === nothing
end

@testset "check points of the Cartesian product basis" begin
    using Teocalli: cartesian_basis, cartesian_product
    S = sphere(3)
    plain = cartesian_basis(S, S, 5)
    @test !isempty(plain)
    @test with_budget(() -> cartesian_basis(S, S, 5), ResourceBudget(seconds = 600.0)) == plain                 # a budget changes no value
    e = try
        with_budget(ResourceBudget(seconds = 0.0)) do
            sleep(0.01); cartesian_basis(S, S, 5)
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :time && occursin("Cartesian product", e.what)
    # the evaluation of a morphism is a check point too
    C = simplicial_chain_complex([[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]])
    e = try
        with_budget(ResourceBudget(seconds = 0.0)) do
            sleep(0.01); Teocalli.apply_to_generator(Teocalli.differential(C), 2, 1)
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :time && occursin("morphism evaluation", e.what)
end

@testset "check points of the tensor product of combinations and of interning" begin
    using Teocalli: complex_from_matrices, tensor_product, differential, interner, intern!, Interner, TensorGenerator, apply_to_generator
    # d(a) has 100 terms: (d (x) d)(a (x) a) is a combination of 10^4 products, made in one evaluation
    C = complex_from_matrices([100, 1], [ones(Int, 100, 1)])
    f = differential(C); T = tensor_product(C, C); m = tensor_product(f, f)
    id = intern!(interner(T.graded_module, 2), TensorGenerator(1, 1, 1))
    value = m.rule(2, id)                                                         # a first evaluation: the factors are in the memo and the target basis is built, so no other check point is reached
    e = try
        with_budget(ResourceBudget(seconds = 0.0)) do
            sleep(0.01); m.rule(2, id)                      # the rule itself: apply_to_generator would stop at its own check point first
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :time && occursin("tensor product", e.what)
    @test length(Teocalli.terms(value)) == 10^4                            # the same evaluation without a budget gives the value
    I = Interner{Int}()
    e = try
        with_budget(ResourceBudget(seconds = 0.0)) do
            sleep(0.01); for k in 1:20_000; intern!(I, k); end
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && occursin("interning", e.what) && length(I) == 16383
end

@testset "memory measure: footprint, private usage, resident" begin
    using Teocalli: current_rss, process_rss, memory_measure, teocalli_provenance, ExecutionConfig, to_dict
    @test memory_measure() == (Sys.islinux() ? "statm_resident" : Sys.isapple() ? "phys_footprint" : Sys.iswindows() ? "private_usage" : "none")
    a = current_rss()
    @test a > 0
    @test abs(process_rss(getpid()) - current_rss()) < 64 * 2^20           # the same measure for this process (the heap moves between the two calls)
    x = zeros(UInt8, 200 * 2^20); x .= 0x01                                 # touch 200 MiB: the footprint grows by about as much
    b = current_rss()
    @test b - a > 150 * 2^20
    @test sum(x) == 200 * 2^20
    # another process is read in the same measure: a child that holds 100 MiB
    p = open(`$(Base.julia_cmd()) --startup-file=no -e "x = ones(UInt8, 100 * 2^20); println(length(x)); sleep(20)"`, "r")
    try
        readline(p)
        @test process_rss(getpid(p)) > 100 * 2^20
    finally
        kill(p)
    end
    @test process_rss(2^22 + 12345) == 0                                    # no such process
    # the peak: the largest reading since the last reset, and never below the present size
    @test Teocalli.peak_memory() >= b - 2^20
    Teocalli.reset_peak_memory!()
    @test Teocalli.PEAK_MEMORY[] == 0
    @test Teocalli.peak_memory() > 0 && Teocalli.PEAK_MEMORY[] > 0
    r0 = homotopy_groups(sphere(2), 3; verbose = false)
    @test all(d -> d.peak_rss > 0 && d.peak_rss < 8 * 2^30, r0.degrees)    # in the measure of the process (not the kernel's resident maximum, which on macOS is another number)
    # the measure is named in the provenance of a run, in the cost of a degree and in a memory stop
    @test teocalli_provenance()["memory_measure"] == memory_measure()
    r = homotopy_groups(sphere(2), 3; exec = ExecutionConfig(memory = 2^30, seconds = 600.0), verbose = false)
    d = to_dict(r; run = true)
    @test d["provenance"]["memory_measure"] == memory_measure()
    @test all(v -> v["cost"]["memory_measure"] == memory_measure(), values(d["degrees"]))
    e = try
        with_budget(ResourceBudget(; rss = 32 * 2^20, rss_fraction = 1.0)) do
            check_budget("the measure test")
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :memory && occursin("(" * memory_measure() * ")", e.what)
    @test occursin(memory_measure(), sprint(show, MIME"text/plain"(), ExecutionConfig()))
end
