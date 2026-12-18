# SPDX-License-Identifier: GPL-3.0-or-later
# The first-five-minutes test: what a new user does on a fresh Julia installation, with the times of each step.
#
#     julia docs/first_five_minutes.jl [path-to-the-package-folder]
#
# It uses a new, empty depot and a new project in temporary folders, so nothing already installed helps, then:
#   1. `Pkg.add` of the package from its local path (a clone of the committed state of the folder) (this installs the dependencies and precompiles);
#   2. `using Teocalli` in a new process;
#   3. the first example of the README, in a new process: the time to the first result, then the time of the same call again.
# It needs the network (registry and dependencies).  It prints one line for each step and a summary.

const PKG = abspath(length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, ".."))
const JULIA = Base.julia_cmd()

# Pkg.add(path = ...) needs a git repository whose .git is a folder; a clone of the committed state is also what a user would add
clone = joinpath(mktempdir(), "Teocalli.jl")
run(`git clone --quiet --no-hardlinks $PKG $clone`)

depot = mktempdir()
project = mktempdir()
env = copy(ENV)
env["JULIA_DEPOT_PATH"] = depot * Base.Filesystem.pathsep()   # the new depot, then the depots that ship with Julia
env["JULIA_PKG_PRECOMPILE_AUTO"] = "1"
delete!(env, "JULIA_PROJECT")

function timed(label, code)
    cmd = setenv(`$JULIA --project=$project --startup-file=no -e $code`, env)
    t = @elapsed run(cmd)
    println(rpad(label, 52), round(t; digits = 1), " s")
    return t
end

println("package: ", PKG, " (cloned to ", clone, ")","\ndepot:   ", depot, "\njulia:   ", VERSION, "\n")
t_add = timed("Pkg.add(path = ...) (install and precompile)", "using Pkg; Pkg.add(path = $(repr(clone)))")
t_using = timed("using Teocalli (a new process)", "using Teocalli")
t_first = timed("first example: start, using, the first result", """
    t0 = time()
    using Teocalli
    t1 = time()
    result = homotopy_groups(sphere(3), 4)
    t2 = time()
    for k in 2:4
        println("π_", k, "(S³) = ", homotopy_group(result, k))
    end
    result = homotopy_groups(sphere(3), 4; verbose = false)
    t3 = time()
    println("using: ", round(t1 - t0; digits = 1), " s; first result: ", round(t2 - t1; digits = 1), " s; the same call again: ", round(t3 - t2; digits = 1), " s")
    """)
println("\nsummary: install ", round(t_add; digits = 1), " s, using ", round(t_using; digits = 1), " s, first example ", round(t_first; digits = 1), " s")
println("install + using + first example: ", round(t_add + t_using + t_first; digits = 1), " s")
