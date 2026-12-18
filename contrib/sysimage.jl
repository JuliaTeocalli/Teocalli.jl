# SPDX-License-Identifier: GPL-3.0-or-later
# Build a sysimage of Teocalli with PackageCompiler, to cut the start-up and first-job compilation of batch workers.
#
#   julia contrib/sysimage.jl <output.so|.dylib> [--cpu-target=<target>]
#
# PackageCompiler is installed in a temporary environment (never in the project of Teocalli); Teocalli is added to it by path. The cpu target defaults to the environment variable JULIA_CPU_TARGET,
# else PackageCompiler's portable default: on a cluster with several node types give a target that covers all of them (for example
# "generic;skylake-avx512,clone_all;znver3,clone_all"), built on one of the nodes. Workers use the image with `LocalBackend(julia_flags = ["-J", "<output>"])`, or the
# `julia_flags` of a `SlurmBackend`. It is built only in CI (Linux) and on the cluster; `Batch.sysimage_advice` says when it is worth it (start-up + compilation > 5 % of the median job).
# Method: PackageCompiler.create_sysimage with a workload that runs a small homotopy computation and a batch job; ref: PackageCompiler.jl documentation (create_sysimage, precompile_execution_file).
using Pkg

out = length(ARGS) >= 1 ? abspath(ARGS[1]) : error("usage: julia contrib/sysimage.jl <output> [--cpu-target=<target>]")
target = get(ENV, "JULIA_CPU_TARGET", "")
for a in ARGS[2:end]
    startswith(a, "--cpu-target=") && (global target = String(split(a, '='; limit = 2)[2]))
end
pkgdir_teocalli = dirname(@__DIR__)
workload = joinpath(@__DIR__, "sysimage_workload.jl")

mktempdir() do tmp
    Pkg.activate(tmp)
    Pkg.develop(path = pkgdir_teocalli)
    Pkg.add("PackageCompiler")
    Core.eval(Main, :(using PackageCompiler))
    pc = Core.eval(Main, :PackageCompiler)               # a binding made after this function was compiled: read it in the latest world
    kw = isempty(target) ? (;) : (; cpu_target = target)
    Base.invokelatest(pc.create_sysimage, ["Teocalli"]; sysimage_path = out, precompile_execution_file = workload, kw...)
end
println("sysimage written to ", out)
