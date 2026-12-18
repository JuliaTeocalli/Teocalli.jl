# [Many jobs and clusters](@id guide-clusters)

```@meta
CurrentModule = Teocalli
```

`Teocalli.Batch` runs a list of computations (*jobs*) on one machine, or as Slurm job arrays, and keeps one result file for each job. It is opt-in: nothing in Teocalli uses it unless you call it, and a scheduler in the environment never changes the behaviour of a plain call. It only makes `homotopy_groups` print a one-line hint that `exec = ExecutionConfig(:cluster)` exists.

## One program, two settings

`ExecutionConfig(:cluster)` reads the allocation of the scheduler from the environment: the Slurm variables for CPUs, memory and end time, or the container's memory limit. It uses 85 % of the job's memory, all allocated CPUs, and stops with a margin before the end of the allocation.

```jldoctest clusters
julia> using Teocalli

julia> using Teocalli: ExecutionConfig

julia> cfg = ExecutionConfig(:cluster; memory = 8 * Teocalli.GiB, workers = 2, seconds = 3600);

julia> cfg.memory == 8 * 2^30 && cfg.workers == 2
true
```

## A small batch run

```julia
using Teocalli, Teocalli.Batch

jobs = [constructor_job(:sphere, 3; n = 6), constructor_job(:moore_space, 5, 2; n = 4)]
summary = run_batch(jobs; backend = LocalBackend(workers = 2),
                    classes = [MemoryClass("small", ExecutionConfig(memory = 8GiB, seconds = 600))],
                    root = "my-batch")
summary                                                     # a count of statuses for each pass
read_record("my-batch", job_id(jobs[1]))["result"]          # the canonical `to_dict` of the result
```

## Jobs

A job is an input, an invariant and its keyword arguments.

- The input is a facet file (its SHA-256 is recorded and checked again when the job runs) or a constructor from a fixed list of named spaces.
- The invariant is one of the invariants of the manual (`:homotopy_groups`, `:em_homology`, `:loop_homology`, `:eilenberg_moore_pages`, `:serre_pages`, `:universal_cover`).
- The **id** of a job is the SHA-256 of the input, the invariant and its arguments, the Teocalli version, the Julia version and the hash of the active `Manifest.toml`. It does not depend on the limits, the backend, the number of workers or where the facet file is: the same job is the same file.

A job has no resources of its own. They belong to the **memory class** it runs in, a name and the `ExecutionConfig` its jobs run under.

## Results

One JSON file for each job, written to a temporary file and renamed, with
- `result`: the canonical `to_dict` of the result, the same for every backend and number of workers;
- `outcome`: `complete`, `over_budget(memory)`, `over_budget(time)`, `interrupted`, `killed(memory)`, `killed(time)`, `crashed`, `limitation`, `overflow`, `not_computed`, `error` or `inconsistent`;
- `streamed` and `attempts`: every degree any attempt finished, and for each attempt the class, the configuration, the outcome, the cost and the provenance. A job that is killed keeps its finished degrees. `conflicts` lists a degree that two attempts computed differently, which is an error in the package, not in the input.

## Workers, passes and resume

Every job runs in a Julia *worker process*, never in the controller. A worker runs many jobs one after another, so that start-up and compilation are paid once, and is replaced after a number of jobs, after a job that leaves its memory above a fraction of the class's, and after a crash. The controller watches each worker's memory and kills it above 1.5 times the class's memory. In normal use a job stops by itself, at a check point, long before that.

- **Pass 1** runs every job in the smallest class. A job that stopped on memory goes to the next class (pass 2), and what is left to the largest. A stop on time is never retried in a larger memory class.
- **Prediction.** From the memory of the degrees a job has finished, the runner fits the growth, extrapolates to the next degree and sends the job to the smallest class that covers it with a margin, instead of failing upward. `predict = false` turns this off.
- **Resume.** Run the same call again with the same `root`. Complete jobs are skipped, and so are jobs that stopped for a reason a rerun cannot change. Interrupted and crashed jobs run again. A rerun of a job rebuilds its tower from degree 2; the degrees an earlier attempt finished stay in the record.
- Killing the controller is safe: its workers see the end of their pipe, stop their jobs as `interrupted` with the finished degrees kept, and a rerun continues.

## Slurm

```julia
backend = SlurmBackend("slurm.json")                       # the classes are in the file
run_batch(jobs; backend, root = "/scratch/me/batch-1")     # run it in a login-node tmux, or under `sbatch`
```

```json
{"partition": "cpu", "account": "proj123", "max_tasks": 64, "jobs_per_task": 20, "signal_margin": 300, "poll_seconds": 30,
 "julia": "/shared/julia-1.12/bin/julia", "project": "/shared/teocalli-env",
 "env": {"JULIA_DEPOT_PATH": "$TMPDIR/depot-$SLURM_JOB_ID:/shared/depot:", "JULIA_PKG_OFFLINE": "true"},
 "classes": [{"name": "small", "cpus": 4,  "mem_gib": 16,  "time": "04:00:00", "seconds": 3000},
             {"name": "large", "cpus": 16, "mem_gib": 128, "time": "12:00:00"}]}
```

One job array is submitted for each class, with `--cpus-per-task`, `--mem` (a job's budget is 0.85 of `mem_gib`), `--time` and `--signal=B:USR1@signal_margin`. Each array task runs its share of the class's jobs on one warm worker with all the allocation's threads. The batch script traps `USR1` and touches a cancel file; the running job stops as `interrupted` with its finished degrees, and a rerun picks up. The jobs' own deadline is 120 s before the end of the allocation, and the warning comes `signal_margin` seconds before it, so the warning always comes first. Values in `env` that contain `$` are expanded by the shell on the node.

## Environment

- **Setup job.** `setup_depot(depot)` instantiates and precompiles the project into a shared depot. It needs the network; nothing else does.
- **Compute jobs run offline,** with the shared depot read-only behind a private writable one: `worker_env(shared_depot = ..., private_depot = ...)`. Keep the trailing `:` of `JULIA_DEPOT_PATH`: it stands for the depots Julia ships with, and without it every worker precompiles the standard libraries again.
- **System image.** `contrib/sysimage.jl` builds one with PackageCompiler; use it with `LocalBackend(julia_flags = ["-J", "out.so"])` when `sysimage_advice(startup, compile, median_job)` says that start-up and compilation are over 5 % of the median job's time.
- **Threads.** One job gains little from many threads: prefer one or two threads for each job and more jobs side by side.

## Shared data

The saved data of Eilenberg–MacLane spaces ([Homology of Eilenberg–MacLane spaces](@ref guide-em)) are built by their own pass, `build_store_pass(jobs; store = dir)`, and are read-only for the compute jobs: `run_batch(jobs; store = dir)` sets `store_mode = :readonly`. At worker start the items of at least 64 MiB are copied to node-local scratch, the others are linked there, and the worker's jobs use that directory.

## What is tested without a cluster

Tested in simulation, in the test suite and in CI on Linux: the worker protocol, memory stops, kills and resume; the local pool; the Slurm batch script, its trap, the share runner and the configuration file, against a mock scheduler and against a real single-node Slurm; the container memory limit; the shared read-only depot, offline jobs and the system image build.

**Not tested:** your cluster's own partitions, accounts and file systems; many-core thread scaling; NUMA; behaviour with very large memory; start-up costs on a shared file system; the output formats of other versions of Slurm (only `--parsable` and `squeue -h -r -o %T` are used); PBS and LSF, which are not supported. Other schedulers are added by implementing `submit_array`, `active_states` and `cancel_array` for a new `Scheduler`.
