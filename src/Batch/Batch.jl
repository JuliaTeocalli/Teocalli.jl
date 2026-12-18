# SPDX-License-Identifier: GPL-3.0-or-later
# Teocalli.Batch: a generic, opt-in runner for a list of computations. Every job runs in a Julia worker process (never in the controller); the backends are `LocalBackend`
# (a pool of warm workers on one machine) and `SlurmBackend` (job arrays, one per memory class); the passes send a job that ran out of memory to a bigger class; a rerun resumes.
# It knows nothing about the database of cohomology-tables. Loading Teocalli does no work for it: the submodule only defines types and functions.
# Method: process isolation with JSON lines over a pipe, one JSON file per job written by atomic rename, passes over memory classes; ref: sbatch(1) (job arrays, --signal),
# Slurm "Job Array Support" and "Signal Handling" (the warning signal precedes the time limit).
module Batch

import ..Teocalli
import ..Teocalli: ExecutionConfig, to_dict, canonical_json, with_fields, GiB, MiB
import JSON3
import SHA
import Dates

export Job, FacetInput, ConstructorInput, constructor_job, facet_job, MemoryClass, LocalBackend, SlurmBackend, SlurmScheduler, run_batch, BatchSummary,
    register_invariant!, register_constructor!, InvariantSpec, job_id, read_record, build_store_pass, worker_env, setup_depot, sysimage_advice, measure_startup

include("Jobs.jl")
include("Results.jl")
include("Worker.jl")
include("Backends.jl")
include("Local.jl")
include("Schedulers.jl")
include("Slurm.jl")
include("Passes.jl")
include("SharedData.jl")
include("Environment.jl")

end # module Batch
