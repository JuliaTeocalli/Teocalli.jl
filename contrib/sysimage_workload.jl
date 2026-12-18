# SPDX-License-Identifier: GPL-3.0-or-later
# The workload that contrib/sysimage.jl records: a few homotopy computations and one batch job, so that the compiled code of a worker is in the image.
using Teocalli
for X in (Teocalli.sphere(2), Teocalli.sphere(3), Teocalli.moore_space(3, 2))
    Teocalli.homotopy_groups(X, 5; verbose = false)
end
Teocalli.homotopy_groups(Teocalli.sphere(3), 4; verbose = false, identities = :sampled)
let root = mktempdir()
    execute = Teocalli.Batch.execute_job!
    job = Teocalli.Batch.constructor_job(:sphere, 3; n = 4)
    execute(root, job, Teocalli.Batch.job_id(job), 1, "workload", Teocalli.ExecutionConfig())
end
