# SPDX-License-Identifier: GPL-3.0-or-later
# Builds the Teocalli.jl manual.  From the package folder:
#
#     julia --project=docs -e 'using Pkg; Pkg.instantiate()'
#     julia --project=docs docs/make.jl
#
# The page tree is defined once, here.  A new invariant needs one Guide page (guide/), one Reference page (reference/)
# and one line in CHANGELOG.md, and one entry in GUIDE and REFERENCE below.  Internals pages are generated from FAMILIES:
# the build fails if a file of src/ is on no page, if a public name has no docstring in the manual, if a cross-reference
# is broken or if a doctest fails.

using Documenter
using DocumenterCitations
using Teocalli
using TOML

const DOCS = @__DIR__
const PKG = dirname(DOCS)
const SRC = joinpath(DOCS, "src")
const GENERATED = joinpath(SRC, "generated")

# Guide pages (a walk-through for each task) and the Reference page that lists the names of the same topic.
const GUIDE = [
    "Conventions" => "guide/conventions.md",
    "Spaces and constructions" => "guide/spaces.md",
    "Homotopy groups" => "guide/homotopy.md",
    "Homology of Eilenberg–MacLane spaces" => "guide/em.md",
    "Loop spaces" => "guide/loops.md",
    "Serre pages" => "guide/serre.md",
    "Limits, interrupts and long runs" => "guide/limits.md",
    "Many jobs and clusters" => "guide/clusters.md",
    "Validation" => "guide/validation.md",
]
const REFERENCE = [
    "Conventions" => "reference/conventions.md",
    "Spaces and constructions" => "reference/spaces.md",
    "Homotopy groups" => "reference/homotopy.md",
    "Homology of Eilenberg–MacLane spaces" => "reference/em.md",
    "Loop spaces" => "reference/loops.md",
    "Serre pages" => "reference/serre.md",
    "Limits, interrupts and long runs" => "reference/limits.md",
    "Many jobs and clusters" => "reference/clusters.md",
]

# Internals: one page for each algorithm family, collecting the docstrings of its files.  Paths are relative to src/.
const FAMILIES = [
    (slug = "chain-complexes", title = "Chain complexes and combinations",
     blurb = "Chain complexes of free abelian groups with lazily evaluated differentials, their elements as sparse combinations, and the machinery that evaluates and parallelizes them.",
     files = ["Algebra/Combinations.jl", "Algebra/Interning.jl", "Algebra/ChainComplexes.jl", "Algebra/Morphisms.jl", "Algebra/ElementaryOps.jl",
              "Algebra/Coefficients.jl", "Algebra/Parallel.jl", "Algebra/Lattices.jl", "Algebra/VectorFields.jl"]),
    (slug = "homology-reductions", title = "Homology and reductions",
     blurb = "Homology by elimination and Smith forms, reductions and equivalences with their identities, and the minimal chain complex.",
     files = ["Algebra/Elimination.jl", "Algebra/Homology.jl", "Algebra/Reductions.jl", "Algebra/EliminationReduction.jl",
              "Algebra/MinimalComplex.jl", "Algebra/KillEpi.jl", "HomologyDegrees.jl"]),
    (slug = "perturbation", title = "Perturbation",
     blurb = "The basic perturbation lemma and the effective homology that follows from it, and the filtered complexes and bicomplexes it is applied to.",
     files = ["Algebra/Perturbation.jl", "Algebra/FilteredComplexes.jl", "Algebra/Bicomplexes.jl"]),
    (slug = "cones-suspensions", title = "Cones, sums and suspensions of chain complexes",
     blurb = "Algebraic cones, bicones, direct sums and suspensions, with the reductions that carry them.",
     files = ["Algebra/Cones.jl", "Algebra/Bicones.jl", "Algebra/ShiftedCones.jl", "Algebra/DirectSums.jl", "Algebra/Suspensions.jl",
              "Algebra/UnreducedSuspensions.jl", "Algebra/ConeQuotientReduction.jl"]),
    (slug = "bar-cobar", title = "Tensor products, bar and cobar constructions",
     blurb = "Tensor products of chain complexes, coalgebras, and the bar and cobar constructions behind the effective homology of loop spaces.",
     files = ["Algebra/TensorProducts.jl", "Algebra/Bar.jl", "Algebra/Coalgebras.jl", "Algebra/Cobar.jl"]),
    (slug = "simplicial-sets", title = "Simplicial sets",
     blurb = "Simplicial sets and groups, degeneracies, Cartesian and twisted products, and the Eilenberg–Zilber reduction.",
     files = ["Simplicial/Degeneracies.jl", "Simplicial/SimplicialSets.jl", "Simplicial/SpecialSets.jl", "Simplicial/SimplicialGroups.jl",
              "Simplicial/CartesianProducts.jl", "Simplicial/EilenbergZilber.jl", "Simplicial/TwistedProducts.jl", "Simplicial/Kan.jl"]),
    (slug = "em-spaces", title = "Eilenberg–MacLane and classifying spaces",
     blurb = "Eilenberg–MacLane spaces as simplicial abelian groups, resolutions, classifying spaces and their effective homology.",
     files = ["Simplicial/EilenbergMacLaneSpaces.jl", "Simplicial/Resolutions.jl", "Simplicial/ClassifyingSpaces.jl",
              "Simplicial/ClassifyingSpaceEffectiveHomology.jl", "Simplicial/CocycleTwisting.jl", "Simplicial/ProductGroups.jl",
              "EMHomology.jl", "SavedEMData.jl", "Store.jl"]),
    (slug = "loop-spaces", title = "Loop spaces",
     blurb = "Kan's loop group, the twisted products over it, and the effective homology of a loop space.",
     files = ["Simplicial/LoopSpaces.jl", "Simplicial/LoopTwistedProducts.jl", "Simplicial/LoopSpaceEffectiveHomology.jl", "LoopHomology.jl"]),
    (slug = "constructions", title = "Constructions",
     blurb = "Suspensions, disk pasting, Moore spaces, pushouts, quotients and skeleta, and the spaces that carry a construction with its effective homology.",
     files = ["Simplicial/Suspensions.jl", "Simplicial/DiskPasting.jl", "Simplicial/MooreSpaces.jl", "Simplicial/Pushouts.jl",
              "Simplicial/InputModels.jl", "Spaces.jl", "NamedSpaces.jl", "Constructions.jl", "Triangulations.jl"]),
    (slug = "whitehead-tower", title = "The Whitehead tower",
     blurb = "Killing a homotopy group with a fibration, the tower of those stages, and the driver that computes the groups.",
     files = ["Simplicial/RemoveCovers.jl", "Simplicial/Whitehead.jl", "Homotopy.jl"]),
    (slug = "fundamental-group", title = "The fundamental group and universal covers",
     blurb = "Facets and simplicial complexes, presentations of π₁ by Tietze moves, coset enumeration, finite groups, universal covers and deck transformations.",
     files = ["Facets.jl", "SimplicialComplexes.jl", "Pi1.jl", "Pi1/EdgePath.jl", "Pi1/Presentation.jl", "Pi1/Gate.jl", "Pi1/FiniteGroups.jl",
              "Pi1/ToddCoxeter.jl", "Pi1/CosetCertificate.jl", "Covers.jl", "DeckAction.jl"]),
    (slug = "spectral-sequences", title = "Spectral sequences",
     blurb = "The pages of a filtered complex, Eilenberg–Moore pages and Serre pages.",
     files = ["Simplicial/SpectralSequenceConstructors.jl", "SpectralPages.jl", "EilenbergMoorePages.jl", "SerrePages.jl"]),
    (slug = "execution", title = "Execution, limits and results",
     blurb = "Abelian groups, resource budgets, the execution configuration, memory measurement, progress lines and canonical output.",
     files = ["Teocalli.jl", "AbelianGroups.jl", "Memory.jl", "Budget.jl", "Execution.jl", "Progress.jl", "Canonical.jl", "Workload.jl"]),
    (slug = "batch", title = "The batch runner",
     blurb = "Jobs, workers, passes, results, schedulers and shared data of `Teocalli.Batch`.",
     files = ["Batch/Batch.jl", "Batch/Jobs.jl", "Batch/Results.jl", "Batch/Worker.jl", "Batch/Passes.jl", "Batch/Backends.jl", "Batch/Local.jl",
              "Batch/Schedulers.jl", "Batch/Slurm.jl", "Batch/Environment.jl", "Batch/SharedData.jl"]),
]

# Every file of src/ is on exactly one Internals page.
function check_internals()
    on_disk = sort!([replace(relpath(joinpath(root, f), joinpath(PKG, "src")), '\\' => '/')
                     for (root, _, fs) in walkdir(joinpath(PKG, "src")) for f in fs if endswith(f, ".jl")])
    listed = sort!(vcat((collect(f.files) for f in FAMILIES)...))
    missing_files = setdiff(on_disk, listed)
    unknown_files = setdiff(listed, on_disk)
    twice = [f for f in unique(listed) if count(==(f), listed) > 1]
    isempty(missing_files) || error("files of src/ on no Internals page (add them to FAMILIES in docs/make.jl): ", join(missing_files, ", "))
    isempty(unknown_files) || error("FAMILIES in docs/make.jl names files that do not exist: ", join(unknown_files, ", "))
    isempty(twice) || error("files on two Internals pages: ", join(twice, ", "))
    return nothing
end

function write_internals()
    dir = joinpath(GENERATED, "internals")
    mkpath(dir)
    for f in FAMILIES
        open(joinpath(dir, f.slug * ".md"), "w") do io
            println(io, "# ", f.title, "\n")
            println(io, f.blurb, "\n")
            for file in f.files
                println(io, "## `", file, "`\n")
                println(io, "```@autodocs\nModules = [Teocalli, Teocalli.Pi1, Teocalli.Batch]\nPages = [\"/", file, "\"]\nPublic = false\n```\n")
            end
        end
    end
    return [f.title => "generated/internals/$(f.slug).md" for f in FAMILIES]
end

# The correspondence page: a table generated from docs/kenzo-correspondence.toml (one [[entry]] table for each ported definition; only `cited = true` entries are listed).
function write_correspondence()
    path = joinpath(DOCS, "kenzo-correspondence.toml")
    out = joinpath(GENERATED, "internals")
    mkpath(out)
    open(joinpath(out, "correspondence.md"), "w") do io
        println(io, "# Correspondence with Kenzo\n")
        println(io, "Teocalli.jl is a port of parts of Kenzo, the program of Sergeraert and coauthors, in the fork ",
                    "<https://github.com/miguelmarco/kenzo> at commit `7fc399c`. This table lists each ported definition: the Teocalli source file, ",
                    "the Teocalli definition when one function follows it, the Kenzo function, and the file and line of that function in the Kenzo source.\n")
        if !isfile(path)
            println(io, "The table is generated from `docs/kenzo-correspondence.toml`, which this checkout does not have.")
            return
        end
        data = TOML.parsefile(path)
        rows = filter(r -> get(r, "cited", true), get(data, "entry", []))
        println(io, "| Teocalli | Kenzo | Kenzo file | Line |\n|:--|:--|:--|--:|")
        for r in sort(rows; by = r -> (r["kenzo_file"], r["kenzo_line"], r["kenzo"]))
            t = isempty(get(r, "teocalli", "")) ? r["source"] : r["teocalli"]
            println(io, "| `", t, "` | `", r["kenzo"], "` | `", r["kenzo_file"], "` | ", r["kenzo_line"], " |")
        end
    end
    return "Correspondence with Kenzo" => "generated/internals/correspondence.md"
end

# The changelog and the page on the name are the repository's own files, copied so that they are not written twice.
function copy_pages()
    mkpath(GENERATED)
    cp(joinpath(PKG, "CHANGELOG.md"), joinpath(GENERATED, "changelog.md"); force = true)
    about = read(joinpath(DOCS, "ABOUT.md"), String)
    about = replace(about, "# About Teocalli" => "# [About Teocalli](@id the-name)"; count = 1)
    about = replace(about, r"\$([^$\n]+)\$" => s"``\1``")   # ABOUT.md is also read on GitHub, where math is $...$; Documenter wants ``...``
    # the figure of the mark, in its light and dark versions (the theme CSS shows one of them); the page is generated/name/index.html with prettyurls, generated/name.html without
    up = get(ENV, "CI", "false") == "true" ? "../../" : "../"
    alt = "The Teocalli mark, rows X⟨2⟩, X⟨3⟩, X⟨4⟩, degrees 2 3 4 3 2"
    figure = "```@raw html\n<div class=\"teo-figure\">\n" *
             "<img class=\"display-light-only\" src=\"$(up)assets/teocalli-name-figure.svg\" alt=\"$alt\">\n" *
             "<img class=\"display-dark-only\" src=\"$(up)assets/teocalli-name-figure-dark.svg\" alt=\"$alt\">\n</div>\n```"
    about = replace(about, "<!-- figure -->" => figure)
    write(joinpath(GENERATED, "name.md"), about)
    return nothing
end

check_internals()
rm(GENERATED; recursive = true, force = true)
copy_pages()
internals = write_internals()
correspondence = write_correspondence()

bib = CitationBibliography(joinpath(SRC, "refs.bib"); style = :authoryear)

makedocs(;
    sitename = "Teocalli.jl",
    modules = [Teocalli, Teocalli.Pi1, Teocalli.Batch],
    authors = "Gabriel Ong",
    repo = Documenter.Remotes.GitHub("JuliaTeocalli", "Teocalli.jl"),
    format = Documenter.HTML(;
        prettyurls = get(ENV, "CI", "false") == "true",
        canonical = nothing,
        edit_link = "dev",
        assets = ["assets/favicon.ico", "assets/teocalli.css"],
        size_threshold = 1_000_000,
        size_threshold_warn = 400_000,
        search_size_threshold_warn = 1_000_000,
    ),
    plugins = [bib],
    pages = [
        "Home" => "index.md",
        "Guide" => GUIDE,
        "Reference" => REFERENCE,
        "Internals" => vcat(["Architecture" => "internals/architecture.md"], internals, [correspondence]),
        "Bibliography" => "bibliography.md",
        "Version history" => "generated/changelog.md",
        "The name" => "generated/name.md",
    ],
    checkdocs = :exports,
    doctestfilters = [r"\(Teocalli [^)]*\)"],
    doctest = get(ENV, "TEOCALLI_DOCTEST_ONLY", "false") == "true" ? :only : get(ENV, "TEOCALLI_NO_DOCTEST", "false") == "true" ? false : true,
    warnonly = false,
    linkcheck = false,
)

# Each branch's documentation is built from that branch's code: `main`, which holds the released code,
# is published at /stable, and `dev`, the development branch, at /dev.  Other builds (pull requests,
# tags, local builds) are not deployed.
const DOCS_FOLDERS = Dict("main" => "stable", "dev" => "dev")
const BUILD_BRANCH = replace(get(ENV, "GITHUB_REF", ""), r"^refs/heads/" => "")
if haskey(DOCS_FOLDERS, BUILD_BRANCH)
    deploydocs(; repo = "github.com/JuliaTeocalli/Teocalli.jl", devbranch = BUILD_BRANCH,
               devurl = DOCS_FOLDERS[BUILD_BRANCH], versions = ["stable" => "stable", "dev" => "dev"],
               push_preview = false)
end
