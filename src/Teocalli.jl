# SPDX-License-Identifier: GPL-3.0-or-later
# Teocalli.jl: homotopy groups of finite simplicial sets by the Whitehead tower, the homology of Eilenberg-MacLane and loop spaces,
# and the Serre and Eilenberg-Moore spectral sequences, by effective homology. Licence: GPL-3.0-or-later (see LICENSE and NOTICE).
# Method: effective homology and the basic perturbation lemma; ref: Rubio and Sergeraert, "Constructive algebraic topology", Bull. Sci. Math. 126 (2002).
module Teocalli

import Dates
import LinearAlgebra
using LinearAlgebra: ×     # `X × Y` of spaces is a method of LinearAlgebra.cross (Constructions.jl), so the two packages share the operator
import Nemo
import Nemo: is_finite     # `is_finite(S::Space)` is a method of Nemo's (and AbstractAlgebra's) function, so the two packages can be used together
import Random

include("Facets.jl")
include("AbelianGroups.jl")
include("Memory.jl")
include("Budget.jl")
include("Execution.jl")
include("Store.jl")
include("Progress.jl")
include("Algebra/Parallel.jl")
include("Algebra/Combinations.jl")
include("Algebra/Interning.jl")
include("Algebra/ChainComplexes.jl")
include("Algebra/Morphisms.jl")
include("Algebra/ElementaryOps.jl")
include("Algebra/Coefficients.jl")
include("Algebra/Elimination.jl")
include("Algebra/Homology.jl")
include("Algebra/Reductions.jl")
include("Algebra/EliminationReduction.jl")
include("Algebra/MinimalComplex.jl")
include("Algebra/Perturbation.jl")
include("Algebra/Cones.jl")
include("Algebra/Bicones.jl")
include("Algebra/KillEpi.jl")
include("Algebra/TensorProducts.jl")
include("Algebra/VectorFields.jl")
include("Algebra/Bar.jl")
include("Algebra/Coalgebras.jl")
include("Algebra/Suspensions.jl")
include("Algebra/Cobar.jl")
include("Algebra/DirectSums.jl")
include("Algebra/UnreducedSuspensions.jl")
include("Algebra/ShiftedCones.jl")
include("Algebra/ConeQuotientReduction.jl")
include("Algebra/Lattices.jl")
include("Algebra/FilteredComplexes.jl")
include("Algebra/Bicomplexes.jl")
include("Simplicial/Degeneracies.jl")
include("Simplicial/SimplicialSets.jl")
include("Simplicial/SpecialSets.jl")
include("Simplicial/Suspensions.jl")
include("Simplicial/DiskPasting.jl")
include("Simplicial/MooreSpaces.jl")
include("Simplicial/CartesianProducts.jl")
include("Simplicial/EilenbergZilber.jl")
include("Simplicial/SimplicialGroups.jl")
include("Simplicial/LoopSpaces.jl")
include("Simplicial/Kan.jl")
include("Simplicial/TwistedProducts.jl")
include("Simplicial/EilenbergMacLaneSpaces.jl")
include("Simplicial/Resolutions.jl")
include("Simplicial/ClassifyingSpaces.jl")
include("Simplicial/ClassifyingSpaceEffectiveHomology.jl")
include("Simplicial/CocycleTwisting.jl")
include("Simplicial/ProductGroups.jl")
include("Simplicial/LoopTwistedProducts.jl")
include("Simplicial/LoopSpaceEffectiveHomology.jl")
include("Simplicial/RemoveCovers.jl")
include("Simplicial/Pushouts.jl")
include("Simplicial/Whitehead.jl")
include("Simplicial/SpectralSequenceConstructors.jl")
include("Simplicial/InputModels.jl")
include("SimplicialComplexes.jl")
include("Pi1.jl")
include("Homotopy.jl")
include("SavedEMData.jl")
include("HomologyDegrees.jl")
include("EMHomology.jl")
include("Spaces.jl")
include("Constructions.jl")
include("Triangulations.jl")
include("NamedSpaces.jl")
include("Covers.jl")
include("DeckAction.jl")
include("LoopHomology.jl")
include("SpectralPages.jl")
include("EilenbergMoorePages.jl")
include("SerrePages.jl")
include("Canonical.jl")
include("Workload.jl")
include("Batch/Batch.jl")

# ---- the public interface ----
# Exported: what a personal user calls. `wedge`, `product`, `quotient` and `is_connected` clash with names exported by Oscar (and
# `is_connected` with Graphs), which Teocalli does not depend on, so they are `public` only; `∨` and `×` build the wedge and the product of
# two spaces. `is_finite` is a method of Nemo's function, and `×` of LinearAlgebra's `cross`.
export Space, AbelianGroup, Zmod, sphere, moore_space, real_projective_space, stunted_projective_space, complex_projective_space,
       quaternionic_projective_space, em_space, facet_space, read_lutz, parse_lutz, lutz_spaces, point_space, suspension, cofiber, skeleton,
       pushout, simplicial_map, ∨, ×, is_finite
export homotopy_groups, homotopy_group, space_homology, homology_group, loop_space, em_homology, loop_homology, serre_pages, eilenberg_moore_pages, universal_cover,
       deck_transformations, path_loop_fibration, tower_fibration
export HomotopyResult, EMHomologyResult, LoopHomologyResult, SerrePagesResult, EilenbergMoorePagesResult, UniversalCover
public wedge, product, quotient, is_connected, skeleton_inclusion, deck_action_check, ExecutionConfig, ResourceBudget,
       set_default_execution!, to_dict, canonical_json, clear_cache, save_em_data!, load_em_data!, with_saved_em_data, Pi1, Batch

end # module Teocalli
