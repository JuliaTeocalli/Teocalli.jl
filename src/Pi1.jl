# SPDX-License-Identifier: GPL-3.0-or-later
# Teocalli.Pi1: the pi_1 gate, which decides whether the fundamental group of a finite simplicial complex is trivial before the Whitehead
# tower runs (the tower needs a simply connected input). The docstrings cite a method and a reference.
#
# Edge-path group of a simplicial complex: Spanier, Algebraic Topology, 3.6.
# Tietze moves: Lyndon-Schupp, Combinatorial Group Theory, II.2; the elimination strategy follows GAP's TzEliminate
#   (Havas, "A Reidemeister-Schreier program", 1974, and the GAP manual, chapter "Presentations").
# Finite quotients: Holt-Eick-O'Brien, Handbook of Computational Group Theory, 9.1 (homomorphism search by backtracking).
module Pi1

using SHA
using ..Teocalli: read_facets, facets_sha256, AbelianGroup, abelian_group_from_relations, group_dict, direct_sum

include("Pi1/Presentation.jl")
include("Pi1/EdgePath.jl")
include("Pi1/FiniteGroups.jl")
include("Pi1/Gate.jl")
include("Pi1/ToddCoxeter.jl")
include("Pi1/CosetCertificate.jl")

end # module Pi1
