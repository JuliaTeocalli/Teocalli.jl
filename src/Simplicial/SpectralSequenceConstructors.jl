# SPDX-License-Identifier: GPL-3.0-or-later
# Spectral sequences built from fibrations and loop spaces: the Serre spectral sequence of a fibration total space or of a product (filtration by the degree of the base simplex),
# the Serre-Whitehead spectral sequence of the first stage of the Whitehead tower, and the Eilenberg-Moore spectral sequence of a loop space (filtration by the length of the cobar word).
# Method: the spectral sequence of a filtered effective chain complex; ref: McCleary, A User's Guide to Spectral Sequences (2001).
#
# (1) The spectral sequence is that of the effective complex of the total space (the right bottom of its effective homology) filtered by the degree of the first tensor
# factor; the groups and differentials of a filtration of the total space are computed through that complex anyway, so the filtration of the simplicial set
# itself is not built; (2) `check_filtration` checks that the differential of that complex lowers the index; (3) the stages are built with the bottom
# perturbation not bypassed; (4) the kills of the Serre-Whitehead sequence are the summands of H_n in the order of `homology` (torsion ascending, then free);
# (5) `E^r` is computed for `r >= 1`.

"The filtration index of a generator of a tensor product: the degree of its first factor."
tensor_product_flin(C::ChainComplex) = (n, id) -> Int(generator(interner(C, n), id).p)

"The filtration index of a generator of a cobar construction: minus the length of its word."
cobar_flin(C::ChainComplex) = (n, id) -> -length(generator(interner(C, n), id))

"""
    serre_spectral_sequence(E; name, check = 8) -> FilteredComplex

The Serre spectral sequence of a total space whose effective homology `E` has a tensor product `base (x) fibre` as right bottom: the filtered complex `E.right_complex` with the index the degree of the base factor; `check_filtration` runs on the degrees `<= check`.
The same construction serves a fibration and a Cartesian product.
"""
function serre_spectral_sequence(E::Equivalence; name::AbstractString = "serre($(E.right_complex.name))", check::Integer = 8)
    F = filtered_complex(E.right_complex, tensor_product_flin(E.right_complex); name)
    check_filtration(F, check)
    return F
end

"""
    serre_spectral_sequence(S::WhiteheadStage) -> FilteredComplex

The Serre spectral sequence of the fibration whose total space is the stage `S` (a kill of a previous stage).
"""
serre_spectral_sequence(S::WhiteheadStage; name::AbstractString = "serre($(S.set.name))", kw...) = serre_spectral_sequence(S.effective_equivalence; name, kw...)

"""
    serre_whitehead_fibration(X; top, bound = 20) -> WhiteheadStage

The first fibration of the Whitehead tower of the 1-reduced effective simplicial set `X`: one kill (`kill_summand`) per summand of the first non-zero ``H_{n}(X)`` (``n \\ge 2``), the total space with its effective
homology, built without the bypass of the bottom perturbation.
"""
function serre_whitehead_fibration(X::SimplicialSet; top::Integer = top_dimension(X), bound::Integer = 20)
    S = whitehead_base(X; top)
    n = findfirst(k -> !iszero_group(homology_group(S.effective_equivalence.right_complex, k)), 2:bound)
    n === nothing && throw(ArgumentError("serre_whitehead_fibration: $(X.name) has no nonzero homology in degrees 2..$bound"))
    n += 1
    H = homology(S.effective_equivalence.right_complex, n)
    old = BYPASS[]; BYPASS[] = false
    try
        for _ in 1:length(H.moduli)
            S = kill_summand(S, n)
        end
    finally
        BYPASS[] = old
    end
    return S
end

"""
    serre_whitehead_spectral_sequence(X; top, bound = 20) -> FilteredComplex

The Serre spectral sequence of the first fibration of the Whitehead tower of `X`.
"""
serre_whitehead_spectral_sequence(X::SimplicialSet; kw...) = serre_spectral_sequence(serre_whitehead_fibration(X; kw...); name = "serre-whitehead($(X.name))")

"""
    eilenberg_moore_spectral_sequence(X, E; n = 1) -> FilteredComplex

The Eilenberg-Moore spectral sequence of the loop space of the 1-reduced simplicial set `X` with effective homology `E`: the effective complex of `loop_space_effective_homology(X, E)`, a cobar construction, filtered
by minus the length of the word.
"""
function eilenberg_moore_spectral_sequence(X::SimplicialSet, E::Equivalence; name::AbstractString = "em($(X.name))", check::Integer = 8)
    EL = loop_space_effective_homology(X, E)
    F = filtered_complex(EL.right_complex, cobar_flin(EL.right_complex); name)
    check_filtration(F, check)
    return F
end

"""
    bicomplex_spectral_sequence(ms; maxdeg) -> FilteredComplex

The spectral sequence of the bicomplex of the list `ms` of chain maps (total complex filtered by the first bidegree).
"""
function bicomplex_spectral_sequence(ms::AbstractVector; maxdeg::Union{Nothing,Integer} = nothing, name::AbstractString = "bicomplex-ss")
    C, flin, _ = bicomplex_total(ms; maxdeg)
    F = filtered_complex(C, flin; name)
    check_filtration(F, C.maxdeg)
    return F
end

"""
    product_simplex_flin(degree, c::ProductSimplex) -> Int

The filtration index of a simplex of a (twisted) Cartesian product: its degree minus the number of degeneracies of the base factor, i.e. the dimension of the base simplex.
"""
product_simplex_flin(degree::Integer, c::ProductSimplex) = Int(degree) - count_ones(c.degeneracy1)

"""
    abar_bidegree(a::BarWord) -> (p, q)

`p` = the number of bars of the generator and `q` = the sum of the degrees of the algebra generators (the bar degrees minus one), so that `p + q` is the degree of the generator.
"""
abar_bidegree(a::BarWord) = (length(a.items), sum((Int(b.degree) for b in a.items); init = 0) - length(a.items))

"""
    abar_flin(degree, a::BarWord) -> Int

The filtration index of a bar-construction generator: its number of bars `p` (0 if `degree != p + q`).
"""
function abar_flin(degree::Integer, a::BarWord)
    p, q = abar_bidegree(a)
    return degree == p + q ? p : 0
end
