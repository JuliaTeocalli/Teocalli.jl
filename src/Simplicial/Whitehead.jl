# SPDX-License-Identifier: GPL-3.0-or-later
# The Whitehead kill step: from a stage X of the tower (a simplicial set with effective homology, simply connected, H_n(X) the first
# nonzero homology) to the total space X x_tau K(pi, n - 1) of the fibration of the fundamental cocycle of a summand of H_n, with its effective
# homology. The tower is driven degree by degree elsewhere; this file only exposes the step.
# Method: the class of a summand of H_n, pulled back to the chain complex of X by `cls o rf o lg` of its effective homology, gives a twisting
# function into K(pi, n - 1); the total space gets its effective homology from the twisted Eilenberg-Zilber reduction; ref: May, Simplicial
# Objects in Algebraic Topology, Sections 18 and 23; Whitehead, Elements of Homotopy Theory, IX (the Postnikov-Whitehead tower).
# With one fibration per summand of H_n (`kill_summand`), the kills are in the order of the summands and the class is recomputed on every new total.
#
# (1) The dispatch on the summand is on its typed modulus (0: Z, 2: Z/2, m >= 3: Z/m), never on printed homology; (2) the summands come
# in the order of `homology` (torsion ascending, then free); (3) the total is not reduced further after a kill before the next class is
# computed: the effective complex of a total is the tensor product with the effective homology of K(pi, n - 1), which is
# infinite, and `kill_epi_reduction` needs a finite complex (the class of H_n is computed on the effective complex, whatever
# its degree-1 part, by `homology`); this changes the size of the complexes, not the homology; (4) the first stage's effective homology is the
# minimal reduction of its chain complex (the effective_equivalence is only used through its right bottom, which has the homology of X).

"""
    WhiteheadStage

A stage of the Whitehead tower: `set` its simplicial set, `chains` its chain complex (`effective_equivalence.left_complex`), `effective_equivalence` its effective homology, `kill = (n, moduli)` the
kill that made it from `prev` (`nothing` for the first stage): the fibre was ``K(\\pi_{1}, n - 1)`` x ... x ``K(\\pi_{s}, n - 1)`` for the moduli (0 for Z, m for ``\\mathbb{Z}/m``) of the
killed summands of ``H_{n}``, one of them for `kill_summand`.
"""
struct WhiteheadStage
    index::Int
    set::SimplicialSet
    chains::ChainComplex
    effective_equivalence::Equivalence
    kill::Union{Nothing,NamedTuple{(:n, :moduli),Tuple{Int,Vector{Int}}}}
    prev::Union{Nothing,WhiteheadStage}
end

"The homology of the effective complex of the stage in degree `k`."
stage_homology(S::WhiteheadStage, k::Integer) = homology_group(S.effective_equivalence.right_complex, k)

"The highest dimension with a nondegenerate simplex of the effective simplicial set `X`."
function top_dimension(X::SimplicialSet)
    is_effective(X) || throw(ArgumentError("top_dimension: $(X.name) is not effective"))
    top = 0
    for d in 0:min(X.maxdeg, 64)
        isempty(X.basis(d)) || (top = d)
    end
    return top
end

const NOT_REDUCED_ADVICE = ". Give `homotopy_groups` the facets of the complex instead of a simplicial set (it builds a reduced model with `input_model`), or reduce the set to one vertex first"
const NOT_SIMPLY_CONNECTED_ADVICE = ". `homotopy_groups(facets, n)` runs the pi_1 gate first and reports the fundamental group; a space with a finite pi_1 goes through its universal cover (`universal_cover`), which `homotopy_groups` on facets takes by itself"

"""
    whitehead_base(X; top = top_dimension(X), effective_equivalence = nothing) -> WhiteheadStage

The first stage on the effective simplicial set `X` (or, with `effective_equivalence` given, on a locally effective one whose effective homology is `effective_equivalence`: its left bottom the chain complex of `X`, e.g. a loop space), which must be reduced (one vertex) with ``H_{1}(X) = 0``; it may have nondegenerate 1-simplices.
Its effective homology is the minimal reduction of its chain complex (`minimal_reduction(C, top)`), whose right bottom has no generator of degree 1.
``H_{1} = 0`` is necessary for simple connectivity, not sufficient: that `X` is simply connected is the caller's to establish (`Teocalli.Pi1.pi1_gate`
on the facets), and the Hurewicz argument of `kill_degree` and of `homotopy_groups` relies on it.

A base with nondegenerate 1-simplices takes the same route as one without:
`fundamental_cocycle` takes the class from `homology` of the right bottom (a cocycle on every generator of it, tested on complexes with
nonzero ``d_{n}``: test/algebra/homology.jl) and pulls it back through `rf o lg`, so it is a cocycle on all of ``C_{n}(X)`` whatever the 1-simplices of `X`;
the twisting function and the total space are built the same way. What can fail on a base with 1-simplices is local nilpotency of the
perturbation in the total space (`PerturbationSeriesError`, the bound of the perturbation series).
"""
function whitehead_base(X::SimplicialSet; effective_equivalence::Union{Nothing,Equivalence} = nothing, top::Integer = effective_equivalence === nothing ? top_dimension(X) : 0)
    if effective_equivalence !== nothing
        # an explicit effective homology (loop spaces, which are locally effective): its left bottom is the chain complex of `X`, its right bottom effective
        is_effective(X) && length(X.basis(0)) != 1 && throw(ArgumentError("whitehead_base: $(X.name) is not reduced (it has $(length(X.basis(0))) vertices)$NOT_REDUCED_ADVICE"))
        h1 = homology_group(effective_equivalence.right_complex, 1)
        iszero_group(h1) || throw(ArgumentError("whitehead_base: H_1($(X.name)) = $h1 is not zero, so the space is not simply connected$NOT_SIMPLY_CONNECTED_ADVICE"))
        return WhiteheadStage(1, X, effective_equivalence.left_complex, effective_equivalence, nothing, nothing)
    end
    length(X.basis(0)) == 1 ||
        throw(ArgumentError("whitehead_base: $(X.name) is not reduced (it has $(length(X.basis(0))) vertices)$NOT_REDUCED_ADVICE"))
    C = simplicial_set_chain_complex(X)
    E = equivalence_of(minimal_reduction(C, top))
    h1 = homology_group(E.right_complex, 1)
    iszero_group(h1) || throw(ArgumentError("whitehead_base: H_1($(X.name)) = $h1 is not zero, so the space is not simply connected$NOT_SIMPLY_CONNECTED_ADVICE"))
    return WhiteheadStage(1, X, C, E, nothing, nothing)
end

"The stage of a ``K(\\pi, n)`` (`KSpace`) as a base for the tests of the path fibration."
whitehead_stage(K::Union{EMSpace,FibreProduct}) = WhiteheadStage(1, K.group.set, K.chains, K.effective_equivalence, nothing, nothing)

const KSPACES = Dict{Tuple{Int,Int},EMSpace}()
"``K(\\mathbb{Z}, n)`` (`modulus = 0`), ``K(\\mathbb{Z}/2, n)`` (2), ``K(\\mathbb{Z}/m, n)`` (`m`), shared between the kills."
kspace(modulus::Integer, n::Integer) = get!(KSPACES, (Int(modulus), Int(n))) do
    modulus == 0 ? k_z(n) : modulus == 2 ? k_z2(n) : k_zp(modulus, n)
end

"""
    fundamental_cocycle(S, n, i = 1) -> (modulus, phi)

The cocycle of the `i`-th summand of ``H_{n}`` of the effective complex of `S`, pulled back to the chain complex of the simplicial set by `cls o rf o lg`:
`phi(g)` is the integer value (reduced mod `modulus` if it is nonzero) on the nondegenerate `n`-simplex `g` of `S.set`. `modulus` is 0 for Z, the order of a torsion summand otherwise.
Any summand can be chosen, in the order of `homology`.
"""
function fundamental_cocycle(S::WhiteheadStage, n::Integer, i::Integer = 1)
    H = homology(S.effective_equivalence.right_complex, n)
    1 <= i <= length(H.moduli) || throw(ArgumentError("fundamental_cocycle: H_$n of stage $(S.index) has $(length(H.moduli)) summands, not $i"))
    return fundamental_cocycle(S, H, i)
end
function fundamental_cocycle(S::WhiteheadStage, H::Homology, i::Integer)
    n = H.degree; modulus = H.moduli[i]
    E = S.effective_equivalence
    pulled = compose(cocycle_morphism(H, i, E.right_complex), compose(E.right_reduction.f, E.left_reduction.g))
    I = interner(S.chains.graded_module, n)
    memo = Dict{Any,Int}(); lk = ReentrantLock()
    phi = function (g)
        return cached(memo, g, lk) do
            v = 0
            for (_, k) in terms(apply_to_generator(pulled, n, intern!(I, g)))
                v = Base.checked_add(v, k)
            end
            modulus == 0 ? v : mod(v, modulus)
        end
    end
    return modulus, phi
end

"""
    fundamental_cocycles(S, H) -> Vector{Function}

The cocycles of every summand of `H = homology(S.effective_equivalence.right_complex, n)`, pulled back to the chain complex of the simplicial set as in `fundamental_cocycle`
(`phi_i(g)` the integer value on the nondegenerate `n`-simplex `g`, reduced mod the modulus of the summand if it is nonzero), sharing one memo of the
image `rf o lg` of each simplex so that a group of rank r costs one pullback per simplex, not r. All the classes come from one `homology` call.
"""
function fundamental_cocycles(S::WhiteheadStage, H::Homology)
    n = H.degree; E = S.effective_equivalence
    rflg = compose(E.right_reduction.f, E.left_reduction.g)
    I = interner(S.chains.graded_module, n)
    memo = Dict{Any,Vector{Tuple{Int32,Int}}}(); lk = ReentrantLock()
    image(g) = cached(memo, g, lk) do
        [(id, k) for (id, k) in terms(apply_to_generator(rflg, n, intern!(I, g)))]
    end
    return Function[
        let vals = H.cocycles[i].vals, modulus = H.moduli[i]
            g -> begin
                v = 0
                for (id, k) in image(g)
                    v = Base.checked_add(v, Base.checked_mul(k, vals[id]))
                end
                modulus == 0 ? v : mod(v, modulus)
            end
        end for i in eachindex(H.moduli)]
end

"""
    z_whitehead(B, n, phi) -> (Fibration, EMSpace)
    z2_whitehead(B, n, phi) -> (Fibration, EMSpace)
    zp_whitehead(m, B, n, phi) -> (Fibration, EMSpace)

The fibration ``B \\to K(\\pi, n - 1)`` of the twisting function of the `n`-cocycle `phi` (``\\pi = \\mathbb{Z}``, ``\\mathbb{Z}/2``, ``\\mathbb{Z}/m``) and the space ``K(\\pi, n - 1)``.
"""
function whitehead_fibration(modulus::Integer, B::SimplicialSet, n::Integer, phi::Function)
    n >= 2 || throw(ArgumentError("whitehead_fibration: n = $n should be at least 2"))
    K = kspace(modulus, n - 1)
    saved_attach!(K, [Int(modulus)], n - 1)
    return fibration(B, K.group, whitehead_simplex_rule(B, n, phi; modulus); name = "$(B.name)x_tau$(K.name)"), K
end
z_whitehead(B::SimplicialSet, n::Integer, phi::Function) = whitehead_fibration(0, B, n, phi)
z2_whitehead(B::SimplicialSet, n::Integer, phi::Function) = whitehead_fibration(2, B, n, phi)
zp_whitehead(m::Integer, B::SimplicialSet, n::Integer, phi::Function) = m >= 3 ? whitehead_fibration(m, B, n, phi) :
    throw(ArgumentError("zp_whitehead: the modulus $m should be at least 3 (2 is z2_whitehead)"))

"""
    kill_summand(S, n; summand = 1) -> WhiteheadStage

The stage ``S \\times_\\tau K(\\pi, n - 1)``, ``\\tau`` the twisting function of the fundamental cocycle of the given summand of ``H_{n}`` of `S` (the first one by default),
with its effective homology `fibration_total_effective_homology` through the twisted Eilenberg-Zilber reduction. The total is not reduced further (see the header).
"""
function kill_summand(S::WhiteheadStage, n::Integer; summand::Integer = 1)
    H = homology(S.effective_equivalence.right_complex, n)
    modulus, phi = fundamental_cocycle(S, H, summand)
    fib, K = whitehead_fibration(modulus, S.set, n, phi)
    pc = product_complexes(S.set, K.group.set; CX = S.chains, CY = K.chains)
    E = fibration_total_effective_homology(fib, pc, S.effective_equivalence, K.effective_equivalence; bypass_below = BYPASS[] ? Int(n) : 0)
    return watch!(WhiteheadStage(S.index + 1, fibration_total(fib), E.left_complex, E, (n = Int(n), moduli = [modulus]), S))
end

"Whether the stages skip the bottom perturbation on the generators whose base factor has degree below the kill degree (`bypass_perturbation`); the tests switch it off to compare."
const BYPASS = Ref(true)

"""
    kill_group(S, n) -> WhiteheadStage

The stage `S x_tau K(pi_1, n - 1) x ... x K(pi_s, n - 1)`: the fibration over the stage's set whose fibre is the product of the K's of all the summands of ``H_{n}`` of
`S` at once, ``\\tau`` the product of the twisting functions of the fundamental cocycles of the summands (`product_simplex_rule`), with the effective homology
`fibration_total_effective_homology` through the twisted Eilenberg-Zilber reduction and that of the product (`fibre_product`). One summand: the same as `kill_summand`.

**Method.** The homotopy fibre of the map ``X \\to K(\\pi_{1}, n) \\times \\cdots \\times K(\\pi_{s}, n)`` given by the classes ``c_{1}, \\dots, c_{s}`` is the total space of the fibration with the product fibre and the product twisting function.

**Reference.** May, Simplicial Objects in Algebraic Topology, Sections 18 and 23; Whitehead, Elements of Homotopy Theory, IX (the Postnikov-Whitehead tower).
"""
function kill_group(S::WhiteheadStage, n::Integer; H::Union{Nothing,Homology} = nothing)
    H === nothing && (H = homology(S.effective_equivalence.right_complex, n))
    H.degree == n || throw(ArgumentError("kill_group: the given homology is that of degree $(H.degree), not $n"))
    isempty(H.moduli) && throw(ArgumentError("kill_group: H_$n of stage $(S.index) is zero, there is nothing to kill"))
    phis = fundamental_cocycles(S, H)
    moduli = Int[H.moduli...]
    K = fibre_kspace(moduli, n - 1)
    saved_attach!(K, moduli, n - 1)
    simplex_rule = product_simplex_rule([whitehead_simplex_rule(S.set, n, phis[i]; modulus = moduli[i]) for i in eachindex(moduli)])
    fib = fibration(S.set, K.group, simplex_rule; name = "$(S.set.name)x_tau$(K.name)")
    pc = product_complexes(S.set, K.group.set; CX = S.chains, CY = K.chains)
    E = fibration_total_effective_homology(fib, pc, S.effective_equivalence, K.effective_equivalence; bypass_below = BYPASS[] ? Int(n) : 0)
    return watch!(WhiteheadStage(S.index + 1, fibration_total(fib), E.left_complex, E, (n = Int(n), moduli = moduli), S))
end

"""
    kill_degree(S, n; route = :product) -> WhiteheadStage

Kills ``H_{n}`` of the stage so that it is zero. ``H_{k}`` must be zero for ``1 \\le k < n`` (Hurewicz); then ``H_{n}(S)`` is ``\\pi_{n}`` of the space. `route = :product` is one
`kill_group` (one stage, the fibre the product of the K's of all summands); `route = :summand` is one `kill_summand` per summand, until ``H_{n}`` is zero
(one stage per summand). A stage that is already zero in degree `n` is returned as it is. `H` is `homology(S.effective_equivalence.right_complex, n)` if the caller has it
(the `:product` route uses it, the `:summand` route recomputes the class on every new stage).
"""
function kill_degree(S::WhiteheadStage, n::Integer; route::Symbol = :product, H::Union{Nothing,Homology} = nothing)
    route in (:product, :summand) || throw(ArgumentError("kill_degree: route $route is not :product or :summand"))
    for k in 1:n - 1
        iszero_group(stage_homology(S, k)) || throw(ArgumentError("kill_degree: H_$k of stage $(S.index) is not zero: $(stage_homology(S, k))"))
    end
    iszero_group(stage_homology(S, n)) && return S
    if route === :product
        S = kill_group(S, n; H)
        iszero_group(stage_homology(S, n)) ||
            throw(ErrorException("kill_degree: H_$n of the stage $(S.index) after the kill of all of H_$n is $(stage_homology(S, n)), not zero"))
        return S
    end
    while !iszero_group(stage_homology(S, n))
        S = kill_summand(S, n)
    end
    return S
end
iszero_group(G::AbelianGroup) = G.free_rank == 0 && isempty(G.torsion)

"""
    effective_homology_identity_failures(E, N; limit = 10, from = 0, sample = 0, rng = nothing) -> Vector{String}

The seven identities of both reductions of the effective homology `E` in degrees `from..N` (`from = 0`: all of them). The bottom on the right is effective, so it is checked on every generator; the top and the
left bottom are not enumerable in general, so they are checked on the generators that the computation reaches: the support of `rg` of the right-bottom generators and
the supports of their boundaries (top, in descending degrees), and the support of `lf` of those (left bottom).

With `sample = k > 0` only `k` generators of the right bottom per degree, drawn by `rng` (an `AbstractRNG`; the same seed gives the same draw), are checked, and the top and left
generators are those reached from them as above (a degree with at most `k` generators is checked whole). The identities are then tested on a subset: a pass is not a proof.
"""
function effective_homology_identity_failures(E::Equivalence, N::Integer; limit::Int = 10, from::Integer = 0, sample::Integer = 0, rng::Union{Nothing,Random.AbstractRNG} = nothing)
    T = E.top_complex; R = E.right_complex; L = E.left_complex
    from = max(Int(from), 0)
    from > N && return String[]
    sample > 0 && rng === nothing && throw(ArgumentError("effective_homology_identity_failures: sample = $sample needs an rng (a seeded Random.Xoshiro, so the draw can be repeated)"))
    topg = [Dict{Any,Nothing}() for _ in 0:N]
    rightg = sample > 0 ? [Any[] for _ in 0:N] : nothing
    for n in from:N
        m = generator_count(R, n)
        chosen = (sample > 0 && m > sample) ? sort!(Random.shuffle!(rng, collect(1:m))[1:Int(sample)]) : (1:m)
        sample > 0 && (rightg[n + 1] = Any[generator(interner(R.graded_module, n), i) for i in chosen])
        for i in chosen
            for (id, _) in terms(apply(E.right_reduction.g, term_combination(n, i)))
                topg[n + 1][generator(interner(T.graded_module, n), id)] = nothing
            end
        end
    end
    for n in N:-1:(from + 1), x in collect(keys(topg[n + 1]))
        for (id, _) in terms(differential_of_combination(T, term_combination(n, intern!(interner(T.graded_module, n), x))))
            topg[n][generator(interner(T.graded_module, n - 1), id)] = nothing
        end
    end
    leftg = [Dict{Any,Nothing}() for _ in 0:N]
    for n in from:N, x in keys(topg[n + 1])
        for (id, _) in terms(apply(E.left_reduction.f, term_combination(n, intern!(interner(T.graded_module, n), x))))
            leftg[n + 1][generator(interner(L.graded_module, n), id)] = nothing
        end
    end
    return equivalence_failures(E, from:N; limit, top_gens = n -> collect(keys(topg[n + 1])), left_gens = n -> collect(keys(leftg[n + 1])),
                                right_gens = sample > 0 ? (n -> rightg[n + 1]) : nothing)
end

"""
    stage_identity_failures(S, N; limit = 10, from = 0, sample = 0, rng = nothing) -> Vector{String}

`effective_homology_identity_failures` of the effective homology of the stage `S`, in degrees `from..N` (on a sample of `sample` generators per degree if `sample > 0`).
"""
stage_identity_failures(S::WhiteheadStage, N::Integer; limit::Int = 10, from::Integer = 0, sample::Integer = 0, rng = nothing) =
    effective_homology_identity_failures(S.effective_equivalence, N; limit, from, sample, rng)
