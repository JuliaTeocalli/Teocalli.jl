# SPDX-License-Identifier: GPL-3.0-or-later
# K(Z/m, 1) with effective homology through the two free resolutions of Z over Z[Z/m] and a mapping cylinder.
# Method: the comparison maps and homotopies between the bar and the periodic resolution, tensored with Z, and the two reductions of the
# mapping cylinder of the comparison map onto its ends.
#
# Conventions. G = Z/m with the identity 0 and t = 1. A free Z[G]-module has the generators x of its basis; an element is
# a sum of terms c (g, x), g in G. A resolution `res` is given by the boundary d x of the generator (0, x) (a Z[G]-element), the
# Z-linear contracting homotopy `h(g, x)` of the augmented complex, and its generator `e0` of degree 0; the augmentation is `(g, e0) -> 1`.
#   bar:     x = [g_1|..|g_n] (nonidentity), d x = (g_1, [g_2..g_n]) + sum_{i<n} (-1)^i (0, [..|g_i + g_{i+1}|..]) + (-1)^n (0, [g_1..g_{n-1}])
#            (the middle term is absent if g_i + g_{i+1} = 0), h(g, x) = (0, [g|x]) for g != 0, h(0, x) = 0;
#   cyclic:  x = e_k; d e_k = -(0, e_{k-1}) + (1, e_{k-1}) for k odd, sum_j (j, e_{k-1}) for k even > 0; h(g, e_k) = (0, e_{k+1}) if k is odd and
#            g = m - 1, sum_{i<g} (i, e_{k+1}) if k is even, 0 otherwise.
# The comparison map F: src -> dst is the Z[G]-linear map with F(e0) = (0, e0') and F(x) = h'(F^(d x)) (F^ the Z[G]-linear extension, h'
# applied termwise); the homotopy of src is H(x) = h((0, x)) - h(N^ F x) - h(H^ (d x)) (N the comparison map dst -> src; the last term only
# in degree > 0). Tensoring with Z (dropping the group element of the values at (0, x)) turns these into Z-chain maps between the Z-complexes
# C(K(Z/m,1)) (the bar resolution: the same generators and differential as the simplicial chain complex) and the small complex
# Z <- Z <-0- Z <-m- ... (the cyclic one, one generator e_k per degree with d e_k = m e_{k-1} for k even, 0 for k odd).
# The mapping cylinder of f: A -> B has the generators (A1, a) of degree n for a in A_{n-1}, (B, b) for b in B_n, (A2, a) for a in A_n
# (in this order), d(a1) = -d a1 + f a1 - a1', d b = d b, d a2 = d a2; it is reduced to B and to A (formulas in `cylinder_reductions`).
#
# The Z[G]-layer is two small structs and dictionaries (no registries of groups or Z[G]-complexes); only the cyclic group is supported; the cyclic
# resolution has no generators in negative degrees; the bar resolution tensored with Z is the simplicial chain complex of `cyclic_group_set`
# itself; the cylinder's morphisms are defined on generators (`:generator`); coefficients are checked integers.

const ZGEl{E} = Dict{Tuple{Int,E},Int}

"""
    ZGResolution{E}

A free resolution of Z over ``\\mathbb{Z}``[``\\mathbb{Z}/m``] by free modules on the generators `E` (see the header): `degree(x)` the degree of a generator, `d(x)`
the boundary of `(0, x)`, `h(g, x)` the contracting homotopy, `e0` the generator of degree 0.
"""
struct ZGResolution{E}
    name::String
    m::Int
    degree::Function
    d::Function
    h::Function
    e0::E
end

# acc += c * x, the group elements reduced mod m
function zg_addto!(acc::ZGEl{E}, x::ZGEl{E}, c::Integer) where {E}
    for (key, k) in x
        v = checked_add(get(acc, key, 0), checked_mul(Int(c), k))
        v == 0 ? delete!(acc, key) : (acc[key] = v)
    end
    return acc
end

"g . x for the group element `g` (left multiplication of every term)."
function zg_shift(m::Integer, g::Integer, x::ZGEl{E}) where {E}
    out = ZGEl{E}()
    for ((g1, e), k) in x
        out[(mod(g1 + Int(g), m), e)] = k
    end
    return out
end

"The Z[G]-linear extension of `F` (generator -> Z[G]-element, the value at `(0, x)`) to the Z[G]-element `x`."
function zg_lift(m::Integer, F::Function, x::ZGEl, ::Type{E2}) where {E2}
    out = ZGEl{E2}()
    for ((g, e), k) in x
        zg_addto!(out, zg_shift(m, g, F(e)::ZGEl{E2}), k)
    end
    return out
end

"The Z-linear extension of `h(g, x)` (an element) to the element `x`."
function zg_zlift(h::Function, x::ZGEl, ::Type{E2}) where {E2}
    out = ZGEl{E2}()
    for ((g, e), k) in x
        zg_addto!(out, h(g, e)::ZGEl{E2}, k)
    end
    return out
end

"The boundary of the element `x` of the resolution."
zg_boundary(res::ZGResolution{E}, x::ZGEl{E}) where {E} = zg_lift(res.m, res.d, x, E)

"""
    bar_resolution(m) -> ZGResolution{Vector{Int}}

The bar resolution of Z over ``\\mathbb{Z}``[``\\mathbb{Z}/m``], with the boundary and contracting homotopy of the header.
"""
function bar_resolution(m::Integer)
    d = function (x::Vector{Int})
        n = length(x)
        out = ZGEl{Vector{Int}}()
        n == 0 && return out
        zg_addto!(out, ZGEl{Vector{Int}}((x[1], x[2:end]) => 1), 1)
        for i in 1:n - 1
            s = mod(x[i] + x[i + 1], m)
            s == 0 && continue
            zg_addto!(out, ZGEl{Vector{Int}}((0, vcat(x[1:i - 1], [s], x[i + 2:end])) => 1), isodd(i) ? -1 : 1)
        end
        zg_addto!(out, ZGEl{Vector{Int}}((0, x[1:n - 1]) => 1), isodd(n) ? -1 : 1)
        return out
    end
    h = (g, x) -> g == 0 ? ZGEl{Vector{Int}}() : ZGEl{Vector{Int}}((0, vcat([Int(g)], x)) => 1)
    return ZGResolution{Vector{Int}}("bar($m)", m, length, d, h, Int[])
end

"""
    cyclic_resolution(m) -> ZGResolution{Int}

The periodic resolution `... -> Z[G] -(N)-> Z[G] -(t-1)-> Z[G] -> Z`, with the contracting homotopy of the header.
"""
function cyclic_resolution(m::Integer)
    d = function (k::Int)
        out = ZGEl{Int}()
        k == 0 && return out
        if isodd(k)
            out[(0, k - 1)] = -1
            out[(1 % m, k - 1)] = 1
        else
            for j in 0:m - 1
                out[(j, k - 1)] = 1
            end
        end
        return out
    end
    h = function (g, k::Int)
        out = ZGEl{Int}()
        if isodd(k)
            g == m - 1 && (out[(0, k + 1)] = 1)
        else
            for i in 0:g - 1
                out[(i, k + 1)] = 1
            end
        end
        return out
    end
    return ZGResolution{Int}("cyclic($m)", m, k -> k, d, h, 0)
end

"""
    comparison_map(src, dst) -> Function

The Z[G]-linear chain map `src -> dst` over the identity of Z as a memoised function ``x \\to F(0, x)`` (a `ZGEl` of `dst`).
"""
function comparison_map(src::ZGResolution{E1}, dst::ZGResolution{E2}) where {E1,E2}
    src.m == dst.m || throw(ArgumentError("comparison_map: different groups"))
    memo = Dict{E1,ZGEl{E2}}(); lk = ReentrantLock()
    function F(x::E1)
        return cached(memo, x, lk) do
            if src.degree(x) == 0
                ZGEl{E2}((0, dst.e0) => 1)
            else
                zg_zlift(dst.h, zg_lift(src.m, F, src.d(x), E2), E2)
            end
        end
    end
    return F
end

"""
    comparison_homotopy(src, dst, Fm, Fn) -> Function

The homotopy `H` (degree +1) of `src` between the identity and `Fn Fm` (`Fm: src -> dst`, `Fn: dst -> src` from `comparison_map`), as a
memoised function ``x \\to H(0, x)``: `H x = h(0, x) - h(N^ F x) - h(H^ d x)`.
"""
function comparison_homotopy(src::ZGResolution{E1}, dst::ZGResolution{E2}, Fm::Function, Fn::Function) where {E1,E2}
    memo = Dict{E1,ZGEl{E1}}(); lk = ReentrantLock()
    function H(x::E1)
        return cached(memo, x, lk) do
            r = ZGEl{E1}()
            zg_addto!(r, src.h(0, x)::ZGEl{E1}, 1)
            zg_addto!(r, zg_zlift(src.h, zg_lift(src.m, Fn, Fm(x)::ZGEl{E2}, E1), E1), -1)
            src.degree(x) > 0 && zg_addto!(r, zg_zlift(src.h, zg_lift(src.m, H, src.d(x), E1), E1), -1)
            r
        end
    end
    return H
end

# ---- the Z-level: tensoring with Z -------------------------------------------------------------------------------------------------------

"""
    cyclic_zcomplex(m) -> ChainComplex{Int}

The cyclic resolution tensored with Z: one generator ``e_{k}`` in each degree ``k \\ge 0``, `d e_k = m e_{k-1}` for even `k > 0`, `0` for odd `k`.
"""
function cyclic_zcomplex(m::Integer)
    M = graded_module(Int; basis = n -> n >= 0 ? Int[n] : Int[], lt = isless, base_generator = 0, name = "cyclic($m) (x) Z")
    dfn = (n, k) -> (n >= 1 && iseven(n)) ? Tuple{Int,Int}[(k - 1, Int(m))] : Tuple{Int,Int}[]
    return chain_complex(M, dfn; name = "cyclic($m) (x) Z")
end

"""
    zg_twisted_morphism(F, source, target, degree, ::Type{E2}; name) -> Morphism

The Z-morphism obtained from the Z[G]-map `F` (values at `(0, x)`): `x` goes to the sum of `c y` over the terms `c (g, y)` of `F(x)`.
"""
function zg_twisted_morphism(F::Function, source::ChainComplex, target::ChainComplex, degree::Integer; name::AbstractString = "")
    rule = function (n, id)
        x = generator(interner(source.graded_module, n), id)
        I = interner(target.graded_module, n + degree)
        ids = Int32[]; coefficients = Int[]
        for ((_, y), k) in F(x)
            push!(ids, intern!(I, y)); push!(coefficients, k)
        end
        return combination_from_terms(n + degree, ids, coefficients)
    end
    return build_morphism(source, target, degree, rule; strategy = :generator, name = name, origin = (:zg_twisted_morphism, name))
end

# ---- the mapping cylinder ---------------------------------------------------------------------------------------------------------------

"A generator of a mapping cylinder: `tag` 0 (A1: a in A_(n-1)), 1 (B: b in B_n) or 2 (A2: a in A_n), and the id in that complex."
struct CylinderGenerator
    tag::Int8
    id::Int32
end
cyl_lt(a::CylinderGenerator, b::CylinderGenerator) = (a.tag, a.id) < (b.tag, b.id)
cyl_terms(tag::Integer, c::Combination) = Tuple{CylinderGenerator,Int}[(CylinderGenerator(Int8(tag), Int32(i)), k) for (i, k) in terms(c)]

"""
    cylinder(f) -> ChainComplex{CylinderGenerator}

The mapping cylinder of the chain map ``f: A \\to B`` (degree 0, effective `A` and `B`): `d(a1) = -d a1 + f a1 - a1'`, `d b = d b`, `d a2 = d a2`.
"""
function cylinder(f::Morphism)
    f.degree == 0 || throw(ArgumentError("cylinder: the morphism has degree $(f.degree)"))
    A, B = f.source, f.target
    (is_effective(A) && is_effective(B)) || throw(ArgumentError("cylinder: A and B must be effective"))
    basis = n -> vcat(CylinderGenerator[CylinderGenerator(Int8(0), Int32(i)) for i in 1:(n >= 1 ? generator_count(A, n - 1) : 0)],
                      CylinderGenerator[CylinderGenerator(Int8(1), Int32(i)) for i in 1:generator_count(B, n)],
                      CylinderGenerator[CylinderGenerator(Int8(2), Int32(i)) for i in 1:generator_count(A, n)])
    M = graded_module(CylinderGenerator; basis = basis, lt = cyl_lt, maxdeg = min(A.maxdeg + 1, B.maxdeg), name = "cylinder($(f.name))")
    dfn = function (n, g)
        if g.tag == 0
            return vcat([(t, -k) for (t, k) in cyl_terms(0, differential_of_generator(A, n - 1, g.id))], cyl_terms(1, apply_to_generator(f, n - 1, g.id)),
                        [(CylinderGenerator(Int8(2), g.id), -1)])
        elseif g.tag == 1
            return cyl_terms(1, differential_of_generator(B, n, g.id))
        else
            return cyl_terms(2, differential_of_generator(A, n, g.id))
        end
    end
    return chain_complex(M, dfn; maxdeg = M.maxdeg, name = M.name)
end

# the combination of degree n of a cylinder with parts ca (A1: a combination of A_(n-1)), cb (B_n), cc (A2: A_n)
function cyl_join(cyl::ChainComplex, n::Integer, ca::Combination, cb::Combination, cc::Combination)
    return make_combination(cyl, n, vcat(cyl_terms(0, ca), cyl_terms(1, cb), cyl_terms(2, cc)))
end

"""
    cylinder_reductions(f, g, h, k, cyl = cylinder(f)) -> (Reduction, Reduction)

The reductions of the mapping cylinder `cyl` of ``f: A \\to B`` onto `B` (`right_reduction`) and onto `A` (`left_reduction`), given ``g: B \\to A`` and the homotopies
``h: A \\to A``, ``k: B \\to B`` (degree +1) between `g f` and `f g` and the identities:
- `rf(a1, b, a2) = b + f a2`, `rg b = b`, `rh(a1, b, a2) = -a2` (into the A1 part);
- `lf(a1, b, a2) = a2 + g b - h a1`, `lg a = a` (into the A2 part), `lh` the homotopy written out in the body.
"""
function cylinder_reductions(f::Morphism, g::Morphism, h::Morphism, k::Morphism, cyl::ChainComplex = cylinder(f))
    A, B = f.source, f.target
    ap(m, c) = apply(m, c)
    # right reduction onto B
    rf = build_morphism(cyl, B, 0, function (n, id)
        t = generator(interner(cyl.graded_module, n), id)
        t.tag == 0 && return zero_combination(n)
        t.tag == 1 && return term_combination(n, t.id)
        return apply_to_generator(f, n, t.id)
    end; strategy = :generator, name = "cylinder_rf")
    rg = build_morphism(B, cyl, 0, (n, id) -> make_combination(cyl, n, [(CylinderGenerator(Int8(1), Int32(id)), 1)]); strategy = :generator, name = "cylinder_rg")
    rh = build_morphism(cyl, cyl, 1, function (n, id)
        t = generator(interner(cyl.graded_module, n), id)
        t.tag == 2 || return zero_combination(n + 1)
        return make_combination(cyl, n + 1, [(CylinderGenerator(Int8(0), t.id), -1)])
    end; strategy = :generator, name = "cylinder_rh")
    right_reduction = build_reduction(cyl, B, rf, rg, rh; name = "cylinder_right_reduction", origin = (:cylinder_right_reduction, f))
    # left reduction onto A
    lf = build_morphism(cyl, A, 0, function (n, id)
        t = generator(interner(cyl.graded_module, n), id)
        t.tag == 2 && return term_combination(n, t.id)
        t.tag == 1 && return ap(g, term_combination(n, t.id))
        return negate_combination(ap(h, term_combination(n - 1, t.id)))
    end; strategy = :generator, name = "cylinder_lf")
    lg = build_morphism(A, cyl, 0, (n, id) -> make_combination(cyl, n, [(CylinderGenerator(Int8(2), Int32(id)), 1)]); strategy = :generator, name = "cylinder_lg")
    lh = build_morphism(cyl, cyl, 1, function (n, id)
        t = generator(interner(cyl.graded_module, n), id)
        t.tag == 2 && return zero_combination(n + 1)
        if t.tag == 1
            b = term_combination(n, t.id)
            gb = ap(g, b)
            return cyl_join(cyl, n + 1, gb, ap(k, b), subtract_combinations(ap(h, gb), ap(g, ap(k, b))))
        end
        a = term_combination(n - 1, t.id)
        ha = ap(h, a); fa = ap(f, a); kfa = ap(k, fa); kkfa = ap(k, kfa); gkfa = ap(g, kfa)
        fha = ap(f, ha); gfha = ap(g, fha); kfha = ap(k, fha)
        a1 = add_combinations(negate_combination(ha), subtract_combinations(gfha, gkfa))
        bp = subtract_combinations(kfha, kkfa)
        # -h h a - h g k f a + h g f h a + g k k f a - g k f h a
        a2 = lincomb(n + 1, Combination[ap(h, ha), ap(h, gkfa), ap(h, gfha), ap(g, kkfa), ap(g, kfha)], [-1, -1, 1, 1, -1])
        return cyl_join(cyl, n + 1, a1, bp, a2)
    end; strategy = :generator, name = "cylinder_lh")
    left_reduction = build_reduction(cyl, A, lf, lg, lh; name = "cylinder_left_reduction", origin = (:cylinder_left_reduction, f))
    return left_reduction, right_reduction
end

# ---- the quotient of the cylinder by the acyclic subcomplex Q = span{sigma, s0 - c0} ------------------------------------------------------

"""
    CylQuotient

The mapping cylinder `cyl` of ``f: A \\to B`` (with `A_0 = Z a0`, `B_0 = Z b0`, `f(a0) = b0`) and its quotient `q` by the acyclic subcomplex
`Q = span{sigma, s0 - c0}`: `sigma` the generator of tag 0 over `a0` (degree 1, `d sigma = c0 - s0`), `s0` the generator of tag 2 over
`a0` and `c0` the generator of tag 1 over `b0` (degree 0). The generators of `q` are those of `cyl` except `sigma` and `c0`; the class of
`c0` is that of `s0`. So ``q_{0} = \\mathbb{Z}`` and `q` is reduced.

**Method.** The quotient of a chain complex by an acyclic subcomplex. A reduction ``(f, g, h)`` of ``T`` onto ``B`` descends to ``T/Q`` when ``f(Q) = 0``, ``h(Q) \\subseteq Q`` and ``Q`` is a subcomplex (then ``g f(Q) = 0`` as well), because every identity of a reduction holds on ``T`` and so modulo ``Q``. The quotient is needed because the bar construction of the unreduced cylinder would keep the degree 0 terms of a boundary as bar items of degree 1 outside the basis.

**Reference.** Rubio and Sergeraert, Constructive Algebraic Topology, Bull. Sci. Math. 126 (2002), Section 1 (the definition of a reduction).
"""
struct CylQuotient
    cyl::ChainComplex{CylinderGenerator}
    q::ChainComplex{CylinderGenerator}
    sigma::CylinderGenerator
    s0::CylinderGenerator
    c0::CylinderGenerator
end

"""
    cylinder_quotient(f, cyl = cylinder(f)) -> CylQuotient

Errors unless ``A_{0}`` and ``B_{0}`` each have one generator, `f(a0) = b0` with coefficient 1 and `d sigma = c0 - s0`.
"""
function cylinder_quotient(f::Morphism, cyl::ChainComplex{CylinderGenerator} = cylinder(f))
    A, B = f.source, f.target
    (generator_count(A, 0) == 1 && generator_count(B, 0) == 1) || throw(ArgumentError("cylinder_quotient: A_0 and B_0 must each have one generator"))
    fa = apply_to_generator(f, 0, 1)
    (length(fa.ids) == 1 && fa.coefficients[1] == 1) || throw(ArgumentError("cylinder_quotient: f(a0) is not one generator with coefficient 1"))
    sigma, s0, c0 = CylinderGenerator(Int8(0), Int32(1)), CylinderGenerator(Int8(2), Int32(1)), CylinderGenerator(Int8(1), fa.ids[1])
    dsig = Set(generator_terms(cyl.graded_module, differential_of_generator(cyl, 1, intern!(interner(cyl.graded_module, 1), sigma))))
    dsig == Set([(c0, 1), (s0, -1)]) || throw(ArgumentError("cylinder_quotient: d sigma = $(sort(collect(dsig); by = x -> (x[1].tag, x[1].id))), expected c0 - s0"))
    keep = (n, g) -> !((n == 1 && g == sigma) || (n == 0 && g == c0))
    M = graded_module(CylinderGenerator; basis = n -> filter(g -> keep(n, g), basis(cyl.graded_module, n)), lt = cyl_lt, maxdeg = cyl.graded_module.maxdeg, name = "$(cyl.name)/Q")
    # a generator of the cylinder is a CylinderGenerator *and a degree*: sigma only in degree 1, s0 and c0 only in degree 0
    proj = (n, ts) -> Tuple{CylinderGenerator,Int}[(n == 0 && g == c0 ? s0 : g, k) for (g, k) in ts if !(n == 1 && g == sigma)]
    dfn = (n, g) -> proj(n - 1, generator_terms(cyl.graded_module, differential_of_generator(cyl, n, intern!(interner(cyl.graded_module, n), g))))
    return CylQuotient(cyl, chain_complex(M, dfn; maxdeg = cyl.maxdeg, name = M.name), sigma, s0, c0)
end

# the combination of the quotient that a combination of the cylinder represents
function cylq_proj(Q::CylQuotient, c::Combination)
    n = c.degree
    ts = Tuple{CylinderGenerator,Int}[(n == 0 && g == Q.c0 ? Q.s0 : g, k) for (g, k) in generator_terms(Q.cyl.graded_module, c) if !(n == 1 && g == Q.sigma)]
    return make_combination(Q.q, c.degree, ts)
end
# the generator of the cylinder that the generator `id` of the quotient is
cylq_lift(Q::CylQuotient, n::Integer, id::Integer) = intern!(interner(Q.cyl.graded_module, n), generator(interner(Q.q.graded_module, n), id))

"""
    cylq_conditions(Q, rho) -> Vector{String}

The conditions under which the reduction `rho` of `Q.cyl` descends to `Q.q`, those that fail: `f(sigma) = 0`, `f(s0 - c0) = 0`,
`h(sigma) = 0` (so ``h(Q_{1})`` is in ``Q_{2} = 0``), `h(s0 - c0)` a multiple of `sigma`.
"""
function cylq_conditions(Q::CylQuotient, ρ::Reduction)
    cyl = Q.cyl
    sg = term_combination(1, intern!(interner(cyl.graded_module, 1), Q.sigma))
    s0 = term_combination(0, intern!(interner(cyl.graded_module, 0), Q.s0)); c0 = term_combination(0, intern!(interner(cyl.graded_module, 0), Q.c0))
    z = subtract_combinations(s0, c0)
    bad = String[]
    iszero(apply(ρ.f, sg)) || push!(bad, "f(sigma) != 0")
    iszero(apply(ρ.f, z)) || push!(bad, "f(s0 - c0) != 0")
    iszero(apply(ρ.h, sg)) || push!(bad, "h(sigma) != 0")
    all(==(sg.ids[1]), apply(ρ.h, z).ids) || push!(bad, "h(s0 - c0) is not a multiple of sigma")
    return bad
end

"""
    cylq_descend(Q, rho) -> Reduction

The reduction `Q.q => rho.bottom_complex` induced by `rho: Q.cyl => rho.bottom_complex`: `f' [x] = f x`, `g' = [g]`, `h' [x] = [h x]`. Errors if a condition of
`cylq_conditions` fails.
"""
function cylq_descend(Q::CylQuotient, ρ::Reduction)
    ρ.top_complex === Q.cyl || throw(ArgumentError("cylq_descend: the top of $(ρ.name) is not the cylinder"))
    bad = cylq_conditions(Q, ρ)
    isempty(bad) || throw(ArgumentError("cylq_descend: the reduction $(ρ.name) does not descend to the quotient: " * join(bad, "; ")))
    f = build_morphism(Q.q, ρ.bottom_complex, 0, (n, id) -> apply_to_generator(ρ.f, n, cylq_lift(Q, n, id)); strategy = :generator, name = "$(ρ.f.name)/Q")
    g = build_morphism(ρ.bottom_complex, Q.q, 0, (n, id) -> cylq_proj(Q, apply_to_generator(ρ.g, n, id)); strategy = :generator, name = "$(ρ.g.name)/Q")
    h = build_morphism(Q.q, Q.q, 1, (n, id) -> cylq_proj(Q, apply_to_generator(ρ.h, n, cylq_lift(Q, n, id))); strategy = :generator, name = "$(ρ.h.name)/Q")
    return build_reduction(Q.q, ρ.bottom_complex, f, g, h; name = "$(ρ.name)/Q", origin = (:cylq_descend, ρ.name))
end

"""
    k_zp_1(m) -> EMSpace

``K(\\mathbb{Z}/m, 1)``, ``m \\ge 2``: the nerve of the cyclic group with the effective homology of `em_zp1_effective_homology`.
"""
function k_zp_1(m::Integer)
    grp = k_g_1_group(m)
    C = simplicial_set_chain_complex(grp.set)
    return EMSpace{EMZ1Generator}("K(Z/$m,1)", Int(m), 1, grp, C, em_zp1_effective_homology(m, C))
end

"""
    em_zp1_effective_homology(m, C) -> Equivalence

`C(K(Z/m,1)) <= Cyl(f)/Q => cyclic(m) (x) Z` for the comparison map `f` from the bar to the cyclic resolution, with `g` the map back and
the two homotopies (the bar one is `h`, the cyclic one `k`). The top is the quotient `Cyl(f)/Q` of the cylinder (`cylinder_quotient`), which is
reduced, so that its bar construction is a reduction (see `CylQuotient`).
"""
function em_zp1_effective_homology(m::Integer, C::ChainComplex)
    cyl, left_reduction, right_reduction, f = em_zp_1_cylinder(m, C)
    Q = cylinder_quotient(f, cyl)
    return build_equivalence(cylq_descend(Q, left_reduction), cylq_descend(Q, right_reduction); name = "em_zp1_effective_homology($m)", origin = (:em_zp1_effective_homology, Int(m)))
end

"""
    em_zp_1_cylinder(m, C) -> (cyl, left_reduction, right_reduction, f)

The mapping cylinder of the comparison map `f: C -> cyclic(m) (x) Z` and its two reductions, before the quotient by `Q` (the data of `em_zp1_effective_homology`).
"""
function em_zp_1_cylinder(m::Integer, C::ChainComplex)
    bar, cyc = bar_resolution(m), cyclic_resolution(m)
    F = comparison_map(bar, cyc); N = comparison_map(cyc, bar)
    Hb = comparison_homotopy(bar, cyc, F, N); Hc = comparison_homotopy(cyc, bar, N, F)
    B = cyclic_zcomplex(m)
    f = zg_twisted_morphism(F, C, B, 0; name = "f")
    g = zg_twisted_morphism(N, B, C, 0; name = "g")
    h = zg_twisted_morphism(Hb, C, C, 1; name = "h")
    k = zg_twisted_morphism(Hc, B, B, 1; name = "k")
    cyl = cylinder(f)
    left_reduction, right_reduction = cylinder_reductions(f, g, h, k, cyl)
    return cyl, left_reduction, right_reduction, f
end
