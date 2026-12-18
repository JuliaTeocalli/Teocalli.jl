# SPDX-License-Identifier: GPL-3.0-or-later
# The cobar construction of a 1-reduced coalgebra, and its functoriality on morphisms, reductions and equivalences (the horizontal
# differential added to the vertical cobar of an equivalence by the perturbation lemmas).
#
# Conventions. A generator of the cobar construction of C is a word [x_1 | ... | x_l] of generators of C of degree >= 2 (C is 1-reduced: one generator in degree 0, none in degree 1);
# the letter x_i of C-degree d_i + 1 is stored as the pair (d_i, id of x_i in C), `CobarGenerator`; the degree of the word is d_1 + ... + d_l, the empty word has degree 0 and is the base generator.
# The order of generators is by length, then lexicographically by letters ((d, id) for the C generators in their order).
#     vertical differential  d_v [x_1|...|x_l] = sum_i (-1)^{d_1 + ... + d_{i-1}} (-1)^{(l - i) + 1} [x_1|..|d x_i|..|x_l]                 (the signs of the recursion: first-sign
#         (-1)^{len(rest) + 1} on the head, rest-sign (-1)^{d_1} on the recursive part)
#     horizontal differential d_h [x_1|...|x_l] = sum_i (-1)^{(l - i) + 1} [x_1|..|x_i'|x_i''|..|x_l], summed over the terms x_i' (x) x_i'' of the reduced coproduct of x_i
#     the homotopy of a reduction (h, g f): h' [x_1|...|x_l] = sum_i +- [x_1|..|x_{i-1}| h x_i | g f x_{i+1} | ... | g f x_l]            (the term is negated when
#         (sum d_j is odd) XOR (an odd number of the letters x_i .. x_l of even degree d))
# Further conventions: (1) the reduced coproduct drops the terms `1 (x) x` and `x (x) 1` by their degrees (a factor of degree 0), so it does not depend on the
# order of the terms of the coproduct; (2) the coefficient of a coproduct term is kept (it need not be 1); (3) nothing is changed in place; (4) a C that is not 1-reduced
# (a generator of degree 1, or a nonzero differential on a generator of degree 2) is refused with an ArgumentError when a letter would get degree 0;
# (5) the basis of a degree is built for effective C only (locally effective otherwise); (6) `maxdeg` of the cobar complex is `C.maxdeg - 1`.

"A letter of a cobar word: `degree` (the degree of the letter in the cobar complex, one less than the degree of the generator in C) and the id of the generator in C."
struct CobarGenerator
    degree::Int32
    id::Int32
end

"A generator of the cobar construction: a word of letters."
struct CobarWord
    letters::Vector{CobarGenerator}
end
Base.:(==)(a::CobarWord, b::CobarWord) = a.letters == b.letters
Base.hash(a::CobarWord, h::UInt) = hash(a.letters, hash(:CobarWord, h))
Base.isless(a::CobarWord, b::CobarWord) = allp_lt(a, b)
Base.length(a::CobarWord) = length(a.letters)
Base.show(io::IO, a::CobarWord) = print(io, "[", join(["$(l.degree):$(l.id)" for l in a.letters], "|"), "]")

const NULL_ALLP = CobarWord(CobarGenerator[])

"The order of cobar words: shorter words first, then letter by letter by (degree, generator id)."
function allp_lt(a::CobarWord, b::CobarWord)
    la, lb = length(a.letters), length(b.letters)
    la != lb && return la < lb
    for i in 1:la
        x, y = a.letters[i], b.letters[i]
        x.degree != y.degree && return x.degree < y.degree
        x.id != y.id && return x.id < y.id
    end
    return false
end

"""
    cobar_words(C, n) -> Vector{CobarWord}

The generators of the cobar construction of degree `n` of an effective C: all words of total degree `n` with letters of degree >= 1. Their number grows exponentially with `n` (for the contractible
model of ``\\mathbb{CP}^{2}``, letters from 16, 30, 16 simplices: 28.3 million words in degree 6, 503 million in degree 7), so the enumeration is a check point of the budget (`check_budget` per word:
without it a run under a 12 GiB budget can grow far past its budget in here).
"""
function cobar_words(C::ChainComplex, n::Integer)
    n < 0 && return CobarWord[]
    n == 0 && return CobarWord[NULL_ALLP]
    out = CobarWord[]
    what = "the basis of degree $n of the cobar construction of $(C.name)"
    function rec(prefix::Vector{CobarGenerator}, left::Int)
        if left == 0
            check_budget(what)
            push!(out, CobarWord(copy(prefix))); return
        end
        for d in 1:left, id in 1:generator_count(C, d + 1)
            push!(prefix, CobarGenerator(Int32(d), Int32(id)))
            rec(prefix, left - d)
            pop!(prefix)
        end
    end
    rec(CobarGenerator[], Int(n))
    return out
end

"""
    cobar_graded_module(C; name, effective = is_effective(C)) -> GradedModule{CobarWord}

The words of the cobar construction. It is effective iff `C` is and `effective` is true. `effective = false` gives a locally effective module whose interners
are filled on demand (used by `loop_space_equivalence`). The base generator is the empty word.
"""
function cobar_graded_module(C::ChainComplex; name::AbstractString = "", effective::Bool = is_effective(C))
    C.graded_module.mindeg <= 0 || throw(ArgumentError("cobar: $(C.name) has generators of positive minimal degree"))   # generators below degree 0 (a bicone) are ignored: only the degrees >= 2 enter
    if is_effective(C)
        (generator_count(C, 0) == 1 && (C.maxdeg < 1 || generator_count(C, 1) == 0)) ||
            throw(ArgumentError("cobar: $(C.name) is not 1-reduced (it has $(generator_count(C, 0)) generators of degree 0 and $(C.maxdeg < 1 ? 0 : generator_count(C, 1)) of degree 1)"))
    end
    basis = effective && is_effective(C) ? (n -> cobar_words(C, n)) : nothing
    return graded_module(CobarWord; basis = basis, lt = allp_lt, base_generator = NULL_ALLP, maxdeg = C.maxdeg >= NO_MAXDEG ? NO_MAXDEG : max(C.maxdeg - 1, 0),
                         name = isempty(name) ? "Cobar($(C.name))" : String(name))
end

# a letter replaced by (a term of) other letters: a new word
replace_letter(w::CobarWord, i::Int, new::CobarGenerator...) = CobarWord(vcat(w.letters[1:i - 1], collect(CobarGenerator, new), w.letters[i + 1:end]))

function check_letter_degree(what::AbstractString, d::Integer)
    d >= 1 || throw(ArgumentError("cobar: $what has a letter of degree $d < 1: the complex is not 1-reduced (a generator of degree 1, or d != 0 on a generator of degree 2)"))
    return nothing
end

"The terms of the vertical differential of the word `w` of the cobar construction of `C`."
function cobar_vertical_terms(C::ChainComplex, w::CobarWord)
    l = length(w.letters)
    ts = Tuple{CobarWord,Int}[]
    prefix = 1
    for i in 1:l
        x = w.letters[i]
        c = differential_of_generator(C, Int(x.degree) + 1, x.id)
        if !iszero(c)
            check_letter_degree("the vertical differential of $w", Int(x.degree) - 1)
            s = prefix * (iseven(l - i) ? -1 : 1)
            for (y, k) in terms(c)
                push!(ts, (replace_letter(w, i, CobarGenerator(x.degree - Int32(1), y)), checked_mul(k, s)))
            end
        end
        prefix *= iseven(Int(x.degree)) ? 1 : -1
    end
    return ts
end

"The terms of the horizontal differential of the word `w` for the coproduct of `co`."
function cobar_horizontal_terms(co::Coalgebra, w::CobarWord)
    l = length(w.letters)
    ts = Tuple{CobarWord,Int}[]
    for i in 1:l
        x = w.letters[i]
        deg = Int(x.degree) + 1
        s = iseven(l - i) ? -1 : 1
        Ti = interner(co.tensor, deg)
        for (j, k) in terms(apply_to_generator(co.coproduct, deg, x.id))
            t = generator(Ti, j)
            p = Int(t.p); q = deg - p
            (p == 0 || q == 0) && continue                 # the reduced coproduct: no 1 (x) x, no x (x) 1
            check_letter_degree("the reduced coproduct of a generator of degree $deg", min(p, q) - 1)
            push!(ts, (replace_letter(w, i, CobarGenerator(Int32(p - 1), t.g1), CobarGenerator(Int32(q - 1), t.g2)), checked_mul(k, s)))
        end
    end
    return ts
end

function terms_to_cobar(M::GradedModule{CobarWord}, n::Integer, ts)
    I = interner(M, n)
    return combination_from_terms(n, Int32[intern!(I, w) for (w, _) in ts], Int[k for (_, k) in ts])
end

"""
    vertical_cobar(C; M = cobar_graded_module(C)) -> ChainComplex

The cobar construction of `C` with the vertical differential only (the one induced by ``d_{C}``).
"""
function vertical_cobar(C::ChainComplex; M::GradedModule{CobarWord} = cobar_graded_module(C))
    dfn = (n, w) -> cobar_vertical_terms(C, w)
    return chain_complex(M, dfn; maxdeg = M.maxdeg, name = "VCobar($(C.name))")
end

"""
    cobar_horizontal_differential(co, V) -> Morphism

The horizontal differential of the cobar construction of the coalgebra `co`, as a morphism of degree -1 of the vertical cobar construction `V = vertical_cobar(co.C)`.
"""
function cobar_horizontal_differential(co::Coalgebra, V::ChainComplex)
    V.graded_module isa GradedModule{CobarWord} || throw(ArgumentError("cobar_horizontal_differential: $(V.name) is not a cobar construction"))
    rule = function (n, id)
        w = generator(interner(V.graded_module, n), id)
        return terms_to_cobar(V.graded_module, n - 1, cobar_horizontal_terms(co, w))
    end
    return build_morphism(V, V, -1, rule; strategy = :generator, name = "dh($(co.name))", origin = (:cobar_horizontal_differential, co.name))
end

"""
    cobar(co) -> ChainComplex

The cobar construction of the 1-reduced coalgebra `co`: the vertical differential plus the horizontal one,
on the graded module of the vertical cobar construction.
"""
function cobar(co::Coalgebra; M::GradedModule{CobarWord} = cobar_graded_module(co.C))
    dfn = function (n, w)
        return vcat(cobar_vertical_terms(co.C, w), cobar_horizontal_terms(co, w))
    end
    return chain_complex(M, dfn; maxdeg = M.maxdeg, name = "Cobar($(co.name))")
end

# the products of combinations of letters: [y_1|..|y_l] for y_i in the terms of c_i
function product_words(lists::Vector{Vector{Tuple{CobarGenerator,Int}}})
    acc = Tuple{Vector{CobarGenerator},Int}[(CobarGenerator[], 1)]
    for lst in lists
        acc = Tuple{Vector{CobarGenerator},Int}[(vcat(w, [y]), checked_mul(k, kk)) for (w, k) in acc for (y, kk) in lst]
    end
    return acc
end

"""
    vertical_cobar_morphism(m, S, T) -> Morphism

The functor on a degree 0 morphism `m: C -> C'`: `[x_1|...|x_l] -> [m x_1|...|m x_l]` (products of the images, letter by letter), between the vertical cobar constructions `S` of `C` and `T` of `C'`.
"""
function vertical_cobar_morphism(m::Morphism, S::ChainComplex, T::ChainComplex)
    m.degree == 0 || throw(ArgumentError("vertical_cobar_morphism: the morphism has degree $(m.degree), expected 0"))
    is_identity_morphism(m) && S.graded_module === T.graded_module && return identity_morphism(S)
    rule = function (n, id)
        w = generator(interner(S.graded_module, n), id)
        lists = [Tuple{CobarGenerator,Int}[(CobarGenerator(x.degree, y), k) for (y, k) in terms(apply_to_generator(m, Int(x.degree) + 1, x.id))] for x in w.letters]
        prod = product_words(lists)
        return terms_to_cobar(T.graded_module, n, [(CobarWord(ws), k) for (ws, k) in prod])
    end
    return build_morphism(S, T, 0, rule; strategy = :generator, name = "VCobar($(m.name))", origin = (:vertical_cobar_morphism, m))
end

"""
    homotopy_vertical_cobar(h, gf, S) -> Morphism

The homotopy of the cobar construction of a reduction: `[x_1|...|x_l] -> sum_i +- [x_1|..|x_{i-1}| h x_i | gf x_{i+1}|...|gf x_l]` on the vertical cobar construction `S` of the top, with
the signs of the header. ``h: C \\to C`` of degree 1, `gf = g f`.
"""
function homotopy_vertical_cobar(h::Morphism, gf::Morphism, S::ChainComplex)
    (h.degree == 1 && gf.degree == 0) || throw(ArgumentError("homotopy_vertical_cobar: the morphism degrees are not the right ones"))
    is_zero_morphism(h) && return zero_morphism(S, S; degree = 1)
    rule = function (n, id)
        w = generator(interner(S.graded_module, n), id)
        letters = w.letters
        isempty(letters) && return zero_combination(n + 1)
        negate = isodd(sum(Int(x.degree) for x in letters))
        tail = Tuple{Vector{CobarGenerator},Int}[(CobarGenerator[], 1)]
        result = Tuple{CobarWord,Int}[]
        for i in length(letters):-1:1
            x = letters[i]
            iseven(Int(x.degree)) && (negate = !negate)
            hx = apply_to_generator(h, Int(x.degree) + 1, x.id)
            head = letters[1:i - 1]
            for (y, k) in terms(hx), (tw, tk) in tail
                push!(result, (CobarWord(vcat(head, [CobarGenerator(x.degree + Int32(1), y)], tw)), checked_mul(checked_mul(k, tk), negate ? -1 : 1)))
            end
            i == 1 && break
            gx = apply_to_generator(gf, Int(x.degree) + 1, x.id)
            tail = Tuple{Vector{CobarGenerator},Int}[(vcat([CobarGenerator(x.degree, z)], tw), checked_mul(k, tk)) for (z, k) in terms(gx) for (tw, tk) in tail]
        end
        return terms_to_cobar(S.graded_module, n + 1, result)
    end
    return build_morphism(S, S, 1, rule; strategy = :generator, name = "hCobar($(h.name))", origin = (:homotopy_vertical_cobar, h, gf))
end

"""
    vertical_cobar_reduction(ρ; top_complex, bottom_complex) -> Reduction

`f`, `g` and `h` of the reduction `ρ` on the vertical cobar constructions (the homotopy `homotopy_vertical_cobar(h, g f)`). A trivial reduction gives the trivial one.
"""
function vertical_cobar_reduction(ρ::Reduction; top_complex::Union{Nothing,ChainComplex} = nothing, bottom_complex::Union{Nothing,ChainComplex} = nothing)
    St = top_complex === nothing ? vertical_cobar(ρ.top_complex) : top_complex
    is_trivial_reduction(ρ) && return trivial_reduction(St)
    Sb = bottom_complex === nothing ? vertical_cobar(ρ.bottom_complex) : bottom_complex
    gf = compose(ρ.g, ρ.f)
    return build_reduction(St, Sb, vertical_cobar_morphism(ρ.f, St, Sb), vertical_cobar_morphism(ρ.g, Sb, St), homotopy_vertical_cobar(ρ.h, gf, St);
                      name = "VCobar($(ρ.name))", origin = (:vertical_cobar_reduction, ρ))
end

"""
    vertical_cobar_equivalence(E) -> Equivalence

The vertical cobar construction of an equivalence: each of the three complexes once, the two reductions on them.
"""
function vertical_cobar_equivalence(E::Equivalence; M::Union{Nothing,GradedModule{CobarWord}} = nothing)
    top_is_left_complex = E.left_complex === E.top_complex
    St = vertical_cobar(E.top_complex; M = (M !== nothing && top_is_left_complex) ? M : cobar_graded_module(E.top_complex))
    Sl = top_is_left_complex ? St : vertical_cobar(E.left_complex; M = M === nothing ? cobar_graded_module(E.left_complex) : M)
    Sr = E.right_complex === E.top_complex ? St : vertical_cobar(E.right_complex)
    return build_equivalence(vertical_cobar_reduction(E.left_reduction; top_complex = St, bottom_complex = Sl), vertical_cobar_reduction(E.right_reduction; top_complex = St, bottom_complex = Sr); name = "VCobar($(E.name))", origin = (:vertical_cobar_equivalence, E))
end

"""
    cobar_equivalence(E, co) -> Equivalence

`Cobar(left_complex) <= ... => Cobar(right_complex)` (the cobar construction of the left bottom is on the graded module `M`, to be shared with other objects): the vertical cobar construction of `E`, perturbed by the horizontal differential of the coalgebra `co` of the left bottom `E.left_complex` (the
basic and easy perturbation lemmas: `perturb`). The left bottom of the result is the cobar construction of `co`.
"""
function cobar_equivalence(E::Equivalence, co::Coalgebra; M::Union{Nothing,GradedModule{CobarWord}} = nothing, maxiter::Integer = 1000)
    co.C.graded_module === E.left_complex.graded_module || throw(ArgumentError("cobar_equivalence: the coalgebra is not on the left bottom of the equivalence"))
    V = vertical_cobar_equivalence(E; M = M)
    δ = cobar_horizontal_differential(co, V.left_complex)
    return perturb(V, δ; maxiter)
end
