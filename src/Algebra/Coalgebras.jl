# SPDX-License-Identifier: GPL-3.0-or-later
# Coalgebras: chain complexes with a coproduct C -> C (x) C, a morphism of degree 0, and a check of coassociativity and the counit.
#
# A coalgebra is a value that holds a chain complex and its coproduct: the complex is not changed, and there is no registry (building the
# same coalgebra twice gives two objects). The tensor product `C (x) C` is built once, by `tensor_product`, and stored with the coproduct.
# The coproduct is `:generator` unless `strategy = :combination` is asked for.
# The coassociativity and counit identities are not checked on construction; `coalgebra_failures` checks them on given generators.

"""
    Coalgebra{G}

A chain complex `C` with the coproduct `coproduct: C -> C (x) C` (degree 0, into `tensor = tensor_product(C, C)`), `name` for printing.
"""
struct Coalgebra{G}
    C::ChainComplex{G}
    tensor::ChainComplex
    coproduct::Morphism
    name::String
end

"""
    coalgebra(C, rule; strategy = :generator, name = C.name) -> Coalgebra

`C` with the coproduct whose image of the generator `id` of degree `n` is `rule(n, id)` (a `Combination` of degree `n` in `tensor_product(C, C)`,
`strategy = :generator`) or whose image of a combination is `rule(c)` (`strategy = :combination`). Use `tensor_combination(co.tensor, n, terms)` to build the image.
The coalgebra is a new value; `C` is not changed.
"""
function coalgebra(C::ChainComplex{G}, rule; strategy::Symbol = :generator, name::AbstractString = C.name,
                   tensor::ChainComplex = tensor_product(C, C)) where {G}
    coproduct = build_morphism(C, tensor, 0, rule; strategy = strategy, name = "cprd($(name))", origin = (:coalgebra_coproduct, String(name)))
    return Coalgebra{G}(C, tensor, coproduct, String(name))
end

"""
    tensor_combination(T, n, terms) -> Combination

The combination of degree `n` of the tensor product `T` with `terms = [(p, id1, id2, coefficient), ...]`: `p` the degree of the first
factor, `id1` and `id2` the ids of the factors in their own complexes.
"""
function tensor_combination(T::ChainComplex, n::Integer, terms)
    I = interner(T, n)
    return combination_from_terms(n, Int32[intern!(I, TensorGenerator(Int32(p), Int32(a), Int32(b))) for (p, a, b, _) in terms], Int[k for (_, _, _, k) in terms])
end

"""
    coalgebra_failures(co, degrees; limit = 10) -> Vector{String}

Coassociativity `(coproduct (x) 1) coproduct = (1 (x) coproduct) coproduct` on every generator of the given degrees (effective complexes), and the counit
identity when the graded module has a base generator `base_generator` of degree 0 (the counit is the coefficient of `base_generator`, and
`(eps (x) 1) coproduct = (1 (x) eps) coproduct = id` on the generators of positive degree), as messages.
"""
function coalgebra_failures(co::Coalgebra{G}, degrees; limit::Int = 10) where {G}
    bad = String[]
    C = co.C
    Tl = tensor_product(co.tensor, C); Tr = tensor_product(C, co.tensor)
    left = tensor_product(co.coproduct, identity_morphism(C); source = co.tensor, target = Tl)      # coproduct (x) 1: C (x) C -> (C (x) C) (x) C
    right = tensor_product(identity_morphism(C), co.coproduct; source = co.tensor, target = Tr)     # 1 (x) coproduct: C (x) C -> C (x) (C (x) C)
    for n in degrees, id in 1:generator_count(C, n)
        length(bad) >= limit && return bad
        c = apply_to_generator(co.coproduct, n, id)
        l = Dict{NTuple{6,Int},Int}(); r = Dict{NTuple{6,Int},Int}()
        for (i, k) in terms(apply(left, c))
            t = generator(interner(Tl.graded_module, n), i); u = generator(interner(co.tensor.graded_module, Int(t.p)), t.g1)
            l[(Int(u.p), Int(u.g1), Int(t.p) - Int(u.p), Int(u.g2), n - Int(t.p), Int(t.g2))] = k
        end
        for (i, k) in terms(apply(right, c))
            t = generator(interner(Tr.graded_module, n), i); u = generator(interner(co.tensor.graded_module, n - Int(t.p)), t.g2)
            r[(Int(t.p), Int(t.g1), Int(u.p), Int(u.g1), n - Int(t.p) - Int(u.p), Int(u.g2))] = k
        end
        l == r || push!(bad, "coassociativity fails on generator $id of degree $n of $(co.name): $l vs $r")
    end
    M = C.graded_module
    if M.base_generator !== nothing
        e = intern!(interner(M, 0), M.base_generator)
        for n in degrees
            n >= 1 || continue
            for id in 1:generator_count(C, n)
                length(bad) >= limit && return bad
                # (eps (x) 1) coproduct g: the terms base_generator (x) h, h read off; same on the right
                fromleft = Dict{Int32,Int}(); fromright = Dict{Int32,Int}()
                for (i, k) in terms(apply_to_generator(co.coproduct, n, id))
                    t = generator(interner(co.tensor.graded_module, n), i)
                    (t.p == 0 && t.g1 == e) && (fromleft[t.g2] = k)
                    (t.p == n && t.g2 == e) && (fromright[t.g1] = k)
                end
                fromleft == Dict(Int32(id) => 1) || push!(bad, "counit (left) fails on generator $id of degree $n of $(co.name): $fromleft")
                fromright == Dict(Int32(id) => 1) || push!(bad, "counit (right) fails on generator $id of degree $n of $(co.name): $fromright")
            end
        end
    end
    return bad
end
