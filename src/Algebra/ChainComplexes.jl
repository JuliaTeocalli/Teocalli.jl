# SPDX-License-Identifier: GPL-3.0-or-later
# Graded modules and chain complexes, locally effective (generators known one at a time, ids by first appearance) and effective
# (a finite sorted basis per degree, with sparse differential matrices).
# Design: the interners (generator ids) belong to the GradedModule, not to the complex, so that complexes on the same graded
# module (compared with `===` when equivalences are composed or perturbed) share ids and their combinations are interchangeable.
# There is no global registry of complexes: building a complex twice gives two objects. Every module and complex carries a
# maximum degree and throws above it. Reductions and equivalences are values (Reductions.jl), not slots of the complex.
# Typing: `basis`, `lt` and `dfn` are typed `Function`, not by their closure type. Every closure has its own type, and morphisms,
# perturbed complexes and cones are built from closures: parametrising on them recompiled `apply` and `differential_of_generator` for every
# composite (the cone tests took 39 s, against 2.5 s with erased types). The cost is one dynamic call per generator.

using SparseArrays

"Marks 'no truncation': larger than any degree used, small enough that `maxdeg - degree` cannot overflow."
const NO_MAXDEG = typemax(Int) ÷ 4

"Thrown when a degree above the maximum degree of an object is asked for."
struct DegreeTruncationError <: Exception
    what::String
    degree::Int
    maxdeg::Int
end
Base.showerror(io::IO, e::DegreeTruncationError) =
    print(io, "DegreeTruncationError: ", e.what, " in degree ", e.degree, ", above the maximum degree ", e.maxdeg)

"""
    @check_degree(what, n, maxdeg)

Throw `DegreeTruncationError` if `n > maxdeg`. `what` (usually an interpolated string) is built only when the error is thrown: this check is on the hot path of every
evaluation, where building the string would cost an allocation per call.
"""
macro check_degree(what, n, maxdeg)
    return quote
        local n_ = $(esc(n)); local mx_ = $(esc(maxdeg))
        n_ > mx_ && throw(DegreeTruncationError(String($(esc(what))), Int(n_), Int(mx_)))
        nothing
    end
end

"""
    GradedModule{G}

The generators of a chain complex: per degree n a set of `G` values, interned to Int32 ids.
- `basis`: `n -> iterable of G` (effective: finite and known) or `nothing` (locally effective: no list of generators exists, ids
  are given by first appearance);
- `lt`: the order of generators within a degree, as a less-than. For an effective module id
  order is `lt` order;
- `base_generator`: a base generator of degree 0 or `nothing`;
- `maxdeg`: no object of a larger degree exists;
- `mindeg` (default 0): none of a smaller degree. Bicones have generators in degree -1 (``B_{n} + C_{n+1} + D_{n}``, Bicones.jl),
  where the identities of an equivalence at degree 0 need them; the differential is zero on degrees `<= mindeg`.
"""
mutable struct GradedModule{G}
    name::String
    basis::Union{Nothing,Function}
    lt::Function
    base_generator::Union{Nothing,G}
    maxdeg::Int
    mindeg::Int
    interners::Dict{Int,Interner{G}}
    lock::ReentrantLock           # guards `interners` while a parallel region runs
    slots::Base.AtomicMemory{Any} # the interners of the degrees -39..152, published atomically: `interner` reads them without a lock
end
const INTERNER_OFF = 40
new_interner_slots() = (m = Base.AtomicMemory{Any}(undef, 192); for i in 1:192; @atomic :monotonic m[i] = nothing; end; m)

"""
    graded_module(G; basis = nothing, lt = isless, base_generator = nothing, maxdeg = NO_MAXDEG, mindeg = 0, name = "")

A graded module with generators of type `G`.
"""
graded_module(::Type{G}; basis = nothing, lt = isless, base_generator = nothing, maxdeg::Integer = NO_MAXDEG, mindeg::Integer = 0, name::AbstractString = "") where {G} =
    GradedModule{G}(String(name), basis, lt, base_generator, Int(maxdeg), Int(mindeg), Dict{Int,Interner{G}}(), ReentrantLock(), new_interner_slots())

is_effective(M::GradedModule) = M.basis !== nothing

function check_degree(what::AbstractString, n::Integer, maxdeg::Integer)
    n > maxdeg && throw(DegreeTruncationError(String(what), Int(n), Int(maxdeg)))
    return nothing
end

"""
    interner(M, n) -> Interner

The generators of degree `n`. An effective module interns its whole basis, sorted by `lt`, on first use (so ids follow the
order) and then refuses foreign generators; degrees below `mindeg` are empty. Throws `DegreeTruncationError` above `M.maxdeg`. The basis of a degree is computed once and kept.
"""
function interner(M::GradedModule{G}, n::Integer) where {G}
    n = Int(n)
    @check_degree("graded module $(M.name)", n, M.maxdeg)
    i = n + INTERNER_OFF
    if 1 <= i <= 192
        I = @atomic :acquire M.slots[i]
        I === nothing || return I::Interner{G}
    end
    PARALLEL[] && return lock(() -> interner_unlocked(M, n), M.lock)
    return interner_unlocked(M, n)
end
function interner_unlocked(M::GradedModule{G}, n::Int) where {G}
    I = get(M.interners, n, nothing)
    I === nothing || return I
    if n < M.mindeg || is_effective(M)
        I = Interner{G}(; owner = M.name, nshard = 1)
        if n >= M.mindeg
            b = collect(G, M.basis(n))
            sort!(b; lt = M.lt)
            for (k, g) in enumerate(b)
                k & 8191 == 0 && check_budget("the basis of a graded module")
                intern!(I, g)
            end
            length(I) == length(b) || throw(ArgumentError("basis of degree $n of $(M.name) has repeated generators"))
        end
        I.closed = true
    else
        I = Interner{G}(; owner = M.name)
    end
    M.interners[n] = I
    i = n + INTERNER_OFF
    1 <= i <= 192 && (@atomic :release M.slots[i] = I)          # published when closed and complete
    return I
end

"Number of generators of degree `n` (effective modules only)."
function generator_count(M::GradedModule, n::Integer)
    n < M.mindeg && return 0
    is_effective(M) || throw(ArgumentError("graded module $(M.name) is locally effective: it has no list of generators"))
    return length(interner(M, n))
end

"The generators of degree `n`, in order (effective modules only)."
function basis(M::GradedModule{G}, n::Integer) where {G}
    generator_count(M, n)
    return n < M.mindeg ? G[] : generators(interner(M, n))
end

"The combination of degree `n` with the given `(generator, coefficient)` terms, interning the generators."
function make_combination(M::GradedModule{G}, n::Integer, ts) where {G}
    I = interner(M, n)
    return combination_from_terms(n, Int32[intern!(I, g) for (g, _) in ts], Int[k for (_, k) in ts])
end

"The terms of `c` as `(generator, coefficient)` pairs."
generator_terms(M::GradedModule{G}, c::Combination) where {G} = Tuple{G,Int}[(generator(interner(M, c.degree), i), k) for (i, k) in terms(c)]

"""
    ChainComplex{G}

A graded module `graded_module` with a differential `dfn(n, g) -> iterable of (generator, coefficient)`: the boundary of the generator
`g` of degree ``n \\ge 1`` as terms of degree `n - 1` generators (in degree 0 the differential is zero and `dfn` is not called).
Boundaries are computed once per generator (`memo`, see `MemoTable`). An effective complex also has `dmatrix(C, n)`.
"""
mutable struct ChainComplex{G}
    name::String
    graded_module::GradedModule{G}
    dfn::Function
    maxdeg::Int
    memo::MemoTable
    dmats::Dict{Int,SparseMatrixCSC{Int,Int}}
end

"""
    chain_complex(M, dfn; maxdeg = M.maxdeg, name = "") -> ChainComplex

The chain complex on the graded module `M` with differential `dfn` (see `ChainComplex`).
"""
function chain_complex(M::GradedModule{G}, dfn; maxdeg::Integer = M.maxdeg, name::AbstractString = "") where {G}
    maxdeg <= M.maxdeg || throw(ArgumentError("maxdeg $maxdeg is above that of the graded module ($(M.maxdeg))"))
    return ChainComplex{G}(String(name), M, dfn, Int(maxdeg), MemoTable(name), Dict{Int,SparseMatrixCSC{Int,Int}}())
end

is_effective(C::ChainComplex) = is_effective(C.graded_module)

"""
    truncate_degree(C, N) -> ChainComplex

`C` with maximum degree `min(N, C.maxdeg)`. It shares the graded module, so ids and combinations are interchangeable with those
of `C`, and shares the memo of the differential.
"""
function truncate_degree(C::ChainComplex{G}, N::Integer) where {G}
    return ChainComplex{G}(C.name, C.graded_module, C.dfn, min(Int(N), C.maxdeg), C.memo, C.dmats)
end

interner(C::ChainComplex, n::Integer) = (@check_degree("chain complex $(C.name)", n, C.maxdeg); interner(C.graded_module, n))
generator_count(C::ChainComplex, n::Integer) = (@check_degree("chain complex $(C.name)", n, C.maxdeg); generator_count(C.graded_module, n))
basis(C::ChainComplex, n::Integer) = (@check_degree("chain complex $(C.name)", n, C.maxdeg); basis(C.graded_module, n))
make_combination(C::ChainComplex, n::Integer, ts) = (@check_degree("chain complex $(C.name)", n, C.maxdeg); make_combination(C.graded_module, n, ts))
generator_terms(C::ChainComplex, c::Combination) = generator_terms(C.graded_module, c)

"The boundary of generator `id` of degree `n`, computed from `dfn`, not stored."
function diff_compute(C::ChainComplex, n::Integer, id::Integer)
    @check_degree("differential of chain complex $(C.name)", n, C.maxdeg)
    n <= C.graded_module.mindeg && return zero_combination(n - 1)
    g = generator(interner(C.graded_module, n), id)
    tgt = interner(C.graded_module, n - 1)
    ids = Int32[]; coefficients = Int[]
    for (h, k) in C.dfn(Int(n), g)
        push!(ids, intern!(tgt, h)); push!(coefficients, Int(k))
    end
    return combination_from_terms(n - 1, ids, coefficients)
end

"The boundary of generator `id` of degree `n`, stored after the first computation."
function differential_of_generator(C::ChainComplex, n::Integer, id::Integer)
    r = memo_get(C.memo, Int(n), id)
    r === nothing || return r
    return memo_put!(C.memo, Int(n), id, diff_compute(C, n, id))
end

"The boundary of a combination of degree `c.degree`."
differential_of_combination(C::ChainComplex, c::Combination) =
    iszero(c) ? zero_combination(c.degree - 1) : lincomb(c.degree - 1, Combination[differential_of_generator(C, c.degree, i) for i in c.ids], c.coefficients)

"""
    dmatrix(C, n) -> SparseMatrixCSC{Int,Int}

The matrix of the differential ``C_{n} \\to C_{n-1}`` of an effective complex: columns are the generators of degree `n`, rows those of
degree `n - 1`, both in id (= basis) order. Stored.
"""
function dmatrix(C::ChainComplex, n::Integer)
    n = Int(n)
    @check_degree("differential matrix of chain complex $(C.name)", n, C.maxdeg)
    return get!(C.dmats, n) do
        cols = generator_count(C, n); rows = generator_count(C, n - 1)
        # the boundaries of the generators are independent: computed by worker tasks when there are several threads (stored in the memo, read below in the order of the ids)
        parallel_foreach(j -> (check_budget("a differential matrix"); differential_of_generator(C, n, j)), 1:cols)
        I = Int[]; J = Int[]; V = Int[]
        for j in 1:cols
            check_budget("a differential matrix")
            for (i, k) in terms(differential_of_generator(C, n, j))
                push!(I, i); push!(J, j); push!(V, k)
            end
        end
        sparse(I, J, V, rows, cols)
    end
end

"""
    check_dd(C, nmax)

Throw `ErrorException` unless `d_{n-1} d_n = 0` for `1 <= n <= nmax` (effective complexes).
"""
function check_dd(C::ChainComplex, nmax::Integer)
    for n in 2:min(nmax, C.maxdeg)
        iszero(dmatrix(C, n - 1) * dmatrix(C, n)) || error("d d != 0 in degree $n of $(C.name)")
    end
    return true
end

"""
    complex_from_matrices(dims, mats; name = "") -> ChainComplex

The effective complex with `dims[n+1]` generators `1, 2, ...` (type `Int`) in degree `n = 0, 1, ...` and ``d_{n}`` given by the
integer matrix `mats[n]` (rows `dims[n]`, columns `dims[n+1]`), for `n = 1 .. length(dims) - 1`. Zero above the top degree.
The matrices are stored as given, and `d d = 0` is checked. This is the explicit form of an effective complex: one sparse matrix per degree.
"""
function complex_from_matrices(dims::AbstractVector{<:Integer}, mats; name::AbstractString = "")
    top = length(dims) - 1
    length(mats) == top || throw(DimensionMismatch("need $top matrices for $(length(dims)) degrees"))
    S = [sparse(Matrix{Int}(mats[n])) for n in 1:top]
    for n in 1:top
        size(S[n]) == (dims[n], dims[n + 1]) || throw(DimensionMismatch("d_$n has size $(size(S[n])), expected $((dims[n], dims[n + 1]))"))
    end
    M = graded_module(Int; basis = n -> (0 <= n <= top ? (1:dims[n + 1]) : (1:0)), name = name)
    dfn = (n, j) -> (n <= top ? [(Int(i), k) for (i, k) in zip(findnz(S[n][:, j])...)] : Tuple{Int,Int}[])
    C = chain_complex(M, dfn; name = name)
    for n in 1:top
        C.dmats[n] = S[n]
    end
    for n in (top + 1):(top + 1)
        C.dmats[n] = spzeros(Int, dims[n], 0)
    end
    check_dd(C, top)
    return C
end
