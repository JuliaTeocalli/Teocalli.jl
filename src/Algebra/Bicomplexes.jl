# SPDX-License-Identifier: GPL-3.0-or-later
# Bicomplexes from a list of chain maps, their total complex and its filtration by the first bidegree (the column), from which the
# spectral sequence of the bicomplex is computed.
#
# The list `ms = [m_1, .., m_k]` of chain maps `m_i: C_i -> C_{i-1}` with `m_i m_{i+1} = 0` gives the columns `C_0, .., C_k` (column j = degree1 = j), the horizontal differential `m_j` from
# column j to column j - 1 and the vertical differential `(-1)^(j+1) d` on column j (j >= 1; `-d` on column 0), so that the total differential squares to zero. The generator `(j, n - j, g)`
# of total degree `n` is a generator `g` of degree `n - j` of column j; the filtration index is j.
#
# Limits: (1) the columns must be effective; (2) the total complex is built up to degree `maxdeg` (the columns' own limit unless given), as
# explicit matrices; (3) the generators are numbered by column, then by the id in the column (the order by column and then by the column's order).

"""
    bicomplex_total(ms; maxdeg) -> (C::ChainComplex, flin::Function, cols::Vector{ChainComplex})

The total complex `C` of the bicomplex of the list `ms` of chain maps (degree-0 morphisms between effective complexes, `target(m_{i+1}) == source(m_i)`), with the filtration index `flin(n, id)` = the column.
`maxdeg` is the highest total degree (default: the least `maxdeg` of the columns).
"""
function bicomplex_total(ms::AbstractVector; maxdeg::Union{Nothing,Integer} = nothing)
    k = length(ms)
    k >= 1 || throw(ArgumentError("bicomplex_total: empty list of morphisms"))
    for i in 1:(k - 1)
        ms[i].source === ms[i + 1].target || throw(ArgumentError("bicomplex_total: the morphisms $i and $(i + 1) may not be composed (source and target differ)"))
    end
    cols = Any[ms[1].target; [m.source for m in ms]]               # columns 0..k
    colmax = minimum(c.maxdeg for c in cols)
    maxdeg === nothing && colmax > 10_000 && throw(ArgumentError("bicomplex_total: the columns have no degree limit, give maxdeg (the highest total degree, above every generator)"))
    top = maxdeg === nothing ? colmax : Int(maxdeg)
    (top <= colmax || colmax > 10_000) || throw(ArgumentError("bicomplex_total: maxdeg $top above that of a column"))
    all(m -> m.degree == 0, ms) || throw(ArgumentError("bicomplex_total: the morphisms must have degree 0"))
    # offsets of the blocks (column j, degree n - j) in total degree n
    cnt(n, j) = (0 <= n - j <= top ? generator_count(cols[j + 1], n - j) : 0)
    off(n) = cumsum([0; [cnt(n, j) for j in 0:k]])
    dims = [off(n)[end] for n in 0:top]
    sgn(j) = j == 0 ? -1 : (isodd(j) ? 1 : -1)
    mats = Matrix{Int}[]
    for n in 1:top
        os = off(n); ot = off(n - 1)
        M = zeros(Int, dims[n], dims[n + 1])
        for j in 0:k
            n - j >= 0 || continue
            col = cols[j + 1]
            for g in 1:generator_count(col, n - j)
                c = os[j + 1] + g
                # vertical: column j, degree n - j - 1
                if n - j >= 1
                    for (i, v) in terms(differential_of_generator(col, n - j, g))
                        M[ot[j + 1] + i, c] += sgn(j) * v
                    end
                end
                # horizontal: m_j: column j -> column j - 1 in degree n - j
                if j >= 1
                    for (i, v) in terms(apply_to_generator(ms[j], n - j, g))
                        M[ot[j] + i, c] += v
                    end
                end
            end
        end
        push!(mats, M)
    end
    C = truncate_degree(complex_from_matrices(dims, mats; name = "bicomplex($(join([c.name for c in cols], ",")))"), top)
    offs = [off(n) for n in 0:top]
    flin = function (n::Int, id::Int)
        o = offs[n + 1]                                  # o[j+1] = number of generators of the columns before j
        return searchsortedlast(o, id - 1) - 1
    end
    return C, flin, cols
end
