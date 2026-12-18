# SPDX-License-Identifier: GPL-3.0-or-later
# Kan fillers of a simplicial group, and the checks of a filling: every simplicial group is Kan, and the filler is built
# face by face from the group product and inverse.
#
# A horn of dimension `dimension` and index `indx` is a list `hat` of `dimension` abstract simplices of dimension `dimension - 1` (the faces `d_j`, `j != indx`, of the missing simplex, in the order of `j`);
# a filler is a simplex of dimension `dimension` of the group with those faces. Every simplicial group is Kan: the filler is built by multiplying the faces with inverses of the faces of the partial result.
# Implementation: there is no Kan simplicial set type: `simplicial_group_kan_fill(grp)` is the function, `check_hat` and `check_kan` take it as an argument;
# failures are returned (`check_kan` a vector of messages, empty if the filler is right), not signalled.

"""
    simplicial_group_kan_fill(grp) -> Function

`(indx, dimension, hat) -> AbstractSimplex`, the filler of the horn `hat` of index `indx` and dimension `dimension` of the simplicial group `grp` (it needs the inverse).

**Method.** Kan filler of a simplicial group (every simplicial group is a Kan complex).

**Reference.** May, "Simplicial objects in algebraic topology" (1967).
"""
function simplicial_group_kan_fill(grp::SimplicialGroup{G}) where {G}
    grp.grin === nothing && throw(ArgumentError("simplicial_group_kan_fill: $(grp.name) has no inverse"))
    X = grp.set
    return function (indx::Integer, dimension::Integer, hat::AbstractVector{AbstractSimplex{G}})
        length(hat) == dimension || throw(ArgumentError("simplicial_group_kan_fill: a horn of dimension $dimension has $dimension faces, not $(length(hat))"))
        hat = collect(AbstractSimplex{G}, hat)
        d1 = dimension - 1
        rslt = AbstractSimplex{G}(0, X.base_point)
        pos = 1                                     # the next face of the horn to use
        if indx > 0
            rslt = degenerate1(0, hat[pos]); pos += 1
            for i in 1:indx - 1
                rslt = a_group_multiplication4(grp, dimension, rslt, degenerate1(i, a_group_multiplication4(grp, d1, a_grin4(grp, d1, face(X, i, rslt, dimension)), hat[pos]))); pos += 1
            end
        end
        if indx < dimension
            rest = reverse(hat[pos:end]); pos = 1
            if indx == 0
                rslt = degenerate1(dimension - 1, rest[pos]); pos += 1
            end
            i = indx == 0 ? dimension - 1 : dimension
            while pos <= length(rest)
                rslt = a_group_multiplication4(grp, dimension, rslt, degenerate1(i - 1, a_group_multiplication4(grp, d1, a_grin4(grp, d1, face(X, i, rslt, dimension)), rest[pos]))); pos += 1
                i -= 1
            end
        end
        return rslt
    end
end

"""
    check_hat(X, indx, dimension, hat) -> Vector{String}

The simplicial identities `d_i d_j = d_{j-1} d_i` between the faces of the horn (the hole at `indx` skipped): messages for those that fail.
"""
function check_hat(X::SimplicialSet{G}, indx::Integer, dimension::Integer, hat::AbstractVector{AbstractSimplex{G}}) where {G}
    length(hat) == dimension || throw(ArgumentError("check_hat: a horn of dimension $dimension has $dimension faces"))
    full = Union{Nothing,AbstractSimplex{G}}[hat[1:indx]..., nothing, hat[indx + 1:end]...]     # d_0 .. d_dimension with the hole at `indx` (0-based)
    bad = String[]
    for j in 0:dimension
        j == indx && continue
        dj = full[j + 1]
        for i in j:dimension - 1
            i == indx - 1 && continue
            full[i + 2] === nothing && continue
            face(X, i, dj, dimension - 1) == face(X, j, full[i + 2], dimension - 1) || push!(bad, "d_$i d_$j != d_$j d_$(i + 1) on the horn of index $indx, dimension $dimension")
        end
    end
    return bad
end

"""
    check_kan(grp, kan_fill, indx, dimension, hat) -> Vector{String}

The failures of the filler `kan_fill(indx, dimension, hat)`: the horn's own identities, and `d_i fill = hat_i` for every `i != indx`.
"""
function check_kan(grp::SimplicialGroup{G}, kan_fill::Function, indx::Integer, dimension::Integer, hat::AbstractVector{AbstractSimplex{G}}) where {G}
    bad = check_hat(grp.set, indx, dimension, hat)
    fill = kan_fill(indx, dimension, hat)
    k = 1
    for i in 0:dimension
        i == indx && continue
        d = face(grp.set, i, fill, dimension)
        d == hat[k] || push!(bad, "wrong result: d_$i of the filler $fill is $d, not $(hat[k])")
        k += 1
    end
    return bad
end
