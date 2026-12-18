# SPDX-License-Identifier: GPL-3.0-or-later
# Killing an epimorphism: the reduction C => C' that removes C_first when d_{first+1}: C_{first+1} -> C_first is onto, read off the
# Smith form with transforms of d_{first+1}.
#
# With M = d_{first+1} (n x m, n = rank C_first, m = rank C_{first+1}), the Smith form U M V = [1_n | 0] (M onto), and C' with
# C'_first = 0, C'_{first+1} = m - n generators, d'_{first+1} = 0, d'_{first+2} = F d_{first+2}, the other degrees unchanged:
#     f = F = (V^-1)[n+1:m, :]  on C_{first+1}, 0 on C_first, identity elsewhere,
#     g = G = V[:, n+1:m]       on C'_{first+1}, identity elsewhere,
#     h = V[:, 1:n] U           on C_first (to C_{first+1}), 0 elsewhere.
# (The identities f g = 1, g f + d h + h d = 1, f h = h g = h h = 0 are checked in the tests.)
#
# The Smith form is Nemo's (FLINT); the new generators are the integers 1..m-n of an explicit complex; the complex is effective with
# generators in degrees 0..N; `kill_epi` returns a new equivalence and does not change its argument; integer arithmetic is checked;
# a non-onto d_{first+1} is an ArgumentError.

"""
    kill_epi_reduction(C, first, N) -> Reduction

The reduction `C => C'` of the header, `C` effective with generators in degrees `0..N` and `first + 1 <= N`. Throws `ArgumentError`
unless ``d_{first+1}`` is onto `C_first`.
"""
function kill_epi_reduction(C::ChainComplex, first::Integer, N::Integer)
    first = Int(first); N = Int(N)
    first >= 0 || throw(ArgumentError("kill_epi_reduction: first = $first < 0"))
    first + 1 <= N || throw(ArgumentError("kill_epi_reduction: first + 1 = $(first + 1) is above N = $N"))
    is_effective(C) || throw(ArgumentError("kill_epi_reduction: $(C.name) is not effective"))
    N <= C.maxdeg || throw(ArgumentError("kill_epi_reduction: N = $N is above the maximum degree $(C.maxdeg)"))
    (N + 1 <= C.maxdeg && generator_count(C, N + 1) != 0) && throw(ArgumentError("kill_epi_reduction: $(C.name) has generators above degree $N"))
    Z = Nemo.ZZ
    n = generator_count(C, first); m = generator_count(C, first + 1)
    if n == 0
        U = Nemo.identity_matrix(Z, 0); V = Nemo.identity_matrix(Z, m)
    else
        m >= n || throw(ArgumentError("kill_epi_reduction: d_$(first + 1) is not onto C_$first (rank $m < $n)"))
        S, U, V = Nemo.snf_with_transform(dense_zz(dmatrix(C, first + 1)))
        all(i -> S[i, i] == 1, 1:n) || throw(ArgumentError("kill_epi_reduction: d_$(first + 1) is not onto C_$first (Smith form is not [1 | 0])"))
    end
    Vinv = Nemo.inv(V)
    F = to_ints(Vinv[n + 1:m, 1:m]); G = to_ints(V[1:m, n + 1:m])
    H = n == 0 ? zeros(Int, m, 0) : to_ints(V[1:m, 1:n] * U)
    dims = [k == first ? 0 : (k == first + 1 ? m - n : generator_count(C, k)) for k in 0:N]
    mats = Matrix{Int}[]
    for k in 1:N
        if k == first
            push!(mats, zeros(Int, generator_count(C, k - 1), 0))
        elseif k == first + 1
            push!(mats, zeros(Int, 0, m - n))
        elseif k == first + 2
            push!(mats, to_ints(dense_zz(F) * dense_zz(dmatrix(C, k))))
        else
            push!(mats, Matrix(dmatrix(C, k)))
        end
    end
    C2 = complex_from_matrices(dims, mats; name = C.name * "/kill_epi($first)")
    col(M, j, degree) = (c = M[:, j]; nz = findall(!iszero, c); Combination(degree, Int32.(nz), c[nz]))
    f = build_morphism(C, C2, 0, (k, id) -> k == first ? zero_combination(k) : (k == first + 1 ? col(F, id, k) : term_combination(k, id));
                   strategy = :generator, name = "f", origin = (:kill_epi_f, first))
    g = build_morphism(C2, C, 0, (k, id) -> k == first + 1 ? col(G, id, k) : term_combination(k, id); strategy = :generator, name = "g", origin = (:kill_epi_g, first))
    h = build_morphism(C, C, 1, (k, id) -> k == first ? col(H, id, k + 1) : zero_combination(k + 1); strategy = :generator, name = "h", origin = (:kill_epi_h, first))
    return build_reduction(C, C2, f, g, h; name = "kill_epi($(C.name),$first)", origin = (:kill_epi, first))
end

"""
    kill_epi(E, first, N) -> Equivalence

`E` with its right reduction followed by `kill_epi_reduction(E.right_complex, first, N)`: the same left side, the right bottom without `C_first`. `E` is not changed.
"""
kill_epi(E::Equivalence, first::Integer, N::Integer) =
    build_equivalence(E.left_reduction, compose(kill_epi_reduction(E.right_complex, first, N), E.right_reduction); name = "kill_epi($(E.name),$first)", origin = (:kill_epi, E, Int(first)))

"""
    kill_epis(E, first, last, N) -> Equivalence

`kill_epi` at the degrees `first, first + 1, ..., last - 1` in turn (`last` excluded).
"""
function kill_epis(E::Equivalence, first::Integer, last::Integer, N::Integer)
    for indx in first:last - 1
        E = kill_epi(E, indx, N)
    end
    return E
end
