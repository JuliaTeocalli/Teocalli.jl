# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: coset enumeration (Todd-Coxeter) on presentations of known orders, the standard form of the table, the limit, lookahead, compaction and budget stops.
using Test
using Teocalli
using Teocalli.Pi1: coset_enumeration, Presentation, eliminate!, simplify!, CosetEnumeration, check_coset_table, deck_map, CosetCertificate

W(xs...) = Int32[xs...]
order_of(rels, n; kw...) = (e = coset_enumeration([W(r...) for r in rels], n; kw...); e.status === :complete ? e.order : e.status)

# a permutation of 1..N in every column, and every relator fixes coset 1 (the full check is `check_coset_table`)
function sane_table(e::CosetEnumeration)
    N = e.order
    all(x -> sort(e.table[:, x]) == collect(1:N), 1:size(e.table, 2)) || return false
    for r in e.relators
        c = 1
        for g in r
            col = e.table[:, abs(g)]
            c = g > 0 ? col[c] : findfirst(==(c), col)
        end
        c == 1 || return false
    end
    return true
end

@testset "coset enumeration" begin
    @testset "orders of known groups" begin
        @test order_of([(1, 1, 1, 1, 1)], 1) == 5                                                  # Z/5
        @test order_of([(1, 1), (2, 2), (1, 2, 1, 2, 1, 2)], 2) == 6                               # S_3 = <a, b | a^2, b^2, (ab)^3>
        @test order_of([(1, 1, -2, -2), (2, 1, -2, 1)], 2) == 8                                    # Q_8 = <a, b | a^2 b^-2, b a b^-1 a>
        @test order_of([(1, 1), (2, 2, 2), (1, 2, 1, 2, 1, 2, 1, 2, 1, 2)], 2) == 60               # A_5 = <a, b | a^2, b^3, (ab)^5>
        @test order_of([(1, 2, 1, 2, -1, -1, -1), (1, 1, 1, -2, -2, -2, -2, -2)], 2) == 120        # SL(2,5) = <s, t | (st)^2 s^-3, s^3 t^-5>
        @test order_of([(1, 2, -3), (2, 3, -4), (3, 4, -5), (4, 5, -1), (5, 1, -2)], 5) == 11      # the Fibonacci group F(2,5) = Z/11
        @test order_of([(-2, 1, 2, -1, -1), (-1, 2, 1, -2, -2)], 2) == 1                          # <a, b | a^b = a^2, b^a = b^2> is trivial
        @test order_of([(1, 2, -1, -2), (1, 1, 1), (2, 2)], 2) == 6                                 # Z/3 x Z/2
        @test order_of(Tuple[], 0) == 1                                                            # no generators
        @test order_of([(1,)], 1) == 1                                                             # <a | a>
    end

    @testset "the table" begin
        for (rels, n) in [([(1, 1), (2, 2), (1, 2, 1, 2, 1, 2)], 2), ([(1, 1, -2, -2), (2, 1, -2, 1)], 2), ([(1, 2, -3), (2, 3, -4), (3, 4, -5), (4, 5, -1), (5, 1, -2)], 5)]
            e = coset_enumeration([W(r...) for r in rels], n)
            @test sane_table(e) && size(e.table) == (e.order, n) && e.gens == collect(1:n)
        end
        # standard form: breadth-first numbering by the columns 1, 1', 2, 2', ...: in Z/5 the cosets 1, a, a^-1, a^2, a^-2 are numbered 1..5
        e = coset_enumeration([W(1, 1, 1, 1, 1)], 1)
        @test e.table[:, 1] == Int32[2, 4, 1, 5, 3]
        # the table does not depend on the order of the relators, nor on the limit (which changes the lookaheads and the compactions)
        sl = [W(1, 2, 1, 2, -1, -1, -1), W(1, 1, 1, -2, -2, -2, -2, -2)]
        base = coset_enumeration(sl, 2)
        @test coset_enumeration(reverse(sl), 2).table == base.table
        big = coset_enumeration(sl, 2; limit = 400)
        @test big.status === :complete && big.table == base.table && big.compactions >= 1 && big.peak <= 400
        f25 = [W(1, 2, -3), W(2, 3, -4), W(3, 4, -5), W(4, 5, -1), W(5, 1, -2)]
        small = coset_enumeration(f25, 5; limit = 92)
        @test small.status === :complete && small.order == 11 && small.table == coset_enumeration(f25, 5).table
    end

    @testset "stops" begin
        @test order_of(Tuple[], 2; limit = 1000) === :over_limit                                    # the free group
        @test order_of([(1, 2, -1, -2)], 2; limit = 2000) === :over_limit                           # Z^2
        @test order_of([(1, 1), (2, 2), (1, 2, 1, 2, 1, 2)], 2; limit = 3) === :over_limit
        e = coset_enumeration([W(1, 2, 1, 2, -1, -1, -1), W(1, 1, 1, -2, -2, -2, -2, -2)], 2; limit = 200)
        @test e.status === :over_limit && e.order == 0 && size(e.table, 1) == 0 && e.lookaheads >= 1 && e.peak <= 200
        @test order_of([(1, 2, 1, 2, -1, -1, -1), (1, 1, 1, -2, -2, -2, -2, -2)], 2; max_defined = 100) === :over_budget
        @test_throws ArgumentError coset_enumeration([W(1, 3)], 2)
        @test_throws ArgumentError coset_enumeration([W(1)], 1; limit = 0)
    end

    @testset "a Presentation after Tietze moves" begin
        P = Presentation(2, [W(1, -2), W(1, 1, 1)])                  # Z/3 on two generators, b = a
        eliminate!(P, 2, 1)
        e = coset_enumeration(P)
        @test e.status === :complete && e.order == 3 && e.gens == [1] && sane_table(e)
        Q = Presentation(4, [W(1, 2, -3), W(2, 3, -4), W(3, 4, -1), W(4, 1, -2)])    # a b = c, b c = d, c d = a, d a = b
        moves, stack = simplify!(Q)
        eq = coset_enumeration(Q)
        @test eq.status === :complete && eq.gens == [x for x in 1:4 if Q.alive[x]] && eq.order == coset_enumeration([W(1, 2, -3), W(2, 3, -4), W(3, 4, -1), W(4, 1, -2)], 4).order
    end
end

# ---- the certificate checker ------------------------------------------------------------------------------------------------------------------------
const KNOWN = [("Z/5", [(1, 1, 1, 1, 1)], 1, 5), ("S3", [(1, 1), (2, 2), (1, 2, 1, 2, 1, 2)], 2, 6), ("Q8", [(1, 1, -2, -2), (2, 1, -2, 1)], 2, 8),
               ("A5", [(1, 1), (2, 2, 2), (1, 2, 1, 2, 1, 2, 1, 2, 1, 2)], 2, 60), ("SL(2,5)", [(1, 2, 1, 2, -1, -1, -1), (1, 1, 1, -2, -2, -2, -2, -2)], 2, 120)]

# the names defined at the top level of a source file (functions, structs, constants)
function defined_names(path)
    out = Set{Symbol}()
    for line in eachline(path)
        m = match(r"^(?:function|const|(?:Base\.@kwdef\s+)?(?:mutable\s+)?struct)\s+([A-Za-z_][A-Za-z0-9_!]*)(?=[\s({<:]|$)", line)
        m === nothing || push!(out, Symbol(m.captures[1]))
        m = match(r"^([A-Za-z_][A-Za-z0-9_!]*)(?:\{[^}]*\})?\(.*\)\s*=", line)
        m === nothing || push!(out, Symbol(m.captures[1]))
    end
    return out
end
all_symbols!(acc, x::Symbol) = push!(acc, x)
all_symbols!(acc, x::QuoteNode) = all_symbols!(acc, x.value)
all_symbols!(acc, x::Expr) = (all_symbols!(acc, x.head); foreach(a -> all_symbols!(acc, a), x.args); acc)
all_symbols!(acc, x) = acc

@testset "coset table certificate" begin
    @testset "tables of the enumeration pass" begin
        for (name, rels, n, N) in KNOWN
            e = coset_enumeration([W(r...) for r in rels], n)
            c = check_coset_table(e.table, e.relators)
            @test c.ok && c.order == N == e.order && c.generators == n && c.closed && c.relators && c.transitive && c.regular === true && isempty(c.failure)
        end
        c = check_coset_table(coset_enumeration([W(1, 1, 1, 1, 1)], 1).table, [W(1, 1, 1, 1, 1)]; regular_max = 3)
        @test c.ok && c.regular === nothing                                           # skipped above regular_max, and recorded as such
        t0 = check_coset_table(zeros(Int32, 1, 0), [])
        @test t0.ok && t0.order == 1 && t0.regular === true                           # the trivial group
    end

    @testset "each property fails alone" begin
        e = coset_enumeration([W(1, 1, 1, 1, 1)], 1)                                  # Z/5
        T = e.table
        bad = copy(T); bad[2, 1] = bad[3, 1]                                          # two cosets with one image: not a permutation
        @test (c = check_coset_table(bad, e.relators); !c.ok && !c.closed && occursin("not closed", c.failure))
        bad = copy(T); bad[1, 1] = 9                                                  # an entry that is not a coset
        @test !check_coset_table(bad, e.relators).closed
        c = check_coset_table(T, [W(1, 1)])                                           # the table of Z/5 does not satisfy a^2
        @test !c.ok && c.closed && !c.relators && occursin("relator 1", c.failure)
        c = check_coset_table(T, [W(1, 1, 1, 1, 1), W(2)])                            # a generator the table does not have
        @test !c.ok && occursin("generator 2", c.failure)
        two = reshape(Int32[2, 1, 4, 3], 4, 1)                                          # Z/2 + Z/2 on 4 points: closed, a^2 = 1, not transitive
        c = check_coset_table(two, [W(1, 1)])
        @test !c.ok && c.closed && c.relators && !c.transitive && occursin("not transitive", c.failure)
        # S_3 on three points: a transitive action satisfying the relators of S_3, not regular
        s3 = Int32[2 1; 1 3; 3 2]                                                     # a = (1 2), b = (2 3)
        c = check_coset_table(s3, [W(1, 1), W(2, 2), W(1, 2, 1, 2, 1, 2)])
        @test !c.ok && c.closed && c.relators && c.transitive && c.regular === false && occursin("not regular", c.failure)
        @test check_coset_table(zeros(Int32, 0, 1), []).ok == false
        # a wrong table of the right shape: a column swapped between two cosets still has permutations, but the relators fail
        e8 = coset_enumeration([W(1, 1, -2, -2), W(2, 1, -2, 1)], 2)
        swapped = copy(e8.table); swapped[2, 1], swapped[3, 1] = swapped[3, 1], swapped[2, 1]
        @test !check_coset_table(swapped, e8.relators).ok
    end

    @testset "deck maps" begin
        e = coset_enumeration([W(1, 1, -2, -2), W(2, 1, -2, 1)], 2)                   # Q8
        T = e.table
        maps = [deck_map(T, d) for d in 1:8]
        @test all(!isnothing, maps) && maps[1] == collect(1:8) && [m[1] for m in maps] == collect(1:8)
        @test all(m -> sort(m) == collect(1:8) && all(x -> m[T[:, x]] == T[m, x], 1:2), maps)      # a permutation commuting with both columns
        @test length(unique(maps)) == 8
        @test deck_map(Int32[2 1; 1 3; 3 2], 2) === nothing                           # S_3 on three points has no such map to 2
        @test deck_map(T, 0) === nothing && deck_map(T, 9) === nothing
    end

    @testset "the checker shares no code with the enumerator" begin
        src = joinpath(pkgdir(Teocalli), "src", "Pi1")
        mine = all_symbols!(Set{Symbol}(), Meta.parseall(read(joinpath(src, "CosetCertificate.jl"), String)))
        other = Set{Symbol}()
        for f in ("ToddCoxeter.jl", "Presentation.jl", "FiniteGroups.jl", "Gate.jl", "EdgePath.jl")
            union!(other, defined_names(joinpath(src, f)))
        end
        @test :coset_enumeration in other && :Presentation in other && :perm_inv in other && :tc_scan! in other && :Word in other      # the scan itself finds the names
        @test isempty(intersect(mine, other))
    end
end
