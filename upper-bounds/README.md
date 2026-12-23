# Planar point sets with fewer empty convex polygons

A Lean 4 formalization. The statements are in [`Challenge.lean`](Challenge.lean), the proofs are reached from
[`Solution.lean`](Solution.lean). The structured record of sources, authorship and limitations is
[`formalization.yaml`](formalization.yaml).

## The results

Let `P` be a finite set of points of the Euclidean plane in general position, that is, no three points of `P` lie on a line. A
*`k`-hole* of `P` is a set of `k` points of `P` in convex position whose convex hull contains no other point of `P`. Let `X_k(P)` be the number of
`k`-holes of `P`, and let `h_k(n)` be the minimum of `X_k(P)` over all sets `P` of `n` points in general position.

| Theorem | Statement in words |
|---|---|
| `Planar.exists_few_holes_decimal` | For all sufficiently large `n` there is a set of `n` points in general position with at most `1.6015 n²` 3-holes, `1.8923 n²` 4-holes, `0.9801 n²` 5-holes and `0.1894 n²` 6-holes, all at the same time, and without `k`-holes for all `k ≥ 7`. |
| `Planar.h_le` | For all sufficiently large `n`, `h₃(n) ≤ 1.6015 n²`, `h₄(n) ≤ 1.8923 n²`, `h₅(n) ≤ 0.9801 n²` and `h₆(n) ≤ 0.1894 n²`. |
| `Planar.exists_few_holes` | For every `ε > 0` and all sufficiently large `n` there is a set of `n` points in general position with at most `(c_k + ε) n²` `k`-holes for `k = 3, 4, 5, 6` at the same time, and without `k`-holes for all `k ≥ 7`. |
| `Planar.constants_lt` | `c₃ < 1.6015`, `c₄ < 1.8923`, `c₅ < 0.9801` and `c₆ < 0.1894`. |
| `Planar.exists_dense` | For every `α > √(2√3/π) = 1.05…` there is a number `C` such that for all sufficiently large `n` there is a set of `n` points in general position for which the ratio of the largest and the smallest distance is at most `α √n`, with at most `C n²` `k`-holes for every `k ≥ 3`, and without `k`-holes for all `k ≥ 7`. |

The constants are defined as follows. Put `p = 3/π²`, let `β = 0.0758287…` be the sum of `1/(z² 2^⌊log₂ z⌋)` over all odd numbers `z ≥ 3`, and let `γ = 0.0321068…` be the sum of
`1/(z² 4^⌊log₂ z⌋)` over the same numbers. Then

    c₃ = 5/3 + (2 + √3)/27 - p (259/648 + 32 β/9)                     = 1.601446…
    c₆ = 1/4 + (2 + √3)/54 - p (260869/793800 + 32 β/9 - 16 γ/3)      = 0.189316…
    c₄ = 2 c₃ + c₆ - 3/2                                              = 1.892209…
    c₅ = c₃ + 2 c₆ - 1                                                = 0.980079…

The decimal expansions are given for orientation. What is proved about them are the four inequalities in `constants_lt`.

## Assumptions and limitations

* There are no hypotheses besides `ε > 0` and `α > √(2√3/π)`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.
* The results are upper bounds. Nothing is proved here about lower bounds for `h_k(n)`, and it is not claimed that the constants are best possible.
* The numbers from which on the statements hold are not explicit.
* The informal paper which belongs to this project contains more than is formalized here. For explicit sets `P_m` of `m²` points it gives the asymptotic formula `X_k(P_m) = c_k m⁴ + o(m⁴)`. The formal proof uses
  slightly different sets, and it proves only the upper bounds. The paper also contains a computer-assisted lower bound for all small perturbations of square grids (Theorem 2). It is not formalized.
* `h_k(n)` is the infimum of a set of natural numbers. This set is not empty, because for every `n` there are `n` points in general position.

## Relation to the literature

Horton (1983) constructed arbitrarily large sets without 7-holes, so `h_k(n) = 0` for `k ≥ 7`. For `3 ≤ k ≤ 6` quadratic upper bounds for `h_k(n)` with smaller and smaller constants were proved by Katchalski and Meir (1988), Bárány and Füredi (1987), Valtr (1995),
Dumitrescu (2000), and Bárány and Valtr (2004). The bounds of the last paper are the best which are known to us:

| | 3-holes | 4-holes | 5-holes | 6-holes |
|---|---|---|---|---|
| Bárány and Valtr (2004), up to an additive `o(n²)` | 1.6196 | 1.9397 | 1.0207 | 0.2006 |
| this project | 1.6015 | 1.8923 | 0.9801 | 0.1894 |

As in the papers from Valtr (1995) on, the sets are perturbed grids. In the construction of Bárány and Valtr the points of every lattice line form a Horton set: they are split into two classes modulo 2, one far above the other, each class is split again,
and so on. Here two consecutive steps are merged. The points of a line are split into the four classes modulo 4, at four equally spaced heights, and then the next, much smaller scale begins. This does not change which
polygons with vertices on two or three lattice lines are empty, but it destroys many of the holes with all vertices on one lattice line.

For `k = 3, 4` lower bounds of the same order `n²` are known, with the constants 1 and 1/2 (Bárány and Füredi, 1987; Bárány; Dumitrescu, 2000), and for `k = 5` a bound of order `n^(20/11)` (Astudillo-Marbán and Solé-Pi, 2026). For `k = 6` only linear lower bounds are known to us.

`exists_dense` is related to a theorem of Valtr (1992), who constructed arbitrarily large dense sets without 7-holes and showed that the number `√(2√3/π)` cannot be made smaller. The theorem shows that the quadratic lower bounds for dense sets in the
project *small-spread* of this repository have the right order of magnitude.

The literature was searched up to 23 December 2026, and no smaller constants than those of Bárány and Valtr were found. This is not a proof of novelty. The exact references are in [`formalization.yaml`](formalization.yaml), together with the relation to
earlier formalizations. No code of other formalizations is used, apart from Mathlib.

## How the proof works

1. **The perturbed grid** (`KHoles/Signature.lean`, `KHoles/Real.lean`, `KHoles/Pert.lean`). The grid has `K` columns and `L` rows. The point `(x, y)` is moved to `(x - ε' F_τ'(y), y + ε F_τ(x))`, where `ε > 0` is tiny and `ε' > 0` is
   tiny in terms of `ε`. Here `F_τ(i)` is the sum of `δ^n (2 τ_{2n}(i) + τ_{2n+1}(i))` over all `n ≥ 0`, where `δ > 0` is small and the *signature* `τ` consists of signs `τ_l(i) = ±1` with `τ_l(i + 2^l) = -τ_l(i)`. So the leading term has the four equally spaced values `3, 1, -1, -3` on the
   classes modulo 4.
2. **The types of holes** (`KHoles/Classify.lean`, `KHoles/Normal.lean`). Triples of grid points which are not on a line keep their orientation. Therefore every hole has its points on one lattice line or on two consecutive parallel lattice lines, or it consists of the vertices of a
   lattice triangle of area 2 and of some midpoints of its sides.
3. **Holes on several lines** (`KHoles/TwoLine.lean`, `KHoles/LimTwo.lean`, `KHoles/Codes.lean`, `KHoles/LimLine.lean`, `KHoles/XSum.lean`). They are counted for every direction, and the sum over all directions is estimated with the density of the primitive lattice vectors.
4. **Holes on one line** (`KHoles/Hole.lean`, `KHoles/Line.lean`, `KHoles/Average.lean` and the files on the averages for odd and even `t`). A hole whose first and last points are `t` steps apart consists of an upper and a lower chain. The average number of
   such pairs of chains over all positions on the line is computed exactly for every `t ≥ 2`. The two infinite series `β` and `γ` come from the sum over all `t`.
5. **The signature** (`KHoles/AvgSig.lean`, `KHoles/Total.lean`). The estimates in 3 and 4 hold for all signatures as long as `t` is bounded. For large `t` an average over signatures shows that there is a signature for which the remaining part of the sum is small.
6. **The constants** (`KHoles/Final.lean`, `KHoles/Euler.lean`). The sums are evaluated and estimated.
7. **All `n`** (`KHoles/Main.lean`, `KHoles/Cut.lean`, `KHoles/NoLarge.lean`). `K` is fixed, and `L` tends to infinity. Removing an extreme point of a set does not create a new hole. So one can remove points until exactly `n` are left. There are no holes with more than six vertices.
8. **Dense sets** (`KHoles/Crude.lean`, `KHoles/Disc.lean`, `KHoles/Dense.lean`). A linear map takes the square lattice to the hexagonal lattice. The set consists of `n` points of the perturbed hexagonal lattice in a disc.

## Authorship, production and review

The author, Shadi Wang, initiated the project and set its goals. The choice of the problem, the construction, the theorems and their proofs, the survey of the literature and all Lean files, including the documentation, were generated by
large language models in December 2026. The names of the models are left out at the request of the author.

**No person has checked the statements, the definitions or the proofs.** The author has not checked them, and nobody else has reviewed them. What can be relied on is what Lean checks. A reader has to judge whether
the definitions and statements in `Challenge.lean` say what this text claims.

An informal paper and the first version of the formalization, without the module system of Lean, are in the repository
[math20291223](https://github.com/3dywang123-glitch/math20291223). The present version has the same proofs.

## How to check it

With [elan](https://github.com/leanprover/elan) installed, run in this folder

    lake exe cache get
    lake build
    lake comparator --config=comparator.json

`lake build` reports five uses of `sorry`, all of them in `Challenge.lean`, where they are the placeholders for the proofs. The comparator needs Linux and `bubblewrap`. It verifies that
`Solution.lean` proves exactly the statements of `Challenge.lean` and uses no other axioms than the three standard ones.

## Licence

Apache License 2.0, see [`LICENSE`](../LICENSE) in the root of the repository.
