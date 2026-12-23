# Many empty pentagons and hexagons in point sets of small spread

A Lean 4 formalization. The statements are in [`Challenge.lean`](Challenge.lean), the proofs are reached from
[`Solution.lean`](Solution.lean). The structured record of sources, authorship and limitations is
[`formalization.yaml`](formalization.yaml).

## The results

Let `P` be a finite set of `n` points of the Euclidean plane in general position, that is, no three points of `P` lie on a line. A
*`k`-hole* of `P` is a set of `k` points of `P` in convex position whose convex hull contains no other point of `P`. The *spread*
`Δ` of `P` is the ratio of the largest and the smallest distance between two points of `P`.

A *hereditary pattern* `𝓛` assigns to every point set `Q` a family `𝓛(Q)` of subsets of `Q`, each with at least two points, such that
`𝓛(P ∩ K) ⊆ 𝓛(P)` for every convex set `K`. The `k`-holes are an example. The pattern is of *type* `(g, h)`, where `g ≥ 2` and `h ≥ 1`, if every set of `g` points
has at least `h` members.

| Theorem | Statement in words |
|---|---|
| `Spread.five_holes` | `P` has at least `⌊n/10⌋⁴ / (4π² n Δ²)` 5-holes. |
| `Spread.six_holes` | `P` has at least `⌊n/30⌋⁴ / (4π² n Δ²)` 6-holes, **provided that** every set of 30 points in general position has a 6-hole. |
| `Spread.dense_five_holes` | For every `α` there is an `ε > 0` such that `P` has at least `ε n²` 5-holes if `n ≥ 10` and `Δ ≤ α √n`. |
| `Spread.dense_six_holes` | For every `α` there is an `ε > 0` such that `P` has at least `ε n²` 6-holes if `n ≥ 30` and `Δ ≤ α √n`, **provided that** every set of 30 points in general position has a 6-hole. |
| `Spread.dense_three_and_four_holes` | For every `α` there are an `ε > 0` and an `n₀` such that `P` has at least `(1 + ε) n²` 3-holes and at least `(1/2 + ε) n²` 4-holes if `n ≥ n₀` and `Δ ≤ α √n`. |
| `Spread.two_colours` | If the points are coloured with two colours, then there are at least `⌊n/10⌋⁴ / (4π² n Δ²)` triangles with three vertices of the same colour in `P` which contain no other point of `P`. |
| `Spread.coloured_triangles` | If the points are coloured with any set of colours, then there are at least `⌊n/g⌋⁴ / (4π² n Δ²)` triangles with three vertices of the same colour in `P` which contain at most `s` other points of `P`, **provided that** `g ≥ 2` and every set of `g` points in general position determines such a triangle. |
| `Spread.weighted_inequality` | If `𝓛` is of type `(g, h)`, then the sum of `diam P / diam L` over all `L ∈ 𝓛(P)` is at least `(2h/π) ⌊n/g⌋²`. There is no assumption on the spread. |
| `Spread.members_of_large_diameter` | Let `𝓛` be of type `(g, h)` and `m = ⌊n/g⌋`. Let `Z ⊆ P` have fewer than `m` points, `Q = P \ Z` and `ρ > 0`. Then at least `h ρ (2 (m - |Z|)² / (π diam Q) - E_ρ(Q))` members `L ∈ 𝓛(P)` with `L ⊆ Q` have a diameter larger than `ρ`. Here `E_ρ(Q)` is the sum of `1/|pq|` over all pairs of points `p, q` of `Q` with `0 < |pq| ≤ ρ`. |
| `Spread.members_of_small_spread` | If `𝓛` is of type `(g, h)`, then `𝓛(P)` has at least `h ⌊n/g⌋⁴ / (4π² n Δ²)` members. |

Since `Δ ≥ √n - 1` for every set of `n` points, the bounds for the numbers of holes are at most of the order `n²`. They are of this order for *dense* sets, that is,
sets with `Δ = O(√n)`. If `Δ = O(n^γ)`, they are of the order `n^(3 - 2γ)`.

## Assumptions and limitations

* **The theorem on 30 points is a hypothesis.** `six_holes` and `dense_six_holes` contain the theorem of Heule and Scheucher (2024) as an explicit
  hypothesis. It is not proved in this project. It was formally verified by Subercaseaux et al. in Lean 4, but the two developments have not been connected.
* **The existence of coloured triangles is a hypothesis** of `coloured_triangles`. For `c ≥ 2` colours it is known to hold for `s = c - 2` and a suitable `g` (Basu, Basu, Bhattacharya, Das), and
  for `c ≥ 4` also for `s = c - 3` (Cravioto-Lagos, González-Martínez, Sakai, Urrutia). For two colours and `s = 0` the case `g = 10` is proved here and used in `two_colours`.
* The other statements have no such hypothesis. The theorem of Harborth (1978) that every set of 10 points has a 5-hole and the identities of García (2012) for the
  numbers of 3-holes and 4-holes are used, and they are proved in this project.
* Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.
* The quotients `⌊n/g⌋` are quotients of natural numbers. If `n < g`, the lower bounds are 0. If `P` has at most one point, then its spread is 0 in Lean, and the lower bounds are 0 as well.
* A colouring is a function on the whole plane. A triangle is represented by the set of its vertices.
* The constants are not optimized. For general point sets the project proves nothing new about the numbers of 5-holes and 6-holes: `Δ` may be arbitrarily large.

## Relation to the literature

For general sets the best lower bound for the number of 5-holes that is known to us is of order `n^(20/11)` (Astudillo-Marbán and Solé-Pi, 2026), after the first superlinear bound of Aichholzer et al.
(2020). For 6-holes only linear bounds are known to us. A quadratic lower bound is conjectured in both cases. For 3-holes and 4-holes the bounds `n² - O(n log n)` (Bárány and
Füredi, 1987) and `n²/2 - O(n)` (Bárány; Dumitrescu, 2000) have been improved only in the terms of lower order, and it is an open problem whether `h₃(n) ≥ (1 + ε) n²` for some `ε > 0`. Dense sets were introduced by Alon, Katchalski and Pulleyblank (1989) and
studied by Valtr (1992), who constructed arbitrarily large dense sets without 7-holes. The project *upper-bounds* in this repository proves that there are dense
sets with `O(n²)` `k`-holes for every `k`. So the bounds for dense sets have the right order of magnitude.

For two colours, a quadratic number of empty monochromatic triangles in every large set, without an assumption on the spread, was proved in the manuscript
[lax-331100](https://laxarchive.org/lax-331100/) of 2026, which comes with a Lean proof. For large `n`, `two_colours` adds to this only the explicit constant and a short proof.

The statements about the spread are original in the sense that they were found in this project. The literature was searched up to 23 December 2026, and no earlier source was found. This is not a proof
of novelty. The averaging argument is elementary. Thin rectangles in random position were already used by Valtr (1992) for a different purpose.

The exact references are in [`formalization.yaml`](formalization.yaml), together with the relation to earlier formalizations.

## How the proof works

1. **One direction** (`Spread/Strips.lean`). Project `P` orthogonally to a line, order the points by their projections, and divide them into blocks of `g` consecutive points. The
   blocks lie in disjoint parallel strips, and the sum of the widths of the strips is at most `diam P`. A strip is convex. So the block in it contributes at least `h` members of `𝓛(P)`, and the projection of
   each of them is not longer than the strip is wide. There are at least `⌊n/g⌋` blocks. If some points `Z` have to be avoided, then the blocks which contain them are left out.
2. **All directions** (`Spread/Angle.lean`, `Spread/Core.lean`). The average of `max(0, 1 - |projection of pq| / w)` over all directions is at most `(π/8) · w/|pq|`. If a block has a member of diameter at most `ρ`, then it
   contains two points of distance at most `ρ`; such blocks are accounted for by the term `E_ρ`. Integrating the inequality for one direction, with a suitable `w`, over all directions gives
   `main_inequality`. It contains `weighted_inequality` (for `Z = ∅` and `ρ = 0`) and `members_of_large_diameter`; see `Spread/Main.lean`.
3. **Small spread** (`Spread/Packing.lean`, `Spread/SmallSpread.lean`). If all distances between points of `Q` are at least `δ`, then `E_ρ(Q) ≤ 4 |Q| ρ / δ²`. With `ρ = ⌊n/g⌋² diam P / (4π n Δ²)` this gives
   `members_of_small_spread`.
4. **Applications** (`Spread/Examples.lean`, `Spread/Theorem1.lean`). The `k`-holes are a hereditary pattern, and so are the monochromatic triangles with at most `s` interior points. By Harborth's theorem the 5-holes are of type `(10, 1)`. Three vertices of a 5-hole have the same colour if there are two colours.
5. **Harborth's theorem** (`Spread/Harborth.lean`). The orientations of the triples of 10 points, sorted around one of them, satisfy certain clauses if there is no 5-hole. The clauses are refuted by a resolution proof
   (`Spread/HarborthData.lean`), which a SAT solver has found. A checker for such proofs is verified in `Spread/Resolution.lean`, and the kernel of Lean runs it. No compiled code is trusted.
6. **3-holes and 4-holes** (`Spread/Identities.lean`, `Spread/Visible.lean`, `Spread/Garcia.lean`). The identities of García express the numbers of 3-holes and 4-holes by `n`, the number of vertices of the convex hull and the
   number of holes which are generated by 5-holes. The generated holes are hereditary patterns of types `(10, 1)` and `(10, 2)`. So there are quadratically many of them in a dense set.

## Authorship, production and review

The author, Shadi Wang, initiated the project and set its goals. The choice of the problem, the theorems and their proofs, the survey of the literature and all Lean files, including the documentation, were generated by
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

`lake build` reports ten uses of `sorry`, all of them in `Challenge.lean`, where they are the placeholders for the proofs. The comparator needs Linux and `bubblewrap`. It verifies that
`Solution.lean` proves exactly the statements of `Challenge.lean` and uses no other axioms than the three standard ones.

## Licence

Apache License 2.0, see [`LICENSE`](../LICENSE) in the root of the repository.
