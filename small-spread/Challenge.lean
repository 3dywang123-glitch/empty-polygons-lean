module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Infsep

/-!
# Empty pentagons and hexagons in point sets of small spread

A *point set* is a finite set `P` of points of the Euclidean plane in general position: no three
points of `P` lie on a line. A *`k`-hole* of `P` is a set of `k` points of `P` in convex position
whose convex hull contains no other point of `P`. The *spread* `Δ` of `P` is the ratio of the
largest and the smallest distance between two points of `P`.

This file states that a set of `n` points with spread `Δ` has at least
`⌊n / 10⌋⁴ / (4 π² n Δ²)` `5`-holes and at least `⌊n / 30⌋⁴ / (4 π² n Δ²)` `6`-holes. In particular
sets with spread `O(√n)`, the *dense* sets, have quadratically many `5`-holes and `6`-holes. The same
argument is stated for coloured point sets and, in general, for *hereditary patterns*. The source
of all these results is the inequality `weighted_inequality`, which does not involve the spread.

Two statements depend on existence theorems which are not proved in this project. Each of them
contains the theorem in question as an explicit hypothesis:

* `six_holes` and `dense_six_holes` assume that every set of `30` points has a `6`-hole. This is the
  theorem of Heule and Scheucher (2024).
* `coloured_triangles` assumes that the coloured set in question has a monochromatic triangle with
  few interior points among any `g` of its points.

The other statements have no such hypothesis. In particular, the theorem of Harborth (1978) that every
set of `10` points has a `5`-hole is not assumed, but proved in this project.

Quotients such as `P.card / 10` are quotients of natural numbers, which are rounded down. If `P` has
at most one point, then `spread P = 0`, and the lower bounds are `0` because `P.card / 10 = 0`.
-/

@[expose] public section

open Real

namespace Spread

/-! ### Point sets and holes -/

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A finite set `P` of points of the plane is in *general position*
if no three of its points lie on a line. -/
def GeneralPosition (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

/-- The diameter of a finite set of points: the largest distance between two of its points. -/
noncomputable def diam (Q : Finset Plane) : ℝ :=
  Metric.diam (Q : Set Plane)

/-- The smallest distance between two different points of a finite set. -/
noncomputable def minDist (Q : Finset Plane) : ℝ :=
  Set.infsep (Q : Set Plane)

/-- The *spread* of a finite set of points: the ratio of the largest and the smallest distance
between two of its points. -/
noncomputable def spread (Q : Finset Plane) : ℝ :=
  diam Q / minDist Q

/-- `H` is a *`k`-hole* of `P`: it consists of `k` points of `P` in convex position, and its
convex hull contains no other point of `P`. -/
def IsHole (k : ℕ) (P H : Finset Plane) : Prop :=
  H ⊆ P ∧ H.card = k ∧ ConvexIndependent ℝ (fun p : H => (p : Plane)) ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (H : Set Plane) → p ∈ H

open Classical in
/-- `X_k(P)`: the number of `k`-holes of `P`. -/
noncomputable def numHoles (k : ℕ) (P : Finset Plane) : ℕ :=
  (P.powerset.filter (IsHole k P)).card

/-! ### Pentagons and hexagons -/

/-- A set of `n` points in general position with spread `Δ` has at least `⌊n / 10⌋⁴ / (4 π² n Δ²)`
`5`-holes. -/
theorem five_holes {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 5 P := by
  sorry

/-- A set of `n` points in general position with spread `Δ` has at least `⌊n / 30⌋⁴ / (4 π² n Δ²)`
`6`-holes. The hypothesis is the theorem of Heule and Scheucher that every set of `30` points in general
position has a `6`-hole. -/
theorem six_holes
    (heule_scheucher : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = 30 → ∃ H, IsHole 6 Q H)
    {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 30 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 6 P := by
  sorry

/-! ### Dense sets -/

/-- For every `α` there is an `ε > 0` such that every set of `n ≥ 10` points in general position with
spread at most `α √n` has at least `ε n²` `5`-holes. -/
theorem dense_five_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Finset Plane, GeneralPosition P → 10 ≤ P.card →
      spread P ≤ α * √P.card → ε * (P.card : ℝ) ^ 2 ≤ numHoles 5 P := by
  sorry

/-- For every `α` there is an `ε > 0` such that every set of `n ≥ 30` points in general position with
spread at most `α √n` has at least `ε n²` `6`-holes. The hypothesis is the theorem of Heule and
Scheucher that every set of `30` points in general position has a `6`-hole. -/
theorem dense_six_holes
    (heule_scheucher : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = 30 → ∃ H, IsHole 6 Q H)
    (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Finset Plane, GeneralPosition P → 30 ≤ P.card →
      spread P ≤ α * √P.card → ε * (P.card : ℝ) ^ 2 ≤ numHoles 6 P := by
  sorry

/-- For every `α` there is an `ε > 0` such that every sufficiently large set of `n` points in general
position with spread at most `α √n` has at least `(1 + ε) n²` `3`-holes, that is, empty triangles, and
at least `(1/2 + ε) n²` `4`-holes. -/
theorem dense_three_and_four_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Plane, GeneralPosition P → n₀ ≤ P.card →
      spread P ≤ α * √P.card →
        (1 + ε) * (P.card : ℝ) ^ 2 ≤ numHoles 3 P ∧
          (1 / 2 + ε) * (P.card : ℝ) ^ 2 ≤ numHoles 4 P := by
  sorry

/-! ### Coloured point sets -/

open Classical in
/-- Let the points of the plane be coloured by `χ`. This is the number of triangles with vertices in `P`
whose three vertices have the same colour and which contain at most `s` other points of `P`, of
whatever colour. A triangle is represented by the set `T` of its vertices. (If `P` is in general
position, then the other points of `P` in the triangle lie in its interior.) -/
noncomputable def numTriangles {C : Type*} (χ : Plane → C) (s : ℕ) (P : Finset Plane) : ℕ :=
  (P.powerset.filter fun T : Finset Plane => T.card = 3 ∧ (∀ x ∈ T, ∀ y ∈ T, χ x = χ y) ∧
    (P.filter fun p => p ∈ convexHull ℝ (T : Set Plane) ∧ p ∉ T).card ≤ s).card

/-- A set of `n` points in general position with spread `Δ`, coloured with two colours, determines at
least `⌊n / 10⌋⁴ / (4 π² n Δ²)` empty monochromatic triangles. -/
theorem two_colours (χ : Plane → Fin 2) {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numTriangles χ 0 P := by
  sorry

/-- Let `χ` be a colouring of the plane with any set `C` of colours. Suppose that every set of `g` points
in general position determines a monochromatic triangle with at most `s` interior points. Then every
set of `n` points in general position with spread `Δ` determines at least `⌊n / g⌋⁴ / (4 π² n Δ²)` such
triangles. (For `c ≥ 2` colours the assumption is known to hold for some `g` if `s = c - 2`, and also if
`c ≥ 4` and `s = c - 3`. This is not proved here.) -/
theorem coloured_triangles {C : Type*} (χ : Plane → C) {s g : ℕ} (hg : 2 ≤ g)
    (hex : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = g → 0 < numTriangles χ s Q)
    {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numTriangles χ s P := by
  sorry

/-! ### Hereditary patterns -/

/-- A *hereditary pattern* `𝓛` assigns to every point set `Q` (finite, in general position)
a family `𝓛(Q)` of subsets of `Q`, each with at least two elements, in such a way that
`𝓛(P ∩ K) ⊆ 𝓛(P)` for every point set `P` and every convex set `K`. For example, the `k`-holes form a
hereditary pattern for every `k ≥ 2`. -/
structure HereditaryPattern where
  /-- The family `𝓛(Q)`. -/
  family : Finset Plane → Finset (Finset Plane)
  /-- The members of `𝓛(Q)` are subsets of `Q`. -/
  subset_of_mem : ∀ Q, GeneralPosition Q → ∀ L ∈ family Q, L ⊆ Q
  /-- Every member has at least two elements. -/
  two_le_card : ∀ Q, GeneralPosition Q → ∀ L ∈ family Q, 2 ≤ L.card
  /-- If `K` is convex and `P' = P ∩ K`, then `𝓛(P') ⊆ 𝓛(P)`. -/
  hereditary : ∀ P, GeneralPosition P → ∀ K : Set Plane, Convex ℝ K →
    ∀ P' : Finset Plane, (P' : Set Plane) = (P : Set Plane) ∩ K → family P' ⊆ family P

/-- For integers `g ≥ 2` and `h ≥ 1` the pattern `𝓛` is of *type* `(g, h)`
if `|𝓛(Q)| ≥ h` for all point sets `Q` with `g` points. -/
def HereditaryPattern.IsOfType (𝓛 : HereditaryPattern) (g h : ℕ) : Prop :=
  2 ≤ g ∧ 1 ≤ h ∧ ∀ Q, GeneralPosition Q → Q.card = g → h ≤ (𝓛.family Q).card

/-- `E_ρ(Q)`: the sum of `1 / |pq|` over all unordered pairs of points `p, q` of `Q`
with `0 < |pq| ≤ ρ`. It is written as one half of the sum over all ordered pairs `(p, q)`
with `p ≠ q` and `|pq| ≤ ρ`. -/
noncomputable def energy (ρ : ℝ) (Q : Finset Plane) : ℝ :=
  (∑ e ∈ Q.offDiag with dist e.1 e.2 ≤ ρ, 1 / dist e.1 e.2) / 2

/-- **The weighted inequality.** Let `𝓛` be a hereditary pattern of type `(g, h)` and let `P` be a set
of `n` points in general position. Then `∑_{L ∈ 𝓛(P)} diam P / diam L ≥ (2 h / π) ⌊n / g⌋²`. There is no
assumption on the spread of `P`. -/
theorem weighted_inequality (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    2 * h / π * ((P.card / g : ℕ) : ℝ) ^ 2 ≤ ∑ L ∈ 𝓛.family P, diam P / diam L := by
  sorry

open Classical in
/-- **Members of large diameter.** Let `𝓛` be a hereditary pattern of type `(g, h)`, let `P` be a point
set and `m = ⌊|P| / g⌋`. Let `Z ⊆ P` be a set of fewer than `m` points and `ρ > 0`. Then the number of
members `L ⊆ P \ Z` of `𝓛(P)` with diameter larger than `ρ` is at least
`h ρ (2 (m - |Z|)² / (π diam (P \ Z)) - E_ρ(P \ Z))`. -/
theorem members_of_large_diameter (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) {Z : Finset Plane} (hZP : Z ⊆ P)
    (hZ : Z.card < P.card / g) {ρ : ℝ} (hρ : 0 < ρ) :
    h * ρ * (2 * (((P.card / g : ℕ) : ℝ) - Z.card) ^ 2 / (π * diam (P \ Z)) - energy ρ (P \ Z)) ≤
      (((𝓛.family P).filter fun L => L ⊆ P \ Z ∧ ρ < diam L).card : ℝ) := by
  sorry

/-- **Sets of small spread.** Let `𝓛` be a hereditary pattern of type `(g, h)` and let `P` be a set of
`n` points in general position with spread `Δ`. Then `|𝓛(P)| ≥ h ⌊n / g⌋⁴ / (4 π² n Δ²)`. -/
theorem members_of_small_spread (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    h * ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      ((𝓛.family P).card : ℝ) := by
  sorry

end Spread
