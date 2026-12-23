module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Infsep

/-!
# Planar point sets with few empty convex polygons

Let `P` be a finite set of points of the Euclidean plane in general position, that is, no three points
of `P` lie on a line. A *`k`-hole* of `P` is a set of `k` points of `P` in convex position whose convex
hull contains no other point of `P`. The number of `k`-holes of `P` is denoted by `X_k(P)`, and
`h_k(n)` is the minimum of `X_k(P)` over all sets `P` of `n` points in general position.

In 2004 Bárány and Valtr proved the upper bounds `1.6196 n²`, `1.9397 n²`, `1.0207 n²` and `0.2006 n²`
for `h₃(n)`, `h₄(n)`, `h₅(n)` and `h₆(n)`, up to an additive `o(n²)`. This file states that for all large
`n` the constants can be lowered to `1.6015`, `1.8923`, `0.9801` and `0.1894`. The four bounds hold for the
same point set, which has no `k`-holes with `k ≥ 7`. (By a construction of Horton, `h_k(n) = 0` for
`k ≥ 7`.)

The theorem `exists_few_holes` gives slightly smaller constants `c₃`, `c₄`, `c₅`, `c₆`, which are defined
by explicit formulas. The theorem `exists_dense` states that there are also *dense* sets with `O(n²)`
`k`-holes for every `k`, that is, sets of `n` points for which the ratio of the largest and the smallest
distance is `O(√n)`.

None of the statements has a hypothesis besides the conditions on the numbers `ε` and `α`.
-/

@[expose] public section

open Real

namespace Planar

/-! ### Point sets and holes -/

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A finite set of points of the plane is in *general position*
if no three of its points lie on a line. -/
def GeneralPosition (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

/-- `H` is a *`k`-hole* of `P`: it consists of `k` points of `P` in convex position, and its
convex hull contains no other point of `P`. -/
def IsHole (k : ℕ) (P H : Finset Plane) : Prop :=
  H ⊆ P ∧ H.card = k ∧ ConvexIndependent ℝ (fun p : H => (p : Plane)) ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (H : Set Plane) → p ∈ H

open Classical in
/-- `X_k(P)`: the number of `k`-holes of `P`. -/
noncomputable def numHoles (k : ℕ) (P : Finset Plane) : ℕ :=
  (P.powerset.filter (IsHole k P)).card

/-- `h_k(n)`: the smallest number of `k`-holes of a set of `n` points in general position. -/
noncomputable def h (k n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n ∧ numHoles k P = m}

/-! ### The constants -/

/-- `p = 3 / π²`. -/
noncomputable def p : ℝ := 3 / π ^ 2

/-- The sum `β = 0.0758287…` of `2^(-⌊log₂ z⌋) / z²` over the odd numbers `z = 2 i + 3 ≥ 3`. -/
noncomputable def beta : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ Nat.log 2 (2 * i + 3) / ((2 * i + 3 : ℕ) : ℝ) ^ 2

/-- The sum `γ = 0.0321068…` of `4^(-⌊log₂ z⌋) / z²` over the odd numbers `z = 2 i + 3 ≥ 3`. -/
noncomputable def gamma : ℝ :=
  ∑' i : ℕ, (1 / 4 : ℝ) ^ Nat.log 2 (2 * i + 3) / ((2 * i + 3 : ℕ) : ℝ) ^ 2

/-- The constant `c₃ = 1.601446…` for `3`-holes, that is, empty triangles. -/
noncomputable def c3 : ℝ := 5 / 3 + (2 + √3) / 27 - p * (259 / 648 + 32 / 9 * beta)

/-- The constant `c₆ = 0.189316…` for `6`-holes. -/
noncomputable def c6 : ℝ :=
  1 / 4 + (2 + √3) / 54 - p * (260869 / 793800 + 32 / 9 * beta - 16 / 3 * gamma)

/-- The constant `c₄ = 1.892209…` for `4`-holes. -/
noncomputable def c4 : ℝ := 2 * c3 + c6 - 3 / 2

/-- The constant `c₅ = 0.980079…` for `5`-holes. -/
noncomputable def c5 : ℝ := c3 + 2 * c6 - 1

/-- Upper bounds for the four constants. -/
theorem constants_lt : c3 < 1.6015 ∧ c4 < 1.8923 ∧ c5 < 0.9801 ∧ c6 < 0.1894 := by
  sorry

/-! ### Upper bounds for the numbers of holes -/

/-- For every `ε > 0` and all sufficiently large `n` there is a set of `n` points in general position
with at most `(c_k + ε) n²` `k`-holes for `k = 3, 4, 5, 6` at the same time, and without `k`-holes for
all `k ≥ 7`. -/
theorem exists_few_holes {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
    GeneralPosition P ∧ P.card = n ∧
      (numHoles 3 P : ℝ) ≤ (c3 + ε) * (n : ℝ) ^ 2 ∧
      (numHoles 4 P : ℝ) ≤ (c4 + ε) * (n : ℝ) ^ 2 ∧
      (numHoles 5 P : ℝ) ≤ (c5 + ε) * (n : ℝ) ^ 2 ∧
      (numHoles 6 P : ℝ) ≤ (c6 + ε) * (n : ℝ) ^ 2 ∧
      ∀ k, 7 ≤ k → numHoles k P = 0 := by
  sorry

/-- For all sufficiently large `n` there is a set of `n` points in general position with at most
`1.6015 n²` empty triangles, at most `1.8923 n²` empty convex quadrilaterals, at most `0.9801 n²` empty
convex pentagons, at most `0.1894 n²` empty convex hexagons, and without empty convex polygons with
more than six vertices. -/
theorem exists_few_holes_decimal : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
    GeneralPosition P ∧ P.card = n ∧
      (numHoles 3 P : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧
      (numHoles 4 P : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
      (numHoles 5 P : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧
      (numHoles 6 P : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2 ∧
      ∀ k, 7 ≤ k → numHoles k P = 0 := by
  sorry

/-- The upper bounds for the functions `h₃(n)`, `h₄(n)`, `h₅(n)` and `h₆(n)`. -/
theorem h_le : ∃ N : ℕ, ∀ n ≥ N,
    (h 3 n : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧ (h 4 n : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
      (h 5 n : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧ (h 6 n : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2 := by
  sorry

/-! ### Dense sets -/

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

/-- For every `α > √(2 √3 / π) = 1.05…` there is a number `C` such that for all sufficiently large `n`
there is a set of `n` points in general position with spread at most `α √n` which has at most `C n²`
`k`-holes for every `k ≥ 3`, and no `k`-holes with `k ≥ 7`. -/
theorem exists_dense {α : ℝ} (hα : √(2 * √3 / π) < α) : ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N,
    ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n ∧ spread P ≤ α * √n ∧
      (∀ k, 3 ≤ k → (numHoles k P : ℝ) ≤ C * (n : ℝ) ^ 2) ∧ ∀ k, 7 ≤ k → numHoles k P = 0 := by
  sorry

end Planar
