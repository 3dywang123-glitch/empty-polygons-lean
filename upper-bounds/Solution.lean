module

public import KHoles

/-!
# Proofs of the statements in `Challenge.lean`

The definitions of point sets, holes and the functions `h_k(n)` are in `KHoles/Defs.lean`, and the spread
is defined in `KHoles/Dense.lean`. They agree with those in `Challenge.lean`. The constants are defined
here by their explicit formulas. In the project they are defined by the infinite series which arise from
the count of the holes, see `KHoles/Final.lean`; `c3_eq` and `c6_eq` below state that both definitions
give the same numbers.
-/

@[expose] public section

open Real

namespace Planar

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

/-- The constant `c₃` is the one which arises from the count of the holes. -/
theorem c3_eq : c3 = KHoles.c3 := by rw [KHoles.c3_eq]; rfl

/-- The constant `c₆` is the one which arises from the count of the holes. -/
theorem c6_eq : c6 = KHoles.c6 := by rw [KHoles.c6_eq]; rfl

theorem c4_eq : c4 = KHoles.c4 := by rw [c4, KHoles.c4, c3_eq, c6_eq]

theorem c5_eq : c5 = KHoles.c5 := by rw [c5, KHoles.c5, c3_eq, c6_eq]

theorem constants_lt : c3 < 1.6015 ∧ c4 < 1.8923 ∧ c5 < 0.9801 ∧ c6 < 0.1894 := by
  rw [c3_eq, c4_eq, c5_eq, c6_eq]
  exact KHoles.constants_lt

theorem exists_few_holes {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
    GeneralPosition P ∧ P.card = n ∧
      (numHoles 3 P : ℝ) ≤ (c3 + ε) * (n : ℝ) ^ 2 ∧
      (numHoles 4 P : ℝ) ≤ (c4 + ε) * (n : ℝ) ^ 2 ∧
      (numHoles 5 P : ℝ) ≤ (c5 + ε) * (n : ℝ) ^ 2 ∧
      (numHoles 6 P : ℝ) ≤ (c6 + ε) * (n : ℝ) ^ 2 ∧
      ∀ k, 7 ≤ k → numHoles k P = 0 := by
  rw [c3_eq, c4_eq, c5_eq, c6_eq]
  exact main_theorem hε

theorem exists_few_holes_decimal : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
    GeneralPosition P ∧ P.card = n ∧
      (numHoles 3 P : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧
      (numHoles 4 P : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
      (numHoles 5 P : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧
      (numHoles 6 P : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2 ∧
      ∀ k, 7 ≤ k → numHoles k P = 0 :=
  theorem_1

theorem h_le : ∃ N : ℕ, ∀ n ≥ N,
    (h 3 n : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧ (h 4 n : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
      (h 5 n : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧ (h 6 n : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2 :=
  h_bounds

theorem exists_dense {α : ℝ} (hα : √(2 * √3 / π) < α) : ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N,
    ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n ∧ spread P ≤ α * √n ∧
      (∀ k, 3 ≤ k → (numHoles k P : ℝ) ≤ C * (n : ℝ) ^ 2) ∧ ∀ k, 7 ≤ k → numHoles k P = 0 :=
  dense_upper hα

end Planar
