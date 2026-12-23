module

public import Spread

/-!
# Proofs of the statements in `Challenge.lean`

The definitions of point sets, holes and hereditary patterns are in `Spread/Defs.lean`. They agree with
those in `Challenge.lean`. Only the number of monochromatic triangles is defined here. The statements
are deduced from the theorems of the project:

* `weighted_inequality` and `members_of_large_diameter` are proved in `Spread/Main.lean`; the main
  step is `main_inequality` in `Spread/Core.lean`.
* `members_of_small_spread` is proved in `Spread/SmallSpread.lean`. The other statements are applications
  of it, see `Spread/Theorem1.lean` and `Spread/Identities.lean`.
* The theorem of Harborth is proved in `Spread/Harborth.lean`.
-/

@[expose] public section

open Real

namespace Spread

theorem five_holes {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 5 P :=
  theorem_1_pentagons hP

theorem six_holes
    (heule_scheucher : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = 30 → ∃ H, IsHole 6 Q H)
    {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 30 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 6 P :=
  (theorem_1 heule_scheucher hP).2

theorem dense_five_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Finset Plane, GeneralPosition P → 10 ≤ P.card →
      spread P ≤ α * √P.card → ε * (P.card : ℝ) ^ 2 ≤ numHoles 5 P :=
  dense_sets_pentagons α

theorem dense_six_holes
    (heule_scheucher : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = 30 → ∃ H, IsHole 6 Q H)
    (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Finset Plane, GeneralPosition P → 30 ≤ P.card →
      spread P ≤ α * √P.card → ε * (P.card : ℝ) ^ 2 ≤ numHoles 6 P := by
  obtain ⟨ε, h0, h⟩ := dense_sets heule_scheucher α
  exact ⟨ε, h0, fun P hP hn hα => (h P hP hn hα).2⟩

theorem dense_three_and_four_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Plane, GeneralPosition P → n₀ ≤ P.card →
      spread P ≤ α * √P.card →
        (1 + ε) * (P.card : ℝ) ^ 2 ≤ numHoles 3 P ∧
          (1 / 2 + ε) * (P.card : ℝ) ^ 2 ≤ numHoles 4 P :=
  corollary_2b α

open Classical in
/-- Let the points of the plane be coloured by `χ`. This is the number of triangles with vertices in `P`
whose three vertices have the same colour and which contain at most `s` other points of `P`, of
whatever colour. A triangle is represented by the set `T` of its vertices. (If `P` is in general
position, then the other points of `P` in the triangle lie in its interior.) -/
noncomputable def numTriangles {C : Type*} (χ : Plane → C) (s : ℕ) (P : Finset Plane) : ℕ :=
  (P.powerset.filter fun T : Finset Plane => T.card = 3 ∧ (∀ x ∈ T, ∀ y ∈ T, χ x = χ y) ∧
    (P.filter fun p => p ∈ convexHull ℝ (T : Set Plane) ∧ p ∉ T).card ≤ s).card

theorem coloured_triangles {C : Type*} (χ : Plane → C) {s g : ℕ} (hg : 2 ≤ g)
    (hex : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = g → 0 < numTriangles χ s Q)
    {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numTriangles χ s P :=
  theorem_3 χ hg (fun Q hQ h => Finset.card_pos.1 (hex Q hQ h)) hP

theorem two_colours (χ : Plane → Fin 2) {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numTriangles χ 0 P := by
  refine coloured_triangles χ (by norm_num) (fun Q hQ h => ?_) hP
  -- the two colours as elements of `Bool`
  obtain ⟨T, hT⟩ := exists_monochromatic (fun x => decide (χ x = 0)) hQ h
  simp only [monochromatic, Finset.mem_filter] at hT
  obtain ⟨h1, h2, h3, h4⟩ := hT
  refine Finset.card_pos.2 ⟨T, ?_⟩
  simp only [Finset.mem_filter]
  refine ⟨h1, h2, fun x hx y hy => ?_, h4⟩
  have h5 := h3 x hx y hy
  rw [decide_eq_decide] at h5
  omega

theorem weighted_inequality (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    2 * h / π * ((P.card / g : ℕ) : ℝ) ^ 2 ≤ ∑ L ∈ 𝓛.family P, diam P / diam L :=
  theorem_4 𝓛 h𝓛 hP

open Classical in
theorem members_of_large_diameter (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) {Z : Finset Plane} (hZP : Z ⊆ P)
    (hZ : Z.card < P.card / g) {ρ : ℝ} (hρ : 0 < ρ) :
    h * ρ * (2 * (((P.card / g : ℕ) : ℝ) - Z.card) ^ 2 / (π * diam (P \ Z)) - energy ρ (P \ Z)) ≤
      (((𝓛.family P).filter fun L => L ⊆ P \ Z ∧ ρ < diam L).card : ℝ) :=
  theorem_5 𝓛 h𝓛 hP hZP hZ hρ

theorem members_of_small_spread (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    h * ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      ((𝓛.family P).card : ℝ) :=
  theorem_9 𝓛 h𝓛 hP

end Spread
