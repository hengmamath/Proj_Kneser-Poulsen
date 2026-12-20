module

public import KneserPoulsen.ProxChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# §6.2. A quadratic below the original height

An arbitrarily small positive perturbation makes the derivative of the
minimizer map invertible. Only after fixing this perturbation do we shrink
the neighborhood in the base. There is no uniform bound on the inverse.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen.ProxChart

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : X → ℝ} (Q : ProxChart h E)

/-- The chart expression with inverse R of DP(y) + σ I. -/
def quadratic (y : E) (R : E →L[ℝ] E) (x : X) : ℝ :=
  let d := Q.coord x - Q.P y
  h (Q.point y) + (⟪d, y - Q.P y⟫ + (⟪d, R d⟫ - ‖d‖ ^ 2) / 2) / Q.δ

theorem quadratic_at (y : E) (R : E →L[ℝ] E) : Q.quadratic y R (Q.point y) = h (Q.point y) := by
  simp [quadratic, P]

theorem quadratic_le_of_dual {y : E} {R M : E →L[ℝ] E} {σ : ℝ}
    (hinv : ∀ ξ, M (R ξ) + σ • R ξ = ξ) {x : X} (hx : x ∈ Q.region)
    (hdual : let ξ := R (Q.coord x - Q.P y)
             Q.dual (y + ξ) ≤ Q.dual y + ⟪Q.P y, ξ⟫ +
               (⟪M ξ, ξ⟫ + σ * ‖ξ‖ ^ 2) / 2) :
    Q.quadratic y R x ≤ h x := by
  let d := Q.coord x - Q.P y
  let ξ := R d
  have he : ⟪M ξ, ξ⟫ + σ * ‖ξ‖ ^ 2 = ⟪d, ξ⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← inner_add_left]
    exact congrArg (fun w => ⟪w, ξ⟫) (hinv d)
  have ht : Q.dual (y + ξ) ≤ Q.dual y + ⟪Q.P y, ξ⟫ +
      (⟪M ξ, ξ⟫ + σ * ‖ξ‖ ^ 2) / 2 := hdual
  rw [he] at ht
  have hl := (Q.supports (y + ξ) hx).trans ht
  unfold dual at hl
  change h (Q.point y) + (⟪d, y - Q.P y⟫ + (⟪d, ξ⟫ - ‖d‖ ^ 2) / 2) / Q.δ ≤ h x
  rw [← le_sub_iff_add_le', div_le_iff₀ Q.positive]
  have he' : Q.coord x = d + Q.P y := (sub_add_cancel _ _).symm
  rw [he', norm_add_sq_real, inner_add_left, inner_add_right, inner_add_right] at hl
  rw [inner_sub_right]
  linarith

theorem quadratic_below [TopologicalSpace X] {y : E} {M R : E →L[ℝ] E} {σ : ℝ}
    (hd : HasFDerivAt Q.P M y) (hσ : 0 < σ)
    (hinv : ∀ ξ, M (R ξ) + σ • R ξ = ξ)
    (hc : ContinuousAt Q.coord (Q.point y)) (hi : Q.region ∈ 𝓝 (Q.point y)) :
    ∀ᶠ x in 𝓝 (Q.point y), Q.quadratic y R x ≤ h x := by
  have ht : Tendsto (fun x => R (Q.coord x - Q.P y)) (𝓝 (Q.point y)) (𝓝 0) := by
    have hl := R.continuous.continuousAt.tendsto.comp (hc.tendsto.sub_const (Q.P y))
    simpa [Function.comp_def, P] using hl
  filter_upwards [hi, ht.eventually (dual_quadratic_upper Q.dual_derivative hd hσ)]
    with x hx he
  exact Q.quadratic_le_of_dual hinv hx he

theorem exists_lower_quadratic [TopologicalSpace X] [FiniteDimensional ℝ E]
    {y : E} {M : E →L[ℝ] E} {σ : ℝ} (hd : HasFDerivAt Q.P M y) (hσ : 0 < σ)
    (hc : ContinuousAt Q.coord (Q.point y)) (hi : Q.region ∈ 𝓝 (Q.point y)) :
    ∃ R : E →L[ℝ] E, (∀ ξ, M (R ξ) + σ • R ξ = ξ) ∧
      Q.quadratic y R (Q.point y) = h (Q.point y) ∧
      ∀ᶠ x in 𝓝 (Q.point y), Q.quadratic y R x ≤ h x := by
  obtain ⟨R, hR⟩ := positive_shift_inverse (Q.nonnegative hd) hσ
  exact ⟨R, hR, Q.quadratic_at _ _, Q.quadratic_below hd hσ hR hc hi⟩

end KneserPoulsen.ProxChart
