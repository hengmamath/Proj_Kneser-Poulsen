module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §6.2. Quadratic upper support for the dual objective

A continuous family of subgradients gives the derivative. Differentiating
that family at a single point is enough for the upper quadratic estimate.
No differentiability of the original height is assumed.
-/

public section
open Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace KneserPoulsen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E → ℝ} {P : E → E} {M : E →L[ℝ] E} {y : E}

theorem derivative_of_support (hc : Continuous P)
    (h : ∀ x w, F x + ⟪P x, w - x⟫ ≤ F w) (y : E) :
    HasFDerivAt F (innerSL ℝ (P y)) y := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [(hc.tendsto y).eventually (ball_mem_nhds _ hε)] with x hx
  rw [dist_eq_norm] at hx
  simp only [innerSL_apply_apply, Real.norm_eq_abs]
  have h₁ := h y x
  have h₂ := h x y
  rw [← neg_sub x y, inner_neg_right] at h₂
  have hb := (real_inner_le_norm (P x - P y) (x - y)).trans
    (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))
  rw [inner_sub_left] at hb
  rw [abs_of_nonneg (by linarith : 0 ≤ F x - F y - ⟪P y, x - y⟫)]
  linarith

theorem derivative_nonneg_of_support (h : ∀ x w, F x + ⟪P x, w - x⟫ ≤ F w)
    (hd : HasFDerivAt P M y) (ξ : E) : 0 ≤ ⟪M ξ, ξ⟫ := by
  have hline : HasDerivAt (fun t : ℝ => y + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ξ).const_add y
  have hp : HasDerivAt (fun t : ℝ => P (y + t • ξ)) (M ξ) 0 := by
    have he : HasFDerivAt P M (y + (0 : ℝ) • ξ) := by simpa
    exact he.comp_hasDerivAt _ hline
  have ht := hp.tendsto_slope_zero_right.inner (tendsto_const_nhds (x := ξ)) (𝕜 := ℝ)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h₁ := h y (y + t • ξ)
  have h₂ := h (y + t • ξ) y
  rw [add_sub_cancel_left, inner_smul_right] at h₁
  rw [← neg_sub (y + t • ξ) y, add_sub_cancel_left, inner_neg_right, inner_smul_right] at h₂
  simp only [zero_add, zero_smul, add_zero, real_inner_smul_left, inner_sub_left]
  apply mul_nonneg (inv_nonneg.mpr ht'.le)
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * (⟪P (y + t • ξ), ξ⟫ - ⟪P y, ξ⟫)) ht'

theorem dual_quadratic_upper (hf : ∀ x, HasFDerivAt F (innerSL ℝ (P x)) x)
    (hd : HasFDerivAt P M y) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ ξ in 𝓝 (0 : E), F (y + ξ) ≤ F y + ⟪P y, ξ⟫ +
      (⟪M ξ, ξ⟫ + σ * ‖ξ‖ ^ 2) / 2 := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound hσ)
  filter_upwards [ball_mem_nhds (0 : E) hδ] with ξ hξ
  rw [mem_ball, dist_zero_right] at hξ
  let c := ⟪M ξ, ξ⟫ + σ * ‖ξ‖ ^ 2
  let g := fun t : ℝ => F (y + t • ξ) - ⟪P y, ξ⟫ * t - c * t ^ 2 / 2
  let d := fun t : ℝ => ⟪P (y + t • ξ), ξ⟫ - ⟪P y, ξ⟫ - c * t
  have hg (t : ℝ) : HasDerivAt g (d t) t := by
    have hline : HasDerivAt (fun r : ℝ => y + r • ξ) ξ t := by
      simpa using ((hasDerivAt_id' t).smul_const ξ).const_add y
    have h₁ := (hf (y + t • ξ)).comp_hasDerivAt t hline
    have h₂ := (hasDerivAt_id' t).const_mul ⟪P y, ξ⟫
    have h₃ := (((hasDerivAt_id' t).pow 2).const_mul c).div_const 2
    convert (h₁.sub h₂).sub h₃ using 1
    · rfl
    · simp [d]
      ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  have htξ : t • ξ ∈ ball (0 : E) δ := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hξ
  have h₁ : ‖P (y + t • ξ) - P y - M (t • ξ)‖ ≤ σ * ‖t • ξ‖ := hsmall htξ
  have h₂ := (real_inner_le_norm _ ξ).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  rw [map_smul, inner_sub_left, inner_sub_left, real_inner_smul_left,
    norm_smul, Real.norm_of_nonneg ht.1.le] at h₂
  simp only [d, g, c, one_smul, zero_smul, add_zero, sub_zero, div_one] at he
  linarith

end KneserPoulsen
