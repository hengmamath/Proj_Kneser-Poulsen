module

public import KneserPoulsen.QuadraticScaling

/-!
Uniform bounds for the degree-two ambient extension, including its derivative at the origin.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

variable [FiniteDimensional ℝ E] {K δ : ℝ}

structure TwoBound (H : E → ℝ) (K : ℝ) : Prop where
  positive : 0 < K
  scale : ∀ ρ : ℝ, 0 < ρ → ∀ x, H (ρ • x) = ρ^2 * H x
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ H x
  size : ∀ x, ‖x‖ = 1 → |H x| ≤ K
  first : ∀ x, ‖x‖ = 1 → ‖gradient H x‖ ≤ K
  second : ∀ x, ‖x‖ = 1 → ∀ v, ‖v‖ = 1 → -K ≤ ⟪fderiv ℝ (gradient H) x v,v⟫

namespace TwoBound

variable (h : TwoBound H K)
include h

theorem at_zero : H 0 = 0 := by
  have he := h.scale 2 (by norm_num) 0
  rw [smul_zero] at he
  linarith

theorem scaled {ρ : ℝ} (hρ : 0 < ρ) : scaleTwo ρ H = H := by
  funext x
  rw [scaleTwo,h.scale _ hρ,inv_mul_cancel_left₀ (pow_ne_zero _ hρ.ne')]

theorem size_bound (x : E) : |H x| ≤ K * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx,h.at_zero]
  have he := h.scale _ (norm_pos_iff.mpr hx) (normalize x)
  rw [norm_smul_normalize] at he
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm K]
  exact mul_le_mul_of_nonneg_left (h.size _ (norm_normalize_eq_one_iff.mpr hx)) (sq_nonneg _)

theorem derivative_zero : HasFDerivAt H (0 : E →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hK := h.positive
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hc hK)] with x hx
  rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ hK,mul_comm] at hx
  simp only [h.at_zero,zero_apply,sub_zero, Real.norm_eq_abs]
  exact (h.size_bound x).trans (by rw [sq,← mul_assoc];exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))

theorem diff : Differentiable ℝ H := fun x => by
  by_cases hx : x = 0
  · rw [hx];exact h.derivative_zero.differentiableAt
  exact (h.smooth x hx).differentiableAt (by simp)

theorem gradient_zero : gradient H 0 = 0 := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient,map_zero,h.derivative_zero.fderiv]

theorem gradient_scale {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    gradient H (ρ • x) = ρ • gradient H x := by
  have he := gradient_scaleTwo hρ (h.diff (ρ • x))
  rw [h.scaled hρ,eq_inv_smul_iff₀ hρ.ne'] at he
  exact he.symm

theorem first_bound (x : E) : ‖gradient H x‖ ≤ K * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx,h.gradient_zero]
  have he := h.gradient_scale (norm_pos_iff.mpr hx) (normalize x)
  rw [norm_smul_normalize] at he
  rw [he,norm_smul,norm_norm,mul_comm K]
  exact mul_le_mul_of_nonneg_left (h.first _ (norm_normalize_eq_one_iff.mpr hx)) (norm_nonneg _)

theorem gradient_continuous : Continuous (gradient H) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,h.gradient_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun x => norm_nonneg _) h.first_bound
      (by simpa using! ((continuous_const (y := K)).mul continuous_norm).tendsto (0 : E))
  exact (smooth_gradient_at (h.smooth x hx)).continuousAt

theorem hessian_scale {ρ : ℝ} (hρ : 0 < ρ) (hx : x ≠ 0) :
    fderiv ℝ (gradient H) (ρ • x) = fderiv ℝ (gradient H) x := by
  have he := hessian_scaleTwo hρ (x := x) (h.smooth _ (smul_ne_zero hρ.ne' hx))
  rw [h.scaled hρ] at he
  exact he.symm

theorem second_bound (hx : x ≠ 0) (v : E) :
    -(K * ‖v‖ ^ 2) ≤ ⟪fderiv ℝ (gradient H) x v,v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  have hx' := norm_normalize_eq_one_iff.mpr hx
  have he := h.hessian_scale (norm_pos_iff.mpr hx)
    (norm_pos_iff.mp (zero_lt_one.trans_eq hx'.symm))
  rw [norm_smul_normalize] at he
  have hl := mul_le_mul_of_nonneg_left
    (h.second _ hx' _ (norm_normalize_eq_one_iff.mpr hv)) (sq_nonneg ‖v‖)
  rw [← he] at hl
  have hm := show ‖v‖ ^ 2 * ⟪fderiv ℝ (gradient H) x (normalize v),normalize v⟫ =
      ⟪fderiv ℝ (gradient H) x v,v⟫ by
    calc
      _ = ⟪fderiv ℝ (gradient H) x (‖v‖ • normalize v),‖v‖ • normalize v⟫ := by
        rw [map_smul,real_inner_smul_left,real_inner_smul_right];ring
      _ = _ := by rw [norm_smul_normalize]
  linarith

end TwoBound
end Radial
end KneserPoulsen
