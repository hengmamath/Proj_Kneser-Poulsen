module

public import KneserPoulsen.TwoSupport
public import KneserPoulsen.LowerQuadratic

/-!
Existence of ambient proximal minimizers and their first order condition.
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

open Metric

def objective (H : E → ℝ) (δ : ℝ) (y x : E) := ‖x‖^2 / 2 + δ * H x - ⟪y,x⟫

theorem forward_of_min {y : E} (hd : DifferentiableAt ℝ H x)
    (hm : IsLocalMin (objective H δ y) x) : TwoBound.forward H δ x = y := by
  have h₁ := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2:ℝ)⁻¹
  unfold objective at hm
  simp_rw [div_eq_mul_inv] at hm
  have h₂ := hd.hasFDerivAt.const_mul δ
  have he := hm.hasFDerivAt_eq_zero ((h₁.add h₂).sub (innerSL ℝ y).hasFDerivAt)
  apply ext_inner_right ℝ
  intro v
  have hv := DFunLike.congr_fun he v
  simp only [sub_apply,add_apply,smul_apply,innerSL_apply_apply,zero_apply,smul_eq_mul,two_smul] at hv
  rw [TwoBound.forward,inner_add_left,real_inner_smul_left,inner_gradient_left]
  linarith

theorem objective_min (hc : Continuous H) (hb : ∀ z, |H z| ≤ K * ‖z‖^2)
    (hδ : 0 < δ) (hk : δ * K ≤ 1/4) (y : E) : ∃ x, IsLocalMin (objective H δ y) x := by
  have h₀ : H 0 = 0 := by simpa using hb 0
  have hR : 0 < 4 * ‖y‖ + 1 := by positivity
  have hf : Continuous (objective H δ y) :=
    (((continuous_norm.pow 2).div_const 2).add (continuous_const.mul hc)).sub (innerSL ℝ y).continuous
  have hz : (0 : E) ∈ closedBall 0 (4 * ‖y‖ + 1) := mem_closedBall_self hR.le
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨0,hz⟩ hf.continuousOn
  have hi : ‖x‖ < 4 * ‖y‖ + 1 := by
    have he : objective H δ y x ≤ objective H δ y 0 := hm hz
    simp only [objective,h₀,inner_zero_right,norm_zero] at he
    by_contra! h
    have hp := mul_le_mul_of_nonneg_right h (norm_nonneg x)
    have ha := mul_le_mul_of_nonneg_left (abs_le.mp (hb x)).1 hδ.le
    have hb' := mul_le_mul_of_nonneg_right hk (sq_nonneg ‖x‖)
    linarith [real_inner_le_norm y x]
  exact ⟨x,hm.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds (by rwa [mem_ball,dist_zero_right])) ball_subset_closedBall)⟩

namespace TwoBound

variable (h : TwoBound H K)
include h

theorem forward_surjective (hδ : 0 < δ) (hk : δ * K ≤ 1/4) :
    Function.Surjective (forward H δ) := by
  intro y
  obtain ⟨x,hx⟩ := objective_min h.diff.continuous h.size_bound hδ hk y
  exact ⟨x,forward_of_min (h.diff x) hx⟩

end TwoBound
end Radial
end KneserPoulsen
