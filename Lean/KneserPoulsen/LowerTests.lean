module

public import KneserPoulsen.QuadraticTest
public import KneserPoulsen.ProxScaling

/-!
Lower tests are preserved in the limit of the regularized inverse differential.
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

variable {δ ρ : ℝ} {y z : E} {A B : E →L[ℝ] E}

/-- Limiting second-order data of quadratic tests from below, with fixed value and slope. -/
def LowerTests (H : E → ℝ) (x q : E) (Z : E →L[ℝ] E) : Prop :=
  ∃ T : ℝ → E →L[ℝ] E, Tendsto T (𝓝[>] 0) (𝓝 Z) ∧
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 x, quadraticTest x (H x) q (T σ) z ≤ H z

/-- A common quadratic support and a linear bound on the choice of slopes. -/
def LowerBound (H : E → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ x, ∃ q : E, ‖q‖ ≤ K * ‖x‖ ∧
    ∀ z, H x + ⟪q,z-x⟫ - K * ‖z-x‖^2 / 2 ≤ H z

theorem Proximal.slope_bound (h : Proximal H δ) (y : E) :
    ‖δ⁻¹ • (y - prox H δ y)‖ ≤ 3/δ * ‖prox H δ y‖ := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.1.le),
    div_eq_mul_inv,mul_comm (3:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith [(h.strong y).2.1,norm_sub_le y (prox H δ y)]) (inv_nonneg.mpr h.1.le)

theorem Proximal.lower_bound (h : Proximal H δ) (hs : Function.Surjective (prox H δ)) :
    LowerBound H (3/δ) := by
  refine ⟨div_pos (by norm_num) h.1,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hs x
  refine ⟨_,h.slope_bound y,fun z => ?_⟩
  let x := prox H δ y
  have hm : objective H δ y x + ‖z-x‖^2/4 ≤ objective H δ y z := (h.strong y).2.2 z
  rw [objective,objective] at hm
  change H x + ⟪δ⁻¹ • (y - x),z-x⟫ - 3/δ * ‖z-x‖^2/2 ≤ H z
  rw [real_inner_smul_left,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq]
  have hh := norm_sub_sq_real z x
  rw [real_inner_comm x z] at hh
  have hδ := h.1
  field_simp
  nlinarith [sq_nonneg ‖z-x‖]

variable [FiniteDimensional ℝ E]

theorem tendsto_shift_inverse (hi : ∀ v, A (B v) = v) (hi' : ∀ v, B (A v) = v) :
    ∃ T : ℝ → E →L[ℝ] E, Tendsto T (𝓝[>] 0) (𝓝 B) ∧
      ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ v, A (T σ v) + σ • T σ v = v := by
  let U : (E →L[ℝ] E)ˣ := ⟨A,B,ContinuousLinearMap.ext hi,ContinuousLinearMap.ext hi'⟩
  let f : ℝ → E →L[ℝ] E := fun σ => A + σ • ContinuousLinearMap.id ℝ E
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (U : E →L[ℝ] E)) := by
    have h : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    change Tendsto f _ (𝓝 A)
    simpa only [f,zero_smul,add_zero] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have ht := (NormedRing.inverse_continuousAt U).tendsto.comp hf
  rw [Ring.inverse_unit] at ht
  refine ⟨Ring.inverse ∘ f,ht,?_⟩
  filter_upwards [hf.eventually (Units.isOpen.eventually_mem U.isUnit)] with σ hσ
  exact fun v => DFunLike.congr_fun (Ring.mul_inverse_cancel (f σ) hσ) v

end Radial
end KneserPoulsen
