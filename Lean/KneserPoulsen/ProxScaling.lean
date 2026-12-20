module

public import KneserPoulsen.ProxDerivative
public import KneserPoulsen.HomogeneousMap

/-!
The homogeneous proximal map is constant on a fiber only in singular directions.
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

theorem objective_scale (hh : ∀ ρ : ℝ, 0 < ρ → ∀ x, H (ρ • x) = ρ^2 * H x)
    (hρ : 0 < ρ) (y x : E) :
    objective H δ (ρ • y) (ρ • x) = ρ^2 * objective H δ y x := by
  rw [objective,objective,norm_smul,Real.norm_of_nonneg hρ.le,hh ρ hρ,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem Proximal.homogeneous (h : Proximal H δ)
    (hh : ∀ ρ : ℝ, 0 < ρ → ∀ x, H (ρ • x) = ρ^2 * H x) :
    DegreeOne (prox H δ) := by
  intro ρ hρ y
  let z := ρ⁻¹ • prox H δ (ρ • y)
  have hz : ρ • z = prox H δ (ρ • y) := smul_inv_smul₀ hρ.ne' _
  have he := (h.strong (ρ • y)).2.2 (ρ • prox H δ y)
  rw [← hz, objective_scale hh hρ,objective_scale hh hρ] at he
  have hm := mul_le_mul_of_nonneg_left ((h.strong y).2.2 z) (sq_nonneg ρ)
  have hs := mul_le_mul_of_nonneg_left (sq_nonneg ‖z-prox H δ y‖) (sq_nonneg ρ)
  rw [← hz,eq_comm,← sub_eq_zero,← norm_eq_zero]
  nlinarith [norm_nonneg (ρ • prox H δ y - ρ • z)]

theorem Proximal.monotonicity (h : Proximal H δ) (y z : E) :
    0 ≤ ⟪prox H δ y - prox H δ z, y - z⟫ := by
  have h₁ := h.chart.subgradient y z
  have h₂ := h.chart.subgradient z y
  rw [← neg_sub y z,inner_neg_right] at h₁
  change 0 ≤ ⟪h.chart.P y - h.chart.P z, y - z⟫
  rw [inner_sub_left]
  linarith

theorem Proximal.unique_of_surjective (h : Proximal H δ) (ha : HasFDerivAt (prox H δ) A y)
    (hs : Function.Surjective A) (he : prox H δ z = prox H δ y) : z = y := by
  have hm : IsLocalMin (fun v => ⟪prox H δ v - prox H δ z, v-z⟫) y := by
    refine Eventually.of_forall fun v => ?_
    simpa only [he,sub_self,inner_zero_left] using h.monotonicity v z
  have hd := hm.hasFDerivAt_eq_zero ((ha.sub_const _).inner ℝ
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const _))
  obtain ⟨v,hv⟩ := hs (y-z)
  have ht := DFunLike.congr_fun hd v
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,
    he,sub_self,inner_zero_left,zero_add,hv] at ht
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp ht)).symm

end Radial
end KneserPoulsen
