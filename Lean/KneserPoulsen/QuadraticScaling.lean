module

public import KneserPoulsen.RestrictionHessian

/-!
Rescaling an ambient function with the quadratic weight preserves its Hessian.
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

def scaleTwo (ρ : ℝ) (H : E → ℝ) (x : E) : ℝ := (ρ^2)⁻¹ * H (ρ • x)

variable {ρ : ℝ}

theorem smooth_scaleTwo (hd : ContDiffAt ℝ ∞ H (ρ • x)) :
    ContDiffAt ℝ ∞ (scaleTwo ρ H) x :=
  contDiffAt_const.mul (hd.comp x (contDiffAt_const.smul contDiffAt_id))

variable [FiniteDimensional ℝ E]

theorem gradient_scaleTwo (hρ : 0 < ρ) (hd : DifferentiableAt ℝ H (ρ • x)) :
    gradient (scaleTwo ρ H) x = ρ⁻¹ • gradient H (ρ • x) := by
  have hh := (hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ρ)).const_mul (ρ^2)⁻¹
  change HasFDerivAt (scaleTwo ρ H) _ x at hh
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,hh.fderiv,real_inner_smul_left,inner_gradient_left]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul]
  field_simp

theorem hessian_scaleTwo (hρ : 0 < ρ) (hd : ContDiffAt ℝ ∞ H (ρ • x)) :
    fderiv ℝ (gradient (scaleTwo ρ H)) x = fderiv ℝ (gradient H) (ρ • x) := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul ρ
  have hg := ((smooth_gradient_at hd).differentiableAt (by simp)).hasFDerivAt
  have h := (hg.comp x ht).const_smul ρ⁻¹
  have he : gradient (scaleTwo ρ H) =ᶠ[𝓝 x] fun y => ρ⁻¹ • gradient H (ρ • y) := by
    filter_upwards [ht.continuousAt.tendsto.eventually
      ((hd.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))]
      with y hy using gradient_scaleTwo hρ (hy.differentiableAt (by simp))
  rw [he.fderiv_eq]
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun h.fderiv v
  simp only [Function.comp_def, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, inv_smul_smul₀ hρ.ne'] at hv
  exact hv

end Radial
end KneserPoulsen
