module

public import KneserPoulsen.RadialRestriction

/-!
Tangential second derivatives of a homogeneous restriction.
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

variable [FiniteDimensional ℝ E]

theorem smooth_gradient_at (h : ContDiffAt ℝ ∞ H x) : ContDiffAt ℝ ∞ (gradient H) x := by
  let T : StrongDual ℝ E ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv
  exact T.contDiff.contDiffAt.comp x (h.fderiv_right (by simp))

theorem hessian_restrictOne (hh : ‖θ‖ = 1) (hd : ContDiffAt ℝ ∞ H θ)
    {v w : E} (hv : ⟪θ,v⟫ = 0) (hw : ⟪θ,w⟫ = 0) :
    ⟪fderiv ℝ (gradient (restrictOne H)) θ v, w⟫ = ⟪fderiv ℝ (gradient H) θ v,w⟫ +
      (H θ - ⟪gradient H θ,θ⟫) * ⟪v,w⟫ := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have he := normalize_eq_self_of_norm_eq_one hh
  have hs := smooth_normalize hn
  have ht : Tendsto NormedSpace.normalize (𝓝 θ) (𝓝 θ) := by
    simpa only [he] using hs.continuousAt.tendsto
  have hd' : ContDiffAt ℝ ∞ H (normalize θ) := he.symm ▸ hd
  have hg := smooth_gradient_at hd'
  let c := fun y => H y - ⟪gradient H y,y⟫
  have hc : ContDiffAt ℝ ∞ c (normalize θ) :=
    hd'.sub (hg.inner ℝ contDiffAt_id)
  have heq : gradient (restrictOne H) =ᶠ[𝓝 θ]
      ((gradient H ∘ NormedSpace.normalize) + (c ∘ NormedSpace.normalize) • NormedSpace.normalize) := by
    filter_upwards [eventually_ne_nhds hn,ht.eventually ((hd.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))]
      with x hx h using gradient_restrictOne hx (h.differentiableAt (by simp))
  have h₁ := (hs.differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((hg.differentiableAt (by simp)).hasFDerivAt.comp θ h₁).add
    (((hc.differentiableAt (by simp)).hasFDerivAt.comp θ h₁).smul h₁)
  rw [heq.fderiv_eq,h₂.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, diff_normalize_tangent hh hv, he, inner_add_left,
    real_inner_smul_left, hw, mul_zero, add_zero, c]

end Radial
end KneserPoulsen
