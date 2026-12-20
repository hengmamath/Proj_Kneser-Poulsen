module

public import KneserPoulsen.HomogeneousHeight

/-!
First derivatives of the homogeneous extension of a spherical restriction.
The radial correction enters both the gradient and the spherical Hessian.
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

def restrictOne (H : E → ℝ) (x : E) : ℝ := ‖x‖ * H (normalize x)

theorem smooth_normalize {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem diff_normalize (hx : x ≠ 0) (v : E) :
    fderiv ℝ NormedSpace.normalize x v = ‖x‖⁻¹ • (v - ⟪normalize x, v⟫ • normalize x) := by
  have hn := norm_ne_zero_iff.mpr hx
  have hd := (norm_derivative hx).smul
    ((smooth_normalize hx).differentiableAt (by simp)).hasFDerivAt
  have he : (fun z : E => ‖z‖ • normalize z) = id := funext norm_smul_normalize
  change HasFDerivAt (fun z : E => ‖z‖ • normalize z) _ x at hd
  rw [he] at hd
  have h := DFunLike.congr_fun (hd.unique (hasFDerivAt_id x)) v
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at h
  rw [eq_inv_smul_iff₀ hn]
  exact eq_sub_of_add_eq h

theorem diff_normalize_tangent (hh : ‖θ‖ = 1) {v : E} (hv : ⟪θ,v⟫ = 0) :
    fderiv ℝ NormedSpace.normalize θ v = v := by
  rw [diff_normalize (norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)), hh,
    normalize_eq_self_of_norm_eq_one hh,hv,zero_smul,sub_zero,inv_one,one_smul]

variable [FiniteDimensional ℝ E]

theorem gradient_restrictOne (hx : x ≠ 0) (hd : DifferentiableAt ℝ H (normalize x)) :
    gradient (restrictOne H) x = gradient H (normalize x) +
      (H (normalize x) - ⟪gradient H (normalize x), normalize x⟫) • normalize x := by
  have hn := norm_ne_zero_iff.mpr hx
  have hg := (norm_derivative hx).mul
    (hd.hasFDerivAt.comp x ((smooth_normalize hx).differentiableAt (by simp)).hasFDerivAt)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, show restrictOne H = (fun y : E => ‖y‖) * (H ∘ NormedSpace.normalize) from rfl, hg.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, smul_eq_mul, innerSL_apply_apply, diff_normalize hx, map_smul, map_sub, inner_gradient_left,
    inner_add_left, real_inner_smul_left]
  field_simp
  ring

end Radial
end KneserPoulsen
