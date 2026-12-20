module

public import KneserPoulsen.NormalDirection

/-!
§3.4. The Jacobian of the polar direction

The radial column of the differential changes from θ to x − p. The
change of determinant depends only on its component along θ.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {p θ y : E}

section

variable (hu : StrictSupport u)

include hu

theorem contactRay_derivative (p : E) (hθ : ‖θ‖ = 1) :
    HasFDerivAt (contactRay u p)
      (A u θ + ((innerSL ℝ θ).comp (A u θ)).smulRight (gradient u θ - p - θ)) θ := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have hd := (norm_derivative_unit hθ).smul ((hu.diff_gradient hn).hasFDerivAt.sub_const p)
  apply hd.congr_fderiv
  rw [hu.A_inner hθ, hθ, one_smul]
  ext v
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, A_apply, innerSL_apply_apply,
    smul_sub]
  abel

theorem contactRay_det (p : E) (hθ : ‖θ‖ = 1) :
    (fderiv ℝ (contactRay u p) θ).det = (u θ - ⟪p, θ⟫) * (A u θ).det := by
  rw [(hu.contactRay_derivative p hθ).fderiv, det_add_precomp, innerSL_apply_apply,
    real_inner_comm, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq, hθ,
    hu.contact (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm))]
  ring

theorem normalRay_det (p : E) (hθ : ‖θ‖ = 1) :
    (fderiv ℝ (normalRay u p) θ).det =
      κ (timeAxis p) * ((u θ - ⟪p, θ⟫) * (A u θ).det) := by
  rw [normalRay, fderiv_comp θ (boostLinear (timeAxis p)).differentiableAt
    (hu.contactRay_derivative p hθ).differentiableAt, Radial.det_comp,
    (boostLinear (timeAxis p)).fderiv, det_boostLinear, hu.contactRay_det p hθ]

variable (hg : Separated u p)

include hg

theorem polarDirection_det (hθ : ‖θ‖ = 1) :
    (fderiv ℝ (polarDirection u p) θ).det =
      κ (timeAxis p) * (u θ - ⟪p, θ⟫) * (A u θ).det / ‖normalRay u p θ‖ ^ Module.finrank ℝ E := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  rw [polarDirection, det_rescaled (hu.normalRay_homogeneous p) hn (hu.normalRay_smooth _ hn)
    (hu.normalRay_ne hg hn), hu.normalRay_det _ hθ, hθ, div_pow, one_pow]
  ring

theorem polarDirection_det_pos (hθ : ‖θ‖ = 1) :
    0 < (fderiv ℝ (polarDirection u p) θ).det := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  rw [hu.polarDirection_det hg hθ]
  exact div_pos (mul_pos (mul_pos (κ_pos _) (sub_pos.mpr (hg _ hθ))) (hu.det_A_pos hθ))
    (pow_pos (norm_pos_iff.mpr (hu.normalRay_ne hg hn)) _)

end

theorem polarDirection_bijective {u : Flat.Space (n+1) → ℝ} {p : Flat.Space (n+1)}
    (hu : StrictSupport u) (hg : Separated u p) (hn : 0 < n) :
    Function.Bijective (polarDirection u p) := by
  have h := hu.polarDirection_extension hg
  refine ⟨h.injective ?_, h.surjective (h.onto_sphere hn (fun θ =>
    (hu.polarDirection_det_pos hg (norm_eq_of_mem_sphere θ)).ne'))⟩
  intro x y he
  exact Subtype.ext (hu.polarDirection_injective_unit hg (norm_eq_of_mem_sphere x)
    (norm_eq_of_mem_sphere y) (congrArg Subtype.val he))

end StrictSupport
end KneserPoulsen
