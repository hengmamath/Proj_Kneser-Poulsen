module

public import KneserPoulsen.HomogeneousMap

/-!
# Radial extensions of smooth maps of the unit sphere

On each ray we preserve distance from the origin. The determinant of
the extension at a unit vector is its area Jacobian up to orientation.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

namespace Radial

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : E → E} {x : E}

structure Extension (f : E → E) : Prop where
  homogeneous : DegreeOne f
  norm : ∀ x, ‖f x‖ = ‖x‖
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x

theorem Extension.ne (h : Extension f) (hx : x ≠ 0) : f x ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_eq (h.norm _).symm)

theorem Extension.zero (h : Extension f) : f 0 = 0 :=
  norm_eq_zero.mp (by rw [h.norm, norm_zero])

theorem Extension.comp (hg : Extension g) (hf : Extension f) : Extension (g ∘ f) where
  homogeneous := fun t ht x => by simp only [Function.comp_apply, hf.homogeneous t ht, hg.homogeneous t ht]
  norm := fun x => by simp only [Function.comp_apply, hg.norm, hf.norm]
  smooth := fun x hx => (hg.smooth _ (hf.ne hx)).comp x (hf.smooth _ hx)

theorem Extension.diff (h : Extension f) (hx : x ≠ 0) : DifferentiableAt ℝ f x :=
  (h.smooth _ hx).differentiableAt (by simp)

theorem Extension.det_comp (hg : Extension g) (hf : Extension f) (hx : x ≠ 0) :
    (fderiv ℝ (g ∘ f) x).det = (fderiv ℝ g (f x)).det * (fderiv ℝ f x).det := by
  rw [fderiv_comp x (hg.diff (hf.ne hx)) (hf.diff hx), Radial.det_comp]

theorem Extension.differential (h : Extension f) (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ f (t • x) = fderiv ℝ f x :=
  h.homogeneous.differential ht (h.diff hx) (h.diff (smul_ne_zero ht.ne' hx))

def rescale (f : E → E) (x : E) := (‖x‖ / ‖f x‖) • f x

theorem rescale_eq (f : E → E) (x : E) : rescale f x = ‖x‖ • normalize (f x) := by
  rw [rescale, NormedSpace.normalize, smul_smul, div_eq_mul_inv]

theorem ratio_zero (h : DegreeOne f) : DegreeZero (fun x => ‖x‖ / ‖f x‖) := by
  intro t ht x
  dsimp only
  rw [h t ht, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht.ne')]

theorem rescale_degree (h : DegreeOne f) : DegreeOne (rescale f) := by
  intro t ht x
  have he := ratio_zero h t ht x
  dsimp only at he
  rw [rescale, he, h t ht, rescale, smul_comm]

theorem ratio_smooth (hx : x ≠ 0) (h : ContDiffAt ℝ ∞ f x) (hf : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => ‖y‖ / ‖f y‖) x :=
  (contDiffAt_id.norm ℝ hx).div (h.norm ℝ hf) (norm_ne_zero_iff.mpr hf)

theorem rescale_extension (h : DegreeOne f) (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (hf : ∀ x, x ≠ 0 → f x ≠ 0) : Extension (rescale f) where
  homogeneous := rescale_degree h
  norm := by
    intro x
    by_cases hx : x = 0
    · simp [hx, rescale]
    rw [rescale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hf _ hx))]
  smooth := fun x hx => (ratio_smooth hx (hd _ hx) (hf _ hx)).smul (hd _ hx)

theorem det_rescaled [FiniteDimensional ℝ E] (h : DegreeOne f)
    (hx : x ≠ 0) (hd : ContDiffAt ℝ ∞ f x) (hf : f x ≠ 0) :
    (fderiv ℝ (rescale f) x).det =
      (‖x‖ / ‖f x‖)^Module.finrank ℝ E * (fderiv ℝ f x).det :=
  det_rescale h (ratio_zero h) (hd.differentiableAt (by simp))
    ((ratio_smooth hx hd hf).differentiableAt (by simp))
    (div_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hf))

end Radial
end KneserPoulsen
