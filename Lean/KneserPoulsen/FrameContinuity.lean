module

public import KneserPoulsen.FrameSpace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
§3.2. Continuous data on the space of all pointwise frames

Every derivative in the formulas is evaluated on the sphere. The square
root is taken only on the positive cone.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace FrameSpace

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {F : Space (n+1) → ℝ}

theorem continuous_gradient (hf : SmoothOne F) :
    Continuous (fun a : FrameSpace u => gradient F a.x.val) := by
  apply Continuous.comp _ continuous_x (g := fun x : Sphere n => gradient F x.val)
  exact continuous_iff_continuousAt.mpr fun x =>
    (hf.smooth_gradient (ne_zero_of_mem_unit_sphere x)).continuousAt.comp
      continuous_subtypeVal.continuousAt

theorem continuous_hessian (hf : SmoothOne F) :
    Continuous (fun a : FrameSpace u => fderiv ℝ (gradient F) a.x.val) := by
  apply Continuous.comp _ continuous_x
    (g := fun x : Sphere n => fderiv ℝ (gradient F) x.val)
  exact continuous_iff_continuousAt.mpr fun x =>
    ((hf.smooth_gradient (ne_zero_of_mem_unit_sphere x)).fderiv_right (m := 1)
      (by simp)).continuousAt.comp continuous_subtypeVal.continuousAt

variable (hu : StrictSupport u)
include hu

theorem continuous_q (i : Fin (n+1)) : Continuous (fun a : FrameSpace u => a.D.q i) :=
  boost_continuous (hu.normal_continuous.comp continuous_x) (continuous_basis i)

theorem continuous_first (hf : SmoothOne F) :
    Continuous (fun a : FrameSpace u => a.D.first F) := by
  have hi (i : Fin (n+1)) : Continuous (fun a : FrameSpace u => a.D.first F i) := by
    simp only [Frame.first, OrthonormalBasis.repr_apply_apply]
    exact (continuous_basis i).inner (boost_continuous (hu.normal_continuous.comp continuous_x)
      (continuous_gradient hf))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp (continuous_pi hi)

theorem continuous_liftTime (hf : SmoothOne F) :
    Continuous (fun a : FrameSpace u => liftTime u F a.x.val) := by
  simp_rw [show ∀ a : FrameSpace u, liftTime u F a.x.val =
      κ (N u a.x.val) * ⟪N u a.x.val, gradient F a.x.val⟫ from fun a =>
    hu.liftTime_eq (ne_zero_of_mem_unit_sphere a.x) _]
  exact (continuous_κ.comp (hu.normal_continuous.comp continuous_x)).mul
    ((hu.normal_continuous.comp continuous_x).inner (continuous_gradient hf))

theorem continuous_second : Continuous (fun a : FrameSpace u => a.D.second) := by
  apply continuous_matrix
  intro i j
  simp only [Frame.second, of_apply, show ∀ a : FrameSpace u,
    II u a.x.val (a.D.v i) (a.D.v j) = _ from fun a =>
      a.D.II_pair hu (ne_zero_of_mem_unit_sphere a.x) i j]
  exact ((hu.radius_continuous.comp continuous_x).div (hu.depth_continuous.comp continuous_x)
    (fun a => (hu.sqrtR_pos (ne_zero_of_mem_unit_sphere a.x)).ne')).mul
    (((continuous_hessian hu.smoothOne).clm_apply (continuous_q hu i.succ)).inner
      (continuous_q hu j.succ))

theorem continuous_heightForm (hf : SmoothOne F) :
    Continuous (fun a : FrameSpace u => a.D.heightForm F) := by
  apply continuous_matrix
  intro i j
  simp only [Frame.heightForm, of_apply, show ∀ a : FrameSpace u,
    W u F a.x.val (a.D.v i) (a.D.v j) = _ from fun a =>
      a.D.W_pair hu (ne_zero_of_mem_unit_sphere a.x) hf i j]
  exact (hu.radius_continuous.comp continuous_x).mul
    ((((continuous_hessian hf).clm_apply (continuous_q hu i.succ)).inner
      (continuous_q hu j.succ)).add ((continuous_liftTime hu hf).mul
        (((continuous_hessian hu.smoothOne).clm_apply (continuous_q hu i.succ)).inner
          (continuous_q hu j.succ))))

theorem continuous_jet (hf : SmoothOne F) :
    Continuous (fun a : FrameSpace u => a.D.jet F) := by
  have h₁ := continuous_first hu hf
  have hh := continuous_heightForm hu hf
  have hc : Continuous (fun a : FrameSpace u => Frame.symmetrize (a.D.heightForm F)) :=
    ((continuous_const (y := (2 : ℝ)⁻¹)).smul (hh.add hh.matrix_transpose)).subtype_mk _
  exact h₁.prodMk (hc.sub (((PiLp.continuous_apply _ _ 0).comp h₁).smul continuous_const))

theorem continuous_frame : Continuous (fun a : FrameSpace u => a.D.frame) := by
  have hc : Continuous (fun a : FrameSpace u => CFC.sqrt a.D.second) :=
    CFC.continuousOn_sqrt.comp_continuous (continuous_second hu) fun a =>
      (a.D.second_pos hu (norm_eq_of_mem_sphere a.x)).posSemidef.nonneg
  rw [continuous_iff_continuousAt]
  intro a
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_nonsing_inv_iff.mp (a.D.frame_unit hu (norm_eq_of_mem_sphere a.x)))).ne_zero
  have hi : ContinuousAt Ring.inverse (CFC.sqrt a.D.second).det := by
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv _ hi).comp
    (f := fun a : FrameSpace u => CFC.sqrt a.D.second) (hc.continuousAt (x := a))

end FrameSpace
end StrictSupport
end KneserPoulsen
