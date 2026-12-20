module

public import KneserPoulsen.RoundChart
public import KneserPoulsen.FrameVariation

/-!
§3.2. The moving frame for the support function

All Lorentz data and derivatives are obtained from the explicit support
geometry. Only the parametrization of the round unit sphere remains.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace Stokes

namespace RoundChart

open StrictSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)} (C : RoundChart n)
    (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

def complexBasis (hu : StrictSupport u) (x : Sphere n) := (hu.basisAt x).complexMatrix

def tangentRows (C : RoundChart n) (hu : StrictSupport u) (y : Fin n → ℝ) :=
  ((hu.basisAt (C.point y)).rows (angularVectors C.point y)).map Complex.ofRealHom

theorem normal_eq :
    (C.induced hu hp hg hn).normal (complexBasis hu) =
      packedNormal u ∘ (Subtype.val ∘ C.point) := by
  funext y
  exact (hu.basisAt (C.point y)).row_normal

theorem lift_eq (s : C(Sphere n, ℝ)) :
    (C.induced hu hp hg hn).lifted (complexBasis hu) s =
      packedLift u (extension u s) ∘ (Subtype.val ∘ C.point) := by
  funext y
  exact (hu.basisAt (C.point y)).lift_vector hu (ne_zero_of_mem_unit_sphere (C.point y)) _

theorem normal_derivative (y : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ ((C.induced hu hp hg hn).normal (complexBasis hu)) y (basisVector j) =
      combination (complexBasis hu (C.point y)) 0 0
        ((C.tangentRows hu y * (hu.basisAt (C.point y)).second.map Complex.ofRealHom) j) := by
  have hx := ne_zero_of_mem_unit_sphere (C.point y)
  rw [C.normal_eq, fderiv_comp y ((hu.packedNormal_smooth hx).differentiableAt (by simp))
    (C.smooth.differentiable (by simp) y), ContinuousLinearMap.comp_apply,
    Function.comp_apply, hu.packedNormal_derivative hx]
  exact (hu.basisAt (C.point y)).normal_row hu (norm_eq_of_mem_sphere (C.point y))
    _ (C.tangent y) j

theorem lift_derivative {s : C(Sphere n, ℝ)} (hs : s ∈ heights u) (y : Fin n → ℝ) :
    ∃ g : Fin n → ℂ, ∀ j : Fin n,
      fderiv ℝ ((C.induced hu hp hg hn).lifted (complexBasis hu) s) y (basisVector j) =
        combination (complexBasis hu (C.point y)) 0 (g j) ((C.tangentRows hu y *
          heightMatrix ((hu.basisAt (C.point y)).jet (extension u s))) j) := by
  have hx := ne_zero_of_mem_unit_sphere (C.point y)
  have he := (hu.basisAt (C.point y)).lift_row hu (norm_eq_of_mem_sphere (C.point y)) _
    (C.tangent y) hs
  choose g hg' using he
  refine ⟨g, fun j => ?_⟩
  rw [C.lift_eq, fderiv_comp y ((hu.packedLift_smooth hx hs).differentiableAt (by simp))
    (C.smooth.differentiable (by simp) y), ContinuousLinearMap.comp_apply,
    Function.comp_apply, hu.packedLift_derivative hx hs]
  exact hg' j

def movingFrame (C : RoundChart n) (hu : StrictSupport u) (hp : ‖p‖ < 1)
    (hg : Separated u p) (hn : 2 ≤ n) : (C.induced hu hp hg hn).MovingFrame where
  A := complexBasis hu
  R := C.tangentRows hu
  metric := fun x => (hu.basisAt x).complex_orthonormal
  volume := fun y _ => (hu.basisAt (C.point y)).complex_volume hu
    (norm_eq_of_mem_sphere (C.point y)) _ (C.tangent y)
  height := fun _ hs => hu.model_jet_height hp hg hn hs
  boundary := C.boundary
  smooth_normal := by
    rw [C.normal_eq]
    exact contDiff_iff_contDiffAt.mpr fun y =>
      (hu.packedNormal_smooth (ne_zero_of_mem_unit_sphere (C.point y))).comp y C.smooth.contDiffAt
  smooth_lift := by
    intro s hs
    rw [C.lift_eq]
    exact contDiff_iff_contDiffAt.mpr fun y =>
      (hu.packedLift_smooth (ne_zero_of_mem_unit_sphere (C.point y)) hs).comp y C.smooth.contDiffAt
  normal_derivative := fun y _ => C.normal_derivative hu hp hg hn y
  lift_derivative := fun _ hs y _ => C.lift_derivative hu hp hg hn hs y

end RoundChart
end Stokes
end KneserPoulsen
