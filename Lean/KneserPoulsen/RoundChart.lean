module

public import KneserPoulsen.FrameDerivatives
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
§3.2. From round coordinates to the induced metric

We isolate the dimension-dependent sphere parametrization. The volume
factor and the orientation of the Lorentz frame have already been computed.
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

def angularVectors (p : (Fin n → ℝ) → Sphere n) (y : Fin n → ℝ) (i : Fin n) :=
  fderiv ℝ (Subtype.val ∘ p) y (basisVector i)

def roundJacobian (p : (Fin n → ℝ) → Sphere n) (y : Fin n → ℝ) :=
  (radialRows (p y).val (angularVectors p y)).det

structure RoundChart (n : ℕ) where
  a : Fin n → ℝ
  b : Fin n → ℝ
  le : a ≤ b
  point : (Fin n → ℝ) → Sphere n
  smooth : ContDiff ℝ ∞ (Subtype.val ∘ point)
  boundary : Boundary point a b
  integral : ∀ F : Sphere n → ℝ, Continuous F →
    (∫ y in Icc a b, roundJacobian point y * F (point y)) = ∫ p, F p ∂area n

namespace RoundChart

variable (C : RoundChart n)

theorem tangent (y : Fin n → ℝ) (i : Fin n) :
    ⟪(C.point y).val, angularVectors C.point y i⟫ = 0 := by
  have hd := (directional (C.smooth.differentiable (by simp) y) (basisVector i)).norm_sq
  have he := hd.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [norm_eq_of_mem_sphere]))
  simp only [zero_smul, add_zero, Function.comp_apply] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

open StrictSupport
variable {u : Space (n+1) → ℝ} {p : Space (n+1)} (hu : StrictSupport u)

theorem integral_volume (hu : StrictSupport u) (F : Sphere n → ℝ) :
    (∫ x, F x ∂dVg u) = ∫ x, volumeFactor u x.val n * F x ∂area n := by
  rw [dVg, integral_withDensity_eq_integral_toReal_smul
    hu.volume_continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere x) _).le,
      smul_eq_mul]

theorem integral_induced (F : Sphere n → ℝ) (hF : Continuous F) (hu : StrictSupport u) :
    (∫ y in Icc C.a C.b, volumeFactor u (C.point y).val n *
      roundJacobian C.point y * F (C.point y)) = ∫ x, F x ∂dVg u := by
  rw [integral_volume hu, ← C.integral (fun x => volumeFactor u x.val n * F x) (hu.volume_continuous.mul hF)]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by dsimp only; ring

variable (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

def induced (C : RoundChart n) (hu : StrictSupport u) (hp : ‖p‖ < 1)
    (hg : Separated u p) (hn : 2 ≤ n) : (hu.model hp hg hn).AngularChart (dVg u) where
  a := C.a
  b := C.b
  le := C.le
  point := C.point
  jacobian := fun y => volumeFactor u (C.point y).val n * roundJacobian C.point y
  orientation := (-1 : ℂ) ^ n
  nonzero := pow_ne_zero _ (by norm_num)
  integral := fun F hF => C.integral_induced F hF hu
  second := fun x => (hu.basisAt x).second
  frame := fun x => (hu.basisAt x).frame_eq hu (norm_eq_of_mem_sphere x)
  weight := fun _ => rfl

end RoundChart
end Stokes
end KneserPoulsen
