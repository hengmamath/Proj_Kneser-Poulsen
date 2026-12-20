module

public import KneserPoulsen.OrthonormalFrame

/-!
# Geometry required of the moving Lorentz frame

Only the normal and lifted vectors have to be smooth. The choice of
a tangent frame is pointwise. Its variation is absorbed by taking the
derivatives of the ambient lifts.
-/

@[expose] public section
noncomputable section
open Set Filter Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace SmoothShifts.AngularChart

open Stokes

variable {P : SmoothShifts n} {m : Measure (Sphere n)} {D : P.AngularChart m}

def lifted (D : P.AngularChart m)
    (A : Sphere n → Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (s : C(Sphere n, ℝ)) (y : Fin n → ℝ) :=
  liftVector (A (D.point y)) (P.jet s (D.point y)).1

def normal (D : P.AngularChart m)
    (A : Sphere n → Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (y : Fin n → ℝ) := A (D.point y) (0 : Fin (n+1)).succ

structure MovingFrame (D : P.AngularChart m) where
  A : Sphere n → Matrix (Fin (n+2)) (Fin (n+2)) ℂ
  R : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ
  metric : ∀ p, Stokes.Orthonormal (A p)
  volume : ∀ y ∈ Icc D.a D.b, (R y).det * (A (D.point y)).det = D.orientation * D.jacobian y
  height : ∀ s ∈ P.smooth, ∀ p, (P.jet s p).1 0 = s p
  boundary : Boundary D.point D.a D.b
  smooth_normal : ContDiff ℝ ∞ (D.normal A)
  smooth_lift : ∀ s ∈ P.smooth, ContDiff ℝ ∞ (D.lifted A s)
  normal_derivative : ∀ y ∈ Icc D.a D.b, ∀ j : Fin n,
    fderiv ℝ (D.normal A) y (basisVector j) =
      combination (A (D.point y)) 0 0 ((R y * (D.second (D.point y)).map Complex.ofRealHom) j)
  lift_derivative : ∀ s ∈ P.smooth, ∀ y ∈ Icc D.a D.b, ∃ g : Fin n → ℂ, ∀ j : Fin n,
    fderiv ℝ (D.lifted A s) y (basisVector j) =
      combination (A (D.point y)) 0 (g j) ((R y * heightMatrix (P.jet s (D.point y))) j)

namespace MovingFrame

variable (E : D.MovingFrame) {s k w : C(Sphere n, ℝ)}

def zeta (s k w : C(Sphere n, ℝ)) :=
  rectangle (D.lifted E.A s) (D.lifted E.A k) (D.lifted E.A w) (D.normal E.A)

theorem lifted_line (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (r : ℝ) (y : Fin n → ℝ) :
    D.lifted E.A (s + r • k) y = D.lifted E.A s y + r • D.lifted E.A k y := by
  simp only [lifted, h.jet_line _ hs _ hk, Prod.fst_add, Prod.smul_fst, liftVector_line]

theorem lifted_rectangle (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) (r u : ℝ) (y : Fin n → ℝ) :
    D.lifted E.A s y + r • D.lifted E.A k y + u • D.lifted E.A w y =
      D.lifted E.A (s + r • k + u • w) y := by
  rw [E.lifted_line h (h.line _ hs _ hk _) hw, E.lifted_line h hs hk]

theorem length (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) (r u t : ℝ) (y : Fin n → ℝ) :
    1 + lorentzSquare (E.zeta s k w (corner r u t y)) =
      (jetLength (P.jet (s+r • k+u • w) (D.point y)).1 : ℂ)^2 + (t:ℂ)^2 := by
  rw [zeta, rectangle_apply, E.lifted_rectangle h hs hk hw]
  exact (E.metric _).length _ t

theorem line (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) : NormalLine (E.zeta s k w) := by
  apply rectangle_line (E.smooth_lift _ hs) (E.smooth_lift _ hk) (E.smooth_lift _ hw) E.smooth_normal
  intro r u t y
  change _ ≤ ‖1+lorentzSquare (E.zeta s k w (corner r u t y))‖
  rw [E.length h hs hk hw]
  exact length_lower _ _

theorem matching (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) : Matching (pull (E.zeta s k w)) D.a D.b := by
  apply matching_of_boundary ((E.line h hs hk hw).smooth.differentiable (by simp)) E.boundary
  intro r u t y z he
  simp only [zeta, rectangle_apply, lifted, normal, he]

end MovingFrame
end SmoothShifts.AngularChart
end KneserPoulsen
