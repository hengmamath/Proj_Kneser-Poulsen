module

public import KneserPoulsen.MovingFrame

/-!
# Construction of the rectangles and the first variation from frame data

All three coordinate directions of the rectangle are differentiated
here. The last n directions use the two geometric derivative identities
for a single smooth height and the normal.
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

namespace MovingFrame

variable (E : D.MovingFrame) {s k w : C(Sphere n, ℝ)}

theorem angular_rows (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) (r u t : ℝ) {y : Fin n → ℝ} (hy : y ∈ Icc D.a D.b) :
    ∃ g : Fin n → ℂ, ∀ j : Fin n,
      fderiv ℝ (E.zeta s k w) (corner r u t y) (basisVector j.succ.succ.succ) =
      combination (E.A (D.point y)) 0 (g j) ((E.R y *
        tangentPencil (D.second (D.point y)) (P.jet (s + r • k + u • w) (D.point y)) t) j) := by
  have hi := h.line _ (h.line _ hs _ hk r) _ hw u
  obtain ⟨g,hg⟩ := E.lift_derivative _ hi _ hy
  refine ⟨g, fun j => ?_⟩
  have hz := E.line h hs hk hw
  unfold zeta at hz ⊢
  rw [angular_deriv hz r u t y ((E.smooth_lift _ hi).differentiable (by simp) y)
    (E.smooth_normal.differentiable (by simp) y) (E.lifted_rectangle h hs hk hw r u),
    hg j, E.normal_derivative _ hy j, pencil_row]

theorem frame_rows (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) (r u t : ℝ) {y : Fin n → ℝ} (hy : y ∈ Icc D.a D.b)
    {v : C(Sphere n, ℝ)} (hv : v ∈ P.smooth)
    {Y : Matrix (Fin (n+2)) (Fin (n+2)) ℂ} (h₀ : Y 0 = D.lifted E.A v y)
    (h₁ : Y (0 : Fin (n+1)).succ = Complex.I • D.normal E.A y)
    (h₂ : ∀ j : Fin n, Y j.succ.succ =
      fderiv ℝ (E.zeta s k w) (corner r u t y) (basisVector j.succ.succ.succ)) :
    FrameRows Y (tangentPencil (D.second (D.point y)) (P.jet (s + r • k + u • w) (D.point y)) t)
      (v (D.point y)) (D.orientation * D.jacobian y) := by
  obtain ⟨g,hg⟩ := E.angular_rows h hs hk hw r u t hy
  refine ⟨E.A (D.point y), E.R y,
    fun j => ((P.jet v (D.point y)).1 j.succ : ℂ), g, E.volume _ hy, ?_, h₁,
    fun j => (h₂ j).trans (hg j)⟩
  rw [h₀, lifted, liftVector, E.height _ hv]

theorem rectangles (h : P.LinearHeights) (E : D.MovingFrame) : D.Rectangles := by
  intro s hs k hk w hw
  have hz := E.line h hs hk hw
  refine ⟨E.zeta s k w, hz, E.matching h hs hk hw, fun r u => ⟨?_, ?_⟩⟩
  · intro y hy
    refine ⟨fun t => E.length h hs hk hw r u t y, fun t => ?_⟩
    obtain ⟨h₀,h₁,h₂⟩ := rows_zero (show NormalLine (rectangle _ _ _ _) from hz) r u t y
    exact E.frame_rows h hs hk hw r u t hy hw h₀ h₁ h₂
  · intro y hy
    refine ⟨fun t => E.length h hs hk hw r u t y, fun t => ?_⟩
    obtain ⟨h₀,h₁,h₂⟩ := rows_one (show NormalLine (rectangle _ _ _ _) from hz) r u t y
    exact E.frame_rows h hs hk hw r u t hy hk h₀ h₁ h₂

theorem variation [IsFiniteMeasure m] (h : P.LinearHeights) (E : D.MovingFrame)
    (hs : s ∈ P.smooth) (hk : k ∈ P.smooth) (r : ℝ) :
    HasDerivAt (fun u : ℝ => P.smoothCost m (s + u • k)) (-P.oneForm m (s + r • k) k) r :=
  P.smoothCost_deriv m h (D.closed h (rectangles h E)) hs hk r

end MovingFrame
end SmoothShifts.AngularChart
end KneserPoulsen
