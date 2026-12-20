module

public import KneserPoulsen.EdgeEstimate

/-!
# The first variation formula (sphDB) from finite circulation

A proof of the finite rectangle identity alone suffices. The bound at
infinity, absolute integrability, the sign and the extension to the
closure in Section 7.2 are derived independently of the identity.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

namespace SmoothShifts

variable (P : SmoothShifts n) (m : Measure (Sphere n)) [IsFiniteMeasure m]
    {s k : C(Sphere n, ℝ)}

/-- Zero circulation in arbitrary pairs of smooth directions. -/
def ClosedForm : Prop :=
  ∀ s ∈ P.smooth, ∀ k ∈ P.smooth, ∀ w ∈ P.smooth,
    Ray.Circulation (fun r t : ℝ => P.oneForm m (s + r • k + t • w) w)
      (fun r t : ℝ => P.oneForm m (s + r • k + t • w) k)

/-- Formula (sphDB) along a smooth affine line, without admissibility. -/
theorem smoothCost_deriv (h : P.LinearHeights) (hc : P.ClosedForm m)
    (hs : s ∈ P.smooth) (hk : k ∈ P.smooth) (x : ℝ) :
    HasDerivAt (fun r : ℝ => P.smoothCost m (s + r • k))
      (-P.oneForm m (s + x • k) k) x := by
  have hi (r : ℝ) := (P.cost_integrable m h.height (h.line _ hs _ hk r)
    (h.bound _ (h.line _ hs _ hk r))).1
  have hg : Continuous (fun r : ℝ => P.oneForm m (s + r • k + (0 : ℝ) • P.z) k) := by
    simpa only [zero_smul, add_zero] using P.line_continuous m h hs hk k
  simpa only [zero_smul, add_zero, smoothCost, smoothMass, oneForm, density] using (hc _ hs _ hk _ P.z_smooth).ray_deriv hi
    (P.edge_limit m h hs hk k) hg x

theorem firstVariation_of_closed (h : P.LinearHeights) (hc : P.ClosedForm m) :
    P.FirstVariation m := by
  intro s hs w hw t _
  exact P.smoothCost_deriv m h hc hs (P.sub_smooth h hw hs) t

theorem smooth_order_of_closed (h : P.LinearHeights) (hc : P.ClosedForm m)
    (hs : s ∈ P.admissible) (hk : k ∈ P.admissible) (hle : ∀ p, s p ≤ k p) :
    P.smoothCost m k ≤ P.smoothCost m s :=
  P.smooth_order m (P.affine_of_linear h) (P.firstVariation_of_closed m h hc) hs hk hle

def toShiftMass_of_closed (B mass : C(Sphere n, ℝ) → ℝ)
    (h : P.LinearHeights) (hc : P.ClosedForm m)
    (hB : ∀ u ∈ P.smooth, B u = P.smoothCost m u)
    (hm : ∀ u ∈ P.smooth, mass u = P.smoothMass m u)
    (hcB : ContinuousOn (fun u => B (u-P.z)) (closure P.admissible))
    (hcm : ContinuousOn (fun u => mass (u-P.z)) (closure P.admissible)) :
    ShiftMass (closure P.admissible) B mass P.z :=
  P.toShiftMass m B mass h.height (fun _ hs =>
    ⟨P.sub_smooth h hs.1 P.z_smooth, h.bound _ (P.sub_smooth h hs.1 P.z_smooth)⟩)
    (P.affine_of_linear h) (P.firstVariation_of_closed m h hc) hB hm hcB hcm

end SmoothShifts
end KneserPoulsen
