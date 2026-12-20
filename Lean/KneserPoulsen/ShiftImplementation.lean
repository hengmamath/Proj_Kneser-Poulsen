module

public import KneserPoulsen.CostOrder

/-!
# Constructing the shift input to the threshold proof

The assumptions concern smooth geometry, the smooth first variation,
and continuous extensions after one fixed backward translation. All
comparisons and the nonsmooth shift derivative are consequences.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

open MeasureTheory

variable (P : SmoothShifts n) (m : Measure (Sphere n)) [IsFiniteMeasure m]
    (B mass : C(Sphere n, ℝ) → ℝ)

/-- On the right ray from s-z, the translated smooth formula continues
to hold as long as the starting point s is admissible. -/
theorem smooth_drop_backward (hz : ∀ p, (P.jet P.z p).1 0 = P.z p)
    (hneg : ∀ s ∈ P.admissible, s - P.z ∈ P.smooth ∧ P.bounded (s-P.z))
    (hB : ∀ s ∈ P.smooth, B s = P.smoothCost m s)
    (hm : ∀ s ∈ P.smooth, mass s = P.smoothMass m s)
    (s : C(Sphere n, ℝ)) (hs : s ∈ P.admissible) (a : ℝ) (ha : 0 ≤ a) :
    B (s-P.z) - B (s + a • P.z - P.z) =
      ∫ r in (0 : ℝ)..a, mass (s + r • P.z - P.z) := by
  obtain ⟨h₁, h₂⟩ := hneg s hs
  have hi := (P.cost_integrable m hz h₁ h₂).1
  have he (r : ℝ) : s + r • P.z - P.z = s - P.z + r • P.z := by abel
  simp_rw [he]
  rw [hB _ h₁, hB _ (P.translate _ h₁ _ ha)]
  refine (rayCost_drop (P.smoothMass m) P.z (s-P.z) hi ha).trans ?_
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ha] at hr
  exact (hm _ (P.translate _ h₁ _ hr.1)).symm

def toShiftMass (hz : ∀ p, (P.jet P.z p).1 0 = P.z p)
    (hneg : ∀ s ∈ P.admissible, s - P.z ∈ P.smooth ∧ P.bounded (s-P.z))
    (ha : P.AffineJets) (hv : P.FirstVariation m)
    (hB : ∀ s ∈ P.smooth, B s = P.smoothCost m s)
    (hm : ∀ s ∈ P.smooth, mass s = P.smoothMass m s)
    (hcB : ContinuousOn (fun s => B (s-P.z)) (closure P.admissible))
    (hcm : ContinuousOn (fun s => mass (s-P.z)) (closure P.admissible)) :
    ShiftMass (closure P.admissible) B mass P.z where
  toShiftDensity := P.toShiftDensity m mass (P.continuous_of_backward hcm) (fun _ hs => hm _ hs.1)
  shift := fun _ hs _ hr => P.shift_closure hs hr
  order := by
    intro s hs w hw hle
    refine order_of_closure (P.continuous_of_backward hcB) ?_ P.positive
      (fun _ hu _ hr => P.shift_closure hu hr) hs hw hle
    intro u hu v hv' huv
    rw [hB _ hu.1, hB _ hv'.1]
    exact P.smooth_order m ha hv hu hv' huv
  derivative := fun _ hs => derivative_of_closure (fun _ hu _ hr => P.shift_closure hu hr)
    hcm hcB (P.smooth_drop_backward m B mass hz hneg hB hm) hs
  tail := by
    intro t ht
    rw [hB _ (P.translate _ P.z_smooth t ht)]
    change rayCost (P.smoothMass m) P.z (P.z + t • P.z) = _
    rw [rayCost_shift]
    exact setIntegral_congr_fun measurableSet_Ioi
      fun r hr => (hm _ (P.translate _ P.z_smooth r (ht.trans (le_of_lt hr)))).symm

end SmoothShifts
end KneserPoulsen
