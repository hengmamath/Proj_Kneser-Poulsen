module

public import KneserPoulsen.ClosureOrder

/-!
# Smooth first variation gives the order needed in Section 7.2

The derivative is evaluated on the difference of two smooth heights.
A convex combination of their jets stays admissible by Lemma 4.1.
The sign is integrated over positions and then along the segment.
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

variable (P : SmoothShifts n) (m : Measure (Sphere n))

/-- Compatibility of a smooth height model with affine interpolation. -/
def AffineJets : Prop :=
  ∀ s ∈ P.smooth, ∀ w ∈ P.smooth, ∀ t ∈ Icc (0 : ℝ) 1,
    s + t • (w-s) ∈ P.smooth ∧ ∀ p,
      P.jet (s + t • (w-s)) p = (1-t) • P.jet s p + t • P.jet w p

/-- The smooth first variation in (sphDB), restricted to the directions
used for order. This is independent of the shift derivative. -/
def FirstVariation : Prop :=
  ∀ s ∈ P.smooth, ∀ w ∈ P.smooth, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun r : ℝ => P.smoothCost m (s + r • (w-s)))
      (-(∫ p, (w p - s p) *
        jetDensity (P.frame p) (P.γ p) (P.jet (s + t • (w-s)) p) ∂m)) t

theorem segment_admissible (h : P.AffineJets) {s w : C(Sphere n, ℝ)}
    (hs : s ∈ P.admissible) (hw : w ∈ P.admissible) (ht : t ∈ Icc (0 : ℝ) 1) :
    s + t • (w-s) ∈ P.admissible := by
  obtain ⟨hv, he⟩ := h _ hs.1 _ hw.1 t ht
  refine ⟨hv, fun p => ?_⟩
  rw [he]
  exact convex_admissibleJets P.dimension (P.factor p) le_rfl (hs.2 p) (hw.2 p)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem smooth_order (ha : P.AffineJets) (h : P.FirstVariation m)
    {s w : C(Sphere n, ℝ)} (hs : s ∈ P.admissible) (hw : w ∈ P.admissible)
    (hle : ∀ p, s p ≤ w p) : P.smoothCost m w ≤ P.smoothCost m s := by
  have hd := h _ hs.1 _ hw.1
  have hA : AntitoneOn (fun t : ℝ => P.smoothCost m (s + t • (w-s))) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    apply neg_nonpos.mpr
    apply integral_nonneg
    intro p
    have hp := (P.segment_admissible ha hs hw (interior_subset ht)).2 p
    exact mul_nonneg (sub_nonneg.mpr (hle p))
      (jetDensity_bounds P.dimension (P.factor p) le_rfl hp).1
  simpa only [one_smul, zero_smul, add_sub_cancel, add_zero] using
    hA (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

theorem continuous_of_backward {f : C(Sphere n, ℝ) → ℝ}
    (hc : ContinuousOn (fun s => f (s-P.z)) (closure P.admissible)) :
    ContinuousOn f (closure P.admissible) := by
  have hm : MapsTo (fun s => s + P.z) (closure P.admissible) (closure P.admissible) :=
    fun _ hs => by simpa using P.shift_closure hs zero_le_one
  exact (hc.comp (continuous_id.add continuous_const).continuousOn hm).congr
    (fun x _ => by simp)

end SmoothShifts
end KneserPoulsen
