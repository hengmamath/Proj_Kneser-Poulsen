module

public import KneserPoulsen.MixedEquality

/-!
# Lemma 3.1 in a moving frame

At smooth heights the derivative is the actual Fréchet derivative in
the height jet, with the frame held fixed at the point of evaluation.
The statement applies to arbitrary smooth directions.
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
    {s k w : C(Sphere n, ℝ)}

theorem self_adjoint_of_closed (h : P.LinearHeights) (hc : P.ClosedForm m)
    (hs : s ∈ P.smooth) (hk : k ∈ P.smooth) (hw : w ∈ P.smooth) :
    P.mixed m s k w = P.mixed m s w k := by
  have hf (r : ℝ) := P.line_continuous m h (h.line _ hs _ hk r) hw w
  have hg (t : ℝ) : Continuous (fun r : ℝ => P.oneForm m (s+r • k+t • w) k) := by
    simp_rw [add_right_comm s _ (t • w)]
    exact P.line_continuous m h (h.line _ hs _ hw t) hk k
  have hr (r t : ℝ) :
      HasDerivAt (fun x : ℝ => P.oneForm m (s+x • k+t • w) w) (P.mixed m (s+r • k+t • w) k w) r := by
    simp_rw [add_right_comm s _ (t • w)]
    exact (P.oneForm_deriv m h (h.line _ hs _ hw t) hk w r).2
  have ht (r t : ℝ) := (P.oneForm_deriv m h (h.line _ hs _ hk r) hw k t).2
  have he := (hc _ hs _ hk _ hw).mixed_eq
    (H := fun r t => P.mixed m (s+r • k+t • w) k w)
    (J := fun r t => P.mixed m (s+r • k+t • w) w k)
    hf hg (P.continuous_mixed m h hs hk hw hk w) (P.continuous_mixed m h hs hk hw hw k)
    hr ht 0 0
  simpa only [zero_smul, add_zero] using he

end SmoothShifts

theorem lemma_3_1 {P : SmoothShifts n} {m : Measure (Sphere n)} [IsFiniteMeasure m]
    {D : P.AngularChart m} (h : P.LinearHeights) (E : D.MovingFrame)
    {s k₁ k₂ : C(Sphere n, ℝ)} (hs : s ∈ P.smooth)
    (hk₁ : k₁ ∈ P.smooth) (hk₂ : k₂ ∈ P.smooth) :
    (∫ p, k₁ p * P.linearization s k₂ p ∂m) = ∫ p, k₂ p * P.linearization s k₁ p ∂m :=
  P.self_adjoint_of_closed m h (D.closed h (E.rectangles h)) hs hk₂ hk₁

end KneserPoulsen
