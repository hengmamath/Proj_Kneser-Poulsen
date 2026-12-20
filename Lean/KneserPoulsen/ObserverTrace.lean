module

public import KneserPoulsen.ObserverCurves

/-!
Cancellation of the first variation in the Laplacian via the signed trace.
-/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}


open scoped RealInnerProductSpace
open Flat Hyperbolic

namespace Observer


variable (H : Parameters n →L[ℝ] Parameters n →L[ℝ] ℝ)
    (v : Space (n+1)) (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)))

theorem velocity_trace :
    (∑ i, H (velocity v (e i)) (velocity v (e i))) =
      (∑ i, H (spatial n (e i)) (spatial n (e i))) + H (dilation n) (dilation n) -
        H (adjusted v) (adjusted v) := by
  simp only [velocity,boosted_trace,diagonal]

theorem adjusted_value (hsym : ∀ x y, H x y = H y x) :
    H (adjusted v) (adjusted v) = H (heightAxis n) (heightAxis n)
      - 2 / κ v * H (heightAxis n) (gap v) + 1 / (κ v)^2 * H (gap v) (gap v) := by
  simp only [adjusted,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
    hsym (gap v) (heightAxis n)]
  ring

def angularSecond (D : Parameters n →L[ℝ] ℝ) (y : Space (n+1)) :=
  -(H (velocity v y) (velocity v y) + D (dilation n))

theorem laplace_identity (D : Parameters n →L[ℝ] ℝ) {R : ℝ}
    (hsym : ∀ x y, H x y = H y x)
    (h : R + H (dilation n) (dilation n) = -((n:ℝ)+1)*D (dilation n)) :
    -(∑ i, angularSecond H v D (e i)) =
      ((∑ i, H (spatial n (e i)) (spatial n (e i))) - H (heightAxis n) (heightAxis n) - R) +
      2 / κ v * H (heightAxis n) (gap v) + 1 / (κ v)^2 * (-H (gap v) (gap v)) := by
  unfold angularSecond
  rw [Finset.sum_neg_distrib,neg_neg,Finset.sum_add_distrib,velocity_trace,adjusted_value H v hsym,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linarith

end Observer
end KneserPoulsen
