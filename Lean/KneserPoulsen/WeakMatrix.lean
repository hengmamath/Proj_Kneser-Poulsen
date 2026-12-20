module

public import KneserPoulsen.WeakInterpolation

/-!
Weak continuity of every determinant of a fixed affine matrix expression in the derivative.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Matrix Polynomial
open scoped Topology ContDiff

namespace KneserPoulsen

namespace WeakJacobian

open scoped NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : ℝ≥0} {f g : E → E}

variable [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem stable_matrix_unit (K : ℝ≥0) (b : Module.Basis ι ℝ E) (M : Matrix ι ι ℝ) :
    Stable m K (fun A => (1 + M * LinearMap.toMatrix b b A.toLinearMap).det) := by
  let T := (Matrix.toLin b b M).toContinuousLinearMap
  have he (A : E →L[ℝ] E) : (ContinuousLinearMap.id ℝ E + T.comp A).det =
      (1 + M * LinearMap.toMatrix b b A.toLinearMap).det := by
    change LinearMap.det (LinearMap.id + (Matrix.toLin b b M).comp A.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b, _root_.map_add, LinearMap.toMatrix_id,
      LinearMap.toMatrix_comp b b b,LinearMap.toMatrix_toLin]
  simpa only [he] using stable_unit m K T

theorem stable_matrix_add (K : ℝ≥0) (b : Module.Basis ι ℝ E)
    (M : Matrix κ κ ℝ) (V : Matrix κ ι ℝ) (W : Matrix ι κ ℝ) (hM : IsUnit M.det) :
    Stable m K (fun A => (M + V * LinearMap.toMatrix b b A.toLinearMap * W).det) := by
  have he (A : E →L[ℝ] E) :
      (M + V * LinearMap.toMatrix b b A.toLinearMap * W).det =
        M.det * (1 + (W * M⁻¹ * V) * LinearMap.toMatrix b b A.toLinearMap).det := by
    rw [Matrix.det_add_mul _ _ hM,Matrix.mul_assoc (W * M⁻¹)]
  simp_rw [he]
  exact (stable_matrix_unit m K b _).smul _

theorem shift_det_unit (M : Matrix κ κ ℝ) :
    ∀ᶠ s : ℝ in atTop, IsUnit (Matrix.scalar κ s + M).det := by
  obtain ⟨b,hb⟩ := (finite_setOfPred_isRoot (-M).charpoly_monic.ne_zero).bddAbove
  filter_upwards [eventually_gt_atTop b] with s hs
  refine isUnit_iff_ne_zero.mpr (fun h => hs.not_ge (hb (show (-M).charpoly.IsRoot s from ?_)))
  rw [IsRoot,Matrix.eval_charpoly,sub_neg_eq_add]
  exact h

theorem stable_affine_matrix (K : ℝ≥0) (b : Module.Basis ι ℝ E)
    (M : Matrix κ κ ℝ) (V : Matrix κ ι ℝ) (W : Matrix ι κ ℝ) :
    Stable m K (fun A => (M + V * LinearMap.toMatrix b b A.toLinearMap * W).det) := by
  let p := fun A : E →L[ℝ] E => (-(M + V * LinearMap.toMatrix b b A.toLinearMap * W)).charpoly
  have he (A : E →L[ℝ] E) (s : ℝ) : (p A).eval s =
      ((Matrix.scalar κ s + M) + V * LinearMap.toMatrix b b A.toLinearMap * W).det := by
    unfold p
    rw [Matrix.eval_charpoly,sub_neg_eq_add,add_assoc]
  have hh : ∀ᶠ s : ℝ in atTop, Stable m K (fun A => (p A).eval s) := by
    filter_upwards [shift_det_unit M] with s hs
    simp_rw [he]
    exact stable_matrix_add m K b _ _ _ hs
  simpa only [he,map_zero,zero_add] using stable_polynomial m K (N := Fintype.card κ) p
    (fun _ => (Matrix.charpoly_natDegree_eq_dim _).le) hh 0

end WeakJacobian
end KneserPoulsen
