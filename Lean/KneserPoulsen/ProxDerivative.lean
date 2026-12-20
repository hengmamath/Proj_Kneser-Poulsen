module

public import KneserPoulsen.AmbientProx
public import KneserPoulsen.ContactDeterminant

/-!
Symmetry and positivity of the derivative of a proximal map, including the singular locus.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

variable {δ K : ℝ} {y z : E}

variable {A B : E →L[ℝ] E}

theorem Proximal.symmetric (h : Proximal H δ) (ha : HasFDerivAt (prox H δ) A y) (v w : E) :
    ⟪A v,w⟫ = ⟪A w,v⟫ := by
  let T : E →L[ℝ] StrongDual ℝ E := innerSL ℝ (E := E)
  have hd : ∀ z, HasFDerivAt h.chart.dual (T (prox H δ z)) z := h.chart.dual_derivative
  exact second_derivative_symmetric_of_eventually_of_real (Eventually.of_forall hd)
    (T.hasFDerivAt.comp y ha) v w

theorem Proximal.nonnegative (h : Proximal H δ) (ha : HasFDerivAt (prox H δ) A y) (v : E) :
    0 ≤ ⟪A v,v⟫ :=
  h.chart.nonnegative ha v

variable [FiniteDimensional ℝ E]

theorem symmetric_hessian (hh : ContDiffAt ℝ ∞ H x) (v w : E) :
    ⟪fderiv ℝ (gradient H) x v,w⟫ = ⟪fderiv ℝ (gradient H) x w,v⟫ := by
  let T : E →L[ℝ] StrongDual ℝ E := innerSL ℝ (E := E)
  have he : T ∘ gradient H = fderiv ℝ H := funext fun _ => toDual_gradient
  have hd := T.hasFDerivAt.comp x ((smooth_gradient_at hh).differentiableAt (by simp)).hasFDerivAt
  rw [he] at hd
  have hs := hh.isSymmSndFDerivAt (by simp) v w
  rw [hd.fderiv] at hs
  exact hs

theorem det_shift_pos (ha : ∀ v, 0 ≤ ⟪A v,v⟫) {σ : ℝ} (hσ : 0 < σ) :
    0 < (A + σ • ContinuousLinearMap.id ℝ E).det := by
  apply det_pos
  intro v hv
  rw [add_apply,smul_apply,ContinuousLinearMap.id_apply,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact add_pos_of_nonneg_of_pos (ha v) (mul_pos hσ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)))

theorem det_nonnegative (ha : ∀ v, 0 ≤ ⟪A v,v⟫) : 0 ≤ A.det := by
  have ht : Continuous (fun σ : ℝ => (A + σ • ContinuousLinearMap.id ℝ E).det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))
  have he := ht.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  have hd : 0 ≤ (A + (0:ℝ) • ContinuousLinearMap.id ℝ E).det :=
    ge_of_tendsto he (by filter_upwards [self_mem_nhdsWithin] with σ hσ using
      (det_shift_pos ha hσ).le)
  simpa using hd

omit [FiniteDimensional ℝ E] in
theorem inverse_symm (ha : ∀ v w, ⟪A v,w⟫ = ⟪A w,v⟫) (hr : ∀ v, A (B v) = v)
    (v w : E) : ⟪B v,w⟫ = ⟪B w,v⟫ := by
  have he := ha (B v) (B w)
  rw [hr,hr,real_inner_comm _ v,real_inner_comm _ w] at he
  exact he.symm

end Radial
end KneserPoulsen
