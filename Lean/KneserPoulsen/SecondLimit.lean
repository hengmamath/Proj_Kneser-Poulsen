module

public import KneserPoulsen.RescaledFrame

/-!
§10.3. The second fundamental form tends uniformly to the identity

The moving frame itself need not converge. Its rescaled Gram matrix does.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open Filter
open scoped Filter

open scoped Matrix.Norms.L2Operator

variable (hu : RegularSupport u)

theorem modified_gram (i l : Fin n) :
    Tendsto (fun j => ⟪(hu.frameAt j).roundVector i, (hu.frameAt j).roundVector l⟫)
      (modified u) (𝓝 (if i = l then 1 else 0)) := by
  have h := ((hu.modified_time i).mul (hu.modified_time l)).const_add
    (if i = l then (1:ℝ) else 0)
  rw [mul_zero, add_zero] at h
  exact h.congr fun j => ((hu.frameAt j).roundVector_inner (hu.strict_shrunk j.1)
    (norm_eq_of_mem_sphere j.2) i l).symm

theorem modified_round_norm (i : Fin n) :
    Tendsto (fun j => ‖(hu.frameAt j).roundVector i‖) (modified u) (𝓝 1) := by
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), ite_true,
    Real.sqrt_one] using (hu.modified_gram i i).sqrt

theorem modified_bilinear (i l : Fin n) :
    Tendsto (fun j => ⟪fderiv ℝ (gradient (deficit u)) j.2.val ((hu.frameAt j).roundVector i),
      (hu.frameAt j).roundVector l⟫) (modified u) (𝓝 0) := by
  have h := (hu.modified_hessian.norm.mul (hu.modified_round_norm i)).mul
    (hu.modified_round_norm l)
  rw [norm_zero, zero_mul, zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  refine Eventually.of_forall fun j => ?_
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))

theorem modified_second_entry (i l : Fin n) :
    Tendsto (fun j => (hu.frameAt j).second i l) (modified u) (𝓝 (if i = l then 1 else 0)) := by
  have hε := (Lift.tendsto_ε.comp (modified_index u)).const_sub 1
  have h := (hu.modified_sqrtR.inv₀ one_ne_zero).mul
    (hε.mul ((hu.modified_gram i l).sub (hu.modified_bilinear i l)))
  rw [inv_one, sub_zero, sub_zero, one_mul, one_mul] at h
  refine h.congr fun j => ?_
  have hx := norm_eq_of_mem_sphere j.2
  have hn := ne_zero_of_mem_unit_sphere j.2
  simp only [Function.comp_apply, inv_div, hu.deficit_hessian hx,
    (hu.frameAt j).roundVector_tangent hx, zero_smul, sub_zero, inner_sub_left,
    sub_sub_cancel, (hu.frameAt j).second_rescaled (hu.strict_shrunk j.1) hx,
    hu.shrunk_hessian _ hn, _root_.smul_apply, real_inner_smul_left]

theorem modified_second :
    Tendsto (fun j => (hu.frameAt j).second) (modified u) (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => ?_
  rw [Matrix.one_apply]
  exact hu.modified_second_entry i l

end RegularSupport
end KneserPoulsen
