module

public import KneserPoulsen.SphericalMetric

/-!
§10.3. The round metric is small compared with the second fundamental form

The lower bound is proved simultaneously for all tangent vectors. The
observer factor is controlled independently, with the stated constant 4.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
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

variable (hu : RegularSupport u)
include hu

theorem II_lower (k : ℕ) (x : Sphere n) {v : Space (n+1)} (hv : ⟪x.val,v⟫ = 0) :
    (Real.sqrt (R (shrunk u k) x.val) / r (shrunk u k) x.val)⁻¹ *
      ((1 - Lift.ε k) * (1 - ‖fderiv ℝ (gradient (deficit u)) x.val‖)) * ‖v‖ ^ 2 ≤
      r (shrunk u k) x.val ^ 2 * II (shrunk u k) x.val v v := by
  have hx := norm_eq_of_mem_sphere x
  have hn := ne_zero_of_mem_unit_sphere x
  have hr := (hu.strict_shrunk k).r_pos hn
  have hR := (hu.strict_shrunk k).sqrtR_pos hn
  have hε := sub_pos.mpr (Lift.ε_lt_one k)
  have he : ⟪fderiv ℝ (gradient (deficit u)) x.val v,v⟫ ≤
      ‖fderiv ℝ (gradient (deficit u)) x.val‖ * ‖v‖ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  have hl : (1 - ‖fderiv ℝ (gradient (deficit u)) x.val‖) * ‖v‖ ^ 2 ≤
      ⟪fderiv ℝ (gradient u) x.val v,v⟫ := by
    rw [hu.deficit_hessian hx, hv, zero_smul, sub_zero, inner_sub_left, real_inner_self_eq_norm_sq] at he
    linarith
  rw [(hu.strict_shrunk k).II_formula hn, hu.shrunk_hessian k hn, smul_apply,
    real_inner_smul_left, inv_div, mul_assoc, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hε.le)
    (div_pos hr hR).le).trans_eq ?_
  field_simp

theorem modified_metric :
    ∀ᶠ j in modified u, ∀ v : Space (n+1), ⟪j.2.val,v⟫ = 0 →
      ‖v‖ ^ 2 ≤ 2 * r (shrunk u j.1) j.2.val ^ 2 * II (shrunk u j.1) j.2.val v v := by
  have h := (hu.modified_sqrtR.inv₀ one_ne_zero).mul
    (((Lift.tendsto_ε.comp (modified_index u)).const_sub 1).mul
      (hu.modified_hessian.norm.const_sub 1))
  rw [norm_zero, inv_one, sub_zero, mul_one, one_mul] at h
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with j hj
  intro v hv
  have hh := (mul_le_mul_of_nonneg_right hj.le (sq_nonneg ‖v‖)).trans (hu.II_lower j.1 j.2 hv)
  linarith

theorem metric_error (w : Space (n+1)) :
    ∀ᶠ k in atTop, ∀ x : Sphere n, Lift.L k ≤ Lift.Z k (u x.val) →
      ∀ v : Space (n+1), ⟪x.val,v⟫ = 0 →
        ‖v‖ ^ 2 ≤ Lift.δ k * (z (shrunk u k) w x.val / L (shrunk u k) w x.val) *
          II (shrunk u k) x.val v v := by
  have h := (hu.modified_z_ratio w).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  filter_upwards [eventually_modified.mp hu.modified_metric, eventually_modified.mp h] with k hk h'
  intro x hx v hv
  have hr := (hu.strict_shrunk k).r_pos (ne_zero_of_mem_unit_sphere x)
  have hσ : r (shrunk u k) x.val ^ 2 ≤ 1 / Lift.L k ^ 2 := by
    have hs := (hu.strict_shrunk k).one_add_height_sq (norm_eq_of_mem_sphere x)
    rw [shrunk_Z u k (norm_eq_of_mem_sphere x)] at hs
    have hl : Lift.L k ^ 2 ≤ 1 / r (shrunk u k) x.val ^ 2 := by
      rw [← hs]
      exact (pow_le_pow_left₀ (Lift.L_pos k).le hx 2).trans (le_add_of_nonneg_left zero_le_one)
    rw [le_div_iff₀ (pow_pos hr 2)] at hl
    rwa [le_div_iff₀ (pow_pos (Lift.L_pos k) 2), mul_comm]
  refine (hk x hx v hv).trans (mul_le_mul_of_nonneg_right ?_
    ((hu.strict_shrunk k).tangent_nonneg (norm_eq_of_mem_sphere x) hv).2)
  refine (mul_le_mul_of_nonneg_left hσ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [show 2 * (1 / Lift.L k ^ 2) = Lift.δ k * (1/2) by rw [Lift.δ]; ring]
  exact mul_le_mul_of_nonneg_left (h' x hx).le (Lift.δ_pos k).le

end RegularSupport
end KneserPoulsen
