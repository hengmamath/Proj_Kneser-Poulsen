module

public import KneserPoulsen.ModifiedRegion

/-!
§10.3. The uniform flatness estimates on the moving region

The error from replacing the fixed support by its shrinkage is controlled
by the square of r. No lower bound on the area of the region is required.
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

theorem modified_deficit :
    Tendsto (fun j => ‖gradient (deficit u) j.2.val‖ / r (shrunk u j.1) j.2.val)
      (modified u) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun j => ha.trans_le
      (div_nonneg (norm_nonneg _) ((hu.strict_shrunk j.1).r_pos
        (ne_zero_of_mem_unit_sphere j.2)).le)
  intro b hb
  have he : ∀ᶠ j in modified u, ‖gradient (deficit u) j.2.val‖ ^ 2 ≤
      (b/2) ^ 2 * deficit u j.2.val :=
    hu.modified_near (P := fun x => ‖gradient (deficit u) x.val‖ ^ 2 ≤ (b/2) ^ 2 * deficit u x.val)
      (fun x hx => continuous_subtypeVal.continuousAt.tendsto.eventually
        (hu.near_plateau (norm_eq_of_mem_sphere x) hx (by positivity)))
  filter_upwards [he, modified_large u, hu.modified_level.eventually (lt_mem_nhds zero_lt_one)]
    with j hj hlarge hpos
  have hx := norm_eq_of_mem_sphere j.2
  have hv := hu.abs_unit j.2
  have hr := (hu.strict_shrunk j.1).r_pos (ne_zero_of_mem_unit_sphere j.2)
  have hc : deficit u j.2.val ≤ r (shrunk u j.1) j.2.val ^ 2 := by
    rw [deficit, hx, shrunk_r _ _ hx, Lift.r_sq _ hv]
    have h₁ := Lift.half_le_u_of_large hv hlarge
    have h₂ := (_root_.abs_lt.mp (Lift.abs_u_lt j.1 hv)).2
    have h₃ : Lift.u j.1 (u j.2.val) ≤ u j.2.val :=
      mul_le_of_le_one_left hpos.le (sub_le_self _ (Lift.ε_pos _).le)
    nlinarith
  refine lt_of_le_of_lt ((div_le_iff₀ hr).mpr ?_) (half_lt_self hb)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hj.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

theorem gradient_le (x : Space (n+1)) : ‖gradient u x‖ ≤ 1 := by
  rw [← (toDual ℝ _).norm_map (gradient u x), toDual_gradient]
  exact hu.norm_fderiv_le x

theorem error_le (k : ℕ) (x : Sphere n) :
    ‖x.val - gradient (shrunk u k) x.val‖ ≤
      ‖gradient (deficit u) x.val‖ + r (shrunk u k) x.val ^ 2 := by
  have hx := norm_eq_of_mem_sphere x
  rw [hu.deficit_gradient_unit hx, hu.shrunk_gradient k (ne_zero_of_mem_unit_sphere x),
    sub_smul, one_smul, sub_sub_eq_add_sub, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul_of_nonneg (Lift.ε_pos k).le]
  refine (mul_le_of_le_one_right (Lift.ε_pos k).le (hu.gradient_le _)).trans ?_
  rw [shrunk_r _ _ hx, Lift.r_sq _ (hu.abs_unit x), Lift.u, mul_pow]
  have he := Lift.ε_pos k
  have hf := Lift.ε_lt_one k
  have h : u x.val ^ 2 ≤ 1 := by
    have ht := _root_.abs_le.mp (hu.abs_unit x)
    nlinarith [ht.1, ht.2]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (1 - Lift.ε k))]

theorem modified_gradient :
    Tendsto (fun j => ‖j.2.val - gradient (shrunk u j.1) j.2.val‖ / r (shrunk u j.1) j.2.val)
      (modified u) (𝓝 0) := by
  have he := hu.modified_deficit.add hu.modified_r
  rw [add_zero] at he
  apply squeeze_zero' _ _ he
  · exact Eventually.of_forall fun j => div_nonneg (norm_nonneg _)
      ((hu.strict_shrunk j.1).r_pos (ne_zero_of_mem_unit_sphere j.2)).le
  refine Eventually.of_forall fun j => ?_
  have hr := (hu.strict_shrunk j.1).r_pos (ne_zero_of_mem_unit_sphere j.2)
  refine (div_le_div_of_nonneg_right (hu.error_le j.1 j.2) hr.le).trans ?_
  rw [add_div, sq, mul_div_cancel_right₀ _ hr.ne']

theorem modified_hessian :
    Tendsto (fun j => fderiv ℝ (gradient (deficit u)) j.2.val) (modified u) (𝓝 0) := by
  intro s hs
  apply hu.modified_near (P := fun x => fderiv ℝ (gradient (deficit u)) x.val ∈ s)
  intro x hx
  have hn := ne_zero_of_mem_unit_sphere x
  have h : fderiv ℝ (gradient (deficit u)) x.val = 0 := by
    ext v
    rw [hu.deficit_hessian (norm_eq_of_mem_sphere x), (hu.plateau_derivatives
      (norm_eq_of_mem_sphere x) hx).2, sub_self, zero_apply]
  have ht := ((hu.deficit_smooth.smooth_gradient hn).continuousAt_fderiv
    (by simp)).tendsto.comp (continuous_subtypeVal.continuousAt (x := x)).tendsto
  rw [h] at ht
  exact ht hs

end RegularSupport
end KneserPoulsen
