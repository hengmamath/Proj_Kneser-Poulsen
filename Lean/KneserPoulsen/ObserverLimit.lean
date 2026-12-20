module

public import KneserPoulsen.RoundLimit

/-!
§10.3. Uniform control for any fixed observer

The time component is strictly larger than the spatial norm. Hence
the numerator of z stays uniformly positive in the modified region.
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

variable (hu : RegularSupport u) (w : Space (n+1))
include hu

theorem observer_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in modified u,
      c ≤ κ w * shrunk u j.1 j.2.val - ⟪w,j.2.val⟫ := by
  have ht := hu.modified_shrunk.const_mul (κ w)
  rw [mul_one] at ht
  have hp := norm_lt_κ w
  refine ⟨(κ w - ‖w‖)/2, by linarith, ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (show (κ w + ‖w‖)/2 < κ w by linarith))] with j hj
  have h := real_inner_le_norm w j.2.val
  rw [norm_eq_of_mem_sphere j.2, mul_one] at h
  linarith

theorem modified_z :
    Tendsto (fun j => z (shrunk u j.1) w j.2.val) (modified u) atTop := by
  obtain ⟨c,hc,he⟩ := hu.observer_gap w
  have hr := hu.modified_r
  refine tendsto_atTop.2 fun M => ?_
  have ht := hr.const_mul M
  rw [mul_zero] at ht
  filter_upwards [he, ht.eventually (gt_mem_nhds hc)] with j hj h
  exact (le_div_iff₀ ((hu.strict_shrunk j.1).r_pos (ne_zero_of_mem_unit_sphere j.2))).mpr
    (h.le.trans hj)

theorem modified_L_ratio :
    Tendsto (fun j => L (shrunk u j.1) w j.2.val / z (shrunk u j.1) w j.2.val)
      (modified u) (𝓝 1) := by
  let a (j : ℕ × Sphere n) := κ w * shrunk u j.1 j.2.val - ⟪w,j.2.val⟫
  let b (j : ℕ × Sphere n) := κ w - ⟪w,gradient (shrunk u j.1) j.2.val⟫
  have he : Tendsto (fun j => b j - a j) (modified u) (𝓝 0) := by
    have h := ((hu.modified_shrunk.const_sub 1).const_mul (κ w)).add
      ((tendsto_const_nhds (x := w)).inner (𝕜 := ℝ) hu.modified_contact)
    rw [sub_self,mul_zero,inner_zero_right,zero_add] at h
    refine h.congr fun j => ?_
    simp only [inner_sub_right, b, a]
    ring
  obtain ⟨c,hc,hg⟩ := hu.observer_gap w
  have hb : IsBoundedUnder (· ≤ ·) (modified u) (norm ∘ fun j => (a j)⁻¹) := by
    apply isBoundedUnder_of_eventually_le (a := c⁻¹)
    filter_upwards [hg] with j hj
    have hh : c ≤ a j := hj
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hc.trans_le hh))]
    exact inv_anti₀ hc hh
  have ht := (he.zero_mul_isBoundedUnder_le hb).const_add 1
  rw [add_zero] at ht
  have h := ht.div hu.modified_sqrtR one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hg] with j hj
  have ha : a j ≠ 0 := (hc.trans_le hj).ne'
  change (1 + (b j - a j) * (a j)⁻¹) / (Real.sqrt (R (shrunk u j.1) j.2.val) / r (shrunk u j.1) j.2.val) =
    (b j / Real.sqrt (R (shrunk u j.1) j.2.val)) / (a j / r (shrunk u j.1) j.2.val)
  rw [sub_mul, mul_inv_cancel₀ ha, add_sub_cancel]
  ring_nf

theorem modified_z_ratio :
    Tendsto (fun j => z (shrunk u j.1) w j.2.val / L (shrunk u j.1) w j.2.val)
      (modified u) (𝓝 1) := by
  have h := (hu.modified_L_ratio w).inv₀ one_ne_zero
  simpa only [inv_one, Pi.inv_def, inv_div] using h

end RegularSupport
end KneserPoulsen
