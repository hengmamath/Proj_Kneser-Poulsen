module

public import KneserPoulsen.FlatLimit

/-!
§10.3. Limits of the radial factors and of d_Z / Z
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

theorem modified_contact :
    Tendsto (fun j => j.2.val - gradient (shrunk u j.1) j.2.val) (modified u) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := hu.modified_gradient.mul hu.modified_r
  rw [mul_zero] at h
  exact h.congr fun j => div_mul_cancel₀ _
    ((hu.strict_shrunk j.1).r_pos (ne_zero_of_mem_unit_sphere j.2)).ne'

theorem modified_radial :
    Tendsto (fun j => (1 - shrunk u j.1 j.2.val) / r (shrunk u j.1) j.2.val)
      (modified u) (𝓝 0) := by
  have h := hu.modified_r.div (hu.modified_shrunk.const_add 1) (by norm_num)
  rw [zero_div] at h
  refine h.congr fun j => ?_
  have hx := ne_zero_of_mem_unit_sphere j.2
  have hr := (hu.strict_shrunk j.1).r_pos hx
  have hc : 0 < 1 + shrunk u j.1 j.2.val :=
    by rw [shrunk]; linarith [(_root_.abs_lt.mp (Lift.abs_u_lt j.1 (hu.abs_unit j.2))).1]
  have hs := (hu.strict_shrunk j.1).r_sq hx
  rw [norm_eq_of_mem_sphere j.2, one_pow] at hs
  rw [Pi.div_apply, div_eq_div_iff hc.ne' hr.ne']
  nlinarith

theorem modified_R :
    Tendsto (fun j => R (shrunk u j.1) j.2.val / r (shrunk u j.1) j.2.val ^ 2)
      (modified u) (𝓝 1) := by
  have h := ((hu.modified_radial.pow 2).const_add 1).sub (hu.modified_gradient.pow 2)
  norm_num at h
  refine h.congr fun j => ?_
  have hx := ne_zero_of_mem_unit_sphere j.2
  have hr := (hu.strict_shrunk j.1).r_pos hx
  have hs := (hu.strict_shrunk j.1).r_sq hx
  rw [norm_eq_of_mem_sphere j.2, one_pow] at hs
  rw [div_pow, div_pow, norm_sub_sq_real, norm_eq_of_mem_sphere j.2, real_inner_comm,
    (hu.strict_shrunk j.1).contact hx, R]
  field_simp
  nlinarith

theorem modified_sqrtR :
    Tendsto (fun j => Real.sqrt (R (shrunk u j.1) j.2.val) / r (shrunk u j.1) j.2.val)
      (modified u) (𝓝 1) := by
  have h := hu.modified_R.sqrt
  rw [Real.sqrt_one] at h
  refine h.congr fun j => ?_
  have hx := ne_zero_of_mem_unit_sphere j.2
  exact (Real.sqrt_div ((hu.strict_shrunk j.1).R_pos hx).le _).trans
    (by rw [Real.sqrt_sq ((hu.strict_shrunk j.1).r_pos hx).le])

theorem modified_length :
    Tendsto (fun j => (1 / Real.sqrt (R (shrunk u j.1) j.2.val)) / Lift.Z j.1 (u j.2.val))
      (modified u) (𝓝 1) := by
  have h := (hu.modified_sqrtR.mul hu.modified_shrunk).inv₀ (by simp)
  rw [one_mul,inv_one] at h
  refine h.congr fun j => ?_
  rw [← shrunk_Z _ _ (norm_eq_of_mem_sphere j.2)]
  ring

end RegularSupport
end KneserPoulsen
