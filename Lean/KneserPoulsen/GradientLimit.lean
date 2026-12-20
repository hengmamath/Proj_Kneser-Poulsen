module

public import KneserPoulsen.ObserverLimit

/-!
§10.3. Normalized first derivatives in a varying orthonormal frame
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

open Garding

def frameAt (hu : RegularSupport u) (j : ℕ × Sphere n) : Frame (shrunk u j.1) j.2.val :=
  (hu.strict_shrunk j.1).basisAt j.2

theorem ambient_derivative_le {u : Space (n+1) → ℝ} (hu : StrictSupport u) (hθ : θ ≠ 0)
    (D : Frame u θ) (w : Space (n+1)) (i : Fin n) (hz : z u w θ ≠ 0) :
    (D.first (ambient u w) i.succ / z u w θ) ^ 2 ≤ (L u w θ / z u w θ) ^ 2 - 1 := by
  have h := jetLength_coordinates (D.first (ambient u w))
  rw [D.ambient_length hu hθ, D.first_ambient_zero hu hθ] at h
  have he := Finset.single_le_sum
    (f := fun i : Fin n => (D.first (ambient u w) i.succ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [div_pow, div_pow, le_sub_iff_add_le]
  have hp := sq_pos_of_ne_zero hz
  field_simp
  apply div_le_div_of_nonneg_right _ hp.le
  linarith

variable (hu : RegularSupport u)

theorem modified_ambient_derivative (w : Space (n+1)) (i : Fin n) :
    Tendsto (fun j => (hu.frameAt j).first (ambient (shrunk u j.1) w) i.succ /
      z (shrunk u j.1) w j.2.val) (modified u) (𝓝 0) := by
  have ht := ((hu.modified_L_ratio w).pow 2).sub_const 1
  rw [one_pow,sub_self] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hd := ht.sqrt
  rw [Real.sqrt_zero] at hd
  refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hd
  filter_upwards [(hu.modified_z w).eventually (eventually_gt_atTop 0)] with j hj
  rw [Real.norm_eq_abs]
  have he := ambient_derivative_le (hu.strict_shrunk j.1)
    (ne_zero_of_mem_unit_sphere j.2) (hu.frameAt j) w i hj.ne'
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt he)

theorem modified_first (i : Fin n) :
    Tendsto (fun j => (hu.frameAt j).first (shrunk u j.1) i.succ / Lift.Z j.1 (u j.2.val))
      (modified u) (𝓝 0) := by
  refine (hu.modified_ambient_derivative 0 i).congr fun j => ?_
  rw [ambient_origin, z_origin, shrunk_Z _ _ (norm_eq_of_mem_sphere _)]

theorem modified_time (i : Fin n) :
    Tendsto (fun j => r (shrunk u j.1) j.2.val * (hu.frameAt j).t i.succ)
      (modified u) (𝓝 0) := by
  have h := hu.modified_shrunk.mul (hu.modified_first i)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [modified_large u] with j hj
  have hx := ne_zero_of_mem_unit_sphere j.2
  have hh := norm_eq_of_mem_sphere j.2
  have hr := (hu.strict_shrunk j.1).r_pos hx
  have hz := (Lift.L_pos _).trans_le hj
  rw [(hu.frameAt j).first_apply, (hu.frameAt j).t_eq (hu.strict_shrunk j.1) hx,
    inner_gradient_left, shrunk_r _ _ hh]
  change Lift.u j.1 (u j.2.val) * _ = _
  rw [← Lift.r_mul_Z _ (hu.abs_unit j.2)]
  field_simp

end RegularSupport
end KneserPoulsen
