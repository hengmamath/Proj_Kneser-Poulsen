module

public import KneserPoulsen.PolarJacobian

/-!
§3.4. Directions on the future light cone

A boost sends the null vector (x, ‖x‖) to the null vector with spatial
coordinate light v x. Rescaling restores the original norm.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Radial

namespace Hyperbolic

variable {x : E}

def light (v x : E) : E := boostLinear v x + ‖x‖ • v

theorem light_homogeneous (v : E) : DegreeOne (light v) := by
  intro t ht x
  rw [light, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_smul, map_smul, ← smul_add]
  rfl

theorem light_smooth (v : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (light v) x :=
  (boostLinear v).contDiff.contDiffAt.add
    ((contDiffAt_id.norm ℝ hx).smul contDiffAt_const)

theorem light_time_pos (v : E) (hx : x ≠ 0) : 0 < κ v * ‖x‖ + ⟪v, x⟫ := by
  have hi := (abs_le.mp (abs_real_inner_le_norm v x)).1
  linarith [mul_lt_mul_of_pos_right (norm_lt_κ v) (norm_pos_iff.mpr hx)]

theorem light_norm (v x : E) : ‖light v x‖ = κ v * ‖x‖ + ⟪v, x⟫ := by
  by_cases hx : x = 0
  · simp [hx, light]
  apply (sq_eq_sq₀ (norm_nonneg _) (light_time_pos v hx).le).mp
  have hi := boostLinear_inner v x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  rw [light, norm_add_sq_real, real_inner_smul_right, real_inner_comm, boostLinear_tangent,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    show ‖boostLinear v x‖ ^ 2 = ‖x‖ ^ 2 + ⟪v, x⟫ ^ 2 by nlinarith,
    add_sq (κ v * ‖x‖), mul_pow (κ v), κ_sq]
  ring

theorem light_ne (v : E) (hx : x ≠ 0) : light v x ≠ 0 :=
  norm_pos_iff.mp ((light_time_pos v hx).trans_eq (light_norm v x).symm)

theorem light_inverse (v x : E) : light (-v) (light v x) = x := by
  rw [light, boostLinear_neg, light_norm, light, map_add, boostLinear_twice,
    map_smul, boostLinear_self, smul_smul, smul_neg, add_smul, mul_comm ‖x‖]
  abel

def ideal (v : E) : E → E := rescale (light v)

theorem ideal_extension (v : E) : Extension (ideal v) :=
  rescale_extension (light_homogeneous v) (fun _ h => light_smooth v h) (fun _ h => light_ne v h)

theorem ideal_unit (v : E) (hx : ‖x‖ = 1) : ideal v x = normalize (light v x) := by
  rw [ideal, rescale_eq, hx, one_smul]

theorem ideal_inverse (v x : E) : ideal (-v) (ideal v x) = x := by
  by_cases hx : x = 0
  · rw [hx, (ideal_extension v).zero, (ideal_extension (-v)).zero]
  have hp := norm_pos_iff.mpr hx
  have hl := norm_pos_iff.mpr (light_ne v hx)
  have he := div_pos hp hl
  rw [ideal, rescale_eq, (ideal_extension v).norm, ideal, rescale,
    light_homogeneous _ _ he, light_inverse, normalize_smul_of_pos he, norm_smul_normalize]

theorem ideal_bijective (v : E) : Function.Bijective (ideal v) := by
  have hi : Function.LeftInverse (ideal (-v)) (ideal v) := ideal_inverse v
  refine ⟨hi.injective, fun x => ⟨ideal (-v) x, ?_⟩⟩
  simpa only [neg_neg] using ideal_inverse (-v) x

end Hyperbolic
end KneserPoulsen
