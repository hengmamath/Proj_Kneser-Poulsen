module

public import KneserPoulsen.LightCone

/-!
§3.4. Area under a change of observer

The radial Jacobian of a boost is its time coordinate at a unit vector.
Rescaling removes n+1 powers of the time coordinate.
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

theorem light_derivative (v : E) (hx : ‖x‖ = 1) :
    HasFDerivAt (light v)
      (boostLinear v + (innerSL ℝ x).smulRight (boostLinear v ((κ v)⁻¹ • v))) x := by
  rw [map_smul, boostLinear_self, inv_smul_smul₀ (κ_pos v).ne']
  exact (boostLinear v).hasFDerivAt.add ((norm_derivative_unit hx).smul_const v)

theorem light_det [FiniteDimensional ℝ E] (v : E) (hx : ‖x‖ = 1) :
    (fderiv ℝ (light v) x).det = ‖light v x‖ := by
  rw [(light_derivative v hx).fderiv, det_add_image, det_boostLinear, innerSL_apply_apply,
    real_inner_smul_right, real_inner_comm, light_norm, hx, mul_one, mul_add, mul_one,
    mul_inv_cancel_left₀ (κ_pos v).ne']

theorem ideal_det (v : Flat.Space (n+1)) {x : Flat.Space (n+1)} (hx : ‖x‖ = 1) :
    (fderiv ℝ (ideal v) x).det = 1 / ‖light v x‖ ^ n := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  have hl := norm_ne_zero_iff.mpr (light_ne v hn)
  rw [ideal, det_rescaled (light_homogeneous v) hn (light_smooth v hn) (light_ne v hn),
    light_det v hx, finrank_euclideanSpace_fin, hx, div_pow, one_pow, pow_succ]
  field_simp

def changeObserver (v w : E) : E → E := ideal (-w) ∘ ideal v

def denominator (v w x : E) : ℝ := κ w * (κ v + ⟪v, x⟫) - ⟪w, v + boostLinear v x⟫

theorem changeObserver_extension (v w : E) : Extension (changeObserver v w) :=
  (ideal_extension _).comp (ideal_extension _)

theorem changeObserver_bijective (v w : E) : Function.Bijective (changeObserver v w) :=
  (ideal_bijective _).comp (ideal_bijective _)

theorem denominator_eq (v w : E) (hx : ‖x‖ = 1) :
    denominator v w x = ‖light (-w) (ideal v x)‖ * ‖light v x‖ := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  have hl := norm_ne_zero_iff.mpr (light_ne v hn)
  rw [light_norm, κ_neg, (ideal_extension v).norm, hx, mul_one, inner_neg_left,
    ideal_unit _ hx, NormedSpace.normalize, real_inner_smul_right, add_mul, neg_mul,
    mul_right_comm _ ⟪w, light v x⟫, inv_mul_cancel₀ hl, one_mul, light_norm, hx, mul_one,
    denominator, light, hx, one_smul, add_comm (boostLinear v x), sub_eq_add_neg]

theorem denominator_pos (v w : E) (hx : ‖x‖ = 1) : 0 < denominator v w x := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  rw [denominator_eq v w hx]
  exact mul_pos (norm_pos_iff.mpr (light_ne _ ((ideal_extension _).ne hn)))
    (norm_pos_iff.mpr (light_ne _ hn))

theorem changeObserver_det (v w : Flat.Space (n+1)) {x : Flat.Space (n+1)} (hx : ‖x‖ = 1) :
    (fderiv ℝ (changeObserver v w) x).det = 1 / denominator v w x ^ n := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  rw [changeObserver, (ideal_extension _).det_comp (ideal_extension _) hn,
    ideal_det _ ((ideal_extension v).norm x |>.trans hx), ideal_det _ hx,
    denominator_eq v w hx, mul_pow, div_mul_div_comm, one_mul]

end Hyperbolic
end KneserPoulsen
