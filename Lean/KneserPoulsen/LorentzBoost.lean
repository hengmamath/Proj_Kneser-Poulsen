module

public import KneserPoulsen.ContactDeterminant

/-!
§3.1 and §3.4. The spatial block of a Lorentz boost

This block is positive definite and has determinant κ. A point in the
open unit ball specifies the spatial component of the time axis.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Hyperbolic

variable {x y p : E}

omit [InnerProductSpace ℝ E] in
theorem norm_lt_κ (v : E) : ‖v‖ < κ v := by
  nlinarith [κ_sq v, κ_pos v, norm_nonneg v]

omit [InnerProductSpace ℝ E] in
theorem κ_neg (v : E) : κ (-v) = κ v := by simp [κ]

theorem inner_lt_κ (v : E) (hx : ‖x‖ ≤ 1) : ⟪v, x⟫ < κ v :=
  (real_inner_le_norm _ _).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt (norm_lt_κ v))

def boostLinear (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + ((κ v + 1)⁻¹ • innerSL ℝ v).smulRight v

theorem boostLinear_apply (v x : E) : boostLinear v x = boost v x := by
  simp [boostLinear, boost, div_eq_inv_mul]

theorem boostLinear_neg (v : E) : boostLinear (-v) = boostLinear v := by
  ext x
  simp [boostLinear_apply, boost, κ_neg, neg_div]

theorem boostLinear_tangent (v x : E) : ⟪v, boostLinear v x⟫ = κ v * ⟪v, x⟫ := by
  rw [boostLinear_apply, boost_tangent]

theorem boostLinear_inner (v x y : E) :
    ⟪boostLinear v x, boostLinear v y⟫ - ⟪v, x⟫ * ⟪v, y⟫ = ⟪x, y⟫ := by
  rw [boostLinear_apply, boostLinear_apply, boost_inner]

theorem boostLinear_self (v : E) : boostLinear v v = κ v • v := by
  have hn : 0 < κ v + 1 := by linarith [κ_pos v]
  rw [boostLinear_apply, boost, real_inner_self_eq_norm_sq,
    show ‖v‖ ^ 2 / (κ v + 1) = κ v - 1 by
      rw [div_eq_iff hn.ne']
      nlinarith [κ_sq v], sub_smul, one_smul]
  abel

theorem boostLinear_twice (v x : E) : boostLinear v (boostLinear v x) = x + ⟪v, x⟫ • v := by
  have hn : 0 < κ v + 1 := by linarith [κ_pos v]
  rw [boostLinear_apply, boost, boostLinear_tangent, boostLinear_apply, boost, add_assoc,
    ← add_smul]
  congr 2
  field_simp
  ring

theorem boostLinear_injective (v : E) : Function.Injective (boostLinear v) := by
  intro x y he
  have hb := congrArg (boostLinear v) he
  have ht := congrArg (inner ℝ v) he
  rw [boostLinear_tangent, boostLinear_tangent] at ht
  rw [boostLinear_twice, boostLinear_twice, mul_left_cancel₀ (κ_pos v).ne' ht] at hb
  exact add_right_cancel hb

theorem det_boostLinear [FiniteDimensional ℝ E] (v : E) : (boostLinear v).det = κ v := by
  have hn : 0 < κ v + 1 := by linarith [κ_pos v]
  rw [boostLinear, Radial.det_rank_one, smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_self_eq_norm_sq]
  field_simp
  nlinarith [κ_sq v]

def timeAxis (p : E) : E := (Real.sqrt (1 - ‖p‖ ^ 2))⁻¹ • p

theorem κ_timeAxis (hp : ‖p‖ < 1) : κ (timeAxis p) = (Real.sqrt (1 - ‖p‖ ^ 2))⁻¹ := by
  have hh : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hs := Real.sqrt_pos.mpr hh
  apply (sq_eq_sq₀ (κ_pos _).le (by positivity)).mp
  rw [κ_sq, timeAxis, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow]
  field_simp
  rw [Real.sq_sqrt hh.le]
  ring

theorem timeAxis_eq (hp : ‖p‖ < 1) : timeAxis p = κ (timeAxis p) • p := by
  rw [κ_timeAxis hp]
  rfl

theorem boostLinear_point {v : E} (hp : v = κ v • p) : boostLinear v p = v := by
  apply smul_right_injective _ (κ_pos v).ne'
  dsimp only
  rw [← map_smul, ← hp, boostLinear_self]

end Hyperbolic
end KneserPoulsen
