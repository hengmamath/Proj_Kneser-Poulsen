module

public import KneserPoulsen.FiniteMean
public import KneserPoulsen.SecondDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# §9. Spatial coordinates on the hyperboloid

An observer is represented by its spatial coordinate v. We boost a Euclidean
orthonormal frame to that observer and use its unit-speed geodesics for
the trace of the Hessian. The boost preserves all tangent inner products.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace KneserPoulsen.Hyperbolic

variable {E : Type} [NormedAddCommGroup E]

def κ (v : E) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

theorem continuous_κ : Continuous (κ : E → ℝ) := by unfold κ; fun_prop

theorem κ_zero : κ (0 : E) = 1 := by simp [κ]

theorem κ_sq (v : E) : κ v ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_κ (v : E) : 1 ≤ κ v :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖v‖])

theorem κ_pos (v : E) : 0 < κ v := zero_lt_one.trans_le (one_le_κ v)

theorem κ_boundary {v : E} {ρ : ℝ} (h : ‖v‖ = Real.sinh ρ) : κ v = Real.cosh ρ := by
  rw [κ, h, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos ρ).le]

theorem κ_le_cosh {v : E} {ρ : ℝ} (h : ‖v‖ ≤ Real.sinh ρ) : κ v ≤ Real.cosh ρ := by
  apply le_of_sq_le_sq _ (Real.cosh_pos _).le
  rw [κ_sq, Real.cosh_sq, add_comm (Real.sinh ρ ^ 2)]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h 2)

variable [InnerProductSpace ℝ E]

def boost (v e : E) : E := e + (⟪v, e⟫ / (κ v + 1)) • v

def geodesic (v e : E) (t : ℝ) : E :=
  Real.cosh t • v + Real.sinh t • boost v e

theorem boost_tangent (v e : E) : ⟪v, boost v e⟫ = κ v * ⟪v, e⟫ := by
  have h : 0 < κ v + 1 := by linarith [κ_pos v]
  rw [boost, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ‖v‖ ^ 2 = (κ v - 1) * (κ v + 1) by nlinarith [κ_sq v]]
  field_simp
  ring

/-- The boosted vector has time component ⟪v,e⟫. -/
theorem boost_inner (v e e' : E) :
    ⟪boost v e, boost v e'⟫ - ⟪v, e⟫ * ⟪v, e'⟫ = ⟪e, e'⟫ := by
  have h : 0 < κ v + 1 := by linarith [κ_pos v]
  rw [boost, inner_add_left, real_inner_smul_left, boost_tangent,
    boost, inner_add_right, real_inner_smul_right, real_inner_comm v e]
  field_simp
  ring

theorem geodesic_zero (v e : E) : geodesic v e 0 = v := by simp [geodesic]

theorem continuous_geodesic (v e : E) : Continuous (geodesic v e) := by
  unfold geodesic
  fun_prop

theorem geodesic_time_sq (v : E) {e : E} (he : ‖e‖ = 1) (t : ℝ) :
    1 + ‖geodesic v e t‖ ^ 2 = (κ v * Real.cosh t + ⟪v, e⟫ * Real.sinh t) ^ 2 := by
  have hb := boost_inner v e e
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he, one_pow] at hb
  rw [geodesic, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, boost_tangent,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    show ‖boost v e‖ ^ 2 = 1 + ⟪v, e⟫ ^ 2 by nlinarith,
    show ‖v‖ ^ 2 = κ v ^ 2 - 1 by linarith [κ_sq v]]
  linarith [Real.cosh_sq_sub_sinh_sq t]

theorem geodesic_time (v : E) {e : E} (he : ‖e‖ = 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), κ (geodesic v e t) = κ v * Real.cosh t + ⟪v, e⟫ * Real.sinh t := by
  have hc : Continuous (fun t => κ v * Real.cosh t + ⟪v, e⟫ * Real.sinh t) := by fun_prop
  have hp : 0 < κ v * Real.cosh 0 + ⟪v, e⟫ * Real.sinh 0 := by simpa using κ_pos v
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  rw [κ, geodesic_time_sq v he, Real.sqrt_sq ht.le]

theorem map_geodesic (R : E ≃ₗᵢ[ℝ] E) (v e : E) (t : ℝ) :
    R (geodesic v e t) = geodesic (R v) (R e) t := by
  simp only [geodesic, boost, κ, map_add, map_smul, R.inner_map_map, R.norm_map]

end KneserPoulsen.Hyperbolic
