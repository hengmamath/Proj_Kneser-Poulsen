module

public import KneserPoulsen.ScaledRay

/-!
§10.4. A uniform bound for the positive-height primitive

The same neighborhood of the limiting data works for every ray parameter.
After rescaling the parameter, a single integrable kernel dominates.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

open MeasureTheory Metric

theorem scaled_integral_bound (hn : 0 < n) {a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (U V : HeightJet n)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t : ℝ, 0 < t → ‖scaleValue ((1+t)⁻¹ • ((B,γ,a⁻¹,a⁻¹ • U) : ScaledData n) +
      (t / (1+t)) • ((B,γ,0,z⁻¹ • V) : ScaledData n))‖ ≤ C) :
    ‖a^n * ∫ t in Ioi (0 : ℝ), z * jetDensity B γ (U + t • V)‖ ≤ C := by
  have hi : IntegrableOn (fun t : ℝ => 1 / (1+t)^2) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), 1 / (1+t)^2) = ∫ _ in (0:ℝ)..1, (1:ℝ) :=
    substitute (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => mul_one _)
  rw [← integral_scale B γ U V ha hz]
  refine (norm_integral_le_of_norm_le (hi.1.integrable.const_mul C) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have h := hb t ht
    rw [mix_value _ _ _ _ ha hz ht, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
    refine le_trans ((le_div_iff₀' (by positivity : 0 < (1+t)^(n+1))).mpr h) ?_
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left hC (by positivity)
      (pow_le_pow_right₀ (by linarith) (by omega))
  · rw [integral_const_mul, hi.2]
    simp

variable {ι : Type} {l : Filter ι} {B : ι → Matrix (Fin n) (Fin n) ℝ} {γ a z : ι → ℝ}
    {U V : ι → HeightJet n}

theorem eventual_integral_bound (hn : 0 < n) (ha : Tendsto a l atTop)
    (hz : Tendsto z l atTop) {q : ScaledData n} (hq : q.2.2.2.1 ≠ 0)
    (hU : Tendsto (fun j => (B j, γ j, (a j)⁻¹, (a j)⁻¹ • U j)) l (𝓝 q))
    (hV : Tendsto (fun j => (B j, γ j, (0:ℝ), (z j)⁻¹ • V j)) l (𝓝 q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in l,
      ‖a j ^ n * ∫ t in Ioi (0 : ℝ), z j * jetDensity (B j) (γ j) (U j + t • V j)‖ ≤ C := by
  have he := (scaleValue_continuous hq).norm.tendsto.eventually
    (gt_mem_nhds (lt_add_one ‖scaleValue q‖))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨‖scaleValue q‖ + 1, by positivity, ?_⟩
  filter_upwards [ha.eventually (eventually_gt_atTop 0), hz.eventually (eventually_gt_atTop 0),
    hU.eventually (ball_mem_nhds q hr), hV.eventually (ball_mem_nhds q hr)] with j hj hj' hu hv
  apply scaled_integral_bound hn hj hj' _ _ _ _ (by positivity)
  intro t ht
  exact (h _ (convex_ball q r hu hv (by positivity) (by positivity) (by field_simp))).le

end Ray
end KneserPoulsen
