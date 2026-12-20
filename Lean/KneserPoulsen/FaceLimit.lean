module

public import KneserPoulsen.FaceBound
public import KneserPoulsen.RationalMoments

/-!
# Passing to the limit in a fixed pair of faces

The complex determinant has an integrable bound independent of the
compact parameters. The same estimate makes both end caps vanish.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ}

theorem cap_vanish (h : NormalLine ζ) (hn : 2 ≤ n) (a b : Fin n → ℝ) (r s u v : ℝ) :
    Tendsto (fun L : ℝ => cap (pull ζ) a b r s u v L - cap (pull ζ) a b r s u v (-L))
      atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := cap_bound h hn a b r s u v
  have hl : Tendsto (fun L : ℝ => M*(1+L^2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using (tendsto_atTop_add_const_left atTop (1:ℝ)
      (tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ)))).inv_tendsto_atTop.const_mul M
  have h₁ := squeeze_zero_norm hM hl
  have h₂ : Tendsto (fun L : ℝ => cap (pull ζ) a b r s u v (-L)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun L => by simpa only [neg_sq] using hM (-L)) hl
  simpa only [sub_zero] using h₁.sub h₂

theorem line_limit {F : ℝ → ℂ} {C : ℝ} (hf : Continuous F)
    (hb : ∀ t, ‖F t‖ ≤ C*(1+t^2)⁻¹) :
    (∀ L : ℝ, ‖∫ t in Icc (-L) L, F t‖ ≤ C*Real.pi) ∧
      Tendsto (fun L : ℝ => ∫ t in Icc (-L) L, F t) atTop (𝓝 (∫ t : ℝ, F t)) := by
  have hi := integrable_inv_one_add_sq.const_mul C
  have hj := hi.mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  constructor
  · intro L
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => norm_nonneg _) hj.norm).trans
    simpa only [integral_const_mul, integral_univ_inv_one_add_sq] using
      integral_mono hj.norm hi (show (fun t => ‖F t‖) ≤ fun t => C*(1+t^2)⁻¹ from hb)
  · apply (intervalIntegral_tendsto_integral hj tendsto_neg_atTop_atBot
      (tendsto_id : Tendsto (fun L : ℝ => L) atTop atTop)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    rw [id_eq, intervalIntegral.integral_of_le (neg_le_self hL), integral_Icc_eq_integral_Ioc]

theorem limit_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) {F : ℝ → X → ℂ} {f : X → ℂ} {C : ℝ}
    (hc : ∀ L, Continuous (F L)) (hb : ∀ x ∈ K, ∀ L, ‖F L x‖ ≤ C)
    (hl : ∀ x ∈ K, Tendsto (fun L => F L x) atTop (𝓝 (f x))) :
    (∀ L, ‖∫ x in K, F L x ∂μ‖ ≤ C * μ.real K) ∧
      Tendsto (fun L => ∫ x in K, F L x ∂μ) atTop (𝓝 (∫ x in K, f x ∂μ)) := by
  refine ⟨fun L => norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    (fun x hx => hb x hx L), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun L => (hc L).aestronglyMeasurable) (Eventually.of_forall ?_)
    (integrableOn_const hK.measure_lt_top.ne) ?_
  · intro L
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hb x hx L
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hl x hx

end Stokes
end KneserPoulsen
