module

public import KneserPoulsen.SmoothMaximum

/-!
A smooth convex rounding of the positive part, identically zero on the negative half line.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace SmoothRamp

variable {δ a b x : ℝ}

def ramp (δ x : ℝ) := ∫ t in (0:ℝ)..x, Real.smoothTransition (t/δ)

theorem derivative (δ x : ℝ) :
    HasDerivAt (ramp δ) (Real.smoothTransition (x/δ)) x := by
  have hc := Real.smoothTransition.continuous.comp (continuous_id.div_const δ)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem smooth (δ : ℝ) : ContDiff ℝ ∞ (ramp δ) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (derivative _ _).differentiableAt, ?_⟩
  rw [show deriv (ramp δ) = fun x => Real.smoothTransition (x/δ) from
    funext fun x => (derivative _ _).deriv]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)

theorem slope (δ x : ℝ) : deriv (ramp δ) x ∈ Icc 0 1 := by
  rw [(derivative _ _).deriv]
  exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem convex (hδ : 0 < δ) (x : ℝ) : 0 ≤ deriv (deriv (ramp δ)) x := by
  apply Monotone.deriv_nonneg
  intro a b h
  rw [(derivative _ _).deriv,(derivative _ _).deriv]
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right h hδ.le)

theorem difference (δ : ℝ) (h : a < b) :
    ∃ c ∈ Ioo a b, ramp δ b - ramp δ a = Real.smoothTransition (c/δ) * (b-a) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (ramp δ)
    (fun x => Real.smoothTransition (x/δ)) h (smooth δ).continuous.continuousOn
    (fun _ _ => derivative _ _)
  exact ⟨c,hc,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩

theorem zero (δ : ℝ) : ramp δ 0 = 0 := by simp [ramp]

theorem vanish (hδ : 0 < δ) (hx : x ≤ 0) : ramp δ x = 0 := by
  rcases hx.eq_or_lt with rfl|hx
  · exact zero _
  obtain ⟨c,hc,he⟩ := difference δ hx
  rw [zero,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    hc.2.le hδ.le),zero_mul] at he
  exact (sub_eq_zero.mp he).symm

theorem bounds (δ : ℝ) (hx : 0 < x) : 0 ≤ ramp δ x ∧ ramp δ x ≤ x := by
  obtain ⟨c,_,he⟩ := difference δ hx
  rw [zero,sub_zero,sub_zero] at he
  rw [he]
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) hx.le,
    mul_le_of_le_one_left hx.le (Real.smoothTransition.le_one _)⟩

theorem tail (hδ : 0 < δ) (hx : δ < x) : ramp δ x = ramp δ δ + x - δ := by
  obtain ⟨c,hc,he⟩ := difference δ hx
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr hc.1.le),one_mul] at he
  linarith

theorem approximation (hδ : 0 < δ) (x : ℝ) :
    |ramp δ x - max x 0| ≤ δ := by
  rcases le_or_gt x 0 with hx|hx
  · rw [vanish hδ hx, max_eq_right hx,sub_zero,abs_zero];exact hδ.le
  rw [max_eq_left hx.le,abs_le]
  have h := bounds δ hx
  rcases le_or_gt x δ with hd|hd
  · constructor <;> linarith
  rw [tail hδ hd]
  constructor <;> linarith [(bounds δ hδ).1,(bounds δ hδ).2]

theorem error (hδ : 0 < δ) (x : ℝ) :
    |ramp δ x - x * deriv (ramp δ) x| ≤ δ := by
  rcases le_or_gt x 0 with hx|hx
  · rw [vanish hδ hx, (derivative _ _).deriv,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hx hδ.le),mul_zero,sub_zero,abs_zero]
    exact hδ.le
  rcases le_or_gt x δ with hd|hd
  · obtain ⟨hl,hu⟩ := bounds δ hx
    obtain ⟨ha,hb⟩ := slope δ x
    rw [abs_le]
    constructor <;> linarith [mul_nonneg hx.le ha,mul_le_of_le_one_right hx.le hb]
  rw [(derivative _ _).deriv,Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr hd.le),
    mul_one]
  simpa only [max_eq_left hx.le] using approximation hδ x

end SmoothRamp
end KneserPoulsen
