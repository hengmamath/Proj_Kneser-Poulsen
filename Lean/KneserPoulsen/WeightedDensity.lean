module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Integrating the positive part of a real density over a parameter space.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory

namespace KneserPoulsen

open scoped ENNReal

variable {Y : Type} [MeasurableSpace Y] {m : Measure Y} {f : Y → ℝ}

/-- Use the positive part. The application to the shifted graph is
nonnegative almost everywhere. -/
def weightedDensity (m : Measure Y) (f : Y → ℝ) : Measure Y :=
  m.withDensity (fun y => ENNReal.ofReal (f y))

namespace weightedDensity

theorem finite (hf : Integrable f m) : IsFiniteMeasure (weightedDensity m f) :=
  isFiniteMeasure_withDensity hf.lintegral_lt_top.ne

theorem apply (hf : AEMeasurable f m) (g : Y → ℝ) :
    (∫ y, g y ∂weightedDensity m f) = ∫ y, g y * max (f y) 0 ∂m := by
  rw [weightedDensity,integral_withDensity_eq_integral_toReal_smul₀
    hf.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,mul_comm, ENNReal.toReal_ofReal']

theorem pairing (hf : AEMeasurable f m) (hn : ∀ᵐ y ∂m, 0 ≤ f y) (g : Y → ℝ) :
    (∫ y, g y ∂weightedDensity m f) = ∫ y, g y * f y ∂m := by
  rw [apply hf]
  apply integral_congr_ae
  filter_upwards [hn] with y hy
  rw [max_eq_left hy]

theorem real (hf : AEMeasurable f m) (hn : ∀ᵐ y ∂m, 0 ≤ f y) {U : Set Y}
    (hU : MeasurableSet U) :
    (weightedDensity m f).real U = ∫ y, U.indicator (fun _ => (1:ℝ)) y * f y ∂m := by
  rw [← integral_indicator_one hU]
  exact pairing hf hn _

end weightedDensity
end KneserPoulsen
