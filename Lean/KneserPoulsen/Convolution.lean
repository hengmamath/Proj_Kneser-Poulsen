module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # §11.1. Smooth approximation preserving the Lipschitz constant -/

public section
open MeasureTheory Metric ContinuousLinearMap
open scoped ContDiff Convolution

namespace KneserPoulsen

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Average translates against the same nonnegative kernel of mass one.
In particular the Lipschitz bound has no error term. -/
theorem smooth_nonexpansive {f : E → F} (hf : LipschitzWith 1 f) {η : ℝ} (hη : 0 < η) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ LipschitzWith 1 g ∧ ∀ x, dist (g x) (f x) ≤ η := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  let φ : ContDiffBump (0 : E) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  let g : E → F := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hdist : ∀ x y, dist (f x) (f y) ≤ dist x y := by
    simpa using lipschitzWith_iff_dist_le_mul.mp hf
  refine ⟨g, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _
      φ.contDiff_normed hf.continuous.locallyIntegrable
  · have hi : ∀ x : E, Integrable (fun t => φ.normed μ t • f (x - t)) μ :=
      φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
        (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable hf.continuous
    apply LipschitzWith.of_dist_le_mul
    intro x y
    unfold g
    rw [NNReal.coe_one, one_mul, dist_eq_norm_sub, convolution_lsmul, convolution_lsmul,
      ← integral_sub (hi x) (hi y)]
    refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (dist x y)) ?_).trans ?_
    · apply Filter.Eventually.of_forall
      intro t
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t),
        ← dist_eq_norm_sub]
      exact mul_le_mul_of_nonneg_left ((hdist (x - t) (y - t)).trans_eq (dist_sub_right _ _ _))
        (φ.nonneg_normed t)
    · rw [integral_mul_const, φ.integral_normed, one_mul]
  · intro x
    exact φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
      (fun y hy => (hdist y x).trans (mem_ball.mp hy).le)

end KneserPoulsen
