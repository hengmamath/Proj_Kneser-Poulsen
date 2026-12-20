module

public import KneserPoulsen.RadialKernel

/-!
# §10.2. Vanishing of all derivatives at a zero of a nonnegative convolution

If a nonnegative convolution vanishes at x, the second factor vanishes on
x minus the closed support of the kernel. The closed support cannot grow
when differentiating the kernel.
-/

public section
open MeasureTheory Set ContinuousLinearMap
open scoped ContDiff Convolution

namespace KneserPoulsen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem flat_convolution {g : E → ℝ} (hg : Continuous g) (x : E) (k : ℕ)
    {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] ℝ →L[ℝ] H) {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hzero : ∀ y ∈ tsupport f, g (x - y) = 0) :
    iteratedFDeriv ℝ k (f ⋆[L, volume] g) x = 0 := by
  induction k generalizing F H with
  | zero =>
    ext m
    rw [iteratedFDeriv_zero_apply, convolution_def]
    have he : (fun t => L (f t) (g (x - t))) = (fun _ => (0 : H)) := by
      funext t
      by_cases ht : f t = 0
      · simp [ht]
      rw [hzero _ (subset_tsupport _ ht), map_zero]
    simp only [he, integral_zero, zero_apply]
  | succ k ih =>
    have hderiv : (fun y => fderiv ℝ (f ⋆[L, volume] g) y) =
        (fderiv ℝ f ⋆[precompL E L, volume] g) := by
      funext y
      exact (hc.hasFDerivAt_convolution_left L (hf.of_le (by simp)) hg.locallyIntegrable y).fderiv
    ext m
    rw [iteratedFDeriv_succ_apply_right, hderiv,
      ih (precompL E L) (hf.fderiv_right (by simp)) (hc.fderiv ℝ)
        (fun y hy => hzero y (tsupport_fderiv_subset ℝ hy))]
    simp

theorem RadialKernel.flat_average {η : ℝ} (φ : RadialKernel E η) {g : E → ℝ}
    (hg : Continuous g) (hn : ∀ t, 0 ≤ g t) {x : E} (hx : φ.average g x 1 = 0) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z => φ.average g z 1) x = 0 := by
  have hzero : ∀ y ∈ tsupport φ.density, g (x - y) = 0 := by
    have hcont : Continuous (fun y => g (x - y)) :=
      hg.comp (continuous_const.sub continuous_id)
    refine closure_minimal (t := {y | g (x - y) = 0}) ?_ (isClosed_eq hcont continuous_const)
    intro y hy
    change g (x - y) = 0
    by_contra h
    have hpos : 0 < ∫ t, φ.density t * g (x - t) :=
      (φ.smooth.continuous.mul hcont).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (φ.compact.mul_right (f' := fun y => g (x - y)))
        (fun t => mul_nonneg (φ.nonneg t) (hn _))
        (mul_ne_zero (Function.mem_support.mp hy) h)
    simp only [RadialKernel.average, one_smul] at hx
    exact hpos.ne' hx
  have he : (fun z => φ.average g z 1) = (φ.density ⋆[lsmul ℝ ℝ, volume] g) := by
    funext z
    simp only [RadialKernel.average, one_smul, convolution_lsmul, smul_eq_mul]
  rw [he]
  exact flat_convolution hg x k _ φ.smooth φ.compact hzero

end KneserPoulsen
