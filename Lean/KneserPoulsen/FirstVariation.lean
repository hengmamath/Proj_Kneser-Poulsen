module

public import KneserPoulsen.SmoothTests
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# §8.3. Extracting an almost-everywhere density bound

A signed variation is represented by the difference of two positive finite
measures. The order of these measures is proved before passing to their
Radon–Nikodym derivatives. The singular part is allowed to be nonzero.
-/

public section
open MeasureTheory Set Filter
open scoped Topology

namespace KneserPoulsen

theorem rnDeriv_le_of_measure_le {X : Type} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m : Measure X) [IsFiniteMeasure m] (h : ν ≤ μ) :
    ∀ᵐ θ ∂m, (ν.rnDeriv m θ).toReal ≤ (μ.rnDeriv m θ).toReal := by
  have he := Measure.rnDeriv_add (μ - ν) ν m
  rw [Measure.sub_add_cancel_of_le h] at he
  filter_upwards [he, Measure.rnDeriv_ne_top μ m] with θ hθ ht
  refine ENNReal.toReal_mono ht ?_
  rw [hθ, Pi.add_apply]
  exact le_add_self

variable {n : ℕ} {w : C(Sphere n, ℝ)} {B : C(Sphere n, ℝ) → ℝ}

theorem measure_order_of_minimum {μ ν : Measure (Sphere n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmin : ∀ ψ, SmoothTest ψ → ∀ᶠ σ : ℝ in 𝓝[>] 0, B w ≤ B (w - σ • ψ))
    (hderiv : ∀ ψ, SmoothTest ψ → HasDerivAt (fun σ : ℝ => B (w - σ • ψ))
      ((∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν) 0) : ν ≤ μ := by
  refine measure_le_of_smoothTests fun ψ hψ => sub_nonneg.mp ?_
  apply ge_of_tendsto (hderiv ψ hψ).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, hmin ψ hψ] with σ hσ h
  simp only [zero_add, zero_smul, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hσ)) (sub_nonneg.mpr h)

/-- The regular part of the first variation has density at least zero.
The identification with the polynomial density is an explicit input. -/
theorem density_of_minimum {μ ν : Measure (Sphere n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {m : Measure (Sphere n)} [IsFiniteMeasure m]
    {ε : ℝ} {density : Sphere n → ℝ}
    (hmin : ∀ ψ, SmoothTest ψ → ∀ᶠ σ : ℝ in 𝓝[>] 0, B w ≤ B (w - σ • ψ))
    (hderiv : ∀ ψ, SmoothTest ψ → HasDerivAt (fun σ : ℝ => B (w - σ • ψ))
      ((∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν) 0)
    (hid : ∀ᵐ θ ∂m, density θ - ε = (μ.rnDeriv m θ).toReal - (ν.rnDeriv m θ).toReal) :
    ∀ᵐ θ ∂m, ε ≤ density θ := by
  filter_upwards [hid, rnDeriv_le_of_measure_le m (measure_order_of_minimum hmin hderiv)]
    with θ h hh
  exact sub_nonneg.mp (h.symm ▸ sub_nonneg.mpr hh)

end KneserPoulsen
