module

public import KneserPoulsen.ExtendedCost
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
§7.1. The radial kernel and its marginal

A Gamma integral and a Euclidean Gaussian integral compute the full
normalization and each slice, including the dependence on the height.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat
open scoped RealInnerProductSpace

namespace PointCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a p t : ℝ}

def gammaKernel (a p t : ℝ) (x : E) := t ^ (p-1) * exp (-((a+‖x‖^2)*t))

theorem gamma_slice (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a p : ℝ) (ht : 0 < t) :
    (∫ x : E, gammaKernel a p t x) =
      π ^ ((Module.finrank ℝ E : ℝ)/2) *
        (t ^ ((p - (Module.finrank ℝ E : ℝ)/2) - 1) * exp (-(a*t))) := by
  have he (x : E) : gammaKernel a p t x = t ^ (p-1) * exp (-(a*t)) * exp (-t * ‖x‖^2) := by
    rw [mul_assoc, ← Real.exp_add, gammaKernel]
    ring_nf
  simp_rw [he]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht,
    Real.div_rpow pi_pos.le ht.le, sub_right_comm p, Real.rpow_sub ht (p-1)]
  ring

theorem gamma_slice_integral (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ha : 0 < a) (hp : (Module.finrank ℝ E : ℝ) / 2 < p) :
    (∫ t in Ioi 0, ∫ x : E, gammaKernel a p t x) =
      π ^ ((Module.finrank ℝ E : ℝ)/2) *
        ((1/a) ^ (p - (Module.finrank ℝ E : ℝ)/2) * Real.Gamma (p - (Module.finrank ℝ E : ℝ)/2)) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hp) ha, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => gamma_slice E _ _ ht

theorem gamma_integrable (ha : 0 < a) (hp : (Module.finrank ℝ E : ℝ) / 2 < p) :
    Integrable (Function.uncurry (gammaKernel a p (E := E)))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hg := Real.Gamma_pos_of_pos (sub_pos.mpr hp)
  have hm : Measurable (Function.uncurry (gammaKernel a p (E := E))) := by
    unfold Function.uncurry gammaKernel
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply Integrable.of_integral_ne_zero
    change (∫ x : E, gammaKernel a p t x) ≠ 0
    rw [gamma_slice E _ _ (show 0 < t from ht)]
    have ht' : 0 < t := ht
    positivity
  · apply Integrable.of_integral_ne_zero
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => ∫ x : E, gammaKernel a p t x)
      (by
        intro t ht
        have ht' : 0 < t := ht
        exact integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg
          (show 0 ≤ gammaKernel a p t x by unfold gammaKernel; positivity)))]
    rw [gamma_slice_integral E ha hp]
    positivity

theorem kernel_integral (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ha : 0 < a) (hp : (Module.finrank ℝ E : ℝ) / 2 < p) :
    (∫ x : E, (a + ‖x‖ ^ 2) ^ (-p)) =
      π ^ ((Module.finrank ℝ E : ℝ)/2) * Real.Gamma (p - (Module.finrank ℝ E : ℝ)/2) /
        Real.Gamma p * a ^ ((Module.finrank ℝ E : ℝ)/2 - p) := by
  have hp' := lt_of_le_of_lt (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / 2) hp
  have hg := Real.Gamma_pos_of_pos hp'
  have he (x : E) : (∫ t in Ioi 0, gammaKernel a p t x) =
      (a + ‖x‖ ^ 2) ^ (-p) * Real.Gamma p := by
    unfold gammaKernel
    have h : 0 < a + ‖x‖ ^ 2 := by positivity
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp' h, one_div, Real.inv_rpow h.le,
      Real.rpow_neg h.le]
  have hi := integral_integral_swap (gamma_integrable ha hp)
  rw [gamma_slice_integral E ha hp] at hi
  simp_rw [he] at hi
  rw [integral_mul_const, one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_sub] at hi
  apply mul_right_cancel₀ hg.ne'
  rw [← hi]
  field_simp

end PointCap
end KneserPoulsen
