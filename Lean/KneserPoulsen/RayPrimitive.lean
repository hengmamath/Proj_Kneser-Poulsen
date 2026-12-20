module

public import KneserPoulsen.RayCompact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The initial integral in Section 3.4

A linear numerator divided by the square root is a primitive after
multiplication of the integrand by the positive factor d²-l².
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

variable {a x y l r b : ℝ}

open MeasureTheory

theorem compactIntegrable (n : ℕ) (b : ℝ) (h : |l| < d) :
    IntervalIntegrable (compactIntegrand n d l b) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact compactIntegrand_continuous n b h

def primitive (d l b t : ℝ) : ℝ :=
  ((d-l*b)*t + (l*d-d^2*b)*(1-t)) / Real.sqrt (radicand d l t)

theorem radicand_deriv (d l t : ℝ) :
    HasDerivAt (radicand d l) (2 * (-d^2 * (1-t) + l*(1-2*t) + t)) t := by
  have h := (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hf := (((h.fun_pow 2).const_mul (d^2)).add
    (((hasDerivAt_id' t).const_mul (2*l)).mul h)).add ((hasDerivAt_id' t).fun_pow 2)
  unfold radicand
  convert hf using 1
  norm_num
  ring

theorem primitive_deriv (h : |l| < d) (b : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (primitive d l b) ((d^2 - l^2) * compactIntegrand 0 d l b t) t := by
  have hr := radicand_pos h ht
  have hp := Real.sqrt_pos.mpr hr
  have hg := (radicand_deriv d l t).sqrt hr.ne'
  rw [mul_div_mul_left _ _ (two_ne_zero (α := ℝ))] at hg
  have hf := ((hasDerivAt_id' t).const_mul (d-l*b)).add
    (((hasDerivAt_id' t).const_sub 1).const_mul (l*d-d^2*b))
  rw [compactIntegrand, pow_zero, one_mul, quotient_one _ hp]
  unfold primitive
  convert hf.fun_div hg hp.ne' using 1
  simp only [Pi.add_apply]
  field_simp
  rw [Real.sq_sqrt hr.le]
  unfold radicand
  ring

theorem compact_initial (h : |l| < d) (b : ℝ) :
    (∫ t in (0 : ℝ)..1, compactIntegrand 0 d l b t) = (1 + b) / (d + l) := by
  have hd := (abs_nonneg _).trans_lt h
  have hd' : 0 < d + l := by linarith [(abs_lt.mp h).1]
  have hp : 0 < d^2 - l^2 := sub_pos.mpr (sq_lt_sq.mpr (h.trans_le (le_abs_self d)))
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive d l b) (f' := fun t => (d^2 - l^2) * compactIntegrand 0 d l b t)
    (a := 0) (b := 1) (fun t ht => primitive_deriv h b
      (by rwa [uIcc_of_le zero_le_one] at ht))
    ((compactIntegrable 0 b h).const_mul _)
  apply mul_left_cancel₀ hp.ne'
  rw [intervalIntegral.integral_const_mul] at hs
  rw [hs]
  simp only [primitive, radicand, sub_self, zero_pow two_ne_zero, mul_zero, mul_one, one_pow,
    add_zero, zero_add, sub_zero, Real.sqrt_one, Real.sqrt_sq hd.le, div_one]
  field_simp
  ring

end Ray
end KneserPoulsen
