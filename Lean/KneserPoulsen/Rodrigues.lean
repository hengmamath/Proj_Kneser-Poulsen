module

public import KneserPoulsen.LegendreCoefficients
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §2.1. Normalized Rodrigues identity in all lower dimensions

For equal eigenvalues use the derivative of order 2n-m of (X²-d²)ⁿ.
The derivative identity and the value at zero determine the entire
polynomial. This also works for d = 0.
-/

@[expose] public section
noncomputable section
open Polynomial
open scoped Polynomial

namespace KneserPoulsen

def equalEigenvalues (n m : ℕ) (d : ℝ) : ℝ[X] := Polar.diagonal (legendreWeight n d) m

theorem eval_equalEigenvalues (n m : ℕ) (d x : ℝ) :
    (equalEigenvalues n m d).eval x = eigenPolynomial n (Multiset.replicate m x) d :=
  Polar.diagonal_eval _ _ _

theorem monic_equalEigenvalues (n m : ℕ) (d : ℝ) : (equalEigenvalues n m d).Monic :=
  Polar.monic (legendreWeight_zero n d) m

theorem degree_equalEigenvalues (n m : ℕ) (d : ℝ) : (equalEigenvalues n m d).natDegree = m :=
  Polar.natDegree (legendreWeight_zero n d) m

def rodrigues (n m : ℕ) (d : ℝ) : ℝ[X] :=
  C ((m.factorial : ℝ) / (2 * n).factorial) *
    derivative^[2 * n - m] ((X ^ 2 - C (d ^ 2)) ^ n)

theorem value_rodrigues {n m : ℕ} (hm : m ≤ n) (d : ℝ) :
    (rodrigues n m d).eval 0 = legendreWeight n d m := by
  have he : (X ^ 2 - C (d ^ 2)) ^ n = expand ℝ 2 ((X + C (-(d ^ 2))) ^ n) := by
    rw [map_pow (expand ℝ 2), map_add, expand_X, expand_C, map_neg, sub_eq_add_neg]
  rw [rodrigues, eval_mul, eval_C, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul, he]
  by_cases hm' : 2 ∣ m
  · obtain ⟨k, rfl⟩ := hm'
    have hk : k ≤ n := by omega
    rw [show 2 * n - 2 * k = 2 * (n - k) by omega, coeff_expand_mul' (by decide),
      coeff_X_add_C_pow, Nat.choose_symm hk, Nat.sub_sub_self hk, legendreWeight_even,
      c_formula hk, pow_mul, show -(d ^ 2) = (-1) * d ^ 2 by ring, mul_pow]
    ring
  · have hn : ¬2 ∣ 2 * n - m := by omega
    rw [coeff_expand (by decide), ite_eq_right hn, legendreWeight, ite_eq_right hm', mul_zero, mul_zero]

theorem derivative_rodrigues {n m : ℕ} (hm : m + 1 ≤ n) (d : ℝ) :
    derivative (rodrigues n (m + 1) d) = (m + 1 : ℕ) * rodrigues n m d := by
  rw [rodrigues, derivative_C_mul, ← Function.iterate_succ_apply' (derivative : ℝ[X] → ℝ[X]),
    show (2 * n - (m + 1)).succ = 2 * n - m by omega, rodrigues, Nat.factorial_succ,
    Nat.cast_mul, mul_div_assoc, map_mul, C_eq_natCast, mul_assoc]

theorem equalEigenvalues_rodrigues {n m : ℕ} (hm : m ≤ n) (d : ℝ) :
    equalEigenvalues n m d = rodrigues n m d := by
  induction m with
  | zero =>
    have he : (rodrigues n 0 d).natDegree ≤ 0 := by
      rw [rodrigues]
      apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add]
      apply (natDegree_iterate_derivative _ _).trans
      rw [natDegree_pow, natDegree_X_pow_sub_C, Nat.mul_comm]
      omega
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he), coeff_zero_eq_eval_zero,
      value_rodrigues hm]
    rfl
  | succ m ih =>
    have hd : derivative (equalEigenvalues n (m + 1) d - rodrigues n (m + 1) d) = 0 := by
      rw [derivative_sub, derivative_rodrigues hm, ← ih (by omega), equalEigenvalues,
        Polar.derivative_diagonal]
      exact sub_self _
    have he := eq_C_of_derivative_eq_zero hd
    rw [coeff_zero_eq_eval_zero, eval_sub, value_rodrigues hm,
      equalEigenvalues, Polar.diagonal_zero, sub_self, map_zero] at he
    exact sub_eq_zero.mp he

theorem equalEigenvalues_splits {n m : ℕ} (hm : m ≤ n) (d : ℝ) :
    (equalEigenvalues n m d).Splits := by
  rw [equalEigenvalues_rodrigues hm, rodrigues,
    show X ^ 2 - C (d ^ 2) = (X - C d) * (X + C d) by rw [map_pow]; ring]
  exact ((((Splits.X_sub_C d).mul (Splits.X_add_C d)).pow n).iterate_derivative _).C_mul _

end KneserPoulsen
