module

public import KneserPoulsen.MatrixGradient
import Mathlib.Tactic.LinearCombination

/-!
# A differential recurrence for the numerator of the ray integral

Apply the polynomial product rule in two orders to the Rodrigues
polynomial. This avoids extracting power-series coefficients.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

theorem iterate_quad (n : ℕ) (f : ℝ[X]) :
    derivative^[n+1] (f * (X^2 - 1)) =
    (X^2 - 1) * derivative^[n+1] f +
      ((n+1 : ℕ) : ℝ[X]) * X * derivative^[n] f + ((n+1 : ℕ) : ℝ[X]) * derivative^[n] (f * X) := by
  rw [mul_sub, mul_one, sq, ← mul_assoc, iterate_derivative_sub,
    iterate_derivative_mul_X, iterate_derivative_mul_X, Nat.add_sub_cancel,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem iterate_power (n : ℕ) :
    derivative^[n+1] ((X^2 - 1 : ℝ[X])^(n+1)) =
    2 * ((n+1 : ℕ) : ℝ[X]) * derivative^[n] ((X^2 - 1 : ℝ[X])^n * X) := by
  have h : derivative ((X^2 - 1 : ℝ[X])^(n+1)) =
      C (2 * (n+1 : ℕ) : ℝ) * ((X^2 - 1 : ℝ[X])^n * X) := by
    rw [derivative_pow_succ, derivative_sub, derivative_one, sub_zero, derivative_X_pow,
      map_mul, C_eq_natCast, map_ofNat]
    norm_num
    ring
  rw [Function.iterate_succ_apply, h, iterate_derivative_C_mul, map_mul, C_eq_natCast,
    map_ofNat]

theorem rodrigues_step (n : ℕ) :
    derivative^[n+1] ((X^2 - 1 : ℝ[X])^(n+1)) = 2 *
      ((X^2 - 1) * derivative^[n+1] ((X^2 - 1 : ℝ[X])^n) +
        ((n+1 : ℕ) : ℝ[X]) * X * derivative^[n] ((X^2 - 1 : ℝ[X])^n)) := by
  have h := iterate_quad n ((X^2 - 1 : ℝ[X])^n)
  rw [← pow_succ] at h
  linear_combination 2 * h - iterate_power n

theorem legendre_step (n : ℕ) (x : ℝ) :
    (2*n+1 : ℝ) * (equalEigenvalues (n+1) (n+1) 1).eval x =
      (x^2 - 1) * (derivative (equalEigenvalues n n 1)).eval x +
      (n+1 : ℝ) * x * (equalEigenvalues n n 1).eval x := by
  have hfac : ((2 * (n + 1)).factorial : ℝ) =
      (2*n+2 : ℝ) * (2*n+1) * (2*n).factorial := by
    rw [show 2 * (n+1) = 2*n+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ (2*n)]
    push_cast
    ring
  have he : ((n+1).factorial : ℝ) = (n+1 : ℝ) * n.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [equalEigenvalues_rodrigues le_rfl, equalEigenvalues_rodrigues le_rfl,
    rodrigues, rodrigues, show 2 * (n+1) - (n+1) = n+1 by omega,
    show 2*n-n = n by omega, one_pow, map_one, rodrigues_step, derivative_C_mul,
    ← Function.iterate_succ_apply' (derivative : ℝ[X] → ℝ[X])]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_add, eval_one,
    eval_ofNat, eval_natCast, hfac, he, Nat.cast_add, Nat.cast_one]
  field_simp

end Ray
end KneserPoulsen
