module

public import KneserPoulsen.RayLegendre
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normalization and differentiation of the scalar matrix density

The homogeneity of the full matrix polynomial reduces the quotient to
a one-variable polynomial evaluated at the ratio of the two scalars.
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

def quotient (n : ℕ) (x y : ℝ) : ℝ :=
  (equalEigenvalues n n 1).eval (x / y) / y^(n+1)

theorem quotient_eq (n : ℕ) (x : ℝ) (hy : 0 < y) :
    quotient n x y = matrixPolynomial n (x • (1 : Matrix (Fin n) (Fin n) ℝ)) y / y^(2*n+1) := by
  have h := (matrixForm_direction (le_refl n)).homogeneous y (scalarPair n (x/y) 1)
  rw [scalarPair_smul, mul_one, mul_div_cancel₀ _ hy.ne'] at h
  change matrixPolynomial n (x • (1 : Matrix (Fin n) (Fin n) ℝ)) y =
    y^n * matrixPolynomial n ((x / y) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 at h
  rw [h, matrixPolynomial_scalar, quotient, show 2*n+1 = n+(n+1) by omega, pow_add y n (n+1),
    mul_div_mul_left _ _ (pow_ne_zero _ hy.ne')]

theorem quotient_one (x : ℝ) (hy : 0 < y) : quotient 1 x y = x / y^3 := by
  have h : equalEigenvalues 1 1 1 = X := by
    rw [equalEigenvalues_rodrigues le_rfl, rodrigues]
    norm_num [Nat.factorial, derivative_X_pow]
    ring_nf
    rw [← map_mul]
    norm_num
  rw [quotient, h, eval_X, div_div]
  field_simp

theorem quotient_scale (n : ℕ) (x y : ℝ) (ha : a ≠ 0) :
    quotient n (a*x) (a*y) = quotient n x y / a^(n+1) := by
  rw [quotient, mul_div_mul_left _ _ ha, quotient, mul_pow, mul_comm (a ^ _), div_div]

theorem quotient_deriv (n : ℕ) {f g : ℝ → ℝ} (hf : HasDerivAt f t a)
    (hg : HasDerivAt g (t * f a / g a) a) (hp : 0 < g a) :
    HasDerivAt (fun u => quotient n (f u) (g u))
      (-(2*n+1 : ℝ) * t * quotient (n+1) (f a) (g a)) a := by
  have hd := (((equalEigenvalues n n 1).hasDerivAt _).comp a
    (hf.fun_div hg hp.ne')).fun_div (hg.fun_pow (n+1)) (pow_ne_zero _ hp.ne')
  unfold quotient
  convert hd using 1 <;> simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  rw [show -(2*n+1 : ℝ) * t * ((equalEigenvalues (n+1) (n+1) 1).eval (f a / g a) /
      g a^(n+1+1)) = -t * ((2*n+1 : ℝ) *
        (equalEigenvalues (n+1) (n+1) 1).eval (f a / g a)) / g a^(n+1+1) by ring,
    legendre_step]
  simp only [pow_succ]
  field_simp
  ring

end Ray
end KneserPoulsen
