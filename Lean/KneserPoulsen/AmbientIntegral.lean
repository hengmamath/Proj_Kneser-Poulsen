module

public import KneserPoulsen.RaySubstitution

/-!
# The scalar integral of Section 3.4 in the original ray variable

The slope parameter can be any real number. The geometric specialization
uses coth ρ. The conclusion includes integrability on the positive ray.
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

def rayLength (d l t : ℝ) := Real.sqrt (d^2 + 2*l*t + t^2)

theorem rayLength_pos (h : |l| < d) (t : ℝ) : 0 < rayLength d l t := by
  have hp : 0 < d^2 - l^2 := sub_pos.mpr (sq_lt_sq.mpr (h.trans_le (le_abs_self d)))
  exact Real.sqrt_pos.mpr (by linarith [sq_nonneg (l+t)])

theorem compact_length (d l : ℝ) (ht : 0 < t) :
    Real.sqrt (radicand d l (fraction t)) = (1+t)⁻¹ * rayLength d l t := by
  have he : radicand d l (fraction t) = ((1+t)⁻¹)^2 * (d^2 + 2*l*t + t^2) := by
    unfold radicand fraction
    field_simp
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), rayLength]

theorem compact_integrand_eq (n : ℕ) (d l b : ℝ) (ht : 0 < t) :
    1 / (1+t)^2 * compactIntegrand n d l b (fraction t) =
      quotient (n+1) (d+b*t) (rayLength d l t) := by
  have he : 1 - fraction t = (1+t)⁻¹ := by unfold fraction; field_simp; ring
  have hf : d*(1+t)⁻¹ + b*fraction t = (1+t)⁻¹ * (d+b*t) := by
    unfold fraction
    field_simp
  rw [compactIntegrand, compact_length _ _ ht, he, hf, quotient_scale _ _ _ (by positivity)]
  rw [one_div, ← inv_pow, ← mul_assoc, ← pow_add, show 2+n=n+1+1 by omega]
  exact mul_div_cancel₀ _ (by positivity)

def scalarDensity (n : ℕ) (d l b t : ℝ) : ℝ :=
  matrixPolynomial n ((d+t*b) • (1 : Matrix (Fin n) (Fin n) ℝ)) (rayLength d l t) /
    rayLength d l t ^ (2*n+1)

theorem ambient_integral (hn : 0 < n) (h : |l| < d) (b : ℝ) :
    IntegrableOn (scalarDensity n d l b) (Ioi 0) volume ∧
    (∫ t in Ioi (0 : ℝ), scalarDensity n d l b t) =
      ((n-1).factorial : ℝ) / (2*n-1).doubleFactorial * ((1+b)/(d+l))^n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he (t : ℝ) (ht : 0 < t) :
      1 / (1+t)^2 * compactIntegrand m d l b (fraction t) = scalarDensity (m+1) d l b t := by
    rw [compact_integrand_eq _ _ _ _ ht, quotient_eq _ _ (rayLength_pos h t), mul_comm b t,
      scalarDensity]
  obtain ⟨hi, hi'⟩ := substitute (compactIntegrable m b h) he
  refine ⟨hi, hi'.trans ?_⟩
  rw [compact_evaluation m b h, value, Nat.succ_sub_one,
    show 2*m.succ - 1 = 2*m+1 by omega]

end Ray
end KneserPoulsen
