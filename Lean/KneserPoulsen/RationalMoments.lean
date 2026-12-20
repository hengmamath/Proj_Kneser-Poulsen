module

public import KneserPoulsen.SmoothDensity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rational moments in the determinant integral of Section 3.2

Both the moments and the integration-by-parts primitive are controlled
on the whole real line, including the origin.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

namespace SeriesIntegral

variable {j k : ℕ}

def term (n j : ℕ) (x : ℝ) : ℝ := x^j / (1+x^2)^(n+1)

def moment (n j : ℕ) : ℝ := ∫ x : ℝ, term n j x

theorem continuous_term (n j : ℕ) : Continuous (term n j) :=
  (continuous_id.pow _).div (by fun_prop) fun x => by dsimp; positivity

theorem term_bound (hj : j ≤ n) (x : ℝ) :
    ‖term n j x‖ ≤ (1+x^2)⁻¹ := by
  have ha : |x| ≤ 1+x^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)],
    by nlinarith [sq_nonneg (x-1)]⟩
  rw [term, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : 0 < (1+x^2)^(n+1)),
    div_le_iff₀ (by positivity), pow_succ' (1+x^2) n, inv_mul_cancel_left₀ (by positivity)]
  exact (pow_le_pow_left₀ (abs_nonneg _) ha _).trans
    (pow_le_pow_right₀ (by nlinarith) hj)

theorem integrable_term (hj : j ≤ n) : Integrable (term n j) :=
  integrable_inv_one_add_sq.mono' (continuous_term _ _).aestronglyMeasurable
    (Eventually.of_forall (term_bound hj))

theorem moment_zero_pos (n : ℕ) : 0 < moment n 0 :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) (continuous_term _ _)
    (integrable_term (Nat.zero_le n)) (fun x => by simp only [term, Pi.zero_apply, pow_zero]; positivity)
    (by simp [term])

theorem moment_odd (n k : ℕ) : moment n (2*k+1) = 0 := by
  have he : (fun x : ℝ => term n (2*k+1) (-x)) = fun x => -term n (2*k+1) x := by
    funext x
    rw [term, term, Odd.neg_pow (by exact ⟨k,rfl⟩ : Odd (2*k+1)), neg_sq, neg_div]
  have h := integral_neg_eq_self (term n (2*k+1)) volume
  rw [he, integral_neg] at h
  unfold moment
  linarith

theorem tendsto_term (hj : j ≤ n) {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => x^2) l atTop) :
    Tendsto (term n j) l (𝓝 0) :=
  squeeze_zero_norm (term_bound hj) (tendsto_atTop_add_const_left _ 1 hl).inv_tendsto_atTop

theorem term_deriv (n k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y^(2*k+1) / (1+y^2)^(n+1))
      ((2*(k:ℝ)+1) * term (n+1) (2*k) x -
        (2*((n:ℝ)+1)-2*k-1) * term (n+1) (2*(k+1)) x) x := by
  have h := ((hasDerivAt_id' x).fun_pow (2*k+1)).div
    ((((hasDerivAt_id' x).fun_pow 2).const_add 1).fun_pow (n+1)) (by dsimp; positivity)
  apply h.congr_deriv
  simp only [term, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hx : 0 < 1+x^2 := by positivity
  field_simp
  ring

theorem moment_step (hk : 2*(k+1) ≤ n) :
    moment n (2*(k+1)) = (2*(k:ℝ)+1) / (2*n-2*k-1) * moment n (2*k) := by
  obtain _ | n := n
  · omega
  have hi := ((integrable_term (by omega : 2*k ≤ n+1)).const_mul (2*(k:ℝ)+1)).sub
    ((integrable_term hk).const_mul (2*((n:ℝ)+1)-2*k-1))
  have h₁ : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
  have h₂ : Tendsto (fun x : ℝ => x^2) atBot atTop := by
    simpa only [Function.comp_def, neg_sq] using h₁.comp tendsto_neg_atBot_atTop
  have h := integral_of_hasDerivAt_of_tendsto (term_deriv n k) hi
    (tendsto_term (by omega : 2*k+1 ≤ n) h₂) (tendsto_term (by omega : 2*k+1 ≤ n) h₁)
  simp only [integral_sub ((integrable_term (by omega : 2*k ≤ n+1)).const_mul _)
    ((integrable_term hk).const_mul _), integral_const_mul, sub_self] at h
  have hn : (2:ℝ)*(k+1) ≤ (n:ℝ)+1 := by exact_mod_cast hk
  rw [Nat.cast_succ, div_mul_eq_mul_div, eq_div_iff (by linarith)]
  unfold moment
  linarith

theorem moment_even (hk : 2*k ≤ n) : (-1:ℝ)^k * moment n (2*k) = c n k * moment n 0 := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    rw [pow_succ, moment_step hk, c, mul_assoc _ (c n k), ← ih (by omega)]
    ring

theorem imaginary_moment (hj : j ≤ n) (d : ℝ) :
    (-(Complex.I * d))^j * (moment n j : ℂ) =
      (legendreWeight n d j : ℂ) * (moment n 0 : ℂ) := by
  rcases Nat.even_or_odd j with ⟨k,h⟩ | ⟨k,h⟩
  · rw [← two_mul] at h
    subst j
    rw [legendreWeight_even, Complex.ofReal_mul, Complex.ofReal_pow, neg_mul_eq_neg_mul,
      mul_pow, pow_mul, neg_sq, Complex.I_sq]
    have he := congrArg Complex.ofReal (moment_even hj)
    push_cast at he
    linear_combination (d:ℂ)^(2*k)*he
  · subst j
    rw [moment_odd, legendreWeight, ite_eq_right (by omega)]
    simp

end SeriesIntegral
end KneserPoulsen
