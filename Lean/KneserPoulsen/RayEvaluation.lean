module

public import KneserPoulsen.RayDifferentiation
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Exact evaluation of the compactified ray

The formula is indexed by n+1 to include the first-order integral in
the same induction. The normalization uses the natural double factorial.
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

def value (n : ℕ) (d l b : ℝ) : ℝ :=
  (n.factorial : ℝ) / (2*n+1).doubleFactorial * ((1+b)/(d+l))^(n+1)

theorem ratio_deriv (h : |l| < d) (b : ℝ) :
    HasDerivAt (fun a : ℝ => (1+b) / (d+a+(l+b*a))) (-((1+b)/(d+l))^2) 0 := by
  have hd : 0 < d+l := by linarith [(abs_lt.mp h).1]
  have h₀ := hasDerivAt_id' (0 : ℝ)
  have hg := (h₀.const_add d).fun_add ((h₀.const_mul b).const_add l)
  have ht := (hasDerivAt_const (0 : ℝ) (1+b)).fun_div hg (by simpa using hd.ne')
  convert ht using 1
  simp only [add_zero, mul_zero, zero_mul, mul_one, div_pow]
  ring

theorem value_deriv (n : ℕ) (h : |l| < d) (b : ℝ) :
    HasDerivAt (fun a : ℝ => value n (d+a) (l+b*a) b)
      (-(2*(n+1 : ℕ)+1 : ℝ) * value (n+1) d l b) 0 := by
  have ht := ((ratio_deriv h b).fun_pow (n+1)).const_mul
    ((n.factorial : ℝ) / (2*n+1).doubleFactorial)
  unfold value
  convert ht using 1
  rw [show 2*(n+1)+1 = 2*n+1+2 by omega, Nat.doubleFactorial_add_two, Nat.factorial_succ]
  simp only [add_zero, mul_zero, Nat.add_sub_cancel]
  push_cast
  rw [show (2*(n : ℝ)+1+2) = 2*(n+1)+1 by ring]
  have hp : (2*((n : ℝ)+1)+1) ≠ 0 := by positivity
  generalize (1+b)/(d+l) = z
  field_simp
  ring

theorem compact_evaluation (n : ℕ) (b : ℝ) (h : |l| < d) :
    (∫ t in (0 : ℝ)..1, compactIntegrand n d l b t) = value n d l b := by
  induction n generalizing d l with
  | zero => simp [compact_initial h, value]
  | succ n ih =>
    have hd := compact_integral_deriv n b h
    have hv := value_deriv n h b
    have he : (fun a : ℝ => ∫ t in (0 : ℝ)..1, compactIntegrand n (d+a) (l+b*a) b t)
        =ᶠ[𝓝 0] (fun a => value n (d+a) (l+b*a) b) :=
      (parameter_neighborhood h b).mono fun _ ha => ih ha
    exact mul_left_cancel₀ (neg_ne_zero.mpr (by positivity))
      (hd.unique (hv.congr_of_eventuallyEq he))

end Ray
end KneserPoulsen
