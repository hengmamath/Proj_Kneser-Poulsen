module

public import KneserPoulsen.PolarForm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §2.1. Coefficients and the eigenvalue formula

The ambient dimension n is fixed as variables are deleted. The list
of eigenvalues is a multiset, including multiplicities.
-/

@[expose] public section
noncomputable section
open Polynomial
open scoped Polynomial

namespace KneserPoulsen

/-- The coefficients cₖ in the manuscript, with the index shifted by one. -/
def c (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -((2 * k + 1 : ℝ) / (2 * n - 2 * k - 1)) * c n k

theorem c_formula {n k : ℕ} (hk : k ≤ n) :
    c n k = (-1 : ℝ) ^ k * (2 * k).factorial * (2 * (n - k)).factorial *
      n.choose k / (2 * n).factorial := by
  induction k with
  | zero =>
    have h : (↑(2 * n).factorial : ℝ) ≠ 0 := by positivity
    simp [c, h]
  | succ k ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hc := congrArg (fun i : ℕ => (i : ℝ)) (Nat.choose_succ_right_eq (k + 1 + r) k)
    have he : k + 1 + r - k = r + 1 := by omega
    rw [he] at hc
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
    rw [c, ih (by omega), he, show k + 1 + r - (k + 1) = r by omega,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k), Nat.factorial_succ (2 * r + 1),
      Nat.factorial_succ (2 * r), pow_succ]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show 2 * ((k : ℝ) + 1 + r) - 2 * k - 1 = 2 * r + 1 by ring]
    have heq : (↑((k + 1 + r).choose (k + 1)) : ℝ) =
        (↑((k + 1 + r).choose k) : ℝ) * (r + 1) / (k + 1) := by
      exact (eq_div_iff (by positivity)).mpr hc
    rw [heq]
    field_simp
    ring

/-- The weight of the coefficient of Xʲ in ∏(X + λᵢ). -/
def legendreWeight (n : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  if 2 ∣ j then c n (j / 2) * d ^ j else 0

@[simp] theorem legendreWeight_zero (n : ℕ) (d : ℝ) : legendreWeight n d 0 = 1 := by
  simp [legendreWeight, c]

@[simp] theorem legendreWeight_even (n : ℕ) (d : ℝ) (k : ℕ) :
    legendreWeight n d (2 * k) = c n k * d ^ (2 * k) := by
  simp [legendreWeight]

/-- The polynomial of §2.1 evaluated on the eigenvalue multiset. -/
def eigenPolynomial (n : ℕ) (s : Multiset ℝ) (d : ℝ) : ℝ :=
  Polar.form (legendreWeight n d) s

theorem eigenPolynomial_eq_sum (n : ℕ) (s : Multiset ℝ) (d : ℝ) :
    eigenPolynomial n s d = ∑ k ∈ Finset.range (s.card / 2 + 1),
      c n k * d ^ (2 * k) * s.esymm (s.card - 2 * k) := by
  rw [eigenPolynomial, Polar.form_eq_sum]
  simp only [legendreWeight, mul_ite, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun j _ => j / 2) (fun k _ => 2 * k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro j hj
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
  · intro k _
    omega
  · intro j hj
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2, mul_comm]

end KneserPoulsen
