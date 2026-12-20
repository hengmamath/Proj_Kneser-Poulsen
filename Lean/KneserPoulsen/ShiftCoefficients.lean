module

public import KneserPoulsen.UniformEllipticity
import Mathlib.Tactic.Linarith

/-!
# One-variable bounds along the identity

The coefficients of an identity shift on the closed cone are
nonnegative by Vieta. The change at a negative shift is bounded in
absolute value by the change at the corresponding positive shift.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

theorem OnBranch.coeff_nonneg (h : OnBranch n s d) (j : ℕ) :
    0 ≤ (eigenvalueShift n s d).coeff j := by
  let p := eigenvalueShift n s d
  have hp := (eigenvalueShift_roots h.1 d).1
  have hs := eigenvalueShift_splits h.1 d
  have hr : ∀ x ∈ p.roots.map Neg.neg, 0 ≤ x := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    apply neg_nonneg.mpr
    exact le_of_not_gt fun hpos => (h.2 x hpos).ne' (isRoot_of_mem_roots hx)
  rcases le_or_gt j p.natDegree with hj | hj
  · have he := Polar.esymm_nonneg hr (p.natDegree - j)
    rw [Multiset.esymm_neg] at he
    rw [coeff_eq_esymm_roots_of_splits hs hj, hp.leadingCoeff, one_mul]
    exact he
  · rw [coeff_eq_zero_of_natDegree_lt hj]

namespace Shift

variable {p : ℝ[X]} {a b : ℝ}

theorem derivative_nonneg (hp : ∀ j, 0 ≤ p.coeff j) (i : ℕ) :
    0 ≤ p.derivative.coeff i := by
  rw [coeff_derivative]
  exact mul_nonneg (hp _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)

theorem eval_mono (hp : ∀ j, 0 ≤ p.coeff j) (ha : 0 ≤ a) (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab i) (hp i)

theorem abs_eval (hp : ∀ j, 0 ≤ p.coeff j) (hab : |a| ≤ b) :
    |p.eval a| ≤ p.eval b := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp i), abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hab _) (hp i)

theorem eval_sub (p : ℝ[X]) (x : ℝ) : p.eval x - p.eval 0 = x * p.divX.eval x := by
  have h := congrArg (eval x) p.X_mul_divX_add
  rw [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] at h
  exact sub_eq_iff_eq_add.mpr h.symm

theorem reflection (hp : ∀ j, 0 ≤ p.coeff j) (ha : 0 ≤ a) :
    |p.eval (-a) - p.eval 0| ≤ p.eval a - p.eval 0 := by
  rw [eval_sub, eval_sub, abs_mul, abs_neg, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left
    (abs_eval (fun i => by rw [coeff_divX]; exact hp _) (by rw [abs_neg, abs_of_nonneg ha])) ha

theorem small_eval (hp : ∀ j, 0 ≤ p.coeff j) (ha : |a| ≤ 1) :
    |p.eval a - p.eval 0| ≤ |a| * p.eval 1 := by
  rw [eval_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have he := eval_sub p 1
  refine (abs_eval (p := p.divX) (fun i => by rw [coeff_divX]; exact hp _) ha).trans ?_
  have h0 := hp 0
  rw [coeff_zero_eq_eval_zero] at h0
  linarith

theorem strict_near_zero (hp : ∀ j, 0 ≤ p.coeff j) {C : ℝ} (hC : 0 < C)
    (h0 : 0 < p.eval 0) (h1 : p.eval 1 ≤ C * p.eval 0) (ha : |a| ≤ 1)
    (ha' : |a| ≤ (2 * C)⁻¹) : 0 < p.eval a := by
  have hc : |a| * C ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
      (show |a| ≤ 1 / (2 * C) by rwa [one_div])
    linarith
  have hb := (small_eval hp ha).trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  rw [← mul_assoc] at hb
  linarith [(abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right hc h0.le))).1]

theorem increment (hp : ∀ j, 0 ≤ p.coeff j) (ha : 0 ≤ a) :
    p.eval a - p.eval 0 ≤ a * p.derivative.eval a := by
  rcases ha.eq_or_lt with he | ha
  · simp [← he]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun x => p.eval x)
    (fun x => p.derivative.eval x) ha p.continuous.continuousOn
    (fun t _ => p.hasDerivAt t)
  rw [sub_zero] at he
  rw [mul_comm, ← div_le_iff₀ ha, ← he]
  exact eval_mono (derivative_nonneg hp) ht.1.le ht.2.le

end Shift

end KneserPoulsen
