module

public import KneserPoulsen.CoordinateVariation
import Mathlib.Tactic.Linarith

/-!
# Moving past a simple zero on a coordinate line

At a zero of both the original polynomial and the deleted one, both
shift polynomials are divisible by X. Near zero we compare the quotients.
For larger shifts it suffices to increase the other coordinates.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

private theorem eval_divX_mul {p : ℝ[X]} (hp : p.eval 0 = 0) (t : ℝ) :
    p.eval t = t * p.divX.eval t := by
  have h := congrArg (eval t) p.X_mul_divX_add
  simpa [eval_mul, coeff_zero_eq_eval_zero, hp] using h.symm

private theorem small_decrement {p q : ℝ[X]} (hp : p.eval 0 = 0)
    (hq : q.eval 0 = 0) (hd : 0 < p.derivative.eval 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 < t → t ≤ a → 0 < p.eval t - a * q.eval t := by
  have he : p.divX.eval 0 = p.derivative.eval 0 := by
    simp only [← coeff_zero_eq_eval_zero, coeff_divX, coeff_derivative, Nat.cast_zero,
      zero_add, mul_one]
  let f := fun z : ℝ × ℝ => p.divX.eval z.2 - z.1 * q.divX.eval z.2
  have hc : Continuous f := (p.divX.continuous.comp continuous_snd).sub
    (continuous_fst.mul (q.divX.continuous.comp continuous_snd))
  have h0 : 0 < f (0, 0) := by simpa [f, he] using hd
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hc.tendsto (0, 0)).eventually (lt_mem_nhds h0))
  obtain ⟨a, ha, ha'⟩ := exists_between hε
  refine ⟨a, ha, ?_⟩
  intro t ht hta
  have hmem : (a, t) ∈ Metric.ball ((0, 0) : ℝ × ℝ) ε := by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ha,
      abs_of_pos ht, max_eq_left hta, ha']
  have hf : 0 < p.divX.eval t - a * q.divX.eval t := hball hmem
  rw [eval_divX_mul hp, eval_divX_mul hq, mul_left_comm a, ← mul_sub]
  exact mul_pos ht hf

theorem OnBranch.decrement (h : OnBranch n (x ::ₘ s) d)
    (hp : eigenPolynomial n (x ::ₘ s) d = 0) (hq : eigenPolynomial n s d = 0)
    (hd : 0 < identityDerivative n (x ::ₘ s) d) :
    ∃ a : ℝ, 0 < a ∧ OnBranch n ((x - a) ::ₘ s) d := by
  obtain ⟨a, ha, hs⟩ := small_decrement ((shift_eval_zero ..).trans hp)
    ((shift_eval_zero ..).trans hq) hd
  refine ⟨a, ha, by simpa only [Multiset.card_cons] using h.1, ?_⟩
  intro t ht
  rcases le_or_gt t a with hta | hat
  · rw [sub_eq_add_neg, shift_add_coordinate, neg_mul, ← sub_eq_add_neg]
    exact hs t ht hta
  · have hu := (h.shift (sub_nonneg.mpr hat.le)).1
    rw [Multiset.map_cons] at hu
    have hv := hu.raise_tail ha.le
    have hw := h.2 _ (sub_pos.mpr hat)
    rw [eigenvalueShift_eval, Multiset.map_cons] at hw ⊢
    refine (hw.trans_le hv).trans_eq ?_
    rw [Multiset.map_map, Function.comp_def, show t - a + x = t + (x - a) by ring]
    simp only [← add_assoc, add_sub_cancel]

theorem OnBranch.least_identity_zero (h : OnBranch n (x ::ₘ s) d)
    (hp : eigenPolynomial n (x ::ₘ s) d = 0) (hq : eigenPolynomial n s d = 0)
    (hl : ∀ y : ℝ, OnBranch n (y ::ₘ s) d → x ≤ y) :
    identityDerivative n (x ::ₘ s) d = 0 := by
  have hn := h.partial_nonneg.trans h.partial_le_identity
  refine le_antisymm (le_of_not_gt fun hd => ?_) hn
  obtain ⟨a, ha, hs⟩ := h.decrement hp hq hd
  exact (not_le.mpr (sub_lt_self _ ha)) (hl _ hs)

end KneserPoulsen
