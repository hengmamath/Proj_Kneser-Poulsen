module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §2.1. One polarization step in the upper half-plane

The logarithmic derivative is a sum over the multiset of roots. A possible
zero would imply (z-w) times this sum equals the number of remaining
variables. Taking imaginary parts after multiplying by the conjugate
avoids division by the derivative and includes constant polynomials.
-/

public section
open Polynomial Complex
open scoped Polynomial

namespace KneserPoulsen.Polar

theorem sum_normSq_le (s : Multiset ℂ) :
    normSq s.sum ≤ (s.card : ℝ) * (s.map normSq).sum := by
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_multiset_sum_le s) 2).trans
    (Multiset.sq_sum_le_card_mul_sum_sq _)
  simpa only [Multiset.card_map, Multiset.map_map, Function.comp_def, Complex.sq_norm] using h

theorem inverse_imaginary_sum (s : Multiset ℂ) (hs : ∀ a ∈ s, a.im ≤ 0) (z : ℂ) :
    let v := s.map (fun a => 1 / (z - a))
    z.im * (v.map normSq).sum ≤ -v.sum.im := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    specialize ih (fun b hb => hs _ (Multiset.mem_cons_of_mem hb))
    have h : z.im * normSq (1 / (z - a)) ≤ -(1 / (z - a)).im := by
      rw [one_div, normSq_inv, inv_im, neg_div, neg_neg, ← div_eq_mul_inv, sub_im]
      exact div_le_div_of_nonneg_right (by linarith) (normSq_nonneg _)
    simp only [Multiset.map_cons, Multiset.sum_cons, add_im, mul_add]
    dsimp only at ih
    linarith

theorem log_derivative_bound {p : ℂ[X]} {r : ℕ} (hd : p.natDegree ≤ r)
    (h : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    z.im * normSq (p.derivative.eval z / p.eval z) ≤
      -(r : ℝ) * (p.derivative.eval z / p.eval z).im := by
  have hp : p ≠ 0 := fun he => h z hz (by rw [he, eval_zero])
  have hs (a) (ha : a ∈ p.roots) : a.im ≤ 0 := by
    exact le_of_not_gt fun ha' => h _ ha' ((mem_roots hp).mp ha)
  let s := p.roots.map (fun a => 1 / (z - a))
  have hc : (s.card : ℝ) ≤ r := by
    have h' : s.card ≤ r := (Multiset.card_map _ _).trans_le (p.card_roots'.trans hd)
    exact_mod_cast h'
  have hpos : 0 ≤ (s.map normSq).sum := by
    refine Multiset.sum_nonneg fun u hu => ?_
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hu
    exact normSq_nonneg _
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero (h z hz)]
  calc
    z.im * normSq s.sum ≤ z.im * ((r : ℝ) * (s.map normSq).sum) :=
      mul_le_mul_of_nonneg_left ((sum_normSq_le s).trans
        (mul_le_mul_of_nonneg_right hc hpos)) hz.le
    _ = (r : ℝ) * (z.im * (s.map normSq).sum) := by ring
    _ ≤ (r : ℝ) * -s.sum.im :=
      mul_le_mul_of_nonneg_left (inverse_imaginary_sum _ hs _) (Nat.cast_nonneg _)
    _ = -(r : ℝ) * s.sum.im := by ring

theorem polarize_nonzero {p : ℂ[X]} {r : ℕ} (hr : 0 < r) (hd : p.natDegree ≤ r)
    (h : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    p.eval z + (w - z) / (r : ℂ) * p.derivative.eval z ≠ 0 := by
  intro he
  let L := p.derivative.eval z / p.eval z
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hp := h z hz
  have hL : (z - w) * L = r := by
    unfold L
    field_simp at he ⊢
    linear_combination -he
  have hn : L ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hL
    exact hr' hL.symm
  have he' := congrArg (fun u : ℂ => (u * (starRingEnd ℂ) L).im) hL
  rw [mul_assoc, mul_conj, mul_im, sub_im, ofReal_im, ofReal_re, mul_im, natCast_re,
    conj_im, natCast_im] at he'
  have hb : z.im * normSq L ≤ -(r : ℝ) * L.im := log_derivative_bound hd h hz
  linarith [mul_pos hw (normSq_pos.mpr hn)]

end KneserPoulsen.Polar
