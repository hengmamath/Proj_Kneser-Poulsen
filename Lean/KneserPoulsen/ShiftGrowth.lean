module

public import KneserPoulsen.ShiftCoefficients
import Mathlib.Tactic.Ring

/-!
# Uniform growth of the identity derivative

A symmetric multiaffine form at a fixed shift is bounded above by a
constant times the product of one plus the original nonnegative
eigenvalues. A zero leading weight saves the top-degree term.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

namespace Polar

theorem form_shift_coordinate (a : ℕ → ℝ) (s : Multiset ℝ) (x t : ℝ) :
    form a ((x ::ₘ s).map (fun y => t + y)) =
      x * form a (s.map (fun y => t + y)) +
        form (fixVar a t) (s.map (fun y => t + y)) := by
  rw [Multiset.map_cons, form_affine, ← form_cons, form_affine a t]
  ring

theorem full_cons (s : Multiset ℝ) (x : ℝ) :
    form (fun _ => 1) (x ::ₘ s) = x * form (fun _ => 1) s + form (fun _ => 1) s :=
  form_affine _ _ _

theorem full_nonneg (hs : ∀ x ∈ s, 0 ≤ x) : 0 ≤ form (fun _ => 1) s :=
  form_nonneg _ hs (fun _ _ => zero_le_one)

theorem shift_bound (n : ℕ) (t : ℝ) (a : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Multiset ℝ, s.card ≤ n → (∀ x ∈ s, 0 ≤ x) →
      form a (s.map (fun y => t + y)) ≤ C * form (fun _ => 1) s := by
  induction n generalizing a with
  | zero =>
    refine ⟨max 1 (a 0), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    intro s hs _
    rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
    simp
  | succ n ih =>
    obtain ⟨b, hb, h₁⟩ := ih a
    obtain ⟨c, _, h₂⟩ := ih (fixVar a t)
    refine ⟨max b c, lt_of_lt_of_le hb (le_max_left _ _), ?_⟩
    intro s hs hn
    induction s using Multiset.induction_on with
    | empty =>
      exact (h₁ 0 (by simp) (by simp)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (full_nonneg (by simp)))
    | cons x s _ =>
      rw [Multiset.card_cons, Nat.succ_le_succ_iff] at hs
      have hx := hn _ (Multiset.mem_cons_self _ _)
      have hs' (y) (hy : y ∈ s) := hn y (Multiset.mem_cons_of_mem hy)
      have hf := full_nonneg hs'
      rw [form_shift_coordinate, full_cons, mul_add, mul_left_comm (max b c) x]
      exact add_le_add (mul_le_mul_of_nonneg_left ((h₁ s hs hs').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hf)) hx)
        ((h₂ s hs hs').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hf))

theorem shift_bound_zero (n : ℕ) (t : ℝ) (a : ℕ → ℝ) (ha : a 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Multiset ℝ, s.card ≤ n → (∀ x ∈ s, 0 ≤ x) →
      form a (s.map (fun y => t + y)) ≤ C * lowerSum s 1 := by
  induction n with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro s hs _
    rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
    simp [ha, lowerSum, lowerWeight]
  | succ n ih =>
    obtain ⟨b, hb, h₁⟩ := ih
    obtain ⟨c, _, h₂⟩ := shift_bound n t (fixVar a t)
    refine ⟨max b c, lt_of_lt_of_le hb (le_max_left _ _), ?_⟩
    intro s hs hn
    induction s using Multiset.induction_on with
    | empty => simp [ha, lowerSum, lowerWeight]
    | cons x s _ =>
      rw [Multiset.card_cons, Nat.succ_le_succ_iff] at hs
      have hx := hn _ (Multiset.mem_cons_self _ _)
      have hs' (y) (hy : y ∈ s) := hn y (Multiset.mem_cons_of_mem hy)
      rw [form_shift_coordinate, lowerSum_cons, mul_add, mul_left_comm (max b c) x]
      exact add_le_add (mul_le_mul_of_nonneg_left ((h₁ s hs hs').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (lowerSum_nonneg hs'))) hx)
        ((h₂ s hs hs').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (full_nonneg hs')))

end Polar

theorem derivative_shift_eval (n : ℕ) (s : Multiset ℝ) (d t : ℝ) :
    (eigenvalueShift n s d).derivative.eval t =
      identityDerivative n (s.map (fun x => t + x)) d := by
  let p := eigenvalueShift n s d
  have h₁ : HasDerivAt (fun a => p.eval (a + t)) (p.derivative.eval t) 0 := by
    simpa [Function.comp_def] using (p.hasDerivAt (0 + t)).comp 0 ((hasDerivAt_id' (0 : ℝ)).add_const t)
  have h₂ := (eigenvalueShift n (s.map (fun x => t + x)) d).hasDerivAt 0
  simp_rw [shift_eval_add] at h₂
  exact h₁.unique h₂

theorem derivative_growth_one (n : ℕ) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Multiset ℝ, OnBranch n s 1 →
      (eigenvalueShift n s 1).derivative.eval t ≤ C * identityDerivative n s 1 := by
  obtain ⟨c, hc, hl⟩ := uniform_ellipticity n
  obtain ⟨b, hb, h₁⟩ := Polar.shift_bound_zero n t
    (Polar.derivativeWeight (legendreWeight n 1)) (by simp [Polar.derivativeWeight])
  refine ⟨b / c, div_pos hb hc, ?_⟩
  intro s h
  rw [derivative_shift_eval, identityDerivative_eq]
  refine (h₁ s h.1 (fun _ hx => h.eigen_nonneg hx)).trans ?_
  have hu := mul_le_mul_of_nonneg_left (hl s 1 h one_pos) (div_pos hb hc).le
  rwa [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at hu

end KneserPoulsen
