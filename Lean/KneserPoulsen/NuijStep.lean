module

public import KneserPoulsen.RealRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A Nuij perturbation of a univariate polynomial

Upper half-plane stability gives real splitting. At a new zero,
Laguerre's strict inequality rules out simultaneous vanishing of
the polynomial and its derivative. At an old zero the multiplicity
drops by exactly one.
-/

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped Polynomial

namespace KneserPoulsen.Nuij

variable {p : ℝ[X]} {δ x : ℝ}

def step (δ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] := LinearMap.id + δ • derivative

theorem step_apply (δ : ℝ) (p : ℝ[X]) : step δ p = p + C δ * p.derivative := by
  change p + δ • p.derivative = _
  rw [smul_eq_C_mul]

theorem step_monic (hp : p.Monic) (δ : ℝ) :
    (step δ p).Monic ∧ (step δ p).natDegree = p.natDegree := by
  rw [step_apply]
  by_cases hd : p.natDegree = 0
  · simpa only [derivative_eq_zero.mpr hd, mul_zero, add_zero, and_true] using
      (show p.Monic ∧ p.natDegree = p.natDegree from ⟨hp, rfl⟩)
  have h := degree_lt_degree ((natDegree_C_mul_le δ p.derivative).trans_lt
    (natDegree_derivative_lt hd))
  exact ⟨hp.add_of_left h, natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt h)⟩

theorem step_splits (hp : p.Monic) (hs : p.Splits) (δ : ℝ) : (step δ p).Splits := by
  have hu (z : ℂ) (hz : 0 < z.im) : (p.map ofRealHom).eval z ≠ 0 := by
    intro he
    have h := (mem_roots (Polynomial.map_ne_zero hp.ne_zero)).mpr
      (show (p.map ofRealHom).IsRoot z from he)
    rw [hs.roots_map] at h
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h
    simp at hz
  apply Polar.real_splits_of_upper
  intro z hz
  let r := p.natDegree + 1
  have hr : 0 < r := Nat.succ_pos _
  have hw : 0 < (z + r * (δ : ℂ)).im := by simpa using hz
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := Polar.polarize_nonzero hr (natDegree_map_le.trans (Nat.le_succ _)) hu hz hw
  rw [add_sub_cancel_left, mul_comm (r : ℂ), mul_div_cancel_right₀ _ hn] at h
  rw [step_apply, Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map,
    eval_add, eval_mul, eval_C]
  exact h

private theorem laguerre_aux (s : Multiset ℝ) (x : ℝ) :
    let p := (s.map (fun a => X - C a)).prod
    0 ≤ p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x ∧
    (p.eval x ≠ 0 → p.derivative.eval x ≠ 0 →
      0 < p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    let q := (s.map (fun b => X - C b)).prod
    let p := (X - C a) * q
    have h :
        p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x =
        q.eval x ^ 2 + (x - a) ^ 2 * (q.derivative.eval x ^ 2 -
          q.eval x * q.derivative.derivative.eval x) := by
      simp only [p, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
        one_mul, map_add, eval_add, eval_mul, eval_sub, eval_X, eval_C]
      ring
    have hn := mul_nonneg (sq_nonneg (x - a)) ih.1
    rw [Multiset.map_cons, Multiset.prod_cons]
    change 0 ≤ p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x ∧ _
    refine ⟨h.symm ▸ add_nonneg (sq_nonneg (q.eval x)) hn, ?_⟩
    intro hp _
    have hq : q.eval x ≠ 0 := by
      intro hzero
      exact hp (by rw [eval_mul, hzero, mul_zero])
    exact h.symm ▸ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq) hn

theorem laguerre (hp : p.Monic) (hs : p.Splits)
    (hx : p.eval x ≠ 0) (hx' : p.derivative.eval x ≠ 0) :
    0 < p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x := by
  have h := laguerre_aux p.roots x
  rw [← hs.eq_prod_roots_of_monic hp] at h
  exact h.2 hx hx'

theorem multiple_old (hp : p.Monic) (hs : p.Splits)
    (h : 1 < (step δ p).rootMultiplicity x) : p.IsRoot x := by
  obtain ⟨h₁, h₂⟩ := (one_lt_rootMultiplicity_iff_isRoot (step_monic hp δ).1.ne_zero).mp h
  rw [IsRoot, step_apply, eval_add, eval_mul, eval_C] at h₁
  rw [IsRoot, step_apply, map_add, derivative_C_mul, eval_add, eval_mul, eval_C] at h₂
  change p.eval x = 0
  by_contra hx
  have hx' : p.derivative.eval x ≠ 0 := by
    intro he
    rw [he, mul_zero, add_zero] at h₁
    contradiction
  have he : p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x = 0 := by
    linear_combination p.derivative.eval x * h₂ - p.derivative.derivative.eval x * h₁
  exact (laguerre hp hs hx hx').ne' he

theorem old_multiplicity (hp : p.Monic) (hx : p.IsRoot x) (hδ : δ ≠ 0) :
    (step δ p).rootMultiplicity x = p.rootMultiplicity x - 1 := by
  have hpos := (rootMultiplicity_pos hp.ne_zero).mpr hx
  have hd : p.derivative ≠ 0 := by
    intro he
    have h := (Multiset.count_le_card x p.roots).trans p.card_roots'
    rw [count_roots, derivative_eq_zero.mp he] at h
    omega
  have hh : step δ p + C (-1) * p = C δ * p.derivative := by
    rw [step_apply, map_neg, map_one]
    ring
  have hn : step δ p + C (-1) * p ≠ 0 := by
    rw [hh]
    exact mul_ne_zero (C_ne_zero.mpr hδ) hd
  have hu := rootMultiplicity_add x hn
  rw [hh, rootMultiplicity_C_mul hδ, rootMultiplicity_C_mul (neg_ne_zero.mpr one_ne_zero),
    derivative_rootMultiplicity_of_root hx] at hu
  have hn' := (step_monic hp δ).1.ne_zero
  rw [step_apply] at hn'
  have hl := rootMultiplicity_add x hn'
  rw [rootMultiplicity_C_mul hδ, derivative_rootMultiplicity_of_root hx, ← step_apply] at hl
  omega

end KneserPoulsen.Nuij
