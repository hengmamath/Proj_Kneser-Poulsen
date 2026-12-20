module

public import KneserPoulsen.StrictEllipticity
import Mathlib.Tactic.Ring

/-!
# The translated derivative as a symmetric multiaffine form

Differentiating in the identity direction replaces the weight in
position j by j times the preceding weight. This makes the derivative
continuous in all eigenvalues and permits uniform coefficient bounds.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

namespace Polar

def derivativeWeight (a : ℕ → ℝ) (j : ℕ) : ℝ := j * a (j - 1)

theorem form_add (a b : ℕ → ℝ) (s : Multiset ℝ) :
    form (fun j => a j + b j) s = form a s + form b s := by
  simp only [form_eq_sum, mul_add, Finset.sum_add_distrib]

theorem derivative_shift (a : ℕ → ℝ) :
    shift (derivativeWeight a) = fun j => a j + derivativeWeight (shift a) j := by
  funext j
  cases j with
  | zero => simp [shift, derivativeWeight]
  | succ j =>
    simp [shift, derivativeWeight]
    ring

theorem translated_zero (a : ℕ → ℝ) (s : Multiset ℝ) :
    (translated a s).eval 0 = form a s := by
  induction s using Multiset.induction_on generalizing a with
  | empty => simp [translated]
  | cons x s ih => rw [translated_cons, eval_add, eval_mul, eval_add, eval_X, eval_C,
      zero_add, ih, ih, form_affine]

theorem translated_derivative (a : ℕ → ℝ) (s : Multiset ℝ) :
    (translated a s).derivative.eval 0 = form (derivativeWeight a) s := by
  induction s using Multiset.induction_on generalizing a with
  | empty => simp [translated, derivativeWeight]
  | cons x s ih =>
    rw [translated_cons, map_add, derivative_mul, map_add, derivative_X, derivative_C,
      add_zero, one_mul, eval_add, eval_add, eval_mul, eval_add, eval_X, eval_C, zero_add,
      translated_zero, ih, ih, form_affine, derivative_shift, form_add]
    ring

theorem continuous_form (m : ℕ) (a : ℕ → ℝ) :
    Continuous (fun r : Fin m → ℝ => form a (List.ofFn r)) := by
  induction m generalizing a with
  | zero => simp; exact continuous_const
  | succ m ih =>
    have hc : Continuous (fun r : Fin (m + 1) → ℝ => fun i : Fin m => r i.succ) :=
      continuous_pi fun i => continuous_apply _
    simp_rw [List.ofFn_succ, ← Multiset.cons_coe, form_affine]
    exact ((continuous_apply 0).mul ((ih a).comp hc)).add ((ih (shift a)).comp hc)

theorem esymm_nonneg (hs : ∀ x ∈ s, 0 ≤ x) (j : ℕ) : 0 ≤ s.esymm j := by
  unfold Multiset.esymm
  refine Multiset.sum_nonneg fun u hu => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hu
  exact Multiset.prod_nonneg fun x hx => hs x
    (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hx)

theorem esymm_scale (s : Multiset ℝ) (d : ℝ) (j : ℕ) :
    (s.map (fun x => d * x)).esymm j = d ^ j * s.esymm j := by
  rw [Multiset.esymm, Multiset.esymm, ← Multiset.sum_map_mul_left,
    Multiset.powersetCard_map, Multiset.map_map, Multiset.map_congr rfl]
  intro t ht
  rw [Function.comp_apply, Multiset.prod_map_mul (f := fun _ => d) (g := fun x => x),
    Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
    (Multiset.mem_powersetCard.mp ht).2]

theorem form_scale (a b : ℕ → ℝ) (s : Multiset ℝ) (d : ℝ)
    (h : ∀ j, d * a j = d ^ j * b j) :
    d * form a (s.map (fun x => d * x)) = d ^ s.card * form b s := by
  rw [form_eq_sum, form_eq_sum, Multiset.card_map, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [esymm_scale, mul_left_comm d, h]
  calc
    _ = (d ^ (s.card - j) * d ^ j) * (s.esymm (s.card - j) * b j) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj']

end Polar

theorem identityDerivative_eq (n : ℕ) (s : Multiset ℝ) (d : ℝ) :
    identityDerivative n s d = Polar.form (Polar.derivativeWeight (legendreWeight n d)) s :=
  Polar.translated_derivative _ _

theorem identityDerivative_scale (n : ℕ) (s : Multiset ℝ) (d : ℝ) :
    d * identityDerivative n (s.map (fun x => d * x)) d =
      d ^ s.card * identityDerivative n s 1 := by
  rw [identityDerivative_eq, identityDerivative_eq]
  apply Polar.form_scale
  intro j
  cases j with
  | zero => simp [Polar.derivativeWeight]
  | succ j =>
    simp only [Polar.derivativeWeight, Nat.add_sub_cancel, legendreWeight, one_pow, mul_one,
      pow_succ]
    split <;> ring

end KneserPoulsen
