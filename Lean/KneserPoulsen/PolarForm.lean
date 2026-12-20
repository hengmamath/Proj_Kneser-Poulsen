module

public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# §2.1. The symmetric multiaffine form

A linear combination of the coefficients of ∏ (X + λᵢ) has elementary
symmetric functions as its terms. Fixing a variable transforms the weight
sequence. This gives a direct implementation of polarization, including
repeated eigenvalues and the empty multiset.
-/

@[expose] public section
noncomputable section
open Polynomial
open scoped Polynomial

namespace KneserPoulsen.Polar

variable {R : Type} [CommRing R]

def weight (a : ℕ → R) (p : R[X]) : R := p.sum (fun i c => c * a i)

def form (a : ℕ → R) (s : Multiset R) : R :=
  weight a (s.map (fun x => X + C x)).prod

def shift (a : ℕ → R) (j : ℕ) : R := a (j + 1)

def fixVar (a : ℕ → R) (x : R) (j : ℕ) : R := x * a j + a (j + 1)

def diagonal (a : ℕ → R) : ℕ → R[X]
  | 0 => C (a 0)
  | m + 1 => X * diagonal a m + diagonal (shift a) m

theorem weight_add (a : ℕ → R) (p q : R[X]) :
    weight a (p + q) = weight a p + weight a q :=
  sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

@[simp] theorem weight_monomial (a : ℕ → R) (n : ℕ) (c : R) :
    weight a (monomial n c) = c * a n := sum_monomial_index _ _ (zero_mul _)

theorem weight_factor (a : ℕ → R) (x : R) (p : R[X]) :
    weight a ((X + C x) * p) = weight (fixVar a x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, weight_add, hp, hq, weight_add]
  | monomial n c =>
    rw [add_mul, X_mul_monomial, C_mul_monomial, weight_add, weight_monomial,
      weight_monomial, weight_monomial, fixVar]
    ring

theorem weight_fix (a : ℕ → R) (x : R) (p : R[X]) :
    weight (fixVar a x) p = x * weight a p + weight (shift a) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [weight_add, hp, hq, weight_add, weight_add]; ring
  | monomial n c => simp only [weight_monomial, fixVar, shift]; ring

@[simp] theorem form_empty (a : ℕ → R) : form a 0 = a 0 := by
  change weight a _ = _
  rw [Multiset.map_zero, Multiset.prod_zero, ← monomial_zero_one, weight_monomial, one_mul]

theorem form_cons (a : ℕ → R) (x : R) (s : Multiset R) :
    form a (x ::ₘ s) = form (fixVar a x) s := by
  simp only [form, Multiset.map_cons, Multiset.prod_cons, weight_factor]

theorem form_affine (a : ℕ → R) (x : R) (s : Multiset R) :
    form a (x ::ₘ s) = x * form a s + form (shift a) s := by
  rw [form_cons]
  exact weight_fix a x _

theorem form_eq_sum [Nontrivial R] (a : ℕ → R) (s : Multiset R) :
    form a s = ∑ j ∈ Finset.range (s.card + 1), s.esymm (s.card - j) * a j := by
  have hd : (s.map (fun x => X + C x)).prod.natDegree ≤ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_add_C]
      omega
  unfold form weight
  rw [Polynomial.sum_eq_of_subset _ (fun _ => zero_mul _) (s := Finset.range (s.card + 1)) ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Multiset.prod_X_add_C_coeff s (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp _ hj).trans hd))

theorem diagonal_eval (a : ℕ → R) (m : ℕ) (x : R) :
    (diagonal a m).eval x = form a (Multiset.replicate m x) := by
  induction m generalizing a with
  | zero => simp [diagonal]
  | succ m ih =>
    rw [diagonal, Multiset.replicate_succ, form_affine, eval_add, eval_mul,
      eval_X, ih, ih]

theorem diagonal_zero (a : ℕ → R) (m : ℕ) : (diagonal a m).eval 0 = a m := by
  induction m generalizing a with
  | zero => simp [diagonal]
  | succ m ih => simp [diagonal, ih, shift]

theorem diagonal_succ (a : ℕ → R) (m : ℕ) :
    diagonal a (m + 1) = X * diagonal a m + diagonal (shift a) m := rfl

theorem diagonal_fix (a : ℕ → R) (m : ℕ) (w : R) :
    diagonal (fixVar a w) m = C w * diagonal a m + diagonal (shift a) m := by
  induction m generalizing a with
  | zero => simp [diagonal, fixVar, shift]
  | succ m ih =>
    have hs : shift (fixVar a w) = fixVar (shift a) w := rfl
    rw [diagonal, hs, ih, ih, diagonal_succ a m, diagonal_succ (shift a) m]
    ring

theorem derivative_diagonal (a : ℕ → R) (m : ℕ) :
    derivative (diagonal a (m + 1)) = (m + 1 : ℕ) * diagonal a m := by
  induction m generalizing a with
  | zero => simp [diagonal]
  | succ m ih =>
    rw [diagonal_succ a (m + 1), map_add, derivative_mul, derivative_X, ih, ih,
      diagonal_succ a m]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

theorem degree_le (a : ℕ → R) (m : ℕ) : (diagonal a m).natDegree ≤ m := by
  induction m generalizing a with
  | zero => simp [diagonal]
  | succ m ih =>
    rw [diagonal]
    refine natDegree_add_le_of_degree_le (natDegree_mul_le.trans ?_) ((ih _).trans (Nat.le_succ _))
    exact (add_le_add natDegree_X_le (ih a)).trans_eq (Nat.add_comm 1 m)

theorem leading (a : ℕ → R) (m : ℕ) : (diagonal a m).coeff m = a 0 := by
  induction m with
  | zero => simp [diagonal]
  | succ m ih =>
    rw [diagonal, coeff_add, coeff_X_mul, ih, coeff_eq_zero_of_natDegree_lt
      ((degree_le (shift a) m).trans_lt (Nat.lt_succ_self m)), add_zero]

theorem monic [Nontrivial R] {a : ℕ → R} (h : a 0 = 1) (m : ℕ) : (diagonal a m).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (degree_le _ _) ((leading _ _).trans h)

theorem natDegree [Nontrivial R] {a : ℕ → R} (h : a 0 = 1) (m : ℕ) :
    (diagonal a m).natDegree = m := by
  exact le_antisymm (degree_le _ _) (le_natDegree_of_ne_zero (by rw [leading, h]; exact one_ne_zero))

end KneserPoulsen.Polar
