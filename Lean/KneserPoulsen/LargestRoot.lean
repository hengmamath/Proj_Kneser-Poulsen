module

public import KneserPoulsen.Rollback
import Mathlib.Tactic.Linarith

/-!
# The largest diagonal root and the scalar section

Parity and simplicity put the largest root strictly between zero and
one. Thus its scalar pair is in the cone, and (I,1) is in the interior.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}

theorem matrixPolynomial_even (n : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) (d : ℝ) :
    matrixPolynomial n T (-d) = matrixPolynomial n T d := by
  unfold matrixPolynomial
  exact Finset.sum_congr rfl fun k _ => by rw [(even_two_mul k).neg_pow]

def scalarPair (m : ℕ) (t d : ℝ) : symmetricMatrices m × ℝ :=
  (t • (identityDirection m).1, d)

theorem scalarPair_zero (m : ℕ) (a : ℝ) : a • identityDirection m = scalarPair m a 0 :=
  Prod.ext rfl (smul_zero a)

theorem scalarPair_smul (m : ℕ) (a t d : ℝ) :
    a • scalarPair m t d = scalarPair m (a * t) (a * d) := by
  apply Prod.ext
  · exact smul_smul a t (identityDirection m).1
  · rfl

theorem scalarPair_add (m : ℕ) (t d x y : ℝ) :
    scalarPair m t d + scalarPair m x y = scalarPair m (t + x) (d + y) := by
  apply Prod.ext
  · exact (add_smul t x (identityDirection m).1).symm
  · rfl

theorem scalarPair_value (n m : ℕ) (t d : ℝ) :
    matrixForm n (scalarPair m t d) = (equalEigenvalues n m d).eval t :=
  matrixPolynomial_scalar n m d t

theorem equalEigenvalues_neg (n : ℕ) (t : ℝ) :
    (equalEigenvalues n n 1).eval (-t) = (-1 : ℝ) ^ n * (equalEigenvalues n n 1).eval t := by
  have he := (matrixForm_direction (le_refl n)).homogeneous (-1) (scalarPair n t 1)
  rw [scalarPair_smul, mul_one, neg_one_mul, scalarPair_value n n t] at he
  rw [← scalarPair_value, ← he]
  exact (matrixPolynomial_even n ((-t) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1).symm

theorem largest_root (hn : 2 ≤ n) :
    ∃ α : ℝ, IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α := by
  let p := equalEigenvalues n n 1
  have hp : p ≠ 0 := (monic_equalEigenvalues _ _ _).ne_zero
  obtain ⟨hc, hnd, _⟩ := equalEigenvalues_roots (le_refl n)
  have hcard : p.roots.toFinset.card = n :=
    (Multiset.toFinset_card_eq_card_iff_nodup.mpr hnd).trans hc
  obtain ⟨a, ha, hmax⟩ := p.roots.toFinset.exists_max_image id
    (Finset.card_pos.mp (by omega))
  exact ⟨a, isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha),
    fun _ hx => hmax _ (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx))⟩

theorem largest_root_bounds (hn : 2 ≤ n)
    (ha : IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α) :
    0 < α ∧ α < 1 := by
  let p := equalEigenvalues n n 1
  have hp : p ≠ 0 := (monic_equalEigenvalues _ _ _).ne_zero
  obtain ⟨hc, hnd, hi⟩ := equalEigenvalues_roots (le_refl n)
  have hcard : p.roots.toFinset.card = n :=
    (Multiset.toFinset_card_eq_card_iff_nodup.mpr hnd).trans hc
  obtain ⟨t, ht, ht'⟩ := Finset.exists_mem_ne
    (show 1 < p.roots.toFinset.card by omega) 0
  have he : (equalEigenvalues n n 1).eval t = 0 := isRoot_of_mem_roots
    (Multiset.mem_toFinset.mp ht)
  have he' : (equalEigenvalues n n 1).eval (-t) = 0 := by
    rw [equalEigenvalues_neg, he, mul_zero]
  refine ⟨?_, (hi α ((mem_roots hp).mpr ha.1)).2⟩
  rcases lt_or_gt_of_ne ht' with ht' | ht'
  · exact (neg_pos.mpr ht').trans_le (ha.2 he')
  · exact ht'.trans_le (ha.2 he)

theorem above_largest_root
    (ha : IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α) (ht : α < t) :
    0 < (equalEigenvalues n n 1).eval t := by
  rw [(equalEigenvalues_splits (le_refl n) 1).eval_eq_prod_roots_of_monic
    (monic_equalEigenvalues ..)]
  apply Multiset.prod_pos
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact sub_pos.mpr ((ha.2 (isRoot_of_mem_roots hr)).trans_lt ht)

theorem scalarPair_mem
    (ha : IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α) (ht : α ≤ t) :
    scalarPair n t 1 ∈ Γ n n := by
  intro a hpos
  rw [scalarPair_zero]
  rw [scalarPair_add, add_zero, scalarPair_value]
  exact above_largest_root ha (ht.trans_lt (lt_add_of_pos_right _ hpos))

theorem unitPair_interior (hn : 2 ≤ n) : scalarPair n 1 1 ∈ interior (Γ n n) := by
  obtain ⟨α, hα⟩ := largest_root hn
  rw [Γ, (matrixForm_direction (le_refl n)).interior_cone]
  intro a hpos
  rw [scalarPair_zero]
  rw [scalarPair_add, add_zero, scalarPair_value]
  exact above_largest_root hα ((largest_root_bounds hn hα).2.trans_le
    (le_add_of_nonneg_right hpos))

end KneserPoulsen
