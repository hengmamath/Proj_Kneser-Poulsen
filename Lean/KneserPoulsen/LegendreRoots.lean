module

public import KneserPoulsen.Rodrigues
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Positivity

/-!
# Lemma 2.1. All roots for equal eigenvalues are simple and interior

Rolle's theorem is applied to adjacent distinct roots in [-1,1]. Each of
the first n differentiations gains one interior root because both endpoints
are still roots. Each further differentiation loses at most one.
-/

@[expose] public section
noncomputable section
open Polynomial Set
open scoped Polynomial

namespace KneserPoulsen

private def interiorRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter (fun x => -1 < x ∧ x < 1)

private theorem rolle_count {p : ℝ[X]} {s : Finset ℝ} (hd : derivative p ≠ 0)
    (hs : ∀ x ∈ s, p.IsRoot x ∧ x ∈ Icc (-1 : ℝ) 1) :
    s.card ≤ (interiorRoots (derivative p)).card + 1 := by
  apply le_trans _ (Nat.add_le_add_right
    (Finset.card_le_card (Finset.sdiff_subset (s := interiorRoots (derivative p)) (t := s))) 1)
  refine Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy _ => ?_
  obtain ⟨hx', h₁, _⟩ := hs x hx
  obtain ⟨hy', _, h₂⟩ := hs y hy
  obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero hxy p.continuousOn (hx'.trans hy'.symm)
  rw [p.deriv] at hz'
  exact ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hd).mpr hz'),
    h₁.trans_lt hz.1, hz.2.trans_le h₂⟩, hz⟩

private theorem interior_mem {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} (hx : x ∈ interiorRoots p) :
    p.IsRoot x ∧ x ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h, h₁, h₂⟩ := Finset.mem_filter.mp hx
  exact ⟨(mem_roots hp).mp (Multiset.mem_toFinset.mp h), h₁.le, h₂.le⟩

private theorem gain_root {p : ℝ[X]} (hp : p ≠ 0) (hd : derivative p ≠ 0)
    (hl : p.IsRoot (-1)) (hr : p.IsRoot 1) :
    (interiorRoots p).card + 1 ≤ (interiorRoots (derivative p)).card := by
  have h := rolle_count (s := insert (-1) (insert 1 (interiorRoots p))) hd (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hl, le_rfl, by norm_num⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hr, by norm_num, le_rfl⟩
    exact interior_mem hp hx)
  rw [Finset.card_insert_of_notMem (by norm_num [interiorRoots]),
    Finset.card_insert_of_notMem (by norm_num [interiorRoots])] at h
  omega

private def legendreDerivative (n k : ℕ) : ℝ[X] :=
  derivative^[k] ((X ^ 2 - 1) ^ n)

private theorem nonzero_derivative {n k : ℕ} (hk : k ≤ 2 * n) :
    legendreDerivative n k ≠ 0 := by
  intro he
  have h := (monic_equalEigenvalues n 0 1).ne_zero
  rw [equalEigenvalues_rodrigues (Nat.zero_le _), rodrigues, Nat.sub_zero,
    one_pow, map_one] at h
  have he' : derivative^[2 * n] (((X : ℝ[X]) ^ 2 - 1) ^ n) = 0 := by
    have hh := Function.iterate_add_apply (derivative : ℝ[X] → ℝ[X]) (2 * n - k) k
      ((X ^ 2 - 1) ^ n)
    rw [Nat.sub_add_cancel hk] at hh
    rw [hh, show derivative^[k] (((X : ℝ[X]) ^ 2 - 1) ^ n) = 0 from he, iterate_derivative_zero]
  exact h (by rw [he', mul_zero])

private theorem derivative_count (n k : ℕ) (hk : k ≤ 2 * n) :
    min k (2 * n - k) ≤ (interiorRoots (legendreDerivative n k)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : legendreDerivative n (k + 1) = derivative (legendreDerivative n k) :=
      Function.iterate_succ_apply' _ _ _
    have hp := nonzero_derivative (n := n) (k := k) (by omega)
    have hd := nonzero_derivative hk
    rw [he] at hd ⊢
    specialize ih (by omega)
    by_cases hkn : k < n
    · have hj : ((X : ℝ[X]) ^ 2 - 1) ∣ legendreDerivative n k :=
        (dvd_pow_self _ (by omega : n - k ≠ 0)).trans
          (pow_sub_dvd_iterate_derivative_pow _ n k)
      have hl : ((X : ℝ[X]) ^ 2 - 1).IsRoot (-1) := by norm_num [IsRoot]
      have hr : ((X : ℝ[X]) ^ 2 - 1).IsRoot 1 := by norm_num [IsRoot]
      have := gain_root hp hd (hl.dvd hj) (hr.dvd hj)
      omega
    · have := rolle_count (s := interiorRoots (legendreDerivative n k)) hd
        (fun _ hx => interior_mem hp hx)
      omega

theorem equalEigenvalues_roots {n m : ℕ} (hm : m ≤ n) :
    (equalEigenvalues n m 1).roots.card = m ∧ (equalEigenvalues n m 1).roots.Nodup ∧
    ∀ x ∈ (equalEigenvalues n m 1).roots, x ∈ Ioo (-1 : ℝ) 1 := by
  have hc : m ≤ (interiorRoots (equalEigenvalues n m 1)).card := by
    have h := derivative_count n (2 * n - m) (by omega)
    rw [show min (2 * n - m) (2 * n - (2 * n - m)) = m by omega] at h
    rw [equalEigenvalues_rodrigues hm, rodrigues, one_pow, map_one, interiorRoots,
      roots_C_mul _ (by positivity)]
    exact h
  let p := equalEigenvalues n m 1
  have h₁ : p.roots.card ≤ m := p.card_roots'.trans_eq (degree_equalEigenvalues _ _ _)
  have h₂ := p.roots.toFinset_card_le
  have h₃ : interiorRoots p ⊆ p.roots.toFinset := Finset.filter_subset _ _
  have h₄ := hc.trans (Finset.card_le_card h₃)
  refine ⟨le_antisymm h₁ (h₄.trans h₂), Multiset.toFinset_card_eq_card_iff_nodup.mp
    (le_antisymm h₂ (h₁.trans h₄)), fun x hx => ?_⟩
  have he := Finset.eq_of_subset_of_card_le h₃ (h₂.trans (h₁.trans hc))
  have hmem : x ∈ interiorRoots p := he.symm ▸ Multiset.mem_toFinset.mpr hx
  exact (Finset.mem_filter.mp hmem).2

end KneserPoulsen
