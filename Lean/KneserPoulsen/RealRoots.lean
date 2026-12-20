module

public import KneserPoulsen.EigenvalueRoots
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordered real roots, with multiplicity

The tuple of real roots of a monic split polynomial is unique when
listed in increasing order. A single complex evaluation bounds each
entry, since every factor of the polynomial at i has modulus at least one.
-/

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped Polynomial

namespace KneserPoulsen.RealRoots

variable {m : ℕ} {p : ℝ[X]} {r s : Fin m → ℝ}

def product (r : Fin m → ℝ) : ℝ[X] := ∏ i, (X - C (r i))

theorem product_eval (r : Fin m → ℝ) (t : ℝ) :
    (product r).eval t = ∏ i, (t - r i) := by
  simp [product, eval_prod]

theorem product_roots (r : Fin m → ℝ) : (product r).roots = ↑(List.ofFn r) := by
  have h : product r = ((↑(List.ofFn r) : Multiset ℝ).map (fun x => X - C x)).prod := by
    change product r = ((List.ofFn r).map (fun x => X - C x)).prod
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [h, roots_multiset_prod_X_sub_C]

theorem product_monic (r : Fin m → ℝ) : (product r).Monic :=
  monic_prod_X_sub_C _ _

theorem product_splits (r : Fin m → ℝ) : (product r).Splits :=
  Splits.prod fun _ _ => Splits.X_sub_C _

theorem product_degree (r : Fin m → ℝ) : (product r).natDegree = m := by
  rw [← splits_iff_card_roots.mp (product_splits r), product_roots]
  simp

theorem tuple_exists (hm : p.Monic) (hd : p.natDegree = m) (hs : p.Splits) :
    ∃ r : Fin m → ℝ, Monotone r ∧ p = product r := by
  have hc : (p.roots.sort (· ≤ ·)).length = m := by
    rw [Multiset.length_sort, splits_iff_card_roots.mp hs, hd]
  clear hd
  subst m
  let l := p.roots.sort (· ≤ ·)
  have hl : l.SortedLE := List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  refine ⟨l.get, hl.monotone_get, ?_⟩
  have he : (product l.get).roots = p.roots := by
    rw [product_roots, List.ofFn_get]
    exact Multiset.sort_eq _ _
  exact (hs.eq_prod_roots_of_monic hm).trans (by
    exact (congrArg (fun u : Multiset ℝ => (u.map (fun x => X - C x)).prod) he.symm).trans
      ((product_splits _).eq_prod_roots_of_monic (product_monic _)).symm)

theorem tuple_unique (hr : Monotone r) (hs : Monotone s) (h : product r = product s) :
    r = s := by
  have he := congrArg Polynomial.roots h
  rw [product_roots, product_roots] at he
  exact List.ofFn_injective (List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    hr.sortedLE_ofFn.pairwise hs.sortedLE_ofFn.pairwise (Multiset.coe_eq_coe.mp he))

theorem tuple_injective (h : (product r).roots.Nodup) : Function.Injective r := by
  rwa [product_roots, Multiset.coe_nodup, List.nodup_ofFn] at h

theorem tuple_bound (r : Fin m → ℝ) (i : Fin m) :
    |r i| ≤ ‖eval₂RingHom ofRealHom I (product r)‖ := by
  have h (j : Fin m) : 1 ≤ ‖I - (r j : ℂ)‖ := by
    simpa using abs_im_le_norm (I - (r j : ℂ))
  have hi : |r i| ≤ ‖I - (r i : ℂ)‖ := by
    simpa using abs_re_le_norm (I - (r i : ℂ))
  simp only [product, map_prod, map_sub, coe_eval₂RingHom, eval₂_X, eval₂_C,
    ofRealHom_eq_coe, norm_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact hi.trans (le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun j _ => h j))

end KneserPoulsen.RealRoots
