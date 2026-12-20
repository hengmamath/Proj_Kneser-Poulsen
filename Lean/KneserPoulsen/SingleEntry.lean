module

public import KneserPoulsen.StrictScalar
public import Mathlib.Data.Matrix.Basis

/-!
# A single matrix entry at a diagonal base point

Off-diagonal increments leave the characteristic polynomial unchanged
by triangularity. On the diagonal, changing entry i replaces exactly
one occurrence of its value in the multiset, even at repeated eigenvalues.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}
variable {r : Fin m → ℝ} {i j : Fin m}

private theorem upper_single_charpoly (r : Fin m → ℝ) (h : i < j) (a : ℝ) :
    (Matrix.diagonal r + single i j a).charpoly = (Matrix.diagonal r).charpoly := by
  have hu : (Matrix.diagonal r + single i j a).IsUpperTriangular := by
    intro k l hkl
    change l < k at hkl
    have hn : ¬(i = k ∧ j = l) := by
      rintro ⟨rfl, rfl⟩
      exact not_lt_of_ge h.le hkl
    simp [hn, hkl.ne']
  rw [charpoly_of_isUpperTriangular _ hu, charpoly_diagonal]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hn : ¬(i = k ∧ j = k) := fun hh => h.ne (hh.1.trans hh.2.symm)
  simp [hn]

theorem offdiag_charpoly (r : Fin m → ℝ) (h : i ≠ j) (a : ℝ) :
    (Matrix.diagonal r + single i j a).charpoly = (Matrix.diagonal r).charpoly := by
  rcases lt_or_gt_of_ne h with h | h
  · exact upper_single_charpoly _ h _
  · rw [← charpoly_transpose, transpose_add, diagonal_transpose, transpose_single]
    exact upper_single_charpoly _ h _

theorem single_roots (r : Fin m → ℝ) (i : Fin m) (a : ℝ) :
    (Matrix.diagonal r + single i i a).charpoly.roots =
      (r i + a) ::ₘ (↑(List.ofFn r) : Multiset ℝ).erase (r i) := by
  let s := (Finset.univ : Finset (Fin m)).val
  have hi : i ∈ s := Finset.mem_val.symm ▸ Finset.mem_univ i
  have hu (q : Fin m → ℝ) : (↑(List.ofFn q) : Multiset ℝ) =
      q i ::ₘ (s.erase i).map q := by
    rw [← Fin.univ_val_map]
    exact (congrArg (Multiset.map q) (Multiset.cons_erase hi)).symm.trans
      (Multiset.map_cons ..)
  rw [← diagonal_single, diagonal_add, diagonal_roots, hu, hu, Multiset.erase_cons_head,
    Pi.single_eq_same]
  congr 1
  apply Multiset.map_congr rfl
  intro j hj
  have hne : j ≠ i := by
    intro he
    exact (show s.Nodup from Finset.univ.nodup).notMem_erase (he ▸ hj)
  rw [Pi.single_eq_of_ne hne, add_zero]

theorem diagonal_entry_value (n : ℕ) (r : Fin m → ℝ) (i : Fin m) (a d : ℝ) :
    matrixPolynomial n (Matrix.diagonal r + single i i a) d =
      eigenPolynomial n ((r i + a) ::ₘ (↑(List.ofFn r) : Multiset ℝ).erase (r i)) d := by
  have h : (Matrix.diagonal r + single i i a).IsSymm := by
    rw [← diagonal_single, diagonal_add]
    exact isSymm_diagonal _
  rw [matrixPolynomial_eq_eigenPolynomial h, single_roots]

theorem smooth_matrixPolynomial (n m : ℕ) (d : ℝ) :
    ContDiff ℝ ∞ (fun T : Matrix (Fin m) (Fin m) ℝ => matrixPolynomial n T d) := by
  have hentry (i j : Fin m) :
      ContDiff ℝ ∞ (fun T : Matrix (Fin m) (Fin m) ℝ => T i j) :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).contDiff
  have hcoeff (k : ℕ) (hk : k ≤ Fintype.card (Fin m)) :
      ContDiff ℝ ∞ (fun T : Matrix (Fin m) (Fin m) ℝ => T.charpoly.coeff k) := by
    have he (T : Matrix (Fin m) (Fin m) ℝ) :=
      Matrix.charpoly_coeff_eq_sum_minors T (Fintype.card (Fin m) - k) (Nat.sub_le _ _)
    simp only [Nat.sub_sub_self hk] at he
    simp_rw [he, Matrix.det_apply']
    refine contDiff_const.mul (ContDiff.sum fun s _ => ContDiff.sum fun σ _ => ?_)
    exact contDiff_const.mul (contDiff_prod fun i _ => hentry (σ i) i)
  unfold matrixPolynomial
  refine ContDiff.sum fun k hk => contDiff_const.mul (contDiff_const.mul (hcoeff _ ?_))
  rw [Fintype.card_fin]
  rw [Finset.mem_range] at hk
  omega

theorem matrixPolynomial_line (n : ℕ) (T V : Matrix (Fin m) (Fin m) ℝ) (d : ℝ) :
    HasDerivAt (fun a : ℝ => matrixPolynomial n (T + a • V) d)
      (fderiv ℝ (fun A => matrixPolynomial n A d) T V) 0 := by
  have he : HasDerivAt (fun t : ℝ => T + t • V) V 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add T)
  have hd := (smooth_matrixPolynomial n m d).differentiable (by simp) (T + (0 : ℝ) • V)
  simpa only [zero_smul, add_zero, Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt 0 he

end KneserPoulsen
