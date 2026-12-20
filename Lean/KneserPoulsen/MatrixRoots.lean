module

public import KneserPoulsen.EigenvalueRoots
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Lemma 2.1 in matrix form

Use characteristic coefficients so that polynomiality in the entries is
visible even before restricting to symmetric matrices. Vieta's formula
identifies the resulting expression with the one in the manuscript.
-/

@[expose] public section
noncomputable section
open Polynomial Matrix Set
open scoped Polynomial

namespace KneserPoulsen

variable {m n : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}

/-- Equation (pol), with the ambient dimension fixed while the size may decrease. -/
def matrixPolynomial (n : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) (d : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m / 2 + 1), c n k * d ^ (2 * k) *
    ((-1 : ℝ) ^ (m - 2 * k) * T.charpoly.coeff (2 * k))

theorem charpoly_roots_card (hT : T.IsSymm) : T.charpoly.roots.card = m := by
  rw [splits_iff_card_roots.mp (isHermitian_iff_isSymm.mpr hT).splits_charpoly,
    charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem matrixPolynomial_eq_eigenPolynomial (hT : T.IsSymm) (n : ℕ) (d : ℝ) :
    matrixPolynomial n T d = eigenPolynomial n T.charpoly.roots d := by
  rw [matrixPolynomial, eigenPolynomial_eq_sum, charpoly_roots_card hT]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 2 * k ≤ T.charpoly.natDegree := by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Finset.mem_range] at hk
    omega
  rw [coeff_eq_esymm_roots_of_splits (isHermitian_iff_isSymm.mpr hT).splits_charpoly hk',
    charpoly_natDegree_eq_dim, Fintype.card_fin, T.charpoly_monic.leadingCoeff, one_mul,
    ← mul_assoc ((-1 : ℝ) ^ _), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem matrixPolynomial_empty (n : ℕ) (T : Matrix (Fin 0) (Fin 0) ℝ) (d : ℝ) :
    matrixPolynomial n T d = 1 := by
  rw [Subsingleton.elim T 0]
  simp [matrixPolynomial, c]

theorem matrixPolynomial_det (n : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixPolynomial n T 0 = T.det := by
  rw [matrixPolynomial, Finset.sum_eq_single 0, T.det_eq_sign_charpoly_coeff]
  · simp [c]
  · intro k _ hk
    simp [zero_pow (show 2 * k ≠ 0 by omega)]
  · simp

theorem matrix_shift_roots (T : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (T + t • 1).charpoly.roots = T.charpoly.roots.map (fun x => t + x) := by
  have hs : T + t • 1 = T - scalar (Fin m) (-t) := by
    rw [map_neg, sub_neg_eq_add, smul_one_eq_diagonal]
    rfl
  rw [hs, charpoly_sub_scalar]
  simpa [add_comm] using roots_comp_C_mul_X_add_C T.charpoly 1 (-t) isUnit_one

theorem matrixPolynomial_shift (hT : T.IsSymm) (n : ℕ) (d t : ℝ) :
    matrixPolynomial n (T + t • 1) d = (eigenvalueShift n T.charpoly.roots d).eval t := by
  rw [matrixPolynomial_eq_eigenPolynomial (hT.add (isSymm_one.smul _)),
    matrix_shift_roots, eigenvalueShift_eval]

theorem matrixPolynomial_scalar (n m : ℕ) (d x : ℝ) :
    matrixPolynomial n (x • (1 : Matrix (Fin m) (Fin m) ℝ)) d =
      (equalEigenvalues n m d).eval x := by
  have h := matrixPolynomial_shift (m := m) isSymm_zero n d x
  simpa [charpoly_zero, roots_X_pow, Multiset.nsmul_singleton, Multiset.map_replicate,
    eigenvalueShift_eval, eval_equalEigenvalues] using h

/-- Lemma 2.1, including the harmless size-zero case. The second root
count is the cardinal of a multiset, so multiplicities are retained. -/
theorem lemma_2_1 (hm : m ≤ n) :
    (∃ p : ℝ[X], p.Monic ∧ p.natDegree = m ∧ p.roots.card = m ∧ p.roots.Nodup ∧
      (∀ x ∈ p.roots, x ∈ Ioo (-1 : ℝ) 1) ∧
      ∀ x : ℝ, p.eval x = matrixPolynomial n (x • (1 : Matrix (Fin m) (Fin m) ℝ)) 1) ∧
    ∀ T : Matrix (Fin m) (Fin m) ℝ, T.IsSymm → ∀ d : ℝ,
      ∃ p : ℝ[X], p.Monic ∧ p.natDegree = m ∧ p.roots.card = m ∧
        ∀ t : ℝ, p.eval t = matrixPolynomial n (T + t • 1) d := by
  obtain ⟨hc, hnd, hi⟩ := equalEigenvalues_roots hm
  refine ⟨⟨_, monic_equalEigenvalues n m 1, degree_equalEigenvalues _ _ _, hc, hnd,
    hi, fun x => (matrixPolynomial_scalar n m 1 x).symm⟩, ?_⟩
  intro T hT d
  have h := charpoly_roots_card hT
  obtain ⟨hmon, hd, hr⟩ := eigenvalueShift_roots (h.trans_le hm) d
  exact ⟨_, hmon, hd.trans h, hr.trans h, fun t => (matrixPolynomial_shift hT n d t).symm⟩

end KneserPoulsen
