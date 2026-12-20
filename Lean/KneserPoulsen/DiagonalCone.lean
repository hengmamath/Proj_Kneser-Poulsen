module

public import KneserPoulsen.MatrixCone
public import Mathlib.Algebra.Order.Star.Real

/-!
# The branch in eigenvalue coordinates

Use a multiset, so deletion removes just one copy at a repeated eigenvalue.
Adding a positive semidefinite matrix preserves membership and increases
the polynomial weakly. The diagonal case allows coordinatewise comparison.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

open Matrix Garding

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

theorem matrixForm_le_add {u v : symmetricMatrices m × ℝ} (hm : m ≤ n)
    (hu : u ∈ Γ n m) (hv : v ∈ Γ n m) : matrixForm n u ≤ matrixForm n (u + v) := by
  have h := matrixForm_direction hm
  by_cases hm' : m = 0
  · subst m
    simp [matrixForm, matrixPolynomial_empty]
  have ha := h.superadditive (Nat.pos_of_ne_zero hm') hu hv
  have hb := Real.rpow_nonneg (h.nonneg hv) (m : ℝ)⁻¹
  exact (Real.rpow_le_rpow_iff (h.nonneg hu) (h.nonneg (h.add hu hv))
    (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hm'))).mp
      ((le_add_of_nonneg_right hb).trans ha)

theorem posSemidef_mem_Γ (n : ℕ) (T : symmetricMatrices m) (hT : T.val.PosSemidef) :
    (T, (0 : ℝ)) ∈ Γ n m := by
  rw [mem_Γ]
  intro t ht
  rw [matrixPolynomial_det, add_comm]
  have hi : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := Matrix.PosDef.one
  exact ((hi.smul ht).add_posSemidef hT).det_pos

def OnBranch (n : ℕ) (s : Multiset ℝ) (d : ℝ) : Prop :=
  s.card ≤ n ∧ ∀ t : ℝ, 0 < t → 0 < (eigenvalueShift n s d).eval t

theorem onBranch_iff (hm : m ≤ n) (u : symmetricMatrices m × ℝ) :
    OnBranch n u.1.val.charpoly.roots u.2 ↔ u ∈ Γ n m := by
  have hT : u.1.val.IsSymm := u.1.property
  simp only [OnBranch, charpoly_roots_card hT, hm, true_and, mem_Γ, matrixPolynomial_shift hT]

def diagonalPair (r : Fin m → ℝ) (d : ℝ) : symmetricMatrices m × ℝ :=
  (⟨Matrix.diagonal r, isSymm_diagonal r⟩, d)

theorem diagonal_roots (r : Fin m → ℝ) :
    (Matrix.diagonal r).charpoly.roots = ↑(List.ofFn r) := by
  rw [Matrix.charpoly_diagonal]
  exact RealRoots.product_roots r

theorem diagonal_value (n : ℕ) (r : Fin m → ℝ) (d : ℝ) :
    matrixForm n (diagonalPair r d) = eigenPolynomial n (List.ofFn r) d := by
  change matrixPolynomial n (Matrix.diagonal r) d = _
  rw [matrixPolynomial_eq_eigenPolynomial (isSymm_diagonal _), diagonal_roots]

theorem diagonal_mem (hm : m ≤ n) (r : Fin m → ℝ) (d : ℝ) :
    diagonalPair r d ∈ Γ n m ↔ OnBranch n (List.ofFn r) d := by
  rw [← onBranch_iff hm]
  change OnBranch n (Matrix.diagonal r).charpoly.roots d ↔ _
  rw [diagonal_roots]

theorem ofFn_exists (s : Multiset ℝ) : ∃ r : Fin s.card → ℝ, ↑(List.ofFn r) = s := by
  have h (l : List ℝ) (k : ℕ) (hk : l.length = k) :
      ∃ r : Fin k → ℝ, ↑(List.ofFn r) = (↑l : Multiset ℝ) := by
    subst k
    exact ⟨l.get, by rw [List.ofFn_get]⟩
  obtain ⟨r, hr⟩ := h s.toList s.card (by simp)
  exact ⟨r, hr.trans s.coe_toList⟩

namespace OnBranch

theorem nonneg (h : OnBranch n s d) : 0 ≤ eigenPolynomial n s d := by
  obtain ⟨r, hr⟩ := ofFn_exists s
  have hu : diagonalPair r d ∈ Γ n s.card := (diagonal_mem h.1 r d).mpr (by rwa [hr])
  have hv := (matrixForm_direction h.1).nonneg hu
  rwa [diagonal_value, hr] at hv

theorem mono {r q : Fin m → ℝ} (h : OnBranch n (List.ofFn r) d) (hrq : r ≤ q) :
    OnBranch n (List.ofFn q) d ∧
    eigenPolynomial n (List.ofFn r) d ≤ eigenPolynomial n (List.ofFn q) d := by
  have hm : m ≤ n := by simpa using h.1
  have hu := (diagonal_mem hm r d).mpr h
  have hv : diagonalPair (q - r) 0 ∈ Γ n m :=
    posSemidef_mem_Γ n _ (Matrix.posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hrq i))
  have ha : diagonalPair r d + diagonalPair (q - r) 0 = diagonalPair q d := by
    apply Prod.ext
    · apply Subtype.ext
      change Matrix.diagonal r + Matrix.diagonal (q - r) = Matrix.diagonal q
      rw [Matrix.diagonal_add]
      congr 1
      funext i
      simp
    · exact add_zero d
  have hc := (matrixForm_direction hm).add hu hv
  have hl := matrixForm_le_add hm hu hv
  rw [ha] at hc hl
  rw [diagonal_value, diagonal_value] at hl
  exact ⟨(diagonal_mem hm q d).mp hc, hl⟩

theorem increase (h : OnBranch n (x ::ₘ s) d) (hxy : x ≤ y) :
    OnBranch n (y ::ₘ s) d ∧
    eigenPolynomial n (x ::ₘ s) d ≤ eigenPolynomial n (y ::ₘ s) d := by
  obtain ⟨r, hr⟩ := ofFn_exists s
  have hu : OnBranch n (List.ofFn (Fin.cons x r)) d := by
    rw [List.ofFn_cons, ← Multiset.cons_coe, hr]
    exact h
  have hl : (Fin.cons x r : Fin (s.card + 1) → ℝ) ≤ Fin.cons y r := by
    intro i
    cases i using Fin.cases
    · simpa
    · simp
  simpa only [List.ofFn_cons, ← Multiset.cons_coe, hr] using hu.mono hl

theorem shift (h : OnBranch n s d) (ht : 0 ≤ t) :
    OnBranch n (s.map (fun x => t + x)) d ∧
    eigenPolynomial n s d ≤ (eigenvalueShift n s d).eval t := by
  obtain ⟨r, hr⟩ := ofFn_exists s
  have hu : OnBranch n (List.ofFn r) d := by rwa [hr]
  have hl : r ≤ (fun x => t + x) ∘ r := fun i => le_add_of_nonneg_left ht
  have ha := hu.mono hl
  rw [← List.map_ofFn, ← Multiset.map_coe, hr, ← eigenvalueShift_eval] at ha
  exact ha

end OnBranch

end KneserPoulsen
