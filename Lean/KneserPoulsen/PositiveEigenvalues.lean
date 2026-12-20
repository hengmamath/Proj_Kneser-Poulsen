module

public import KneserPoulsen.Deletion
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity of the individual eigenvalues

Deletion reduces the problem to sizes one and two and gives the
pairwise bound of §2.3, including pairs of equal eigenvalues.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

@[simp] theorem eigenPolynomial_empty (n : ℕ) (d : ℝ) : eigenPolynomial n 0 d = 1 := by
  simp [eigenPolynomial]

@[simp] theorem eigenPolynomial_singleton (n : ℕ) (d x : ℝ) :
    eigenPolynomial n {x} d = x := by
  change eigenPolynomial n (x ::ₘ 0) d = x
  simp only [eigenPolynomial, Polar.form_affine, Polar.form_empty, Polar.shift]
  norm_num [legendreWeight, c]

theorem eigenPolynomial_pair (n : ℕ) (d x y : ℝ) :
    eigenPolynomial n (x ::ₘ {y}) d = x * y - d ^ 2 / (2 * (n : ℝ) - 1) := by
  change eigenPolynomial n (x ::ₘ y ::ₘ 0) d = _
  simp only [eigenPolynomial, Polar.form_affine, Polar.form_empty, Polar.shift]
  norm_num [legendreWeight, c]
  ring

namespace OnBranch

theorem eigen_nonneg (h : OnBranch n s d) (hx : x ∈ s) : 0 ≤ x := by
  simpa using (h.submultiset (Multiset.singleton_le.mpr hx)).nonneg

theorem pair_bound (h : OnBranch n (x ::ₘ y ::ₘ s) d) :
    d ^ 2 / (2 * (n : ℝ) - 1) ≤ x * y := by
  have ha : x ::ₘ ({y} : Multiset ℝ) ≤ x ::ₘ y ::ₘ s :=
    Multiset.cons_le_cons _ (Multiset.singleton_le.mpr (Multiset.mem_cons_self _ _))
  have hb := (h.submultiset ha).nonneg
  rwa [eigenPolynomial_pair, sub_nonneg] at hb

theorem eigen_pos (h : OnBranch n s d) (hm : 2 ≤ s.card) (hd : d ≠ 0) (hx : x ∈ s) :
    0 < x := by
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.card_cons] at hm
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < u.card by omega)
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hy
  have hn := h.1
  rw [Multiset.card_cons, Multiset.card_cons] at hn
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  exact pos_of_mul_pos_left
    ((div_pos (sq_pos_of_ne_zero hd) (by linarith : 0 < 2 * (n : ℝ) - 1)).trans_le
      h.pair_bound) (h.delete.eigen_nonneg (Multiset.mem_cons_self _ _))

end OnBranch

theorem posDef_of_mem_Γ {u : symmetricMatrices m × ℝ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hd : 0 < u.2) (hu : u ∈ Γ n m) : u.1.val.PosDef := by
  have hT : u.1.val.IsSymm := u.1.property
  have hH := Matrix.isHermitian_iff_isSymm.mpr hT
  apply hH.posDef_iff_eigenvalues_pos.mpr
  intro i
  apply ((onBranch_iff hmn u).mpr hu).eigen_pos (by rwa [charpoly_roots_card hT]) hd.ne'
  rw [hH.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp]
  exact Multiset.mem_map_of_mem _ (by rw [Finset.mem_val]; exact Finset.mem_univ i)

end KneserPoulsen
