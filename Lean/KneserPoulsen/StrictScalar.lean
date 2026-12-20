module

public import KneserPoulsen.Perturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The strict inequality on reducing the positive scalar

A nonzero quadratic coefficient rules out constancy on any interval.
The proof also works if the starting point is on the cone boundary.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}

theorem esymm_pos {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) {j : ℕ} (hj : j ≤ s.card) :
    0 < s.esymm j := by
  let u := (s.powersetCard j).map Multiset.prod
  have hp (x : ℝ) (hx : x ∈ u) : 0 < x := by
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
    exact Multiset.prod_pos fun y hy => hs y
      (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hv).1 hy)
  have hc : 0 < u.card := by
    rw [Multiset.card_map, Multiset.card_powersetCard]
    exact Nat.choose_pos hj
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  change 0 < u.sum
  calc
    _ < x + (u.erase x).sum := add_pos_of_pos_of_nonneg (hp x hx)
      (Multiset.sum_nonneg fun y hy => (hp y (Multiset.mem_of_le (Multiset.erase_le _ _) hy)).le)
    _ = _ := by rw [← Multiset.sum_cons, Multiset.cons_erase hx]

def scalarPolynomial (n : ℕ) (s : Multiset ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (s.card / 2 + 1), C (c n k * s.esymm (s.card - 2 * k)) * X ^ (2 * k)

theorem eval_scalarPolynomial (n : ℕ) (s : Multiset ℝ) (d : ℝ) :
    (scalarPolynomial n s).eval d = eigenPolynomial n s d := by
  rw [scalarPolynomial, eval_finsetSum, eigenPolynomial_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_right_comm]

theorem quadratic_coeff_neg {s : Multiset ℝ} (hs : OnBranch n s d)
    (hm : 2 ≤ s.card) (hd : 0 < d) : (scalarPolynomial n s).coeff 2 < 0 := by
  have hn : 2 ≤ (n : ℝ) := by exact_mod_cast hm.trans hs.1
  have he : 0 < s.esymm (s.card - 2 * 1) :=
    esymm_pos (fun _ hx => hs.eigen_pos hm hd.ne' hx) (Nat.sub_le _ _)
  rw [scalarPolynomial, finsetSum_coeff, Finset.sum_eq_single 1]
  · rw [coeff_C_mul_X_pow, ite_eq_left (show 2 = 2 * (1 : ℕ) by rfl)]
    apply mul_neg_of_neg_of_pos _ he
    norm_num [c]
    linarith
  · intro k _ hk
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem reduce_scalar_strict (hm : 2 ≤ m) (hmn : m ≤ n) {T : symmetricMatrices m}
    (hu : (T, d) ∈ Γ n m) (ht : 0 ≤ t) (htd : t < d) :
    (T, t) ∈ interior (Γ n m) ∧ matrixPolynomial n T.val d < matrixPolynomial n T.val t := by
  have hd := ht.trans_lt htd
  have hT : T.val.IsSymm := T.property
  have hs := (onBranch_iff hmn (T, d)).mpr hu
  have he := charpoly_roots_card hT
  let p := scalarPolynomial n T.val.charpoly.roots - C (matrixPolynomial n T.val d)
  have hn : p ≠ 0 := by
    intro hzero
    have hc := congrArg (fun q : ℝ[X] => q.coeff 2) hzero
    simp [p] at hc
    exact (quadratic_coeff_neg hs (he.symm ▸ hm) hd).ne hc
  obtain ⟨a, ha, ha'⟩ := (Set.Ioo_infinite htd).exists_notMem_finset p.roots.toFinset
  have ha0 := ht.trans_lt ha.1
  have had : |a| ≤ d := by rw [abs_of_pos ha0]; exact ha.2.le
  have hat : |t| ≤ a := by rw [abs_of_nonneg ht]; exact ha.1.le
  have ht' : |t| ≤ d := hat.trans ha.2.le
  have hma : 0 < m := by omega
  have hle := reduce_scalar_le hmn hma hu hd had
  have hlt : matrixPolynomial n T.val d < matrixPolynomial n T.val a := by
    apply lt_of_le_of_ne hle
    intro hEq
    apply ha' (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_))
    unfold p
    rw [IsRoot, eval_sub, eval_C, eval_scalarPolynomial,
      ← matrixPolynomial_eq_eigenPolynomial hT, hEq, sub_self]
  have hv := reduce_scalar hmn hu hd had
  have hfinal := hlt.trans_le (reduce_scalar_le hmn hma hv ha0 hat)
  refine ⟨(mem_interior_Γ hmn).mpr ?_, hfinal⟩
  intro b hb
  rcases hb.eq_or_lt with hzero | hb
  · rw [← hzero, zero_smul, add_zero]
    exact ((matrixForm_direction hmn).nonneg hu).trans_lt hfinal
  · exact mem_Γ.mp (reduce_scalar hmn hu hd ht') b hb

end KneserPoulsen
