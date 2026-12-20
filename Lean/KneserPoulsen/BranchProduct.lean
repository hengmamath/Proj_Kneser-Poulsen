module

public import KneserPoulsen.Admissibility

/-!
§§2 and 6. Uniform determinant floor from deletion of all but two entries.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}


theorem OnBranch.prod_bound {s : Multiset ℝ} (h : OnBranch n s d) (hm : 2 ≤ s.card)
    (hd : 1 ≤ d) : (1 / (2 * (n:ℝ) - 1)) ^ s.card ≤ s.prod := by
  induction s using Multiset.strongInductionOn with
  | ih s ih =>
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.card_cons] at hm
  obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < u.card by omega)
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hy
  have hn := h.1
  simp only [Multiset.card_cons] at hn hm ⊢
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  let c := 1 / (2 * (n:ℝ) - 1)
  have hc : 0 < c := one_div_pos.mpr (by linarith)
  have hxy : c ^ 2 ≤ x*y := by
    have he : c ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2 * (n:ℝ) - 1)).mpr (by linarith)
    exact (pow_le_of_le_one hc.le he (by decide : 2 ≠ 0)).trans
      ((div_le_div_of_nonneg_right (one_le_pow₀ hd) (by linarith)).trans h.pair_bound)
  by_cases hv : v = 0
  · subst v
    simpa [c] using hxy
  have hvc := Multiset.card_pos.mpr hv
  have hx' := h.eigen_nonneg (Multiset.mem_cons_self _ _)
  have hy' := h.delete.eigen_nonneg (Multiset.mem_cons_self _ _)
  rw [pow_succ',Multiset.prod_cons]
  rcases le_total c x with hx''|hx''
  · have he := ih _ (Multiset.lt_cons_self _ _) h.delete (by rw [Multiset.card_cons]; omega)
    rw [Multiset.card_cons] at he
    exact mul_le_mul hx'' he (by positivity) hx'
  · have hy'' : c ≤ y := by
      apply le_of_mul_le_mul_left _ hc
      rw [← sq]
      exact hxy.trans (mul_le_mul_of_nonneg_right hx'' hy')
    have h' := (show OnBranch n (y ::ₘ x ::ₘ v) d by rw [Multiset.cons_swap]; exact h)
    have hlt : x ::ₘ v < x ::ₘ y ::ₘ v := by
      rw [Multiset.cons_swap]
      exact Multiset.lt_cons_self _ _
    rw [Multiset.prod_cons,mul_left_comm x y]
    have he := ih _ hlt h'.delete (by rw [Multiset.card_cons]; omega)
    rw [Multiset.card_cons,Multiset.prod_cons] at he
    exact mul_le_mul hy'' he (by positivity) hy'

theorem det_floor {T : symmetricMatrices n} (hn : 2 ≤ n) (hd : 1 ≤ d) (hu : (T,d) ∈ Γ n n) :
    (1 / (2 * (n:ℝ) - 1)) ^ n ≤ T.val.det := by
  have hs : T.val.IsSymm := T.property
  have hh := isHermitian_iff_isSymm.mpr hs
  have he := ((onBranch_iff le_rfl (T,d)).mpr hu).prod_bound
    (show 2 ≤ T.val.charpoly.roots.card by rwa [charpoly_roots_card hs]) hd
  change _ ^ T.val.charpoly.roots.card ≤ T.val.charpoly.roots.prod at he
  rw [charpoly_roots_card hs,hh.roots_charpoly_eq_eigenvalues] at he
  rw [hh.det_eq_prod_eigenvalues]
  exact he

end KneserPoulsen
