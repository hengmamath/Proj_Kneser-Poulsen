module

public import KneserPoulsen.BoundaryDeletion

/-!
# Strict ellipticity up to the boundary, Lemma 2.3 (1)

Suppose a deleted polynomial vanishes. Go to the least possible
value of that coordinate. The identity derivative must vanish there.
The difference identity and induction then force every coordinate to
equal that least value, contradicting simplicity on the diagonal.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

private theorem no_common_diagonal_root (hm : m + 1 ≤ n) (x : ℝ)
    (hp : eigenPolynomial n (x ::ₘ Multiset.replicate m x) 1 = 0)
    (hq : eigenPolynomial n (Multiset.replicate m x) 1 = 0) : False := by
  have hd := (equalEigenvalues_roots hm).2.1
  have hc := Multiset.nodup_iff_count_le_one.mp hd x
  rw [count_roots] at hc
  apply not_lt_of_ge hc
  apply (one_lt_rootMultiplicity_iff_isRoot (monic_equalEigenvalues _ _ _).ne_zero).mpr
  constructor
  · rwa [IsRoot, eval_equalEigenvalues, Multiset.replicate_succ]
  · rw [IsRoot, equalEigenvalues, Polar.derivative_diagonal, eval_mul]
    change _ * (equalEigenvalues n m 1).eval x = _
    rw [eval_equalEigenvalues, hq, mul_zero]

namespace OnBranch

theorem partial_pos_one (h : OnBranch n (x ::ₘ s) 1) : 0 < eigenPolynomial n s 1 := by
  induction s using Multiset.strongInductionOn generalizing x with
  | _ s ih =>
    by_contra! hle
    have hq := le_antisymm hle h.partial_nonneg
    obtain ⟨z, hz, hp, hl⟩ := h.least_coordinate
    have hd := hz.least_identity_zero hp hq hl
    have he : s = Multiset.replicate s.card z := by
      apply Multiset.eq_replicate_card.mpr
      intro y hy
      obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hy
      have hu := ih u (Multiset.lt_cons_self u y) hz.delete
      rw [Multiset.cons_swap] at hz hd
      have hz' := le_antisymm (hz.partial_le_identity.trans_eq hd) hz.partial_nonneg
      have heq := eigenPolynomial_diff n u 1 z y
      rw [hq, hz', sub_self, eq_comm, mul_eq_zero, sub_eq_zero] at heq
      exact heq.resolve_right hu.ne'
    have hm : s.card + 1 ≤ n := by simpa using h.1
    exact no_common_diagonal_root hm z (by rwa [← he]) (by rwa [← he])

theorem partial_pos (h : OnBranch n (x ::ₘ s) d) (hd : 0 < d) :
    0 < eigenPolynomial n s d := by
  have hs := h.scale (inv_pos.mpr hd).le
  rw [Multiset.map_cons, inv_mul_cancel₀ hd.ne'] at hs
  have hp := hs.partial_pos_one
  have he := eigenPolynomial_scale h.delete.1 d⁻¹ d
  rw [inv_mul_cancel₀ hd.ne'] at he
  rw [he] at hp
  exact pos_of_mul_pos_right hp (pow_nonneg (inv_pos.mpr hd).le _)

theorem identity_pos (h : OnBranch n s d) (hm : 0 < s.card) (hd : 0 < d) :
    0 < identityDerivative n s d := by
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hm
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hx
  exact (h.partial_pos hd).trans_le h.partial_le_identity

theorem erase (h : OnBranch n s d) (hd : 0 < d) (hx : x ∈ s) :
    OnBranch n (s.erase x) d ∧ 0 < eigenPolynomial n (s.erase x) d ∧
      HasDerivAt (fun y : ℝ => eigenPolynomial n (y ::ₘ s.erase x) d)
        (eigenPolynomial n (s.erase x) d) x := by
  have h' : OnBranch n (x ::ₘ s.erase x) d := by rwa [Multiset.cons_erase hx]
  exact ⟨h'.delete, h'.partial_pos hd, eigenPolynomial_partial ..⟩

end OnBranch

theorem lemma_2_3_part_one {u : symmetricMatrices m × ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (hu : u ∈ Γ n m) (hd : 0 < u.2) :
    (2 ≤ m → u.1.val.PosDef) ∧ 0 < identityDerivative n u.1.val.charpoly.roots u.2 ∧
    ∀ x ∈ u.1.val.charpoly.roots,
      OnBranch n (u.1.val.charpoly.roots.erase x) u.2 ∧
      0 < eigenPolynomial n (u.1.val.charpoly.roots.erase x) u.2 ∧
      HasDerivAt (fun y : ℝ => eigenPolynomial n (y ::ₘ u.1.val.charpoly.roots.erase x) u.2)
        (eigenPolynomial n (u.1.val.charpoly.roots.erase x) u.2) x := by
  have h := (onBranch_iff hmn u).mpr hu
  have hc := charpoly_roots_card (show u.1.val.IsSymm from u.1.property)
  exact ⟨fun hm' => posDef_of_mem_Γ hm' hmn hd hu,
    h.identity_pos (by rwa [hc]) hd, fun _ hx => h.erase hd hx⟩

end KneserPoulsen
