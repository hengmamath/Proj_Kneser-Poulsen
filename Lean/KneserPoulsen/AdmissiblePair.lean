module

public import KneserPoulsen.TraceOrder

/-!
# The pointwise branch condition in Section 4

The scalar is independent of the matrix here. Allowing zero gives the
closed extension of the condition. At a height jet the scalar is at least one.
The parameter q is the ratio of the requested density to the positive factor γ.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {q : ℝ} {u : symmetricMatrices n × ℝ}

def admissiblePairs (n : ℕ) (q : ℝ) : Set (symmetricMatrices n × ℝ) :=
  {u | u ∈ Γ n n ∧ 0 ≤ u.2 ∧ q * u.2 ^ (2*n+1) ≤ matrixForm n u}

def strictPairs (n : ℕ) (q : ℝ) : Set (symmetricMatrices n × ℝ) :=
  {u | u ∈ interior (Γ n n) ∧ 0 < u.2 ∧ q * u.2 ^ (2*n+1) < matrixForm n u}

theorem strictPairs_subset (n : ℕ) (q : ℝ) : strictPairs n q ⊆ admissiblePairs n q :=
  fun _ hu => ⟨interior_subset hu.1, hu.2.1.le, hu.2.2.le⟩

theorem strictPairs_iff (hq : 0 ≤ q) :
    u ∈ strictPairs n q ↔ u ∈ Γ n n ∧ 0 < u.2 ∧ q * u.2 ^ (2*n+1) < matrixForm n u := by
  refine ⟨fun h => ⟨interior_subset h.1, h.2⟩, ?_⟩
  rintro ⟨h, hd, hp⟩
  refine ⟨(mem_interior_Γ le_rfl).mpr ?_, hd, hp⟩
  intro a ha
  rcases ha.eq_or_lt with rfl | ha
  · simpa [matrixForm] using lt_of_le_of_lt (mul_nonneg hq (pow_nonneg hd.le _)) hp
  · exact mem_Γ.mp h a ha

theorem closed_admissiblePairs (n : ℕ) (q : ℝ) : IsClosed (admissiblePairs n q) :=
  (matrixForm_direction (le_refl n)).isClosed_cone.inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_const.mul (continuous_snd.pow _)) (smooth_matrixForm n n).continuous))

theorem open_strictPairs (n : ℕ) (q : ℝ) : IsOpen (strictPairs n q) :=
  isOpen_interior.inter ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_const.mul (continuous_snd.pow _)) (smooth_matrixForm n n).continuous))

theorem convex_admissiblePairs (hn : 0 < n) (hq : 0 ≤ q) :
    Convex ℝ (admissiblePairs n q) := by
  have h := matrixForm_direction (le_refl n)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : 1 ≤ ((2*n+1 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hn']
    push_cast
    linarith
  have hc := ConvexOn.smul (Real.rpow_nonneg hq (n : ℝ)⁻¹) (convexOn_rpow he)
  have heq (x : symmetricMatrices n × ℝ) (hx : x ∈ Γ n n) (hd : 0 ≤ x.2) :
      q * x.2 ^ (2*n+1) ≤ matrixForm n x ↔
      q ^ (n : ℝ)⁻¹ • x.2 ^ (((2*n+1 : ℕ) : ℝ) * (n : ℝ)⁻¹) ≤
        matrixForm n x ^ (n : ℝ)⁻¹ := by
    rw [smul_eq_mul, Real.rpow_natCast_mul hd, ← Real.mul_rpow hq (pow_nonneg hd _),
      Real.rpow_le_rpow_iff (mul_nonneg hq (pow_nonneg hd _)) (h.nonneg hx) (inv_pos.mpr hn')]
  rintro x ⟨hx, hdx, hpx⟩ y ⟨hy, hdy, hpy⟩ a b ha hb hab
  have hv := h.convex hx hy ha hb hab
  have hd : 0 ≤ (a • x + b • y).2 := add_nonneg
    (smul_nonneg ha hdx) (smul_nonneg hb hdy)
  refine ⟨hv, hd, (heq _ hv hd).mpr ?_⟩
  exact (hc.2 hdx hdy ha hb hab).trans
    ((add_le_add (smul_le_smul_of_nonneg_left ((heq _ hx hdx).mp hpx) ha)
      (smul_le_smul_of_nonneg_left ((heq _ hy hdy).mp hpy) hb)).trans
        ((h.concave hn).2 hx hy ha hb hab))

theorem strictPairs_decrease (hn : 2 ≤ n) (hq : 0 ≤ q) (hu : u ∈ admissiblePairs n q)
    (ht : 0 < t) (htd : t < u.2) : (u.1, t) ∈ strictPairs n q := by
  obtain ⟨hi, hp⟩ := reduce_scalar_strict hn le_rfl hu.1 ht.le htd
  exact ⟨hi, ht, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htd.le _) hq).trans_lt
    (hu.2.2.trans_lt hp)⟩

theorem admissiblePairs_decrease (hn : 2 ≤ n) (hq : 0 ≤ q) (hu : u ∈ admissiblePairs n q)
    (ht : 0 < t) (htd : t ≤ u.2) : (u.1, t) ∈ admissiblePairs n q := by
  rcases htd.eq_or_lt with rfl | htd
  · exact hu
  · exact strictPairs_subset _ _ (strictPairs_decrease hn hq hu ht htd)

theorem strictPairs_increase (hq : 0 ≤ q) (hu : u ∈ admissiblePairs n q) (hd : 0 < u.2)
    (V : symmetricMatrices n) (hV : V.val.PosSemidef) (hv : V.val ≠ 0) :
    u + (V, (0 : ℝ)) ∈ strictPairs n q := by
  rw [strictPairs_iff hq]
  refine ⟨(matrixForm_direction le_rfl).add hu.1 (posSemidef_mem_Γ _ V hV), ?_⟩
  rw [Prod.snd_add, add_zero]
  exact ⟨hd, hu.2.2.trans_lt (matrix_strict_increase hu.1 hd V hV hv)⟩

end KneserPoulsen
