module

public import KneserPoulsen.HeightJet

/-!
# Lemma 4.1: convexity, strict inequalities, and the determinant bound
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {B D : Matrix (Fin n) (Fin n) ℝ} {x : FirstJet n} {H : symmetricMatrices n}
  {u v : HeightJet n}

theorem jetDensity_lower_iff (hγ : 0 < γ) :
    ε ≤ jetDensity B γ u ↔
      ε / γ * (jetLength u.1) ^ (2*n+1) ≤ matrixForm n (jetPair B u) := by
  have hd := pow_pos (jetLength_pos u.1) (2*n+1)
  rw [jetDensity, div_mul_eq_mul_div, le_div_iff₀ hd, div_mul_eq_mul_div, div_le_iff₀ hγ,
    mul_comm γ]

theorem jetDensity_strict_iff (hγ : 0 < γ) :
    ε < jetDensity B γ u ↔
      ε / γ * (jetLength u.1) ^ (2*n+1) < matrixForm n (jetPair B u) := by
  have hd := pow_pos (jetLength_pos u.1) (2*n+1)
  rw [jetDensity, div_mul_eq_mul_div, lt_div_iff₀ hd, div_mul_eq_mul_div, div_lt_iff₀ hγ,
    mul_comm γ]

theorem admissibleJets_iff (hγ : 0 < γ) :
    u ∈ admissibleJets B γ ε ↔ jetPair B u ∈ Γ n n ∧ ε ≤ jetDensity B γ u :=
  (and_congr_right fun _ => (and_iff_right (jetLength_pos u.1).le).trans
    (jetDensity_lower_iff hγ).symm)

theorem strictJets_iff (hγ : 0 < γ) (hε : 0 ≤ ε) :
    u ∈ strictJets B γ ε ↔ jetPair B u ∈ Γ n n ∧ ε < jetDensity B γ u := by
  rw [strictJets, mem_preimage, strictPairs_iff (div_nonneg hε hγ.le)]
  exact and_congr_right fun _ => (and_iff_right (jetLength_pos u.1)).trans
    (jetDensity_strict_iff hγ).symm

theorem closed_admissibleJets (B : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) :
    IsClosed (admissibleJets B γ ε) :=
  (closed_admissiblePairs n _).preimage (jetPair_continuous continuous_const continuous_id)

theorem open_strictJets (B : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) :
    IsOpen (strictJets B γ ε) :=
  (open_strictPairs n _).preimage (jetPair_continuous continuous_const continuous_id)

theorem strictJets_subset (B : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) :
    strictJets B γ ε ⊆ admissibleJets B γ ε :=
  preimage_mono (strictPairs_subset _ _)

theorem jetPair_mix (B : Matrix (Fin n) (Fin n) ℝ) (u v : HeightJet n) (a b : ℝ) :
    jetPair B (a • u + b • v) =
      ((a • jetPair B u + b • jetPair B v).1, jetLength (a • u.1 + b • v.1)) := by
  refine Prod.ext ?_ rfl
  change jetMatrix B (a • u + b • v) = a • jetMatrix B u + b • jetMatrix B v
  rw [map_add, map_smul, map_smul]

theorem jetPair_snd_mix (B : Matrix (Fin n) (Fin n) ℝ) (u v : HeightJet n) (a b : ℝ) :
    (a • jetPair B u + b • jetPair B v).2 = a • jetLength u.1 + b • jetLength v.1 := rfl

theorem convex_admissibleJets (hn : 2 ≤ n) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    Convex ℝ (admissibleJets B γ ε) := by
  intro u hu v hv a b ha hb hab
  have hq := div_nonneg hε hγ.le
  have hw := convex_admissiblePairs (n := n) (by omega) hq
    (x := jetPair B u) (y := jetPair B v) hu hv ha hb hab
  have hd := (jetLength_strictConvex n).convexOn.2 (mem_univ u.1) (mem_univ v.1) ha hb hab
  rw [admissibleJets, mem_preimage, jetPair_mix]
  rw [← jetPair_snd_mix B u v a b] at hd
  exact admissiblePairs_decrease hn hq hw (jetLength_pos (a • u.1 + b • v.1)) hd

theorem strictJets_segment (hn : 2 ≤ n) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : u ∈ admissibleJets B γ ε) (hv : v ∈ admissibleJets B γ ε)
    (hne : u.1 ≠ v.1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • u + b • v ∈ strictJets B γ ε := by
  have hq := div_nonneg hε hγ.le
  have hw := convex_admissiblePairs (n := n) (by omega) hq
    (x := jetPair B u) (y := jetPair B v) hu hv ha.le hb.le hab
  have hd := (jetLength_strictConvex n).2 (mem_univ u.1) (mem_univ v.1) hne ha hb hab
  rw [strictJets, mem_preimage, jetPair_mix]
  rw [← jetPair_snd_mix B u v a b] at hd
  exact strictPairs_decrease hn hq hw (jetLength_pos (a • u.1 + b • v.1)) hd

theorem strictJets_increase (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : u ∈ admissibleJets B γ ε) (V : symmetricMatrices n)
    (hV : V.val.PosSemidef) (hv : V.val ≠ 0) :
    (u.1, u.2 + V) ∈ strictJets B γ ε := by
  rw [strictJets, mem_preimage, jetPair_increment]
  exact strictPairs_increase (div_nonneg hε hγ.le) hu (jetLength_pos u.1) (congrSymm B V)
    (hV.conjTranspose_mul_mul_same B) (congrSymm_ne_zero hB hv)

theorem jetDensity_bounds (hn : 2 ≤ n) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : u ∈ admissibleJets B γ ε) :
    0 ≤ jetDensity B γ u ∧ jetDensity B γ u ≤
      γ * (jetMatrix B u).val.det / (jetLength u.1) ^ (2*n+1) := by
  obtain ⟨hw, hh⟩ := (admissibleJets_iff hγ).mp hu
  have hd := jetLength_pos u.1
  have hp := reduce_scalar_le (n := n) (t := 0) le_rfl (by omega) hw hd
    (by rw [abs_zero]; exact hd.le)
  rw [matrixPolynomial_det] at hp
  refine ⟨hε.trans hh, ?_⟩
  rw [jetDensity, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left hp (div_nonneg hγ.le (pow_nonneg hd.le _))

end KneserPoulsen
