module

public import KneserPoulsen.ControlMargin

/-!
# Section 4.3. Removing the relaxation at a tight control

The radius depends only on the dimension until the matrix norm of
the geometry is introduced. The strict conclusion for positive translation
uses the full rollback lemma because the unshifted data may be off branch.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {A B C : Matrix (Fin n) (Fin n) ℝ} {x : FirstJet n} {H K : symmetricMatrices n}
  {u v : HeightJet n}

theorem cone_rollback_add (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : symmetricMatrices n × ℝ) (U : symmetricMatrices n), 1 ≤ w.2 →
      ‖U.val‖ ≤ δ → w + (U, (0 : ℝ)) ∈ Γ n n → 0 ≤ matrixForm n w → w ∈ Γ n n := by
  obtain ⟨δ, hδ, h⟩ := lemma_2_4_part_two hn
  refine ⟨δ, hδ, ?_⟩
  intro w U hd hu hw hp
  have hu' := hu.trans (le_mul_of_one_le_right hδ.le hd)
  have hr := h _ hw
  rw [Prod.snd_add, Prod.fst_add, add_zero] at hr
  specialize hr (zero_lt_one.trans_le hd) U (matrix_norm_upper hu')
  rw [Submodule.coe_add, add_sub_cancel_right, add_sub_cancel_right] at hr
  exact hr hp

theorem jet_rollback (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (B : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ), 0 < γ → 0 ≤ ε →
      ∀ (u : HeightJet n) (t : ℝ), 0 ≤ t → t * ‖Bᴴ * B‖ ≤ δ →
        (u.1, u.2 + t • (identityDirection n).1) ∈ admissibleJets B γ ε →
        ε ≤ jetDensity B γ u → u ∈ admissibleJets B γ ε := by
  obtain ⟨δ, hδ, h⟩ := cone_rollback_add hn
  refine ⟨δ, hδ, ?_⟩
  intro B γ ε hγ hε u t ht hsmall ha he
  let V := t • (identityDirection n).1
  let U := congrSymm B V
  have hu : ‖U.val‖ ≤ δ := by
    have he' : U.val = t • (Bᴴ * B) := by
      change Bᴴ * (t • (1 : Matrix (Fin n) (Fin n) ℝ)) * B = _
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [he', norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact hsmall
  have hw := ((admissibleJets_iff hγ).mp ha).1
  rw [jetPair_increment] at hw
  have hp : 0 ≤ matrixForm n (jetPair B u) :=
    (mul_nonneg (div_nonneg hε hγ.le) (pow_nonneg (jetLength_pos u.1).le _)).trans
      ((jetDensity_lower_iff hγ).mp he)
  exact (admissibleJets_iff hγ).mpr
    ⟨h (jetPair B u) U (jetLength_one_le u.1) hu hw hp, he⟩

theorem eq_relaxsign (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (B : Matrix (Fin n) (Fin n) ℝ), IsUnit B →
      ∀ (γ ε : ℝ), 0 < γ → 0 ≤ ε →
      ∀ (x : FirstJet n) (H : symmetricMatrices n) (t : ℝ), 0 ≤ t → t * ‖Bᴴ * B‖ ≤ δ →
        (∀ C ∈ controls n, φ B γ ε x C - t ≤ pairing C H) →
        (∃ C ∈ controls n, φ B γ ε x C - t = pairing C H) →
        jetDensity B γ (x, H) ≤ ε ∧ (0 < t → jetDensity B γ (x, H) < ε) := by
  obtain ⟨δ, hδ, hr⟩ := jet_rollback hn
  refine ⟨δ, hδ, ?_⟩
  intro B hB γ ε hγ hε x H t ht hsmall hc he
  have hd := tight_density hn hB hγ hε hc he
  rcases ht.eq_or_lt with rfl | hpos
  · rw [zero_smul, add_zero] at hd
    exact ⟨hd.le, fun ht => (lt_irrefl _ ht).elim⟩
  have hlt : jetDensity B γ (x, H) < ε := by
    by_contra! hh
    have ha := hr B γ ε hγ hε (x, H) t hpos.le hsmall ((eq_control hn hB hγ hε).mpr hc) hh
    have hs := strictJets_shift hn hB hγ hε ha hpos
    exact ((strictJets_iff hγ hε).mp hs).2.ne hd.symm
  exact ⟨hlt.le, fun _ => hlt⟩

theorem uniform_relaxsign {X : Type*} [TopologicalSpace X] {s : Set X}
    (hn : 2 ≤ n) (hs : IsCompact s) {B : X → Matrix (Fin n) (Fin n) ℝ}
    (hc : ContinuousOn B s) (hi : ∀ p ∈ s, IsUnit (B p)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ p ∈ s, ∀ (γ ε : ℝ), 0 < γ → 0 ≤ ε →
      ∀ (x : FirstJet n) (H : symmetricMatrices n) (t : ℝ), 0 ≤ t → t ≤ t₀ →
        (∀ C ∈ controls n, φ (B p) γ ε x C - t ≤ pairing C H) →
        (∃ C ∈ controls n, φ (B p) γ ε x C - t = pairing C H) →
        jetDensity (B p) γ (x, H) ≤ ε ∧ (0 < t → jetDensity (B p) γ (x, H) < ε) := by
  obtain ⟨δ, hδ, h⟩ := eq_relaxsign hn
  have hnorm : ContinuousOn (fun p => ‖(B p)ᴴ * B p‖) s := by
    have ha : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => ‖Aᴴ * A‖) :=
      (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).norm
    exact ha.comp_continuousOn hc
  obtain ⟨M, hM⟩ := hs.bddAbove_image hnorm
  have hm : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨δ / max 1 M, div_pos hδ hm, ?_⟩
  intro p hp γ ε hγ hε x H t ht ht₀
  have hb : ‖(B p)ᴴ * B p‖ ≤ max 1 M :=
    le_trans (hM (mem_image_of_mem _ hp)) (le_max_right _ _)
  exact h (B p) (hi p hp) γ ε hγ hε x H t ht
    ((mul_le_mul_of_nonneg_left hb ht).trans ((le_div_iff₀ hm).mp ht₀))

end KneserPoulsen
