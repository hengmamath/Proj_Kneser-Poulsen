module

public import KneserPoulsen.ControlFunction

/-!
# Strict margins and tight controls

The equivalence of strictness and a positive margin uses the openness
of the strict branch. A single tight control then forces equality in the
density inequality at the translated Hessian.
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

theorem strictJets_shift (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hH : (x, H) ∈ admissibleJets B γ ε) (ht : 0 < t) :
    (x, H + t • (identityDirection n).1) ∈ strictJets B γ ε := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  exact strictJets_increase hB hγ hε hH _ (PosSemidef.one.smul ht.le)
    (smul_ne_zero ht.ne' (one_ne_zero (α := Matrix (Fin n) (Fin n) ℝ)))

theorem strictJets_subtract (h : (x, H) ∈ strictJets B γ ε) :
    ∃ η : ℝ, 0 < η ∧ (x, H - η • (identityDirection n).1) ∈ admissibleJets B γ ε := by
  let f := fun η : ℝ => (x, H - η • (identityDirection n).1)
  have hf : Continuous f :=
    continuous_const.prodMk (continuous_const.sub (continuous_id.smul continuous_const))
  have hf₀ : f 0 ∈ strictJets B γ ε := by simpa [f] using h
  have he := (hf.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    ((open_strictJets _ _ _).eventually_mem hf₀)
  obtain ⟨η, hη, hη'⟩ := (he.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  exact ⟨η, hη', strictJets_subset _ _ _ hη⟩

theorem strictJets_iff_margin (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    (x, H + t • (identityDirection n).1) ∈ strictJets B γ ε ↔
      ∃ η : ℝ, 0 < η ∧ ∀ C ∈ controls n, φ B γ ε x C - t + η ≤ pairing C H := by
  constructor
  · intro h
    obtain ⟨η, hη, hm⟩ := strictJets_subtract h
    rw [add_sub_assoc, ← _root_.sub_smul t η (identityDirection n).1, eq_control hn hB hγ hε] at hm
    refine ⟨η, hη, fun C hC => ?_⟩
    linarith [hm C hC]
  · rintro ⟨η, hη, hm⟩
    have h : (x, H + (t-η) • (identityDirection n).1) ∈ admissibleJets B γ ε := by
      rw [eq_control hn hB hγ hε]
      intro C hC
      linarith [hm C hC]
    have he := strictJets_shift hn hB hγ hε h hη
    rwa [add_assoc, ← add_smul, sub_add_cancel] at he

theorem tight_density (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (h : ∀ C ∈ controls n, φ B γ ε x C - t ≤ pairing C H)
    (he : ∃ C ∈ controls n, φ B γ ε x C - t = pairing C H) :
    jetDensity B γ (x, H + t • (identityDirection n).1) = ε := by
  obtain ⟨hΓ, hd⟩ := (admissibleJets_iff hγ).mp ((eq_control hn hB hγ hε).mpr h)
  refine hd.eq_or_lt.resolve_right ?_ |>.symm
  intro hs
  obtain ⟨η, hη, hm⟩ := (strictJets_iff_margin hn hB hγ hε).mp
    ((strictJets_iff hγ hε).mpr ⟨hΓ, hs⟩)
  obtain ⟨C, hC, he⟩ := he
  linarith [hm C hC]

end KneserPoulsen
