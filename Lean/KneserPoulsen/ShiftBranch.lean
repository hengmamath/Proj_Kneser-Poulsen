module

public import KneserPoulsen.GraphAction

/-!
A sufficiently large shift reaches the admissible branch. Positivity on a connected set preserves it.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open scoped RealInnerProductSpace

variable {B : Matrix (Fin n) (Fin n) ℝ} {u v w : HeightJet n} {L α β ρ : ℝ}

theorem large_shift (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (u : HeightJet n) (t : ℝ) :
    ∃ a : ℝ, t ≤ a ∧ relaxJet u a ∈ admissibleJets B γ ε := by
  obtain ⟨H,hH⟩ := nonempty_hessians hn hB γ ε u.1
  let a := max t ‖(H - u.2).val‖
  have hm := matrix_norm_upper (V := H-u.2) (K := a) (le_max_right _ _)
  let V := a • (identityDirection n).1 - (H-u.2)
  have hv : V.val.PosSemidef := hm
  have he := hessians_add hB hγ hε hH V hv
  rw [show H + V = u.2 + a • (identityDirection n).1 by unfold V;abel] at he
  exact ⟨a,le_max_left _ _,he⟩

theorem strict_of_positive_path (hγ : 0 < γ) (hε : 0 ≤ ε)
    {S : Set ℝ} (hS : IsPreconnected S) {a : ℝ} (ha : a ∈ S) (ht : t ∈ S)
    (hu : relaxJet u a ∈ admissibleJets B γ ε)
    (hd : ∀ d ∈ S, ε < jetDensity B γ (relaxJet u d)) :
    relaxJet u t ∈ strictJets B γ ε := by
  let A := relaxJet u ⁻¹' strictJets B γ ε
  let D := (relaxJet u ⁻¹' admissibleJets B γ ε)ᶜ
  have hc : Continuous (relaxJet u) :=
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have hA : IsOpen A := (open_strictJets _ _ _).preimage hc
  have hD : IsOpen D := ((closed_admissibleJets _ _ _).preimage hc).isOpen_compl
  have h (d) (h₁ : d ∈ S) (h₂ : relaxJet u d ∈ admissibleJets B γ ε) : d ∈ A :=
    (strictJets_iff hγ hε).mpr ⟨((admissibleJets_iff hγ).mp h₂).1,hd d h₁⟩
  have hs : S ⊆ A ∪ D := by
    intro d hd
    by_cases he : relaxJet u d ∈ admissibleJets B γ ε
    · exact Or.inl (h d hd he)
    exact Or.inr he
  have hi : Disjoint A D := disjoint_compl_right.mono_left
    (preimage_mono (strictJets_subset _ _ _))
  exact hS.subset_left_of_subset_union hA hD hi hs ⟨a,ha,h a ha hu⟩ ht

end KneserPoulsen
