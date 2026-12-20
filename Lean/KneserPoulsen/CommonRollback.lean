module

public import KneserPoulsen.GraphBounds
public import KneserPoulsen.RelaxationSign

/-!
A common rollback size for the model, independent of the density floor.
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

theorem density_after_shift (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : relaxJet u t ∈ admissibleJets B γ ε) (ht : t ≤ d) :
    jetDensity B γ (relaxJet u t) ≤ jetDensity B γ (relaxJet u d) := by
  obtain ⟨hg,hk⟩ := (admissibleJets_iff hγ).mp hu
  have h := relaxJet_mono hn hB hγ (hε.trans hk)
    ((admissibleJets_iff hγ).mpr ⟨hg,le_rfl⟩) ht
  exact ((admissibleJets_iff hγ).mp h).2

namespace SmoothShifts

variable (P : SmoothShifts n) {b : ℝ}

def Rollback (b : ℝ) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 ≤ ε → ∀ v : HeightJet n, ∀ t ∈ Icc (0:ℝ) b,
    relaxJet v t ∈ admissibleJets (P.frame x) (P.γ x) ε →
    ε ≤ jetDensity (P.frame x) (P.γ x) v →
    v ∈ admissibleJets (P.frame x) (P.γ x) ε

theorem exists_rollback (hf : P.RegularFrames) : ∃ b : ℝ, 0 < b ∧ P.Rollback b := by
  obtain ⟨K,hK,hb⟩ := hf.bound
  obtain ⟨δ,hδ,hd⟩ := jet_rollback P.dimension
  refine ⟨δ/K,div_pos hδ hK,fun x e he v a ha =>
    hd _ _ _ (P.factor x) he v a ha.1 ?_⟩
  exact (mul_le_mul_of_nonneg_left (hb x) ha.1).trans ((le_div_iff₀ hK).mp ha.2)

theorem density_comparison (hf : P.RegularFrames) (hr : P.Rollback b)
    (hε : 0 ≤ ε) {x : Sphere n} (ht : t ∈ Icc (0:ℝ) b)
    (ha : relaxJet u t ∈ admissibleJets (P.frame x) (P.γ x) ε) :
    jetDensity (P.frame x) (P.γ x) (relaxJet u 0) ≤
      jetDensity (P.frame x) (P.γ x) (relaxJet u t) := by
  rcases le_total (jetDensity (P.frame x) (P.γ x) u) ε with he|he
  · rw [relaxJet_zero]
    exact he.trans ((admissibleJets_iff (P.factor x)).mp ha).2
  exact density_after_shift P.dimension (hf.unit x) (P.factor x) hε
    (by rw [relaxJet_zero]; exact hr x ε hε u t ht ha he) ht.1

end SmoothShifts
end KneserPoulsen
