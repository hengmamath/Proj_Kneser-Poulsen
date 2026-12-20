module

public import KneserPoulsen.ObstacleReduction

/-!
Additive Hessian relaxations and joint convexity in the jet and the relaxation parameter.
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


def relaxJet (u : HeightJet n) (t : ℝ) : HeightJet n :=
  (u.1,u.2+t • (identityDirection n).1)

@[simp] theorem relaxJet_zero (u : HeightJet n) : relaxJet u 0 = u := by
  simp [relaxJet]

theorem relaxJet_control (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    relaxJet u t ∈ admissibleJets B γ ε ↔
      ∀ C ∈ controls n, φ B γ ε u.1 C - t ≤ pairing C u.2 :=
  eq_control hn hB hγ hε

theorem relaxJet_strict (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : relaxJet u t ∈ admissibleJets B γ ε) (ht : t < d) :
    relaxJet u d ∈ strictJets B γ ε := by
  have hh := strictJets_shift (x := u.1) (H := u.2 + t • (identityDirection n).1)
    hn hB hγ hε hu (sub_pos.mpr ht)
  rwa [add_assoc, ← add_smul, add_sub_cancel] at hh

theorem relaxJet_mono (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : relaxJet u t ∈ admissibleJets B γ ε) (ht : t ≤ d) :
    relaxJet u d ∈ admissibleJets B γ ε := by
  rcases ht.eq_or_lt with rfl | ht
  · exact hu
  exact strictJets_subset _ _ _ (relaxJet_strict hn hB hγ hε hu ht)

theorem relaxJet_mix (hn : 2 ≤ n) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : relaxJet u t ∈ admissibleJets B γ ε)
    (hv : relaxJet v d ∈ admissibleJets B γ ε)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α+β = 1) :
    relaxJet (α • u + β • v) (α*t + β*d) ∈ admissibleJets B γ ε := by
  have h := convex_admissibleJets hn hγ hε hu hv hα hβ hab
  have he : relaxJet (α • u + β • v) (α*t + β*d) =
      α • relaxJet u t + β • relaxJet v d := by
    refine Prod.ext rfl ?_
    change α • u.2 + β • v.2 + (α*t + β*d) • (identityDirection n).1 =
      α • (u.2+t • (identityDirection n).1) + β • (v.2+d • (identityDirection n).1)
    module
  rwa [he]

theorem relaxJet_floor (hγ : 0 < γ) (hu : relaxJet u t ∈ admissibleJets B γ ε)
    (hle : d ≤ ε) : relaxJet u t ∈ admissibleJets B γ d := by
  obtain ⟨hg,hd⟩ := (admissibleJets_iff hγ).mp hu
  exact (admissibleJets_iff hγ).mpr ⟨hg,hle.trans hd⟩

end KneserPoulsen
