module

public import KneserPoulsen.ControlSeparation

/-!
# Admissible Hessians with prescribed first-order data

The matrix variable can be prescribed freely. A large scalar matrix
therefore supplies a strictly admissible test. All admissible Hessians
are bounded below by minus the height times the identity.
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

def hessians (B : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) (x : FirstJet n) :
    Set (symmetricMatrices n) := {H | (x, H) ∈ admissibleJets B γ ε}

def fromMatrix (B : Matrix (Fin n) (Fin n) ℝ) (x : FirstJet n)
    (T : symmetricMatrices n) : symmetricMatrices n :=
  congrSymm B⁻¹ T - x 0 • (identityDirection n).1

theorem jetPair_fromMatrix (hB : IsUnit B) (x : FirstJet n) (T : symmetricMatrices n) :
    jetPair B (x, fromMatrix B x T) = (T, jetLength x) := by
  refine Prod.ext ?_ rfl
  change congrSymm B (fromMatrix B x T + x 0 • (identityDirection n).1) = T
  rw [fromMatrix, sub_add_cancel, congrSymm_right hB]

theorem fromMatrix_jetMatrix (hB : IsUnit B) (u : HeightJet n) :
    fromMatrix B u.1 (jetMatrix B u) = u.2 := by
  change congrSymm B⁻¹ (congrSymm B (u.2 + u.1 0 • (identityDirection n).1)) -
    u.1 0 • (identityDirection n).1 = u.2
  rw [congrSymm_left hB, add_sub_cancel_right]

theorem posDef_jetMatrix (hn : 2 ≤ n) (hu : u ∈ admissibleJets B γ ε) :
    (jetMatrix B u).val.PosDef := by
  have h : jetPair B u ∈ admissiblePairs n (ε / γ) := hu
  exact posDef_of_mem_Γ hn le_rfl (jetLength_pos u.1) h.1

theorem hessian_lower (hn : 2 ≤ n) (hB : IsUnit B) (hH : H ∈ hessians B γ ε x) :
    (H.val + x 0 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have h := posDef_jetMatrix (u := (x, H)) (B := B) (γ := γ) (ε := ε) hn hH
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    (Matrix.isUnit_nonsing_inv_iff.mpr hB)
  have he := h.conjTranspose_mul_mul_same hi
  change (congrSymm B⁻¹ (congrSymm B (H + x 0 • (identityDirection n).1))).val.PosDef at he
  rw [congrSymm_left hB] at he
  exact he

theorem exists_scalar_strict (hn : 2 ≤ n) (hd : 0 < d) (q : ℝ) :
    ∃ a : ℝ, 0 < a ∧ scalarPair n a d ∈ strictPairs n q := by
  have h := matrixForm_direction (le_refl n)
  have hi := unitPair_interior hn
  have hp : 0 < matrixForm n (scalarPair n 1 1) := by
    rw [Γ, h.interior_cone] at hi
    exact Garding.positive hi
  obtain ⟨a, ha⟩ := exists_gt (max (max 1 d) (q * d^(2*n+1) / matrixForm n (scalarPair n 1 1)))
  obtain ⟨⟨ha₁, had⟩, haq⟩ := (and_congr_left' max_lt_iff).mp (max_lt_iff.mp ha)
  have ha₀ := hd.trans had
  have hs := scale_interior_Γ le_rfl hi ha₀
  have he := h.homogeneous a (scalarPair n 1 1)
  rw [scalarPair_smul, mul_one] at hs he
  have ht : |d| ≤ a := by rw [abs_of_pos hd]; exact had.le
  have hq : q * d^(2*n+1) < matrixForm n (scalarPair n a a) := by
    rw [he]
    exact ((div_lt_iff₀ hp).mp haq).trans_le (mul_le_mul_of_nonneg_right
      (le_self_pow₀ ha₁.le (by omega : n ≠ 0)) hp.le)
  refine ⟨a, ha₀, reduce_scalar_interior le_rfl hs ha₀ ht, hd, ?_⟩
  exact hq.trans_le (reduce_scalar_le le_rfl (by omega) (interior_subset hs) ha₀ ht)

theorem nonempty_hessians (hn : 2 ≤ n) (hB : IsUnit B) (γ ε : ℝ) (x : FirstJet n) :
    (hessians B γ ε x).Nonempty := by
  obtain ⟨a, _, ha⟩ := exists_scalar_strict hn (jetLength_pos x) (ε / γ)
  refine ⟨fromMatrix B x (a • (identityDirection n).1), ?_⟩
  change jetPair B _ ∈ admissiblePairs n (ε / γ)
  rw [jetPair_fromMatrix hB]
  exact strictPairs_subset _ _ ha

theorem closed_hessians (B : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) (x : FirstJet n) :
    IsClosed (hessians B γ ε x) :=
  (closed_admissibleJets B γ ε).preimage (continuous_const.prodMk continuous_id)

theorem convex_hessians (hn : 2 ≤ n) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    Convex ℝ (hessians B γ ε x) := by
  intro H hH K hK a b ha hb hab
  have h := convex_admissibleJets (B := B) hn hγ hε
    (x := (x, H)) (y := (x, K)) hH hK ha hb hab
  have he : a • (x, H) + b • (x, K) = (x, a • H + b • K) := by
    refine Prod.ext ?_ rfl
    change a • x + b • x = x
    rw [← add_smul, hab, one_smul]
  rw [he] at h
  exact h

theorem hessians_add (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hH : H ∈ hessians B γ ε x) (V : symmetricMatrices n) (hV : V.val.PosSemidef) :
    H + V ∈ hessians B γ ε x := by
  by_cases h : V.val = 0
  · rwa [show V = 0 from Subtype.ext h, add_zero]
  exact strictJets_subset B γ ε (strictJets_increase (u := (x, H)) hB hγ hε hH V hV h)

end KneserPoulsen
