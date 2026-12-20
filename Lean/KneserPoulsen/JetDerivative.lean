module

public import KneserPoulsen.Admissibility

/-!
# The Hessian derivative in (div) and Lemma 4.1

The Fréchet derivative on symmetric matrices is represented by a positive
definite matrix, including at admissible data of zero density.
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

theorem jetMatrix_deriv (B : Matrix (Fin n) (Fin n) ℝ) (x : FirstJet n)
    (H : symmetricMatrices n) :
    HasFDerivAt (fun K : symmetricMatrices n => (jetMatrix B (x, K)).val)
      (((symmetricMatrices n).subtype.comp (congrSymm B)).toContinuousLinearMap) H := by
  let L := ((symmetricMatrices n).subtype.comp (congrSymm B)).toContinuousLinearMap
  have h : (fun K : symmetricMatrices n => (jetMatrix B (x, K)).val) =
      fun K => L K + L (x 0 • (identityDirection n).1) := by
    funext K
    exact L.map_add K _
  rw [h]
  exact (L.hasFDerivAt (x := H)).add_const _

theorem jetDensity_hessian (hB : IsUnit B) (hγ : 0 < γ) (hu : u ∈ admissibleJets B γ ε) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧
      DifferentiableAt ℝ (fun K => jetDensity B γ (u.1, K)) u.2 ∧
      ∀ V : symmetricMatrices n, fderiv ℝ (fun K => jetDensity B γ (u.1, K)) u.2 V =
        (A * V.val).trace := by
  have hd := jetLength_pos u.1
  have hpos := div_pos hγ (pow_pos hd (2*n+1))
  obtain ⟨G, hG, he⟩ := matrix_gradient_pos le_rfl ((admissibleJets_iff hγ).mp hu).1 hd
  have ha := (hG.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hB)).smul hpos
  have hp := (smooth_matrixPolynomial n n (jetLength u.1)).differentiable
    (by simp) (jetMatrix B u).val
  have h := (hp.hasFDerivAt.comp u.2 (jetMatrix_deriv B u.1 u.2)).const_mul
    (γ / (jetLength u.1) ^ (2*n+1))
  refine ⟨_, ha, h.differentiableAt, ?_⟩
  intro V
  refine (congrArg (fun f : symmetricMatrices n →L[ℝ] ℝ => f V) h.fderiv).trans ?_
  change γ / (jetLength u.1) ^ (2*n+1) *
    fderiv ℝ (fun M => matrixPolynomial n M (jetPair B u).2) (jetPair B u).1.val
      (Bᴴ * V.val * B) = _
  rw [he, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_cycle']
  simp only [Matrix.mul_assoc]

theorem lemma_4_1 (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    IsClosed (admissibleJets B γ ε) ∧ Convex ℝ (admissibleJets B γ ε) ∧
    ∀ u ∈ admissibleJets B γ ε,
      (∀ v ∈ admissibleJets B γ ε, u.1 ≠ v.1 →
        ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a • u + b • v ∈ strictJets B γ ε) ∧
      (∀ V : symmetricMatrices n, V.val.PosSemidef → V.val ≠ 0 →
        (u.1, u.2 + V) ∈ strictJets B γ ε) ∧
      (∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧
        DifferentiableAt ℝ (fun K => jetDensity B γ (u.1, K)) u.2 ∧
        ∀ V : symmetricMatrices n, fderiv ℝ (fun K => jetDensity B γ (u.1, K)) u.2 V =
          (A * V.val).trace) ∧
      0 ≤ jetDensity B γ u ∧ jetDensity B γ u ≤
        γ * (jetMatrix B u).val.det / (jetLength u.1) ^ (2*n+1) :=
  ⟨closed_admissibleJets _ _ _, convex_admissibleJets hn hγ hε, fun _ hu =>
    ⟨fun _ hv hne _ _ ha hb hab => strictJets_segment hn hγ hε hu hv hne ha hb hab,
      strictJets_increase hB hγ hε hu, jetDensity_hessian hB hγ hu,
      jetDensity_bounds hn hγ hε hu⟩⟩

end KneserPoulsen
