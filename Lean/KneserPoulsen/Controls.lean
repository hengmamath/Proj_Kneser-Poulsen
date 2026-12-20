module

public import KneserPoulsen.JetDerivative

/-!
# The compact set of controls in Section 4.2

All positive semidefinite matrices of trace one are included. Compactness
uses the spectral theorem and the compact group of orthogonal matrices.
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

def controls (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {C | C.PosSemidef ∧ C.trace = 1}

theorem nonempty_controls (hn : 0 < n) : (controls n).Nonempty := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨(n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ),
    PosSemidef.one.smul (inv_pos.mpr hn').le, ?_⟩
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hn'.ne']

theorem closed_controls (n : ℕ) : IsClosed (controls n) :=
  isClosed_setOfPred_posSemidef.inter (isClosed_eq continuous_id.matrix_trace continuous_const)

theorem compact_controls (n : ℕ) : IsCompact (controls n) := by
  let F := fun z : unitary (Matrix (Fin n) (Fin n) ℝ) × (Fin n → ℝ) =>
    z.1.val * Matrix.diagonal z.2 * z.1.valᴴ
  have hf : Continuous F :=
    ((continuous_subtypeVal.comp continuous_fst).matrix_mul continuous_snd.matrix_diagonal).matrix_mul
      (continuous_subtypeVal.comp continuous_fst).matrix_conjTranspose
  have hk := (isCompact_univ.prod (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1))).image hf
  refine hk.of_isClosed_subset (closed_controls n) ?_
  rintro C ⟨hp, ht⟩
  let U := hp.isHermitian.eigenvectorUnitary
  let r := hp.isHermitian.eigenvalues
  have hs : ∑ i, r i = 1 := by
    rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using ht
  refine ⟨(U, r), ⟨mem_univ _, hp.eigenvalues_nonneg, ?_⟩, ?_⟩
  · intro i
    exact (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j)
      (Finset.mem_univ i)).trans hs.le
  · simpa only [F, U, r, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] using hp.isHermitian.spectral_theorem.symm

def pairing (C : Matrix (Fin n) (Fin n) ℝ) : symmetricMatrices n →ₗ[ℝ] ℝ where
  toFun H := (C * H.val).trace
  map_add' H K := by simp [Matrix.mul_add]
  map_smul' a H := by simp

theorem pairing_val (C : Matrix (Fin n) (Fin n) ℝ) (H : symmetricMatrices n) :
    pairing C H = (C * H.val).trace := rfl

theorem pairing_continuous {X : Type*} [TopologicalSpace X]
    {C : X → Matrix (Fin n) (Fin n) ℝ} {H : X → symmetricMatrices n}
    (hC : Continuous C) (hH : Continuous H) : Continuous (fun z => pairing (C z) (H z)) :=
  (hC.matrix_mul (continuous_subtypeVal.comp hH)).matrix_trace

theorem pairing_identity (hC : C ∈ controls n) : pairing C (identityDirection n).1 = 1 := by
  change (C * 1).trace = _
  rw [Matrix.mul_one, hC.2]

theorem pairing_relax (hC : C ∈ controls n) (H : symmetricMatrices n) (t : ℝ) :
    pairing C (H + t • (identityDirection n).1) = pairing C H + t := by
  rw [map_add, map_smul, pairing_identity hC, smul_eq_mul, mul_one]

end KneserPoulsen
