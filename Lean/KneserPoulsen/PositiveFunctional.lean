module

public import KneserPoulsen.Controls

/-!
# Positive functionals on real symmetric matrices

Symmetrize on the full matrix algebra and read off each coefficient on
a matrix unit. Testing on rank-one matrices gives positivity of the
representative. A nontrivial representative has strictly positive trace.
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

def symmetrize (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] symmetricMatrices n where
  toFun M := ⟨(2 : ℝ)⁻¹ • (M + Mᵀ), by
    show ((2 : ℝ)⁻¹ • (M + Mᵀ))ᵀ = _
    rw [transpose_smul, transpose_add, transpose_transpose, add_comm]⟩
  map_add' M N := by
    apply Subtype.ext
    simp only [transpose_add, Submodule.coe_add, smul_add]
    abel
  map_smul' a M := by
    apply Subtype.ext
    simp only [transpose_smul, Submodule.coe_smul_of_tower, RingHom.id_apply,
      ← smul_add, smul_comm (2 : ℝ)⁻¹ a]

theorem symmetrize_val (H : symmetricMatrices n) : symmetrize n H.val = H := by
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • (H.val + H.valᵀ) = H.val
  rw [(show H.val.IsSymm from H.property).eq, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

theorem symmetrize_transpose (M : Matrix (Fin n) (Fin n) ℝ) :
    symmetrize n Mᵀ = symmetrize n M := by
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • (Mᵀ + Mᵀᵀ) = (2 : ℝ)⁻¹ • (M + Mᵀ)
  rw [transpose_transpose, add_comm]

theorem trace_representation (f : symmetricMatrices n →ₗ[ℝ] ℝ) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, C.IsSymm ∧ ∀ H, f H = pairing C H := by
  let F := f.comp (symmetrize n)
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => F (Matrix.single j i 1)
  have hs : C.IsSymm := by
    ext i j
    change f (symmetrize n (Matrix.single i j 1)) = f (symmetrize n (Matrix.single j i 1))
    rw [← symmetrize_transpose (Matrix.single i j 1), transpose_single]
  have ha (i j : Fin n) (a : ℝ) :
      F (Matrix.single i j a) = (C * Matrix.single i j a).trace := by
    rw [trace_mul_single]
    change _ = F (Matrix.single i j 1) * a
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  refine ⟨C, hs, fun H => ?_⟩
  have he : f H = F H.val := by simp [F, symmetrize_val]
  rw [he, pairing_val, Matrix.matrix_eq_sum_single H.val]
  simp_rw [map_sum, Matrix.mul_sum, Matrix.trace_sum, ha]

theorem positive_representation (f : symmetricMatrices n →ₗ[ℝ] ℝ)
    (hf : ∀ V : symmetricMatrices n, V.val.PosSemidef → 0 ≤ f V) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, C.PosSemidef ∧ ∀ H, f H = pairing C H := by
  obtain ⟨C, hC, he⟩ := trace_representation f
  refine ⟨C, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hC, ?_⟩, he⟩
  intro y
  have hp := posSemidef_vecMulVec_self_star y
  let V : symmetricMatrices n :=
    ⟨_, Matrix.isHermitian_iff_isSymm.mp hp.isHermitian⟩
  have h := hf V hp
  rw [he, pairing_val, show V.val = vecMulVec y (star y) from rfl, Matrix.mul_vecMulVec,
    trace_vecMulVec, dotProduct_comm] at h
  exact h

theorem normalize_positive (f : symmetricMatrices n →ₗ[ℝ] ℝ)
    (hf : ∀ V : symmetricMatrices n, V.val.PosSemidef → 0 ≤ f V) (hne : f ≠ 0) :
    ∃ C ∈ controls n, ∃ a : ℝ, 0 < a ∧ ∀ H, pairing C H = a * f H := by
  obtain ⟨C, hp, he⟩ := positive_representation f hf
  have hC : C ≠ 0 := by
    rintro rfl
    apply hne
    ext H
    simp [he, pairing_val]
  have ht : 0 < C.trace := lt_of_le_of_ne hp.trace_nonneg
    (Ne.symm (mt hp.trace_eq_zero_iff.mp hC))
  refine ⟨C.trace⁻¹ • C, ⟨hp.smul (inv_pos.mpr ht).le, ?_⟩, C.trace⁻¹, inv_pos.mpr ht, ?_⟩
  · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  · intro H
    rw [he, pairing_val, pairing_val, Matrix.smul_mul, trace_smul, smul_eq_mul]

end KneserPoulsen
