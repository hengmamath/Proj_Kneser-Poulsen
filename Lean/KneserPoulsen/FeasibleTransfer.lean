module

public import KneserPoulsen.EigenbasisComparison

/-!
# Transport of feasible matrices in the lower semicontinuity argument

Rotating the whole matrix transports it between the two diagonalizing
bases. Neither replacing it by its diagonal part nor bounding its norm
is needed. The scalar rescaling handles variable density floors.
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
variable {B' C' D : Matrix (Fin n) (Fin n) ℝ} {x' : FirstJet n}
  {γ' ε' β r q q' d' : ℝ} {T : symmetricMatrices n}

theorem rotate_admissible (hD : D * Dᴴ = 1) (hD' : Dᴴ * D = 1)
    (h : (T, d) ∈ admissiblePairs n q) : (congrSymm D T, d) ∈ admissiblePairs n q := by
  refine ⟨mem_Γ.mpr ?_, h.2.1, ?_⟩
  · intro a ha
    have he := matrixPolynomial_conjugate n hD (T.val + a • 1) d
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hD'] at he
    exact he.symm ▸ mem_Γ.mp h.1 a ha
  · change q * d ^ (2*n+1) ≤ matrixPolynomial n (Dᴴ * T.val * D) d
    rw [matrixPolynomial_conjugate n hD]
    exact h.2.2

theorem rescale_admissible (hn : 0 < n) (hβ : 0 < β) (hd : 0 < d) (hd' : 0 < d')
    (he : d ≤ β * d') (hf : q * d ^ (2*n+1) ≤ β ^ n * (q' * d' ^ (2*n+1)))
    (h : (T, d') ∈ admissiblePairs n q') : (β • T, d) ∈ admissiblePairs n q := by
  have hp := matrixForm_direction (le_refl n)
  have hw : (β • T, β * d') ∈ Γ n n := hp.scale h.1 hβ.le
  have ha : |d| ≤ β * d' := by rwa [abs_of_pos hd]
  refine ⟨reduce_scalar le_rfl hw (mul_pos hβ hd') ha, hd.le, ?_⟩
  have hc : q * d ^ (2*n+1) ≤ matrixForm n (β • (T,d')) := by
    rw [hp.homogeneous]
    exact hf.trans (mul_le_mul_of_nonneg_left h.2.2 (pow_nonneg hβ.le _))
  exact hc.trans (reduce_scalar_le le_rfl hn hw (mul_pos hβ hd') ha)

def transformedControl (B C : Matrix (Fin n) (Fin n) ℝ) := B⁻¹ * C * (B⁻¹)ᴴ

theorem transformedControl_nonneg (B : Matrix (Fin n) (Fin n) ℝ) (hC : C ∈ controls n) :
    (transformedControl B C).PosSemidef := hC.1.mul_mul_conjTranspose_same _

theorem pairing_fromMatrix (hC : C ∈ controls n) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : FirstJet n) (T : symmetricMatrices n) :
    pairing C (fromMatrix B x T) + x 0 = pairing (transformedControl B C) T := by
  rw [fromMatrix, map_sub, map_smul, pairing_identity hC, smul_eq_mul, mul_one, sub_add_cancel,
    pairing_val, congrSymm_val, trace_rotate]
  rfl

theorem pairing_jetMatrix (hB : IsUnit B) (hC : C ∈ controls n) (u : HeightJet n) :
    pairing (transformedControl B C) (jetMatrix B u) = pairing C u.2 + u.1 0 := by
  rw [← pairing_fromMatrix hC B u.1, fromMatrix_jetMatrix hB]

theorem φ_transfer (hn : 2 ≤ n) (hB : IsUnit B) (hB' : IsUnit B')
    (hC : C ∈ controls n) (hC' : C' ∈ controls n) (hβ : 0 < β) (hr : 0 ≤ r)
    (he : jetLength x ≤ β * jetLength x')
    (hf : ε / γ * jetLength x ^ (2*n+1) ≤ β ^ n * (ε' / γ' * jetLength x' ^ (2*n+1)))
    (hD : D * Dᴴ = 1) (hD' : Dᴴ * D = 1)
    (hc : ∀ T : symmetricMatrices n, T.val.PosSemidef →
      r * pairing (transformedControl B C) (congrSymm D T) ≤ pairing (transformedControl B' C') T) :
    r * (φ B γ ε x C + x 0) ≤ β * (φ B' γ' ε' x' C' + x' 0) := by
  rw [mul_comm β, ← div_le_iff₀ hβ, ← sub_le_iff_le_add]
  apply (glb_φ hn hB' hC' γ' ε' x').2
  rintro _ ⟨K, hK, rfl⟩
  let T := jetMatrix B' (x', K)
  let V := β • congrSymm D T
  have ht : (T, jetLength x') ∈ admissiblePairs n (ε' / γ') := hK
  have hV : fromMatrix B x V ∈ hessians B γ ε x := by
    change jetPair B (x, fromMatrix B x V) ∈ admissiblePairs n (ε / γ)
    rw [jetPair_fromMatrix hB]
    exact rescale_admissible (by omega) hβ (jetLength_pos x) (jetLength_pos x') he hf
      (rotate_admissible hD hD' ht)
  have hl := add_le_add_left (φ_le hn hB hC hV) (x 0)
  rw [pairing_fromMatrix hC, show V = β • congrSymm D T from rfl, map_smul, smul_eq_mul] at hl
  have hp := hc T (posDef_jetMatrix (u := (x', K)) (B := B') (γ := γ') (ε := ε') hn hK).posSemidef
  rw [sub_le_iff_le_add, div_le_iff₀ hβ, ← pairing_jetMatrix hB' hC' (x', K)]
  refine (mul_le_mul_of_nonneg_left hl hr).trans ?_
  rw [mul_left_comm, mul_comm _ β]
  exact mul_le_mul_of_nonneg_left hp hβ.le

end KneserPoulsen
