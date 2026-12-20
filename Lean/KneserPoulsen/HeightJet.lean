module

public import KneserPoulsen.FirstJet

/-!
# Section 4 in an orthonormal frame

In the geometric application B is the symmetric inverse square root of II.
All pointwise statements work for any invertible B, using Bᵀ on the left.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

abbrev HeightJet (n : ℕ) := FirstJet n × symmetricMatrices n

variable {B D : Matrix (Fin n) (Fin n) ℝ} {x : FirstJet n} {H : symmetricMatrices n}
  {u v : HeightJet n}

def congrSymm (B : Matrix (Fin n) (Fin n) ℝ) : symmetricMatrices n →ₗ[ℝ] symmetricMatrices n where
  toFun H := ⟨Bᴴ * H.val * B, by
    have hH : H.val.IsSymm := H.property
    apply Matrix.isHermitian_iff_isSymm.mp
    show (Bᴴ * H.val * B)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_iff_isSymm.mpr hH).eq, Matrix.mul_assoc]⟩
  map_add' H K := by
    apply Subtype.ext
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' a H := by
    apply Subtype.ext
    simp

theorem congrSymm_val (B : Matrix (Fin n) (Fin n) ℝ) (H : symmetricMatrices n) :
    (congrSymm B H).val = Bᴴ * H.val * B := rfl

theorem congrSymm_cancel (h : B * D = 1) (H : symmetricMatrices n) :
    congrSymm D (congrSymm B H) = H := by
  apply Subtype.ext
  rw [congrSymm_val, congrSymm_val, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← conjTranspose_mul, h, conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

theorem congrSymm_left (hB : IsUnit B) (H : symmetricMatrices n) :
    congrSymm B⁻¹ (congrSymm B H) = H :=
  congrSymm_cancel (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB)) H

theorem congrSymm_right (hB : IsUnit B) (H : symmetricMatrices n) :
    congrSymm B (congrSymm B⁻¹ H) = H :=
  congrSymm_cancel (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB)) H

theorem congrSymm_ne_zero (hB : IsUnit B) (hH : H.val ≠ 0) :
    (congrSymm B H).val ≠ 0 := by
  intro h
  have h' : congrSymm B H = 0 := Subtype.ext h
  rw [← congrSymm_left hB H, h', map_zero] at hH
  exact hH rfl

def jetMatrix (B : Matrix (Fin n) (Fin n) ℝ) : HeightJet n →ₗ[ℝ] symmetricMatrices n where
  toFun u := congrSymm B (u.2 + u.1 0 • (identityDirection n).1)
  map_add' u v := by
    simp only [Prod.snd_add, Prod.fst_add, PiLp.add_apply, add_smul, map_add]
    abel
  map_smul' a u := by
    simp only [Prod.smul_snd, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply, smul_add, smul_smul, map_add, map_smul]

theorem jetMatrix_val (B : Matrix (Fin n) (Fin n) ℝ) (u : HeightJet n) :
    (jetMatrix B u).val = Bᴴ * (u.2.val + u.1 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) * B := rfl

def jetPair (B : Matrix (Fin n) (Fin n) ℝ) (u : HeightJet n) : symmetricMatrices n × ℝ :=
  (jetMatrix B u, jetLength u.1)

theorem jetPair_increment (B : Matrix (Fin n) (Fin n) ℝ) (u : HeightJet n)
    (V : symmetricMatrices n) :
    jetPair B (u.1, u.2 + V) = jetPair B u + (congrSymm B V, (0 : ℝ)) := by
  refine Prod.ext ?_ (add_zero _).symm
  change congrSymm B (u.2 + V + u.1 0 • (identityDirection n).1) =
    congrSymm B (u.2 + u.1 0 • (identityDirection n).1) + congrSymm B V
  rw [add_right_comm, map_add]

theorem jetPair_continuous {X : Type*} [TopologicalSpace X]
    {B : X → Matrix (Fin n) (Fin n) ℝ} {u : X → HeightJet n}
    (hB : Continuous B) (hu : Continuous u) :
    Continuous (fun z => jetPair (B z) (u z)) := by
  apply Continuous.prodMk _ ((jetLength_continuous n).comp hu.fst)
  have hx : Continuous (fun z => (u z).1 0) := (PiLp.continuous_apply _ _ _).comp hu.fst
  exact ((hB.matrix_conjTranspose.matrix_mul
    ((continuous_subtypeVal.comp hu.snd).add (hx.smul continuous_const))).matrix_mul hB).subtype_mk _

def admissibleJets (B : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) : Set (HeightJet n) :=
  jetPair B ⁻¹' admissiblePairs n (ε / γ)

def strictJets (B : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) : Set (HeightJet n) :=
  jetPair B ⁻¹' strictPairs n (ε / γ)

def jetDensity (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (u : HeightJet n) : ℝ :=
  γ / (jetLength u.1) ^ (2*n+1) * matrixForm n (jetPair B u)

end KneserPoulsen
