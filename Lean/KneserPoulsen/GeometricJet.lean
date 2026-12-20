module

public import KneserPoulsen.CurvatureDet
public import Mathlib.Analysis.Matrix.Order

/-!
§3.1–2. Normalizing the height Hessian

The inverse square root is the positive one from continuous functional
calculus. For smooth heights the symmetrization is the identity.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

def inverseRoot (M : Matrix (Fin n) (Fin n) ℝ) := (CFC.sqrt M)⁻¹

theorem inverseRoot_unit {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) : IsUnit (inverseRoot M) :=
  isUnit_nonsing_inv_iff.mpr ((CFC.isUnit_sqrt_iff _ h.posSemidef.nonneg).mpr h.isUnit)

theorem inverseRoot_eq {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) :
    (inverseRoot M)ᴴ * M * inverseRoot M = 1 := by
  have hs := (CFC.sqrt_nonneg M).posSemidef.isHermitian
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp
    ((CFC.isUnit_sqrt_iff _ h.posSemidef.nonneg).mpr h.isUnit)
  unfold inverseRoot
  rw [hs.inv.eq]
  calc
    _ = (CFC.sqrt M)⁻¹ * (CFC.sqrt M * CFC.sqrt M) * (CFC.sqrt M)⁻¹ := by
      rw [CFC.sqrt_mul_sqrt_self M h.posSemidef.nonneg]
    _ = 1 := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hi, one_mul, mul_nonsing_inv _ hi]

def symmetrize (M : Matrix (Fin n) (Fin n) ℝ) : symmetricMatrices n :=
  ⟨(2 : ℝ)⁻¹ • (M + Mᵀ), by
    show ((2 : ℝ)⁻¹ • (M + Mᵀ)).IsSymm
    rw [Matrix.IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]⟩

theorem symmetrize_eq {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsSymm) :
    (symmetrize M).val = M := by
  change (2 : ℝ)⁻¹ • (M + Mᵀ) = _
  rw [h.eq, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

def jet (F : Space (n+1) → ℝ) : HeightJet n :=
  (D.first F, symmetrize (D.heightForm F) - D.first F 0 • (identityDirection n).1)

def frame := inverseRoot D.second

variable (hu : StrictSupport u)

include hu

theorem frame_unit (hh : ‖θ‖ = 1) : IsUnit D.frame := inverseRoot_unit (D.second_pos hu hh)

theorem frame_eq (hh : ‖θ‖ = 1) : D.frameᴴ * D.second * D.frame = 1 :=
  inverseRoot_eq (D.second_pos hu hh)

theorem hessian_eq (hθ : θ ≠ 0) {F : Space (n+1) → ℝ} (hf : SmoothOne F) :
    (D.jet F).2.val + (D.jet F).1 0 • (1 : Matrix (Fin n) (Fin n) ℝ) = D.heightForm F := by
  change (symmetrize (D.heightForm F) - D.first F 0 • (identityDirection n).1 +
    D.first F 0 • (identityDirection n).1).val = _
  rw [sub_add_cancel, symmetrize_eq (D.heightForm_symm hu hθ hf)]

theorem jetMatrix_eq (hθ : θ ≠ 0) {F : Space (n+1) → ℝ} (hf : SmoothOne F) :
    (jetMatrix D.frame (D.jet F)).val = D.frameᴴ * D.heightForm F * D.frame := by
  rw [jetMatrix_val, D.hessian_eq hu hθ hf]

theorem jet_ambient (hh : ‖θ‖ = 1) (w : Space (n+1)) :
    jetMatrix D.frame (D.jet (ambient u w)) =
      jetLength (D.jet (ambient u w)).1 • (identityDirection n).1 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  apply Subtype.ext
  change (jetMatrix _ _).val = jetLength (D.first (ambient u w)) • (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [D.jetMatrix_eq hu hn (hu.ambient_smooth w), D.heightForm_ambient hu hn,
    Matrix.mul_smul, Matrix.smul_mul, D.frame_eq hu hh, D.ambient_length hu hn]

end Frame
end StrictSupport
end KneserPoulsen
