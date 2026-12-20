module

public import KneserPoulsen.SphereRestriction
public import KneserPoulsen.RelaxedJets

/-!
The two-jet of a restricted ambient function, in a g-orthonormal frame.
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

open scoped Matrix.Norms.L2Operator
open Garding
variable {a ρ t : ℝ} {q : Space (n+1)}
    {Z : Space (n+1) →L[ℝ] Space (n+1)}

def sliceGradient (θ : Space (n+1)) (a : ℝ) (q : Space (n+1)) :=
  q + (a - ⟪q,θ⟫) • θ

def sliceFirst (a : ℝ) (q : Space (n+1)) : FirstJet n :=
  D.basis.repr (boostLinear (N u θ) (sliceGradient θ a q))

def tangentMatrix (Z : Space (n+1) →L[ℝ] Space (n+1)) :=
  Matrix.of fun i j => ⟪Z (D.v j),D.v i⟫

def offsetMatrix (a : ℝ) (q : Space (n+1)) :=
  (a - ⟪q,θ⟫) • D.tangentMatrix (.id ℝ _) +
    (⟪gradient u θ,sliceGradient θ a q⟫ / R u θ) • D.tangentMatrix (fderiv ℝ (gradient u) θ)

def sliceForm (a : ℝ) (q : Space (n+1)) (Z : Space (n+1) →L[ℝ] Space (n+1)) :=
  (r u θ)⁻¹ • (D.tangentMatrix Z + D.offsetMatrix a q)

def sliceJet (a : ℝ) (q : Space (n+1)) (Z : Space (n+1) →L[ℝ] Space (n+1)) : HeightJet n :=
  (D.sliceFirst a q, symmetrize (D.sliceForm a q Z) -
    D.sliceFirst a q 0 • (identityDirection n).1)

variable (hu : StrictSupport u) (hh : ‖θ‖ = 1)
include hu hh

theorem offset_symm (a : ℝ) (q : Space (n+1)) : (D.offsetMatrix a q).IsSymm := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  ext i j
  simp only [offsetMatrix,transpose_apply,Matrix.add_apply,Matrix.smul_apply,tangentMatrix,
    of_apply,ContinuousLinearMap.id_apply]
  rw [real_inner_comm (D.v j) (D.v i), hu.symmetric hn (D.v i) (D.v j)]

theorem sliceForm_symm (a : ℝ) (q : Space (n+1))
    (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫) : (D.sliceForm a q Z).IsSymm := by
  have he : (D.tangentMatrix Z).IsSymm := by
    ext i j
    exact hz _ _
  rw [Matrix.IsSymm,sliceForm,transpose_smul,transpose_add,he.eq,(D.offset_symm hu hh a q).eq]

theorem sliceJet_matrix (a : ℝ) (q : Space (n+1)) (t : ℝ)
    (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫) :
    (jetMatrix D.frame (relaxJet (D.sliceJet a q Z) t)).val =
      D.frameᴴ * (D.sliceForm a q Z + t • (1 : Matrix (Fin n) (Fin n) ℝ)) * D.frame := by
  rw [jetMatrix_val]
  have he := symmetrize_eq (D.sliceForm_symm hu hh a q hz)
  change D.frameᴴ * ((symmetrize (D.sliceForm a q Z) - D.sliceFirst a q 0 •
    (identityDirection n).1 + t • (identityDirection n).1 +
    D.sliceFirst a q 0 • (identityDirection n).1).val) * D.frame = _
  rw [add_right_comm,sub_add_cancel]
  exact congrArg (fun M => D.frameᴴ * (M + t • (1 : Matrix (Fin n) (Fin n) ℝ)) * D.frame) he

end Frame
end StrictSupport
end KneserPoulsen
