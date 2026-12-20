module

public import KneserPoulsen.ShiftBranch
public import KneserPoulsen.SmoothMaximum

/-!
Increasing the ambient Hessian at fixed value and gradient preserves the shifted constraint.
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

variable (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)))
    (D' : Frame u θ)
variable {δ ε : ℝ} {A B : Space (n+1) →L[ℝ] Space (n+1)}

theorem tangent_nonnegative (hA : ∀ v w, ⟪A v,w⟫ = ⟪A w,v⟫)
    (hn : ∀ v, 0 ≤ ⟪A v,v⟫) : (D.tangentMatrix A).PosSemidef := by
  have hs : (D.tangentMatrix A).IsSymm := by
    ext i j
    exact hA _ _
  apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hs)
  intro x
  apply le_trans (hn (∑ i, x i • D.v i))
  apply le_of_eq
  rw [real_inner_comm, sum_inner]
  simp only [map_sum,map_smul,real_inner_smul_left,inner_sum,real_inner_smul_right,
    dotProduct,mulVec,tangentMatrix,of_apply,Pi.star_apply,star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (A (D.v j))];ring

theorem slice_mono (hu : StrictSupport u) (hh : ‖θ‖ = 1)
    (hA : ∀ v w, ⟪A v,w⟫ = ⟪A w,v⟫) (hB : ∀ v w, ⟪B v,w⟫ = ⟪B w,v⟫)
    (hle : ∀ v, ⟪A v,v⟫ ≤ ⟪B v,v⟫)
    {γ : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hs : relaxJet (D.sliceJet a q A) t ∈ admissibleJets D.frame γ ε) :
    relaxJet (D.sliceJet a q B) t ∈ admissibleJets D.frame γ ε := by
  let V := symmetrize (D.sliceForm a q B) - symmetrize (D.sliceForm a q A)
  have hv : V.val = (r u θ)⁻¹ • D.tangentMatrix (B-A) := by
    unfold V
    rw [Submodule.coe_sub,symmetrize_eq (D.sliceForm_symm hu hh _ _ hB),
      symmetrize_eq (D.sliceForm_symm hu hh _ _ hA),sliceForm,sliceForm,← smul_sub,
      add_sub_add_right_eq_sub]
    ext i j
    simp [tangentMatrix,inner_sub_left]
  have ht : (D.tangentMatrix (B-A)).PosSemidef :=
    D.tangent_nonnegative (fun v w => by
      simp only [_root_.sub_apply,inner_sub_left]
      rw [hA v w,hB v w]) (fun v => by
        rw [_root_.sub_apply,inner_sub_left];exact sub_nonneg.mpr (hle v))
  have hp : V.val.PosSemidef := by
    rw [hv]
    exact ht.smul (inv_nonneg.mpr (hu.r_pos (norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm))).le)
  have he : D.sliceJet a q A + (0,V) = D.sliceJet a q B := by
    apply Prod.ext
    · exact add_zero _
    simp only [Prod.snd_add,sliceJet,V]
    abel
  rw [← he]
  exact relaxJet_add_psd (D.frame_unit hu hh) hγ hε hs V hp

end Frame
end StrictSupport
end KneserPoulsen
