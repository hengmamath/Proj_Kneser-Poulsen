module

public import KneserPoulsen.MaximumForm

/-!
§§6–8. Evaluating the height form on tangent combinations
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

variable {F : Space (n+1) → ℝ}

theorem W_sum_left (F : Space (n+1) → ℝ) (x : Fin n → ℝ) (v : Space (n+1)) :
    W u F θ (∑ i, x i • D.v i) v = ∑ i, x i * W u F θ (D.v i) v := by
  simp only [W, map_sum, map_smul, sum_inner, real_inner_smul_left, smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub, mul_assoc]

theorem W_sum_right (F : Space (n+1) → ℝ) (x : Fin n → ℝ) (v : Space (n+1)) :
    W u F θ v (∑ i, x i • D.v i) = ∑ i, x i * W u F θ v (D.v i) := by
  simp only [W, map_sum, map_smul, inner_sum, real_inner_smul_right, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem form_quadratic (F : Space (n+1) → ℝ) (x : Fin n → ℝ) :
    star x ⬝ᵥ D.heightForm F *ᵥ x = W u F θ (∑ i, x i • D.v i) (∑ i, x i • D.v i) := by
  rw [D.W_sum_left]
  simp only [D.W_sum_right, dotProduct, mulVec, heightForm, of_apply, Pi.star_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem W_positive (hu : StrictSupport u) (hh : ‖θ‖ = 1)
    (hp : (D.heightForm F).PosDef) {v : Space (n+1)} (hv : ⟪θ,v⟫ = 0) (hne : v ≠ 0) :
    0 < W u F θ v v := by
  have he := D.v_expansion hu hh hv
  have hn : D.coordinates v ≠ 0 := by
    intro h
    rw [h] at he
    exact hne (by simpa using he)
  have h := hp.dotProduct_mulVec_pos hn
  rw [D.form_quadratic, ← he] at h
  exact h

theorem negative_form (hu : StrictSupport u) (hn : θ ≠ 0) (hf : SmoothOne F)
    (hm : IsLocalMax F θ) : (-(D.heightForm F)).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (D.heightForm_symm hu hn hf).neg)
  intro x
  rw [neg_mulVec, dotProduct_neg, D.form_quadratic]
  exact neg_nonneg.mpr (W_at_maximum hf hn hu hm _)

end Frame
end StrictSupport
end KneserPoulsen
