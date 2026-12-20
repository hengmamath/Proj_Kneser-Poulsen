module

public import KneserPoulsen.ShiftDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator norm bounds as cone comparisons

The norm is the operator norm induced by the Euclidean norm. No
dimension-dependent norm conversion is needed. The same comparison
applies to the negative of the perturbation.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}
open scoped RealInnerProductSpace

variable {K : ℝ} {V : symmetricMatrices n}

theorem matrix_norm_upper (hV : ‖V.val‖ ≤ K) :
    (K • (1 : Matrix (Fin n) (Fin n) ℝ) - V.val).PosSemidef := by
  have hv : V.val.IsSymm := V.property
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr ((isSymm_one.smul K).sub hv), ?_⟩
  intro x
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg, dotProduct_comm (star x) x, dotProduct_comm (star x) (V.val *ᵥ x)]
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (V.val *ᵥ x)
  have he : ⟪u, w⟫ ≤ K * ⟪u, u⟫ := by
    rw [real_inner_self_eq_norm_sq]
    calc
      _ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (K * ‖u‖) := mul_le_mul_of_nonneg_left
        ((V.val.l2_opNorm_mulVec x).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _)))
        (norm_nonneg _)
      _ = _ := by ring
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at he
  exact he

theorem scalarPair_abs (hn : 2 ≤ n) (ρ : ℝ) : scalarPair n |ρ| ρ ∈ Γ n n := by
  have h := (matrixForm_direction (le_refl n)).scale
    (interior_subset (unitPair_interior hn)) (abs_nonneg ρ)
  rw [scalarPair_smul, mul_one] at h
  rcases le_total 0 ρ with hρ | hρ
  · simpa [Γ, abs_of_nonneg hρ] using h
  · have h' : scalarPair n |ρ| (-|ρ|) ∈ Γ n n := scalar_neg_mem_Γ h
    simpa [abs_of_nonpos hρ] using h'

theorem bounded_direction (hn : 2 ≤ n) (hK : ‖V.val‖ + |ρ| ≤ K) :
    K • identityDirection n - (V, ρ) ∈ Γ n n := by
  let W := (K - |ρ|) • (identityDirection n).1 - V
  have hw : (W, (0 : ℝ)) ∈ Γ n n :=
    posSemidef_mem_Γ n W (matrix_norm_upper (le_sub_iff_add_le.mpr hK))
  have hc := (matrixForm_direction (le_refl n)).add hw (scalarPair_abs hn (-ρ))
  rw [abs_neg] at hc
  have he : K • identityDirection n - (V, ρ) =
      (W, (0 : ℝ)) + scalarPair n |ρ| (-ρ) := by
    apply Prod.ext
    · change K • (identityDirection n).1 - V =
        ((K - |ρ|) • (identityDirection n).1 - V) + |ρ| • (identityDirection n).1
      rw [sub_smul (K : ℝ) |ρ| (identityDirection n).1]
      abel
    · change K • (0 : ℝ) - ρ = 0 + -ρ
      simp
  rw [he]
  exact hc

theorem bounded_direction_add (hn : 2 ≤ n) (hK : ‖V.val‖ + |ρ| ≤ K) :
    K • identityDirection n + (V, ρ) ∈ Γ n n := by
  have h : ‖(-V).val‖ + |-ρ| ≤ K := by
    change ‖-V.val‖ + |-ρ| ≤ K
    rwa [norm_neg, abs_neg]
  have he := bounded_direction hn h
  rwa [show ((-V, -ρ) : symmetricMatrices n × ℝ) = -(V, ρ) from rfl, sub_neg_eq_add] at he

end KneserPoulsen
