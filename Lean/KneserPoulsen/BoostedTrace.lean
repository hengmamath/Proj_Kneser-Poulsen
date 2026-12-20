module

public import KneserPoulsen.PositiveRemainder

/-!
Contraction of an arbitrary bilinear form over an orthonormal frame after a Lorentz boost.
-/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}


open scoped RealInnerProductSpace
open Flat

namespace Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (H : E →L[ℝ] E →L[ℝ] ℝ) (Q : Space (n+1) →L[ℝ] E)
  (v : Space (n+1)) (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)))

theorem rank_trace (W : E) :
    (∑ i, H (Q (e i) + ⟪v,e i⟫ • W) (Q (e i) + ⟪v,e i⟫ • W)) =
      (∑ i, H (Q (e i)) (Q (e i))) + H (Q v) W + H W (Q v) + ‖v‖^2*H W W := by
  have he : ∑ i, ⟪v,e i⟫ • e i = v := by
    simpa only [real_inner_comm v] using e.sum_repr' v
  have hk : ∑ i, ⟪v,e i⟫ * ⟪v,e i⟫ = ‖v‖^2 := by
    simpa only [real_inner_comm v,real_inner_self_eq_norm_sq] using e.sum_inner_mul_inner v v
  have h₁ : ∑ i, ⟪v,e i⟫ * H (Q (e i)) W = H (Q v) W := by
    simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] using
      congrArg (fun x => H (Q x) W) he
  have h₂ : ∑ i, ⟪v,e i⟫ * H W (Q (e i)) = H W (Q v) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (fun x => H W (Q x)) he
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,mul_add,← mul_assoc,h₁,h₂,← Finset.sum_mul,hk]
  ring

theorem boost_identity (W X : E) :
    H X (W+(κ v+1)⁻¹ • X) + H (W+(κ v+1)⁻¹ • X) X +
      ‖v‖^2*H (W+(κ v+1)⁻¹ • X) (W+(κ v+1)⁻¹ • X) =
    H (κ v • W+X) (κ v • W+X) - H W W := by
  let Y := (κ v+1)⁻¹ • X
  have hn : κ v+1 ≠ 0 := by linarith [κ_pos v]
  have hx : X = (κ v+1) • Y := (smul_inv_smul₀ hn X).symm
  change H X (W+Y) + H (W+Y) X + ‖v‖^2*H (W+Y) (W+Y) = _
  rw [hx,show ‖v‖^2 = κ v ^ 2 - 1 by linarith [κ_sq v]]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem boosted_trace (W : E) :
    (∑ i, H (⟪v,e i⟫ • W + Q (boost v (e i))) (⟪v,e i⟫ • W + Q (boost v (e i)))) =
      (∑ i, H (Q (e i)) (Q (e i))) + H (κ v • W+Q v) (κ v • W+Q v) - H W W := by
  have h (x : Space (n+1)) : ⟪v,x⟫ • W + Q (boost v x) =
      Q x + ⟪v,x⟫ • (W + (κ v+1)⁻¹ • Q v) := by
    rw [boost,map_add,map_smul,div_eq_mul_inv]
    module
  simp_rw [h]
  rw [rank_trace]
  linarith [boost_identity H v W (Q v)]

end Hyperbolic
end KneserPoulsen
