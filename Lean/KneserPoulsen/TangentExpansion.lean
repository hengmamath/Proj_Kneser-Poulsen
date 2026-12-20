module

public import KneserPoulsen.VectorDecomposition

/-!
§3.1. Coordinates of angular derivatives

The expansion of db gives the expansion of the parameter tangent
vector by injectivity. This includes zero angular derivatives.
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

def coordinates (v : Space (n+1)) (i : Fin n) := g u θ v (D.v i)

variable (hu : StrictSupport u) (hθ : θ ≠ 0)
include hu hθ

theorem db_expansion (v : Space (n+1)) :
    fderiv ℝ (b u) θ v = ∑ i, D.coordinates v i • D.q i.succ := by
  let Y := fderiv ℝ (b u) θ v
  let t := fderiv ℝ (fun x => u x / r u x) θ v
  let y := rest (N u θ) Y t
  have hc (i : Fin (n+1)) :
      ⟪D.basis i, y⟫ = ⟪Y, D.q i⟫ - t * D.t i := by
    rw [show y = rest (N u θ) Y t from rfl, rest, inner_sub_right, real_inner_smul_right, ← boostLinear_symmetric,
      real_inner_comm Y, real_inner_comm (N u θ), q, Frame.t]
  have h₀ : ⟪D.basis 0, y⟫ = 0 := by
    rw [hc, D.q_zero hu hθ, D.t_zero hu hθ, real_inner_comm]
    exact sub_eq_zero.mpr ((hu.b_tangent hθ v).trans (mul_comm _ _))
  have hs (i : Fin n) : ⟪D.basis i.succ, y⟫ = D.coordinates v i := by
    rw [hc, coordinates, g, D.db hu hθ, D.db_time hu hθ]
  have he := congrArg (boostLinear (N u θ)) (D.basis.sum_repr' y)
  rw [Fin.sum_univ_succ, h₀, zero_smul, zero_add, map_sum] at he
  have hz : time (N u θ) Y t = 0 := sub_eq_zero.mpr (hu.b_normal hθ v).symm
  have hv : boostLinear (N u θ) y = Y := by
    rw [show y = rest (N u θ) Y t from rfl, boostLinear_rest, hz, zero_smul, sub_zero]
  rw [hv] at he
  simp only [map_smul, hs] at he
  exact he.symm

omit hθ in
theorem v_expansion (hh : ‖θ‖ = 1) {v : Space (n+1)} (hv : ⟪θ, v⟫ = 0) :
    v = ∑ i, D.coordinates v i • D.v i := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  apply sub_eq_zero.mp
  apply hu.immersion hh
  · simp only [inner_sub_right, inner_sum, real_inner_smul_right, D.tangent hh, hv,
      mul_zero, Finset.sum_const_zero, sub_zero]
  rw [map_sub, map_sum, D.db_expansion hu hn v]
  simp only [map_smul, D.db hu hn, sub_self]

omit hθ in
theorem expand_second (hh : ‖θ‖ = 1) {v : Space (n+1)} (hv : ⟪θ,v⟫ = 0) (i : Fin n) :
    II u θ v (D.v i) = ∑ j, D.coordinates v j * D.second j i := by
  have he := D.v_expansion hu hh hv
  conv_lhs => arg 3; rw [he]
  simp only [second, of_apply, II, map_sum, map_smul, sum_inner, real_inner_smul_left,
    smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub, mul_assoc]

omit hθ in
theorem expand_height (hh : ‖θ‖ = 1) (F : Space (n+1) → ℝ)
    {v : Space (n+1)} (hv : ⟪θ,v⟫ = 0) (i : Fin n) :
    W u F θ v (D.v i) = ∑ j, D.coordinates v j * D.heightForm F j i := by
  have he := D.v_expansion hu hh hv
  conv_lhs => arg 4; rw [he]
  simp only [heightForm, of_apply, W, map_sum, map_smul, sum_inner, real_inner_smul_left,
    smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub, mul_assoc]

end Frame
end StrictSupport
end KneserPoulsen
