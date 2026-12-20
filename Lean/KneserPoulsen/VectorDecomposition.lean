module

public import KneserPoulsen.LorentzMatrix

/-!
§3.2. Decomposition in the Lorentz frame

We first decompose real vectors, then apply the fixed real-linear map
to complex coordinates. The coefficients use only ambient pairings.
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

open Stokes

theorem spatial_expansion (v : Space (n+1)) :
    pack (boostLinear (N u θ) v, ⟪N u θ, v⟫) =
      ∑ i : Fin (n+1), (⟪D.basis i, v⟫ : ℂ) • pack (D.q i, D.t i) := by
  have he : (boostLinear (N u θ) v, ⟪N u θ, v⟫) =
      ∑ i, ⟪D.basis i, v⟫ • (D.q i, D.t i) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, q, ← map_smul, ← map_sum, D.basis.sum_repr']
    · simp only [Prod.snd_sum, Prod.smul_snd, t, smul_eq_mul, mul_comm ⟪D.basis _, v⟫]
      exact (D.basis.sum_inner_mul_inner _ _).symm
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Complex.coe_smul]

theorem expansion (x : Space (n+1)) (s : ℝ) :
    pack (x,s) = combination D.complexMatrix ((⟪x, D.q 0⟫ - s * D.t 0 : ℝ) : ℂ)
      (time (N u θ) x s) (fun i => ((⟪x, D.q i.succ⟫ - s * D.t i.succ : ℝ) : ℂ)) := by
  have hc (i : Fin (n+1)) :
      ⟪D.basis i, rest (N u θ) x s⟫ = ⟪x, D.q i⟫ - s * D.t i := by
    rw [rest, inner_sub_right, real_inner_smul_right, ← boostLinear_symmetric,
      real_inner_comm x, real_inner_comm (N u θ), q, t]
  let y := rest (N u θ) x s
  have he : (x,s) = (boostLinear (N u θ) y, ⟪N u θ, y⟫) +
      time (N u θ) x s • (N u θ, κ (N u θ)) := by
    apply Prod.ext
    · simp [y, boostLinear_rest]
    · simp [y, inner_rest, mul_comm]
  conv_lhs => rw [he, map_add, map_smul, D.spatial_expansion, Fin.sum_univ_succ]
  simp only [y, hc, combination, D.row_zero, D.row_normal, D.row_tangent, Complex.coe_smul]
  abel

theorem lift_vector (hu : StrictSupport u) (hθ : θ ≠ 0) (F : Space (n+1) → ℝ) :
    liftVector D.complexMatrix (D.first F) = pack (liftSpace u F θ, liftTime u F θ) := by
  rw [hu.liftSpace_eq hθ, hu.liftTime_eq hθ, ← boostLinear_tangent,
    D.spatial_expansion, Fin.sum_univ_succ]
  simp only [liftVector, combination, D.row_zero, D.row_tangent, zero_smul, add_zero,
    first, OrthonormalBasis.repr_apply_apply]

end Frame
end StrictSupport
end KneserPoulsen
