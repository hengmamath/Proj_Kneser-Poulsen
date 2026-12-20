module

public import KneserPoulsen.TimeColumn

/-!
§3.1–2. Volume and orientation in the moving frame

For any n tangent vectors, possibly dependent, the two determinants
differ by the volume factor and a sign fixed by the row ordering.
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

def rows (V : Fin n → Space (n+1)) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i => D.coordinates (V i)

theorem Q_det : D.Q.det ^ 2 = κ (N u θ) ^ 2 := by
  have he : D.fullMatrix (ContinuousLinearMap.id ℝ _) = D.Q * D.Qᵀ := by
    ext i j
    rw [D.fullMatrix_apply, ContinuousLinearMap.id_apply, Matrix.mul_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Q, of_apply, transpose_apply, dotProduct, Pi.star_apply, star_trivial]
  have h := D.fullMatrix_det (ContinuousLinearMap.id ℝ _)
  rw [he, det_mul, det_transpose, ← sq, show (ContinuousLinearMap.id ℝ (Space (n+1))).det = 1
    from LinearMap.det_id, mul_one] at h
  exact h

variable (hu : StrictSupport u)

include hu

theorem realMatrix_det_sq (hθ : θ ≠ 0) : D.realMatrix.det ^ 2 = 1 := by
  rw [D.realMatrix_det hu hθ, mul_pow, mul_pow, ← pow_mul, mul_comm n, pow_mul,
    D.Q_det, hu.κ_N hθ, inv_pow]
  have hp := hu.sqrtR_pos hθ
  simp [hp.ne']

theorem volume_eq (hh : ‖θ‖ = 1) (V : Fin n → Space (n+1)) (hv : ∀ i, ⟪θ, V i⟫ = 0) :
    (D.rows V).det * D.realMatrix.det =
      (-1 : ℝ) ^ n * (volumeFactor u θ n * (radialRows θ V).det) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have hr := hu.r_pos hn
  rw [radialRows_det θ D.v V (D.rows V) (fun i => D.v_expansion hu hh (hv i)),
    D.radial_det hu hn, D.realMatrix_det hu hn, volumeFactor]
  field_simp

theorem complex_volume (hh : ‖θ‖ = 1) (V : Fin n → Space (n+1)) (hv : ∀ i, ⟪θ, V i⟫ = 0) :
    ((D.rows V).map Complex.ofRealHom).det * D.complexMatrix.det =
      (-1 : ℂ) ^ n * ((volumeFactor u θ n * (radialRows θ V).det : ℝ) : ℂ) := by
  have h := congrArg Complex.ofRealHom (D.volume_eq hu hh V hv)
  rw [map_mul, RingHom.map_det, RingHom.map_det, map_mul, map_pow, map_neg, map_one] at h
  exact h

theorem g_coordinates (hh : ‖θ‖ = 1) {v w : Space (n+1)} (hv : ⟪θ,v⟫ = 0) :
    g u θ v w = ∑ i, D.coordinates v i * D.coordinates w i := by
  conv_lhs => arg 3; rw [D.v_expansion hu hh hv]
  simp only [coordinates, g, map_sum, map_smul, sum_inner, real_inner_smul_left,
    smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (fderiv ℝ (b u) θ w) (fderiv ℝ (b u) θ (D.v i))]
  ring

theorem gram_det (hh : ‖θ‖ = 1) (V : Fin n → Space (n+1)) (hv : ∀ i, ⟪θ,V i⟫ = 0) :
    (of fun i j => g u θ (V i) (V j)).det =
      (volumeFactor u θ n * (radialRows θ V).det) ^ 2 := by
  let D := (hu.frame_exists (norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm))).some
  have he : (of fun i j => g u θ (V i) (V j)) = D.rows V * (D.rows V)ᵀ := by
    ext i j
    rw [of_apply, Matrix.mul_apply, D.g_coordinates hu hh (hv i)]
    rfl
  have h := congrArg (fun t : ℝ => t ^ 2) (D.volume_eq hu hh V hv)
  rw [mul_pow, D.realMatrix_det_sq hu (norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)),
    mul_one, mul_pow, ← pow_mul, mul_comm n, pow_mul, neg_one_sq, one_pow, one_mul] at h
  rw [he, det_mul, det_transpose, ← sq, h]

end Frame
end StrictSupport
end KneserPoulsen
