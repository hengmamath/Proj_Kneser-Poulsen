module

public import KneserPoulsen.VolumeFrame

/-!
§3.2. Frame coefficients of the derivatives

Differentiating the normal and the lift is an ambient operation. The
coefficient of b vanishes, and the remaining rows are II and W.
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

variable (hu : StrictSupport u) (hh : ‖θ‖ = 1) (V : Fin n → Space (n+1))
  (hV : ∀ i, ⟪θ,V i⟫ = 0)
include hu hh hV

theorem normal_row (j : Fin n) :
    pack (fderiv ℝ (N u) θ (V j), fderiv ℝ (fun x => κ (N u x)) θ (V j)) =
      combination D.complexMatrix 0 0
        (((D.rows V).map Complex.ofRealHom * D.second.map Complex.ofRealHom) j) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have he : time (N u θ) (fderiv ℝ (N u) θ (V j))
      (fderiv ℝ (fun x => κ (N u x)) θ (V j)) = 0 :=
    sub_eq_zero.mpr (hu.N_orthogonal hn _).symm
  rw [D.expansion, D.q_zero hu hn, D.t_zero hu hn, hu.N_tangent hn, sub_self,
    he, Complex.ofReal_zero]
  apply congrArg (combination D.complexMatrix 0 0)
  funext i
  rw [← D.db hu hn, ← D.db_time hu hn]
  change ((II u θ (V j) (D.v i) : ℝ) : ℂ) = _
  rw [D.expand_second hu hh (hV j), Matrix.mul_apply]
  simp [rows]

theorem lift_row {F : Space (n+1) → ℝ} (hf : SmoothOne F) (j : Fin n) :
    ∃ l : ℂ, pack (fderiv ℝ (liftSpace u F) θ (V j), fderiv ℝ (liftTime u F) θ (V j)) =
      combination D.complexMatrix 0 l
        (((D.rows V).map Complex.ofRealHom * heightMatrix (D.jet F)) j) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  rw [D.expansion, D.q_zero hu hn, D.t_zero hu hn, hu.lift_derivative_tangent hn hf,
    sub_self, Complex.ofReal_zero]
  refine ⟨_, congrArg (combination D.complexMatrix 0 _) ?_⟩
  funext i
  rw [← D.db hu hn, ← D.db_time hu hn]
  change ((W u F θ (V j) (D.v i) : ℝ) : ℂ) = _
  rw [D.expand_height hu hh F (hV j), Matrix.mul_apply, heightMatrix, D.hessian_eq hu hn hf]
  simp [rows]

end Frame

def packedNormal (u : Space (n+1) → ℝ) (θ : Space (n+1)) :=
  Stokes.pack (N u θ, κ (N u θ))

def packedLift (u F : Space (n+1) → ℝ) (θ : Space (n+1)) :=
  Stokes.pack (liftSpace u F θ, liftTime u F θ)

variable (hu : StrictSupport u) (hθ : θ ≠ 0) {F : Space (n+1) → ℝ}
include hu hθ

theorem packedNormal_smooth : ContDiffAt ℝ ∞ (packedNormal u) θ :=
  Stokes.pack.contDiff.contDiffAt.comp θ ((hu.N_smooth hθ).prodMk (hu.normalTime_smooth hθ))

theorem packedLift_smooth (hf : SmoothOne F) : ContDiffAt ℝ ∞ (packedLift u F) θ :=
  Stokes.pack.contDiff.contDiffAt.comp θ
    ((hu.liftSpace_smooth hθ hf).prodMk (hu.liftTime_smooth hθ hf))

theorem packedNormal_derivative (v : Space (n+1)) :
    fderiv ℝ (packedNormal u) θ v =
      Stokes.pack (fderiv ℝ (N u) θ v, fderiv ℝ (fun x => κ (N u x)) θ v) := by
  have hd := ((hu.N_smooth hθ).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((hu.normalTime_smooth hθ).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (Stokes.pack.hasFDerivAt.comp θ hd).fderiv v

theorem packedLift_derivative (hf : SmoothOne F) (v : Space (n+1)) :
    fderiv ℝ (packedLift u F) θ v =
      Stokes.pack (fderiv ℝ (liftSpace u F) θ v, fderiv ℝ (liftTime u F) θ v) := by
  have hd := ((hu.liftSpace_smooth hθ hf).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((hu.liftTime_smooth hθ hf).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (Stokes.pack.hasFDerivAt.comp θ hd).fderiv v

end StrictSupport
end KneserPoulsen
