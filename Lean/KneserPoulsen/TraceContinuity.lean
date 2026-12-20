module

public import KneserPoulsen.TraceRay

/-!
§6.4. Frame invariance and continuity for the linearization and its contraction with II.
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

open Garding
open scoped Matrix.Norms.L2Operator

variable (D' : Frame u θ) (hu : StrictSupport u) (hh : ‖θ‖ = 1)
  {F G : Space (n+1) → ℝ}

include hu hh


theorem linearization_eq (hf : SmoothOne F) (hg : SmoothOne G) :
    jetLinearization D'.frame (massConstant n * D'.second.det) (D'.jet F) (D'.jet G) =
      jetLinearization D.frame (massConstant n * D.second.det) (D.jet F) (D.jet G) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have he (a : ℝ) := D.density_eq D' hu hh (hf.add (hg.smul a))
  simp only [D'.jet_line hf hg hn hu,D.jet_line hf hg hn hu] at he
  have h₁ := jetLinearization_deriv D'.frame (massConstant n * D'.second.det) (D'.jet F)
    (D'.jet G) 0
  have h₂ := jetLinearization_deriv D.frame (massConstant n * D.second.det) (D.jet F)
    (D.jet G) 0
  rw [funext he,zero_smul,add_zero] at h₁
  rw [zero_smul,add_zero] at h₂
  exact h₁.unique h₂

theorem trace_eq (hf : SmoothOne F) :
    jetTrace D'.frame (massConstant n * D'.second.det) (D'.jet F) =
      jetTrace D.frame (massConstant n * D.second.det) (D.jet F) := by
  have he : jetLength (D'.jet F).1 = jetLength (D.jet F).1 := by
    change jetLength (D'.first F) = jetLength (D.first F)
    rw [jetLength, D'.first_norm_eq D, jetLength]
  have ho := D.transition_orthogonal D' hu hh
  have hp : (D.transition D')ᴴ * D.transition D' = 1 := mul_eq_one_comm.mp ho
  have hm (t : ℝ) : (jetMatrix D'.frame (D'.jet F)).val + t • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (D.transition D')ᴴ * ((jetMatrix D.frame (D.jet F)).val + t • 1) * D.transition D' := by
    rw [D.matrix_conjugate D' hu hh hf,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,hp]
  simp only [jetTrace,matrixForm_fderiv_I,jetPair,D'.second_det hu hh,D.second_det hu hh,
    he,hm,matrixPolynomial_conjugate _ ho]

end Frame

open scoped Matrix.Norms.L2Operator
open Garding
variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


theorem model_linearization_continuous {k : C(Sphere n, ℝ)} (hs : s ∈ heights u)
    (hk : k ∈ heights u) : Continuous ((hu.model hp hg hn).linearization s k) := by
  rw [(FrameSpace.quotient hu).continuous_iff]
  have he : (hu.model hp hg hn).linearization s k ∘ FrameSpace.x = fun a : FrameSpace u =>
      jetLinearization a.D.frame (massConstant n * a.D.second.det)
        (a.D.jet (extension u s)) (a.D.jet (extension u k)) :=
    funext fun a => a.D.linearization_eq (hu.basisAt a.x) hu (norm_eq_of_mem_sphere a.x) hs hk
  rw [he]
  exact continuous_jetLinearization (FrameSpace.continuous_frame hu)
    (continuous_const.mul (FrameSpace.continuous_second hu).matrix_det)
    (FrameSpace.continuous_jet hu hs) (FrameSpace.continuous_jet hu hk)

theorem model_trace_continuous (hs : s ∈ heights u) :
    Continuous ((hu.model hp hg hn).traceDensity s) := by
  rw [(FrameSpace.quotient hu).continuous_iff]
  have he : (hu.model hp hg hn).traceDensity s ∘ FrameSpace.x = fun a : FrameSpace u =>
      jetTrace a.D.frame (massConstant n * a.D.second.det) (a.D.jet (extension u s)) :=
    funext fun a => a.D.trace_eq (hu.basisAt a.x) hu (norm_eq_of_mem_sphere a.x) hs
  rw [he]
  have hj := FrameSpace.continuous_jet hu (F := extension u s) hs
  exact ((continuous_const.mul (FrameSpace.continuous_second hu).matrix_det).div
    (((jetLength_continuous n).comp hj.fst).pow (2*n+1))
    (fun _ => pow_ne_zero _ (jetLength_pos _).ne')).mul
    ((((smooth_matrixForm n n).continuous_fderiv (by simp)).comp
      (jetPair_continuous (FrameSpace.continuous_frame hu) hj)).clm_apply continuous_const)
end StrictSupport
end KneserPoulsen
