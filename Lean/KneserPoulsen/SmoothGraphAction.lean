module

public import KneserPoulsen.GraphSign

/-!
Integration of the zero-shift graph density for smooth heights, by a Lipschitz change of variables.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

variable {A B : Space (n+1) →L[ℝ] Space (n+1)}
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

open Annulus WeakJacobian
open scoped NNReal ENNReal

def homeomorph (hs : s ∈ G.smooth b) : Space (n+1) ≃ₜ Space (n+1) where
  toFun := G.P s
  invFun := TwoBound.forward (liftTwo u s) G.δ
  left_inv := (G.two hs).right_inverse G.pos G.small
  right_inv := (G.two hs).left_inverse G.pos G.small
  continuous_toFun := (G.lipschitz (subset_closure hs)).continuous
  continuous_invFun := (G.two hs).forward_continuous _

theorem substitution (hs : s ∈ G.smooth b) (F : Space (n+1) → ℝ) :
    (∫ y, F (G.P s y) * |(fderiv ℝ (G.P s) y).det|) = ∫ x, F x := by
  let H := G.homeomorph hs
  have hH : LipschitzWith 2 H := G.lipschitz (subset_closure hs)
  have he := WeakJacobian.change volume H hH (fun x => F (H x))
  simp only [Homeomorph.apply_symm_apply] at he
  exact he

theorem smooth_action (hs : s ∈ G.smooth b) (k : C(Sphere n,ℝ)) :
    (∫ y, k (G.point s y) * G.density 0 s y ∂base n) =
      ∫ z, k z * (hu.density s z - ε) ∂dVg u := by
  let F := fun z : Sphere n => volumeFactor u z.val n * (k z * (hu.density s z - ε))
  let L := fun x : Space (n+1) => weight n ‖x‖ * F (direction x)
  have hf : Measurable F :=
    (hu.volume_continuous.mul (k.continuous.mul
      ((hu.density_continuous hs.1.1).sub continuous_const))).measurable
  have he : (∫ x, L x) = ∫ z, k z * (hu.density s z - ε) ∂dVg u := by
    rw [Stokes.RoundChart.integral_volume hu]
    exact Annulus.integral F hf
  rw [← he,← G.substitution hs, base,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have hd : ∀ᵐ y ∂(volume : Measure (Space (n+1))), DifferentiableAt ℝ (G.P s) y :=
      (G.lipschitz (subset_closure hs)).ae_differentiableAt
    apply integral_congr_ae
    have hz : ∀ᵐ y ∂(volume : Measure (Space (n+1))), y ≠ 0 := by simp [ae_iff]
    filter_upwards [hd,hz] with y hy hnz
    rw [density,integrand,G.value_smooth hs hnz hy.hasFDerivAt,relaxJet_zero,
      abs_of_pos ((G.two hs).jacobian_pos G.pos G.small hnz hy.hasFDerivAt)]
    change k (G.point s y) * (G.factor s y * ((fderiv ℝ (G.P s) y).det *
      (hu.density s (G.point s y) - ε))) = weight n ‖G.P s y‖ * F (G.point s y) * _
    unfold factor F
    ring
  intro y hy
  have hz : G.density 0 s y = 0 := by
    by_contra h
    exact hy (G.density_support (subset_closure hs) 0 (Function.mem_support.mpr h))
  rw [hz,mul_zero]

end GraphFamily
end StrictSupport
end KneserPoulsen
