module

public import KneserPoulsen.RegularBranch
public import KneserPoulsen.QuadraticTest

/-!
Ambient quadratic lower tests from the regularized inverse derivative.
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

def test (s : C(Sphere n,ℝ)) (y : Space (n+1)) (B : Space (n+1) →L[ℝ] Space (n+1)) :=
  quadraticTest (G.P s y) (liftTwo u s (G.P s y)) (G.δ⁻¹ • (y - G.P s y))
    (Frame.inverseHessian G.δ B)

theorem test_smooth (s : C(Sphere n,ℝ)) (y : Space (n+1))
    (B : Space (n+1) →L[ℝ] Space (n+1)) : ContDiff ℝ ∞ (G.test s y B) :=
  quadraticTest_smooth _ _ _ _

theorem test_at (s : C(Sphere n,ℝ)) (y : Space (n+1)) (B : Space (n+1) →L[ℝ] Space (n+1)) :
    G.test s y B (G.P s y) = liftTwo u s (G.P s y) := quadraticTest_at _ _ _ _

theorem test_gradient (hB : ∀ v w, ⟪B v,w⟫ = ⟪B w,v⟫) :
    gradient (G.test s y B) (G.P s y) = G.δ⁻¹ • (y-G.P s y) := by
  rw [test,gradient_quadraticTest (G.inverse_hessian_symmetric hB),sub_self,map_zero,add_zero]

theorem test_hessian (hB : ∀ v w, ⟪B v,w⟫ = ⟪B w,v⟫) (z : Space (n+1)) :
    fderiv ℝ (gradient (G.test s y B)) z = Frame.inverseHessian G.δ B :=
  hessian_quadraticTest (G.inverse_hessian_symmetric hB) _ _ _ _

theorem test_eq (hs : s ∈ G.domain b) :
    G.test s y B = (G.proximal hs).chart.quadratic y B := by
  funext z
  let x := G.P s y
  change liftTwo u s x + ⟪G.δ⁻¹ • (y-x),z-x⟫ +
    ⟪Frame.inverseHessian G.δ B (z-x),z-x⟫ / 2 = liftTwo u s x +
      (⟪z-x,y-x⟫ + (⟪z-x,B (z-x)⟫ - ‖z-x‖^2)/2)/G.δ
  rw [Frame.inverseHessian,smul_apply,sub_apply,ContinuousLinearMap.id_apply,
    real_inner_smul_left,real_inner_smul_left,inner_sub_left (B (z-x)),real_inner_self_eq_norm_sq,
    real_inner_comm (z-x) (y-x), real_inner_comm (z-x) (B (z-x))]
  ring

theorem test_below (hs : s ∈ G.domain b) (ha : HasFDerivAt (G.P s) A y)
    {σ : ℝ} (hσ : 0 < σ) (hi : ∀ v, A (B v) + σ • B v = v) :
    ∀ᶠ z in 𝓝 (G.P s y), G.test s y B z ≤ liftTwo u s z := by
  rw [G.test_eq hs]
  exact (G.proximal hs).chart.quadratic_below ha hσ hi continuousAt_id univ_mem

end GraphFamily
end StrictSupport
end KneserPoulsen
