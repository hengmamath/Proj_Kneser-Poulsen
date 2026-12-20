module

public import KneserPoulsen.GraphCoordinates
public import KneserPoulsen.SmoothProxInverse
public import KneserPoulsen.SliceFormula

/-!
Evaluation of the actual graph polynomial at regular points of a smooth height.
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

def slope (s : C(Sphere n,ℝ)) (y : Space (n+1)) :=
  ‖G.P s y‖⁻¹ • (G.δ⁻¹ • (y - G.P s y))

def value (s : C(Sphere n,ℝ)) (y : Space (n+1)) (t : ℝ)
    (A : Space (n+1) →L[ℝ] Space (n+1)) :=
  hu.graphCore G.δ ε (G.point s y) (r u (G.point s y).val * s (G.point s y)) (G.slope s y) t A

theorem radial (s : C(Sphere n,ℝ)) (y : Space (n+1)) :
    ‖G.P s y‖ • (G.point s y).val = G.P s y := by
  by_cases h : G.P s y = 0
  · simp [h]
  rw [point,direction_val h,norm_smul_normalize]

theorem slope_smooth (hs : s ∈ G.smooth b) (y : Space (n+1)) :
    G.slope s y = ‖G.P s y‖⁻¹ • gradient (liftTwo u s) (G.P s y) := by
  have he : G.P s y + G.δ • gradient (liftTwo u s) (G.P s y) = y :=
    (G.two hs).right_inverse G.pos G.small y
  have ha := eq_sub_of_add_eq' he
  rw [slope,← ha,inv_smul_smul₀ G.pos.ne']

theorem jet_smooth (hs : s ∈ G.smooth b) (hy : y ≠ 0) (D : Frame u (G.point s y).val) :
    D.jet (extension u s) =
      D.sliceJet (r u (G.point s y).val * s (G.point s y)) (G.slope s y)
        (fderiv ℝ (gradient (liftTwo u s)) (G.P s y)) := by
  have he := Frame.liftTwo_jet hu (G.point s y) D
    (norm_pos_iff.mpr (G.nonzero (subset_closure hs) hy)) hs.1.1
  rwa [G.radial,← G.slope_smooth hs] at he

theorem value_smooth (hs : s ∈ G.smooth b) (hy : y ≠ 0)
    (ha : HasFDerivAt (G.P s) A y) (t : ℝ) :
    let M := hu.model hp hg hn
    G.value s y t A = A.det * (jetDensity (M.frame (G.point s y)) (M.γ (G.point s y))
      (relaxJet (M.jet s (G.point s y)) t) - ε) := by
  let D := hu.basisAt (G.point s y)
  have hi := (G.two hs).inverse_deriv G.pos G.small hy ha
  have hz := (G.two hs).inverse_symmetric G.pos G.small hy
  have he : Frame.inverseHessian G.δ (ContinuousLinearMap.id ℝ _ +
      G.δ • fderiv ℝ (gradient (liftTwo u s)) (G.P s y)) =
        fderiv ℝ (gradient (liftTwo u s)) (G.P s y) := by
    rw [Frame.inverseHessian,add_sub_cancel_left, inv_smul_smul₀ G.pos.ne']
  rw [value,hu.graphCore_frame _ D,
    D.graphValue_eq _ hu (norm_eq_of_mem_sphere _) G.pos _ _ _ _ hi hz]
  change A.det * (jetDensity _ _ (relaxJet (D.sliceJet _ _
    (Frame.inverseHessian G.δ (ContinuousLinearMap.id ℝ _ +
      G.δ • fderiv ℝ (gradient (liftTwo u s)) (G.P s y)))) t) - ε) = _
  rw [he,← G.jet_smooth hs hy]
  rfl

end GraphFamily
end StrictSupport
end KneserPoulsen
