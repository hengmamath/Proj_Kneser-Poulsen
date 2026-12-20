module

public import KneserPoulsen.ObserverAxes

/-!
The upper-support curves factor through one family of affine perturbations.
-/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}


open scoped RealInnerProductSpace
open Flat Hyperbolic

namespace Observer

variable (s a : C(Sphere n, ℝ)) (Q : C(Sphere n, Space (n+1))) (v y : Space (n+1))

theorem trial_linear (w : Space (n+1)) :
    trialHeight (obstacleHeight a Q) v s w (κ w / κ v) =
      variationMap s a Q (κ w • adjusted v + spatial n w) := by
  rw [trialHeight,map_add,map_smul,variation_adjusted,variation_spatial,obstacle_eq _ _ w,div_eq_mul_inv]
  module

theorem geodesic_parameters (hy : ‖y‖ = 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), κ (geodesic v y t) • adjusted v + spatial n (geodesic v y t) =
      Real.cosh t • dilation n + Real.sinh t • velocity v y := by
  filter_upwards [geodesic_time v hy] with t ht
  rw [ht,geodesic,map_add,map_smul,map_smul,velocity,← diagonal v]
  module

theorem trial_curve (hy : ‖y‖ = 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), trialHeight (obstacleHeight a Q) v s (geodesic v y t)
      (κ (geodesic v y t)/κ v) = s + variationMap s a Q
        ((Real.cosh t - 1) • dilation n + Real.sinh t • velocity v y) := by
  filter_upwards [geodesic_parameters v y hy] with t ht
  rw [trial_linear,ht,map_add,map_smul,map_smul,map_add,map_smul,map_smul,variation_dilation]
  module

variable {B : C(Sphere n, ℝ) → ℝ}

def cost (B : C(Sphere n, ℝ) → ℝ) (x : Parameters n) := -B (s+variationMap s a Q x)

variable (hf : ContDiffAt ℝ 2 (cost s a Q B) 0)
include hf

theorem geodesic_second (hy : ‖y‖ = 1) :
    let F := cost s a Q B
    SecondAtZero (fun t => B (trialHeight (obstacleHeight a Q) v s (geodesic v y t)
      (κ (geodesic v y t)/κ v)))
      (-(fderiv ℝ (fderiv ℝ F) 0 (velocity v y) (velocity v y) + fderiv ℝ F 0 (dilation n))) := by
  apply (SecondAtZero.cosh_sinh hf (velocity v y) (dilation n)).congr
  filter_upwards [trial_curve s a Q v y hy] with t ht
  simp only [ht,cost,neg_neg]

theorem vertical_second :
    let F := cost s a Q B
    SecondAtZero (fun t : ℝ => B (s-t • (obstacleHeight a Q v-s)))
      (-(fderiv ℝ (fderiv ℝ F) 0 (gap v) (gap v))) := by
  have he := SecondAtZero.straight hf (-(gap v))
  simp only [map_neg,neg_apply,neg_neg] at he
  apply he.congr
  exact Eventually.of_forall fun t => by
    simp only [cost,map_smul,map_neg,variation_gap,smul_neg,neg_neg,sub_eq_add_neg]

theorem vertical_first :
    HasDerivAt (fun t : ℝ => B (s-t • (obstacleHeight a Q v-s)))
      (fderiv ℝ (cost s a Q B) 0 (gap v)) 0 := by
  have h : HasDerivAt (fun t : ℝ => t • (-gap v)) (-gap v) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (-gap v)
  have hd : HasFDerivAt (cost s a Q B) (fderiv ℝ (cost s a Q B) 0) ((0:ℝ) • (-gap v)) := by
    rw [zero_smul]
    exact (hf.differentiableAt (by norm_num)).hasFDerivAt
  have he := (hd.comp_hasDerivAt (f := fun t : ℝ => t • (-gap v)) 0 h).neg
  rw [map_neg,neg_neg] at he
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp only [Function.comp_def,Pi.neg_apply,cost,map_smul,map_neg,variation_gap,smul_neg,
      neg_neg,sub_eq_add_neg])

end Observer
end KneserPoulsen
