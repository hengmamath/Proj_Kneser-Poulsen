module

public import KneserPoulsen.ObserverTrial

/-!
General nearby trial heights belong to the same affine family used for the Hessian.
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

def displacement (v : Space (n+1)) (z : Space (n+1) × ℝ) : Parameters n :=
  (z.2-1,κ z.1-z.2*κ v,z.1-z.2 • v)

theorem displacement_limit : Tendsto (displacement v) (𝓝 (v,(1:ℝ))) (𝓝 0) := by
  have hc : Continuous (displacement v) := by
    unfold displacement
    exact (continuous_snd.sub continuous_const).prodMk
      (((continuous_κ.comp continuous_fst).sub (continuous_snd.mul continuous_const)).prodMk
        (continuous_fst.sub (continuous_snd.smul continuous_const)))
  have h₀ : displacement v (v,1) = 0 := by
    simp [displacement]
  exact h₀ ▸ hc.tendsto (v,1)

theorem trial_displacement (z : Space (n+1) × ℝ) :
    trialHeight (obstacleHeight a Q) v s z.1 z.2 =
      s + variationMap s a Q (displacement v z) := by
  rw [trialHeight,obstacle_eq,obstacle_eq]
  change _ = s + ((z.2-1) • s + ((κ z.1-z.2*κ v) • a + component Q (z.1-z.2 • v)))
  rw [map_sub,map_smul]
  module

end Observer
end KneserPoulsen
