module

public import KneserPoulsen.DifferenceSmoothing
public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Analysis.Convex.Continuous

/-!
Convex constraints on the value and the gradient follow by affine separation.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

namespace LinearTest

variable (L : LinearTest E n) {a t d : ℝ} {q : E} {Z : E →L[ℝ] E}

open Metric MeasureTheory

variable [FiniteDimensional ℝ E] {K R η : ℝ}

variable [MeasurableSpace E] [BorelSpace E] (φ : RadialKernel E η)

omit [MeasurableSpace E] [BorelSpace E] in
theorem affine_lower {F : ℝ × E → ℝ} (hF : ConvexOn ℝ univ F)
    {a : ℝ} {q : E} (hd : d < F (a,q)) :
    ∃ (c : ℝ) (w : E) (b : ℝ), (∀ t z, c * t + ⟪z,w⟫ + b ≤ F (t,z)) ∧
      c * a + ⟪q,w⟫ + b = d := by
  have hc : ContinuousOn F univ := by simpa using hF.continuousOn_interior
  obtain ⟨l,b,h₁,h₂⟩ := hF.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ _)
    hd isClosed_univ hc.lowerSemicontinuousOn
  let w := (toDual ℝ E).symm (l.comp (ContinuousLinearMap.inr ℝ ℝ E))
  have he (t : ℝ) (z : E) : l (1,0) * t + ⟪z,w⟫ = l (t,z) := by
    rw [real_inner_comm w z,show ⟪w,z⟫ = l (0,z) from toDual_symm_apply,mul_comm,
      ← smul_eq_mul,← map_smul,← map_add]
    simp
  refine ⟨l (1,0),w,b,fun t z => ?_,?_⟩
  · rw [he]
    exact h₁ ⟨(t,z),trivial⟩
  rw [he]
  exact h₂

theorem smoothing_convex (hc : Continuous H) (h : LowerBound H K)
    {F : ℝ × E → ℝ} (hF : ConvexOn ℝ univ F) (v : Fin n → E)
    (hp : ∀ᵐ z ∂(volume : Measure E), dist z x < η →
      ∃ (q : E) (Z : E →L[ℝ] E), LowerTests H z q Z ∧
        F (H z,q) ≤ ∑ i, ⟪Z (v i),v i⟫) :
    F (smooth φ H x,gradient (smooth φ H) x) ≤
      ∑ i, ⟪fderiv ℝ (gradient (smooth φ H)) x (v i),v i⟫ := by
  by_contra! hlt
  obtain ⟨d,hd,hd'⟩ := exists_between hlt
  obtain ⟨c,w,b,h₁,h₂⟩ := affine_lower hF hd'
  let L : LinearTest E n := ⟨v,-w,-c⟩
  have he : b ≤ L.value (smooth φ H x) (gradient (smooth φ H) x)
      (fderiv ℝ (gradient (smooth φ H)) x) := by
    refine L.smoothing φ hc h ?_
    filter_upwards [hp] with z hz hx
    obtain ⟨q,Z,hq,hZ⟩ := hz hx
    refine ⟨q,Z,hq,?_⟩
    simp only [L,value,inner_neg_right]
    linarith [h₁ (H z) q]
  simp only [L,value,inner_neg_right] at he
  linarith

end LinearTest
end Radial
end KneserPoulsen
