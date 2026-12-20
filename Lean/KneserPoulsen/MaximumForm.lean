module

public import KneserPoulsen.FixedGeometry

/-!
§8.2. Testing a smooth height by a constant

A local maximum of the homogeneous difference gives an ordinary
Euclidean second-derivative test and kills the lift time component.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {p θ y : E}

variable {F : E → ℝ} (hf : SmoothOne F) (hθ : θ ≠ 0)
include hf hθ

theorem second_on_line (v : E) :
    SecondAtZero (fun t : ℝ => F (θ + t • v)) ⟪fderiv ℝ (gradient F) θ v,v⟫ := by
  refine ⟨fun t => ⟪gradient F (θ+t • v),v⟫, ?_, ?_⟩
  · have h (t : ℝ) : HasDerivAt (fun s : ℝ => θ + s • v) v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add θ)
    have ht := (h 0).continuousAt.tendsto
    rw [zero_smul, add_zero] at ht
    filter_upwards [ht.eventually (eventually_ne_nhds hθ)] with t hy
    rw [inner_gradient_left]
    exact (hf.diff hy).hasFDerivAt.comp_hasDerivAt t (h t)
  · have h := (Stokes.directional (hf.diff_gradient hθ) v).inner ℝ (hasDerivAt_const (0:ℝ) v)
    simpa only [inner_zero_right, zero_add] using h

theorem W_at_maximum (hu : StrictSupport u) (hm : IsLocalMax F θ) (v : E) :
    W u F θ v v ≤ 0 := by
  have ht : Tendsto (fun t : ℝ => θ + t • v) (𝓝 0) (𝓝 θ) := by
    simpa using! (continuous_const.add (continuous_id.smul (continuous_const (y := v))) :
      Continuous (fun t : ℝ => θ + t • v)).continuousAt (x := 0) |>.tendsto
  have he : IsLocalMin (fun t : ℝ => (0:ℝ) - F (θ + t • v)) 0 := by
    filter_upwards [ht.eventually hm] with t h
    simpa only [zero_smul, add_zero] using sub_le_sub (le_refl (0:ℝ)) h
  have hs := ((SecondAtZero.const 0).sub (second_on_line hf hθ v)).nonneg he
  have hg : gradient F θ = 0 := by
    apply (toDual ℝ E).injective
    rw [toDual_gradient, hm.fderiv_eq_zero, map_zero]
  rw [hu.W_formula hθ hf, liftTime, hg, inner_zero_right, zero_div, zero_mul, add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hu.r_pos hθ).le

end StrictSupport
end KneserPoulsen
