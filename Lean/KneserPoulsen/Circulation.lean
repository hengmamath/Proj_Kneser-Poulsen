module

public import KneserPoulsen.ShiftImplementation

/-!
# From zero circulation to the improper first variation

On a finite rectangle the two mixed derivatives give the same double
integral. Letting the upper edge escape to infinity before differentiating
removes the need to differentiate an improper integral.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

namespace Ray

variable {F G H : ℝ → ℝ → ℝ}

/-- F is the coefficient of dt and G is the coefficient of dr. -/
def Circulation (F G : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b u v : ℝ, (∫ t in u..v, F b t) - (∫ t in u..v, F a t) =
    (∫ r in a..b, G r v) - (∫ r in a..b, G r u)

theorem circulation_of_mixed (hf : ∀ r, Continuous (F r))
    (hg : ∀ t, Continuous (fun r => G r t)) (hc : Continuous H.uncurry)
    (hr : ∀ r t, HasDerivAt (fun x => F x t) (H r t) r)
    (ht : ∀ r t, HasDerivAt (G r) (H r t) t) : Circulation F G := by
  intro a b u v
  have hi : IntegrableOn H.uncurry (uIoc a b ×ˢ uIoc u v) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_sub ((hf b).intervalIntegrable _ _)
    ((hf a).intervalIntegrable _ _), ← intervalIntegral.integral_sub
    ((hg v).intervalIntegrable _ _) ((hg u).intervalIntegrable _ _)]
  calc
    _ = ∫ t in u..v, ∫ r in a..b, H r t := by
      apply intervalIntegral.integral_congr
      intro t _
      have h : Continuous (fun r => H r t) := hc.comp (continuous_id.prodMk continuous_const)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hr r t) (h.intervalIntegrable _ _)).symm
    _ = ∫ r in a..b, ∫ t in u..v, H r t := (intervalIntegral_intervalIntegral_swap hi).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro r _
      have h : Continuous (H r) := hc.comp (continuous_const.prodMk continuous_id)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => ht r t) (h.intervalIntegrable _ _)

theorem Circulation.ray_diff (h : Circulation F G)
    (hi : ∀ r, IntegrableOn (F r) (Ioi 0) volume)
    (hlim : ∀ a b, Tendsto (fun T => ∫ r in a..b, G r T) atTop (𝓝 0)) (a b : ℝ) :
    (∫ t in Ioi (0 : ℝ), F b t) - (∫ t in Ioi (0 : ℝ), F a t) =
      0 - ∫ r in a..b, G r 0 := by
  have hF (r : ℝ) := intervalIntegral_tendsto_integral_Ioi 0 (hi r)
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  exact tendsto_nhds_unique_of_eventuallyEq ((hF b).sub (hF a))
    ((hlim a b).sub tendsto_const_nhds) (Eventually.of_forall (h a b 0))

theorem Circulation.ray_deriv (h : Circulation F G)
    (hi : ∀ r, IntegrableOn (F r) (Ioi 0) volume)
    (hlim : ∀ a b, Tendsto (fun T => ∫ r in a..b, G r T) atTop (𝓝 0))
    (hg : Continuous (fun r => G r 0)) (x : ℝ) :
    HasDerivAt (fun r => ∫ t in Ioi (0 : ℝ), F r t) (-(G x 0)) x := by
  have he : (fun r => ∫ t in Ioi (0 : ℝ), F r t) =
      (fun r => (∫ t in Ioi (0 : ℝ), F 0 t) - ∫ y in (0 : ℝ)..r, G y 0) := by
    funext r
    have hd := h.ray_diff hi hlim 0 r
    linarith
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_sub _

end Ray
end KneserPoulsen
