module

public import KneserPoulsen.MixedPairing

/-!
# From finite circulation to equality of mixed derivatives

Use Fubini and the fundamental theorem twice. This also handles
rectangles of zero width and both orientations of each parameter.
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

theorem primitive_unique {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, (∫ r in (0:ℝ)..x, f r) = ∫ r in (0:ℝ)..x, g r) (x : ℝ) :
    f x = g x := by
  have hd {k : ℝ → ℝ} (h : Continuous k) :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have ha := hd hf
  rw [funext he] at ha
  exact ha.unique (hd hg)

theorem continuous_slice {f : ℝ → ℝ → ℝ} (h : Continuous f.uncurry) (x : ℝ) :
    Continuous (f x) := h.comp (continuous_const.prodMk continuous_id)

theorem Circulation.mixed_eq {F G H J : ℝ → ℝ → ℝ} (h : Circulation F G)
    (hf : ∀ r, Continuous (F r)) (hg : ∀ t, Continuous (fun r => G r t))
    (hh : Continuous H.uncurry) (hj : Continuous J.uncurry)
    (hr : ∀ r t, HasDerivAt (fun x => F x t) (H r t) r)
    (ht : ∀ r t, HasDerivAt (G r) (J r t) t) (x y : ℝ) : H x y = J x y := by
  apply primitive_unique (continuous_slice hh x) (continuous_slice hj x) _ y
  intro v
  apply primitive_unique
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh 0 v)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 v) _ x
  intro b
  have hi : IntegrableOn H.uncurry (uIoc 0 b ×ˢ uIoc 0 v) volume :=
    (hh.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap hi]
  calc
    _ = ∫ t in (0:ℝ)..v, F b t - F 0 t := by
      apply intervalIntegral.integral_congr
      intro t _
      have h' : Continuous (fun r => H r t) := hh.comp (continuous_id.prodMk continuous_const)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hr r t) (h'.intervalIntegrable _ _)
    _ = ∫ r in (0:ℝ)..b, G r v - G r 0 := by
      rw [intervalIntegral.integral_sub ((hf b).intervalIntegrable _ _)
        ((hf 0).intervalIntegrable _ _), intervalIntegral.integral_sub
        ((hg v).intervalIntegrable _ _) ((hg 0).intervalIntegrable _ _), h]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro r _
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht r t)
        ((continuous_slice hj r).intervalIntegrable _ _)).symm

end Ray
end KneserPoulsen
