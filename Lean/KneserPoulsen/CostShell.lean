module

public import KneserPoulsen.PolarShell

/-!
§7.1. The entire smooth cost on a translated exterior domain

We first integrate the nonnegative density against dVg and then use
polar coordinates with a radial offset. The volume element cancels
the denominator in the Euclidean representation.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat
open scoped RealInnerProductSpace

namespace PointCap

open Radial
open scoped ENNReal

open StrictSupport Hyperbolic

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)} {s : C(Sphere n, ℝ)}

def polarDensity (u : Space (n+1) → ℝ) (P : SmoothShifts n) (s : C(Sphere n, ℝ))
    (z : Sphere n × ℝ) : ℝ :=
  volumeFactor u z.1.val n * P.density (s+z.2 • P.z) z.1

def shell (u : Space (n+1) → ℝ) (P : SmoothShifts n) (s : C(Sphere n, ℝ))
    (a : ℝ) (y : Space (n+1)) : ℝ≥0∞ :=
  if a < ‖y‖ then ENNReal.ofReal (polarDensity u P s (direction y, ‖y‖-a) / ‖y‖^n) else 0

variable (hu : StrictSupport u) (P : SmoothShifts n) (hl : P.LinearHeights)

include hu hl in
theorem polarDensity_measurable (hs : s ∈ P.smooth) : Measurable (polarDensity u P s) := by
  let F := fun (t : ℝ) (x : Sphere n) => P.density (s+t • P.z) x
  have he (x) : Continuous fun t => F t x := by
    have h : (fun t => F t x) = Ray.integrand (P.data s x) := by
      funext t
      unfold F SmoothShifts.density
      rw [hl.jet_line _ hs _ P.z_smooth]
      change P.z x * jetDensity _ _ _ = jetDensity (P.frame x) (P.z x * P.γ x)
        (P.jet s x + t • P.jet P.z x)
      rw [jetDensity, jetDensity, mul_div_assoc, mul_assoc]
    rw [h]
    exact Ray.continuous_integrand _
  have hf : Measurable (Function.uncurry F) :=
    measurable_uncurry_of_continuous_of_measurable he fun t =>
      (P.z.continuous.mul (P.continuous_density _ (hl.line _ hs _ P.z_smooth t))).measurable
  exact (hu.volume_continuous.measurable.comp measurable_fst).mul (hf.comp measurable_swap)

include hu hl in
theorem shell_measurable (hs : s ∈ P.smooth) (a : ℝ) : Measurable (shell u P s a) := by
  have hf := polarDensity_measurable hu P hl hs
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id.norm)
    ((hf.comp (direction_measurable.prodMk (measurable_id.norm.sub measurable_const))).div
      (measurable_id.norm.pow_const _)).ennreal_ofReal measurable_const

include hu hl in
theorem shell_integral (hs : s ∈ P.admissible) {a : ℝ} (ha : 0 < a) :
    (∫⁻ y, shell u P s a y) = ENNReal.ofReal (P.smoothCost (dVg u) s) := by
  let := hu.volume_finite
  have hm := polarDensity_measurable hu P hl hs.1
  have hi := (P.cost_integrable (dVg u) hl.height hs.1 (hl.bound _ hs.1)).1
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => P.smoothMass (dVg u) (s+t • P.z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact P.smoothMass_nonneg _ (P.shift hs (le_of_lt ht))
  refine (exterior_integral hm ha).trans ?_
  have hf : Measurable (Function.uncurry
      (fun x t => ENNReal.ofReal (polarDensity u P s (x,t)))) := hm.ennreal_ofReal
  rw [lintegral_lintegral_swap hf.aemeasurable, SmoothShifts.smoothCost,
    ofReal_integral_eq_lintegral_ofReal hi hp]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h := P.shift hs (le_of_lt ht)
  have hd : Measurable (P.density (s + t • P.z)) :=
    (P.z.continuous.mul (P.continuous_density _ h.1)).measurable
  dsimp only [SmoothShifts.smoothMass]
  rw [ofReal_integral_eq_lintegral_ofReal (P.integrable_density (dVg u) h.1)
    (Eventually.of_forall (P.density_nonneg h)), dVg,
    lintegral_withDensity_eq_lintegral_mul _ hu.volume_continuous.measurable.ennreal_ofReal
      hd.ennreal_ofReal]
  exact lintegral_congr fun x =>
    ENNReal.ofReal_mul (hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere x) n).le

end PointCap
end KneserPoulsen
