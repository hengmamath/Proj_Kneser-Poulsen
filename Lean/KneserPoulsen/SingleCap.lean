module

public import KneserPoulsen.ShellDensity

/-!
§7.1. The lower bound from one point

The height added at the contact point is nonnegative and vanishes
there. The translated exterior-domain integrals cost at most B(s).
On the strict half-space Fatou's lemma yields the exact cap fraction.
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

open InnerProductSpace
variable {F G : Space (n+1) → ℝ}

theorem contact_nonnegative (hu : StrictSupport u) (x y : Sphere n) :
    0 ≤ hu.ambientHeight (N u x.val) y := by
  change 0 ≤ z u (timeAxis (gradient u x.val)) y.val
  rw [z_axis u (hu.norm_contact (ne_zero_of_mem_unit_sphere x))]
  exact div_nonneg (mul_nonneg (κ_pos _).le
    (sub_nonneg.mpr (hu.supports (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y))))
      (hu.r_pos (ne_zero_of_mem_unit_sphere y)).le

theorem ambient_shift (P : SmoothShifts n) (hl : P.LinearHeights) (hs : s ∈ P.admissible)
    {w : C(Sphere n, ℝ)} (hw : w ∈ P.smooth)
    (he : ∀ x, jetMatrix (P.frame x) (P.jet w x) =
      jetLength (P.jet w x).1 • (identityDirection n).1) {a : ℝ} (ha : 0 < a) :
    s + a • w ∈ P.admissible := by
  refine ⟨hl.line _ hs.1 _ hw _, fun x => ?_⟩
  rw [hl.jet_line _ hs.1 _ hw]
  exact strictJets_subset _ _ _ (strict_ambient_shift P.dimension (hs.2 x) (he x) ha)

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

theorem smooth_single_cap (hs : s ∈ (hu.model hp hg hn).admissible) (x : Sphere n) :
    capFraction n (s x) ≤ (hu.model hp hg hn).smoothCost (dVg u) s := by
  let := hu.volume_finite
  let P := hu.model hp hg hn
  let w := hu.ambientHeight (N u x.val)
  let f := fun k => s + Lift.L k • w
  let Q := fun k v => shell u P (f k) (Lift.L k) (offset x.val v k)
  have hl := hu.model_linear hp hg hn
  have hf (k) : f k ∈ P.admissible :=
    ambient_shift P hl hs (hu.ambient_mem _) (hu.coordinate_ambient _) (Lift.L_pos k)
  have hm (k) : Measurable (Q k) :=
    (shell_measurable hu P hl (hf k).1 _).comp (measurable_const.add measurable_id)
  have hc (k) : (∫⁻ v, Q k v) ≤ ENNReal.ofReal (P.smoothCost (dVg u) s) := by
    unfold Q offset
    rw [lintegral_add_left_eq_self, shell_integral hu P hl (hf k) (Lift.L_pos k)]
    apply ENNReal.ofReal_le_ofReal
    apply P.smooth_order _ (P.affine_of_linear hl) (hu.firstVariation hp hg hn) hs (hf k)
    intro y
    exact le_add_of_nonneg_right (mul_nonneg (Lift.L_pos k).le (contact_nonnegative hu x y))
  have hx := ne_zero_of_mem_unit_sphere x
  have he (a : C(Sphere n, ℝ)) : extension u a x.val / r u x.val = a x := by
    rw [extension_unit, mul_div_cancel_left₀ _ (hu.r_pos hx).ne']
  have ht := limitIntegral hu (by omega) (norm_eq_of_mem_sphere x)
    (F := extension u s) (G := extension u P.z) hs.1 P.z_smooth
    ((P.positive x).trans_eq (he _).symm)
  rw [he, he] at ht
  apply (ENNReal.ofReal_le_ofReal_iff (P.smoothCost_nonneg _ hs)).mp
  rw [← ht]
  exact fatou_subset (measurableSet_lt measurable_const
    (continuous_const.inner continuous_id).measurable) hm hc
      (fun _ hv => shell_limit hu hp hg hn hs.1 x hv)

end PointCap

theorem capFraction_continuous (hn : 0 < n) : Continuous (capFraction n) := by
  have h := capDensity_integrable hn
  have hc := intervalIntegral.continuous_primitive
    (fun a b => h.intervalIntegrable (a := a) (b := b)) 0
  have he (x : ℝ) : (∫ t in Ioi x, capDensity n t) =
      (∫ t in Ioi 0, capDensity n t) - ∫ t in (0:ℝ)..x, capDensity n t := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' h.integrableOn h.integrableOn, sub_sub_cancel]
  have hf := (continuous_const (y := ∫ t in Ioi 0, capDensity n t) |>.sub hc).div_const
    (∫ t, capDensity n t)
  exact hf.congr fun x => congrArg (· / ∫ t, capDensity n t) (he x).symm

open StrictSupport

theorem lemma_7_1 {u : Space (n+1) → ℝ} {p : Space (n+1)}
    (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
    {s : C(Sphere n, ℝ)} (hs : s ∈ closure (hu.model hp hg hn).admissible) (x : Sphere n) :
    capFraction n (s x) ≤ (hu.model hp hg hn).B (dVg u) s := by
  let := hu.volume_finite
  let P := hu.model hp hg hn
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have hu' := P.extend_tendsto (hu.model_linear hp hg hn)
    (P.cost_regular (dVg u) (hu.model_linear hp hg hn) (hu.lineVariation hp hg hn)) hf ht
  have hx : Tendsto (fun k => f k x) atTop (𝓝 (s x)) :=
    (continuous_eval_const x).continuousAt.tendsto.comp ht
  exact le_of_tendsto_of_tendsto (((capFraction_continuous (by omega : 0 < n)).tendsto _).comp hx)
    hu' (Eventually.of_forall fun k => PointCap.smooth_single_cap hu hp hg hn (hf k) x)

end KneserPoulsen
