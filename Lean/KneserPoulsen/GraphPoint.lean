module

public import KneserPoulsen.LowerQuadratic
public import KneserPoulsen.LocalRaise
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# §6.2. From a positive graph density to contact

The regularized matrix is chosen *after* the upper endpoint of the
shift interval. A positive value at the lower endpoint of the limiting
polynomial therefore keeps the perturbed path in one positive component.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen

theorem same_component_of_positive_path {F : ℝ × ℝ → ℝ} {t a : ℝ}
    (hc : Continuous F) (hta : t ≤ a) (hpos : 0 < F (0, t))
    (hm : ∀ r ∈ Icc t a, F (0, t) ≤ F (0, r)) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, t ∈ connectedComponentIn {r | 0 < F (σ, r)} a := by
  have he : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ r ∈ Icc t a, 0 < F (σ, r) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    exact (hc.tendsto (0, r)).eventually (lt_mem_nhds (hpos.trans_le (hm r hr)))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with σ hσ
  exact isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr hta)
    (fun r hr => hσ r hr) (left_mem_Icc.mpr hta)

variable {X : Type} [MetricSpace X] {h v : C(X, ℝ)} {A : Set C(X, ℝ)} {x : X} {t D : ℝ}

/-- Local analytic data at one graph point of positive cutoff. The
function F represents the graph polynomial after adding σ I to DP and
shifting the Hessian by r g. The last field encodes the admissible-branch
criterion and local preservation of the height class under maxima. -/
structure GraphPoint (A : Set C(X, ℝ)) (h : C(X, ℝ)) (x : X) (t D : ℝ) where
  dimension : ℕ
  chart : ProxChart h (EuclideanSpace ℝ (Fin dimension))
  y : EuclideanSpace ℝ (Fin dimension)
  at_point : chart.point y = x
  interior : chart.region ∈ 𝓝 x
  coords : ∀ᶠ z in 𝓝 x, ContinuousAt chart.coord z
  differentiable : DifferentiableAt ℝ chart.P y
  F : ℝ × ℝ → ℝ
  continuous : Continuous F
  value : F (0, t) = D
  nonneg : 0 ≤ D
  a : ℝ
  large : t ≤ a
  sign : ∀ r ∈ Icc t a, F (0, t) ≤ F (0, r)
  patch : ∀ σ : ℝ, 0 < σ → t ∈ connectedComponentIn {r | 0 < F (σ, r)} a →
    ∀ R : EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension),
      (∀ ξ, fderiv ℝ chart.P y (R ξ) + σ • R ξ = ξ) →
      AllowsPatch A h x (chart.quadratic y R)

namespace GraphPoint

variable (G : GraphPoint A h x t D)

include G in
theorem contact (hm : IsGreatest (A ∩ Iic v) h) (hp : 0 < D) : h x = v x := by
  obtain ⟨σ, hσ, ha⟩ := ((show ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin).and
    (same_component_of_positive_path G.continuous G.large (hp.trans_eq G.value.symm) G.sign)).exists
  have hi : G.chart.region ∈ 𝓝 (G.chart.point G.y) := by
    rw [G.at_point]
    exact G.interior
  have hc : ContinuousAt G.chart.coord (G.chart.point G.y) := by
    rw [G.at_point]
    exact G.coords.self_of_nhds
  obtain ⟨R, hR, he, hle⟩ := G.chart.exists_lower_quadratic G.differentiable.hasFDerivAt hσ hc hi
  rw [G.at_point] at he hle
  apply contact_of_lower_test hm he _ hle (G.patch σ hσ ha R hR)
  filter_upwards [G.coords] with z hz
  have hd := hz.sub (continuousAt_const (y := G.chart.P G.y))
  exact continuousAt_const.add (((hd.inner continuousAt_const).add
    (((hd.inner (R.continuous.continuousAt.comp hd)).sub
      (hd.norm.pow 2)).div_const 2)).div_const _)

include G in
theorem zero_of_free (hm : IsGreatest (A ∩ Iic v) h) (hne : h x ≠ v x) : D = 0 :=
  le_antisymm (le_of_not_gt (fun hp => hne (G.contact hm hp))) G.nonneg

end GraphPoint
end KneserPoulsen
