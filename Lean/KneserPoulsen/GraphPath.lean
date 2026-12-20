module

public import KneserPoulsen.GraphContact
public import KneserPoulsen.GraphComparison
public import KneserPoulsen.WeightedDensity

/-!
§6.3. A single bounded family and one parameter measure suffice along the obstacle path.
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

open Annulus WeakJacobian
open scoped NNReal ENNReal

variable {v : C(Sphere n,ℝ)} {P : RelaxedPath k v}

def Covers (P : RelaxedPath k v) : Prop :=
  ∀ q ∈ P.domain, q.1 ∈ Icc 0 b ∧ q.2 ∈ G.domain q.1

theorem covers (ha : 0 ≤ P.a) (hb : P.b ≤ b)
    (hc : P.A = (hu.model hp hg hn).relaxedClass ε) (hM : ‖k‖ + ‖v‖ < G.M) : G.Covers P := by
  intro q hq
  refine ⟨⟨ha.trans hq.1.1,hq.1.2.trans hb⟩,G.mem (hc ▸ hq.2.1) (lt_of_le_of_lt ?_ hM)⟩
  refine (q.2.norm_le (by positivity)).mpr fun x => ?_
  have hk := k.norm_coe_le_norm x
  have hv := v.norm_coe_le_norm x
  rw [Real.norm_eq_abs] at hk hv ⊢
  have h₁ : k x ≤ q.2 x := hq.2.2.1 x
  have h₂ : q.2 x ≤ v x := hq.2.2.2 x
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hk).1,norm_nonneg v],
    by linarith [(abs_le.mp hv).2,norm_nonneg k]⟩

variable (hc : G.Covers P)

include hc in
theorem covers_top : MapsTo Prod.snd P.domain (G.domain b) :=
  fun q hq => G.monotone (hc q hq).1.2 (hc q hq).2

theorem measurable_point (hs : s ∈ G.domain b) : Measurable (G.point s) :=
  direction_measurable.comp (G.lipschitz hs).continuous.measurable

def contacts (hc : G.Covers P) : ContactMap P (Space (n+1)) where
  point := G.point
  measurable := fun _ hq => G.measurable_point (G.covers_top hc hq)
  continuous_point := fun y =>
    (G.continuous_point y).comp continuous_snd.continuousOn (G.covers_top hc)
  fixed_at_contact := by
    intro q r hq hr hle y he
    have he' := le_antisymm ((hr.2.2.2 _).trans_eq he.symm) (hle _)
    exact congrArg direction (G.fixed (G.covers_top hc hq) (G.covers_top hc hr) hle he'.symm)

def graph (q : ℝ × C(Sphere n,ℝ)) : Measure (Space (n+1)) :=
  weightedDensity (base n) (G.density q.1 q.2)

include hc in
theorem graph_finite (q) (hq : q ∈ P.domain) : IsFiniteMeasure (G.graph q) :=
  weightedDensity.finite (G.integrable_density (G.covers_top hc hq) _)

def pathDensity (hc : G.Covers P) : GraphDensity (G.contacts hc) G.graph where
  m := base n
  finite := inferInstance
  cutoff := fun _ _ => 1
  continuous := fun _ => continuous_const
  small := fun _ _ => by simp
  measurable := fun _ _ => aestronglyMeasurable_const
  density := fun q => G.density q.1 q.2
  bound := (G.uniform_density_bound (Icc 0 b) isCompact_Icc).choose
  measurable_density := fun _ hq => G.measurable_density (G.covers_top hc hq) _
  bounded := fun q hq => (G.uniform_density_bound (Icc 0 b) isCompact_Icc).choose_spec
    _ (hc q hq).1 _ (G.covers_top hc hq)
  weak := fun _ hψ => G.weak_density continuous_snd.continuousOn (G.covers_top hc)
    continuous_fst.continuousOn hψ
  represents := fun q hq _ hU =>
    weightedDensity.real (G.measurable_density (G.covers_top hc hq) _).aemeasurable
      (G.nonnegative (hc q hq).1.2 (hc q hq).2) hU

end GraphFamily
end StrictSupport
end KneserPoulsen
