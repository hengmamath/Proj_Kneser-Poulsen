module

public import KneserPoulsen.LiftGeometry
public import KneserPoulsen.SupportVariation

/-!
§10. Reduction to the analysis of a single fixed support geometry

All limiting arguments and all hypotheses on the data a,Q in this
reduction are verified. The analytic extension and observer variation
statements for a fixed geometry remain explicit hypotheses.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

/-- Fixed-geometry results needed from §§5–9. The choice of support, interior
point or density bounds need not be uniform across different geometries. -/
def FixedGeometryInputs (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (u : Space (n+1) → ℝ) (hu : StrictSupport u)
    (p : Space (n+1)) (hp : ‖p‖ < 1) (hg : Separated u p),
    let M := hu.model hp hg hn
    ∃ P : HeightTheory n, M.admissible ⊆ P.A ∧
      (∀ s ∈ M.admissible, P.B s = M.smoothCost (dVg u) s) ∧
      ∀ (α β δ : ℝ), IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α →
        α < β → β < 1 → 0 ≤ δ → ∀ (a : C(Sphere n, ℝ)) (Q : C(Sphere n, Space (n+1))),
          hu.ObserverGeometry p a Q β δ → P.ObserverInputs a Q α β δ

theorem analyticInputs_of_fixedGeometry (hn : 2 ≤ n) (h : FixedGeometryInputs n) :
    AnalyticInputs n := by
  intro f hf hl u hu hgap
  obtain ⟨p,hp,hg⟩ := SupportGap.eventually_separated hu hgap
  obtain ⟨α,ha⟩ := largest_root hn
  obtain ⟨β,hab,hb⟩ := exists_between (largest_root_bounds hn ha).2
  refine ⟨_,_,hu.localCost hn hp hg,α,β,hab,hb,?_⟩
  filter_upwards [hg,hu.raised_admissible hn hp,hu.observer_geometry hn hp hb hf hl]
    with k hk had hgeom
  obtain ⟨P,hA,hB,ho⟩ := h hn _ (hu.strict_shrunk k) p hp hk
  have hs := had hk
  rw [← hu.height_eq] at hs
  refine ⟨P,hA hs,(hB _ hs).trans ?_,ho α β _ ha hab hb (Lift.δ_pos k).le _ _ (hgeom hk)⟩
  rw [hu.height_eq,hu.raised_cost_eq hp hn k hk]

theorem both_of_fixedGeometry (h : ∀ n : ℕ, 2 ≤ n → FixedGeometryInputs n) :
    TheoremA ∧ TheoremB :=
  both_of_analyticInputs fun n hn => analyticInputs_of_fixedGeometry hn (h n hn)

end KneserPoulsen
