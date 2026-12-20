module

public import KneserPoulsen.CostDecay

/-!
§10.4. Formula (cost) for the actual raised heights

Both integrands are constructed from the support. The interior point
is common to all sufficiently large indices.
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

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : RegularSupport u)

theorem decay (hn : 0 < n) (p : Space (n+1)) : hu.densityDecay p := by
  obtain ⟨C,hC,h⟩ := hu.cost_decay hn p
    (s := fun k => (hu.strict_shrunk k).ambientHeight 0)
    (fun k => (hu.strict_shrunk k).ambient_mem 0) (modified_Z u)
    (by simp_rw [StrictSupport.extension_origin]; exact hu.modified_Z_jet)
  obtain ⟨D,_,h'⟩ := hu.cost_decay hn p (s := fun k => (hu.strict_shrunk k).raised k)
    (fun k => (hu.strict_shrunk k).raised_mem k) (modified_a u)
    (by simp_rw [StrictSupport.extension_raised]; exact hu.modified_raised_jet)
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  filter_upwards [eventually_modified.mp h, eventually_modified.mp h'] with k hk hk'
  intro x hx
  have h₁ := hk x hx
  have h₂ := hk' x hx
  rw [shrunk_r u k (norm_eq_of_mem_sphere x)] at h₁ h₂
  have hr := Lift.r_pos k (hu.abs_unit x)
  have hz := (Lift.L_pos k).trans_le hx
  have ha := hz.trans_le (Lift.Z_le_a _ _)
  exact ⟨h₁.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
    h₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem localCost (hn : 2 ≤ n) (hp : ‖p‖ < 1) (hg : ∀ᶠ k in atTop, Separated (shrunk u k) p) :
    Lift.LocalCost (fun x : Sphere n => u x.val) (hu.oldDensity p) (hu.raisedDensity p) :=
  hu.localCost_of_decay hp hg hn (hu.decay (by omega) p)

theorem cost_tendsto (hn : 2 ≤ n) (hgap : SupportGap n u)
    (hp : ‖p‖ < 1) (hg : ∀ᶠ k in atTop, Separated (shrunk u k) p) :
    Tendsto (Lift.cost (hu.raisedDensity p)) atTop
      (𝓝 ((area n).real {x : Sphere n | u x.val < 1} / (area n).real univ)) :=
  (hu.localCost hn hp hg).tendsto_cost (by omega) hgap.lower
    (fun x => (_root_.abs_le.mp (hu.abs_unit x)).2)
    (isOpen_lt (hu.lipschitz.continuous.comp continuous_subtypeVal) continuous_const).measurableSet

theorem lift_cost (hn : 2 ≤ n) (hgap : SupportGap n u) :
    ∃ p : Space (n+1), ∃ hp : ‖p‖ < 1,
      (∀ᶠ k in atTop, ∃ hg : Separated (shrunk u k) p,
        let P := (hu.strict_shrunk k).model hp hg hn
        (hu.strict_shrunk k).raised k ∈ P.admissible ∧
        Lift.cost (hu.raisedDensity p) k =
          P.smoothCost (dVg (shrunk u k)) ((hu.strict_shrunk k).raised k)) ∧
      Tendsto (Lift.cost (hu.raisedDensity p)) atTop
        (𝓝 ((area n).real {x : Sphere n | u x.val < 1} / (area n).real univ)) := by
  obtain ⟨p,hp,hg⟩ := SupportGap.eventually_separated hu hgap
  refine ⟨p,hp,?_,hu.cost_tendsto hn hgap hp hg⟩
  filter_upwards [hg,hu.raised_admissible hn hp] with k hk ha
  exact ⟨hk,ha hk,hu.raised_cost_eq hp hn k hk⟩

end RegularSupport
end KneserPoulsen
