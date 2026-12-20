module

public import KneserPoulsen.RelaxedControl

/-!
Control perturbation for arbitrary bounded first jets. The estimates apply to uniform limits of smooth heights.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}


theorem stable_jets (hf : P.RegularFrames) (hε : 0 ≤ ε) (ht : t < d) (R : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : Sphere n) (u : HeightJet n), ‖u.1‖ ≤ R →
      relaxJet u t ∈ admissibleJets (P.frame x) (P.γ x) ε →
      ∀ a δ : ℝ, |a-1| < ρ → 0 ≤ δ → |δ-ε| < ρ → ∀ v : HeightJet n, ‖v‖ < ρ →
        relaxJet (a • u + v) d ∈ admissibleJets (P.frame x) (P.γ x) δ := by
  obtain ⟨K,hK,hu,hm⟩ := hf
  obtain ⟨ρ,hρ,hh⟩ := Metric.eventually_nhds_iff.mp
    (control_stability P.dimension hK hu hε ht R)
  refine ⟨ρ,hρ,?_⟩
  intro x u hR ha a δ h₁ hδ h₂ v hv
  have h := hh (y := (a,δ,v)) (by
    simp only [Prod.dist_eq,Real.dist_eq,dist_zero_right,max_lt_iff]
    exact ⟨h₁,h₂,hv⟩)
  have hi := (hu _ (hm x)).1
  refine (relaxJet_control P.dimension hi (P.factor x) hδ).mpr ?_
  intro C hC
  have he := h.2 _ (hm x) _ hR C hC
  rw [max_eq_left hδ] at he
  have hh' := (relaxJet_control P.dimension hi (P.factor x) hε).mp ha C hC
  rw [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,map_add,map_smul,smul_eq_mul]
  exact he.le.trans (add_le_add_left (mul_le_mul_of_nonneg_left hh' h.1.le) _)

theorem stable_smooth (hf : P.RegularFrames) (hl : P.LinearHeights) (hb : P.FirstBound)
    (hε : 0 ≤ ε) (ht : t < d) (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a δ : ℝ, |a-1| < ρ → 0 ≤ δ → |δ-ε| < ρ →
      ∀ w ∈ P.smooth, (∀ x, ‖P.jet w x‖ < ρ) →
        ∀ s ∈ P.relaxedSmooth ε t, ‖s‖ ≤ M → a • s + w ∈ P.relaxedSmooth δ d := by
  obtain ⟨R,_,hR⟩ := P.relaxed_first hf hb hε t M
  obtain ⟨ρ,hρ,he⟩ := P.stable_jets hf hε ht R
  refine ⟨ρ,hρ,?_⟩
  intro a δ ha hδ hδε w hw hw' s hs hM
  have h := P.smul_smooth hl hs.1 a
  refine ⟨P.add_smooth hl h hw,fun x => ?_⟩
  rw [P.add_jet hl h hw,P.smul_jet hl hs.1]
  exact he _ _ (hR _ hs hM x) (hs.2 x) a δ ha hδ hδε _ (hw' x)

theorem stable_class (hf : P.RegularFrames) (hl : P.LinearHeights) (hb : P.FirstBound)
    (hε : 0 ≤ ε) (ht : t < d) (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a δ : ℝ, |a-1| < ρ → 0 ≤ δ → |δ-ε| < ρ →
      ∀ w ∈ P.smooth, (∀ x, ‖P.jet w x‖ < ρ) →
        ∀ s ∈ P.relaxedClass ε t, ‖s‖ ≤ M → a • s + w ∈ P.relaxedClass δ d := by
  obtain ⟨ρ,hρ,he⟩ := P.stable_smooth hf hl hb hε ht (M+1)
  refine ⟨ρ,hρ,?_⟩
  intro a δ ha hδ hδε w hw hw' s hs hM
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  refine mem_closure_of_tendsto ((ht.const_smul a).add_const w) ?_
  filter_upwards [ht.norm.eventually_lt_const (hM.trans_lt (lt_add_one _))] with i hi
  exact he a δ ha hδ hδε w hw hw' _ (hf i) hi.le

theorem jet_norm_bound (hl : P.LinearHeights) (hw : w ∈ P.smooth) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, ‖P.jet w x‖ ≤ K := by
  obtain ⟨K,hK⟩ := hl.bound _ hw
  refine ⟨|K|+1,by positivity,fun x => ?_⟩
  have h := (norm_fst_le (P.data w x).2.2).trans
    ((norm_snd_le (P.data w x).2).trans ((norm_snd_le _).trans (hK x)))
  exact h.trans ((le_abs_self _).trans (lt_add_one _).le)

end SmoothShifts
end KneserPoulsen
