module

public import KneserPoulsen.PositiveArc
import Mathlib.Tactic.Linarith

/-!
# §8.3. A positive plane would cross the boundary at lower cost

A polynomial arc from e₀ to -e₀ replaces the semicircle. Its two
coordinates never vanish simultaneously. Compactness and connectedness
are all that is needed from the shape of the arc.
-/

public section
open Set Filter
open scoped Topology

namespace KneserPoulsen

variable {X : Type} [TopologicalSpace X] {K : Set X}

theorem connected_crossing {A : Set X} (hA : IsPreconnected A) (hK : IsClosed K)
    (hin : (A ∩ interior K).Nonempty) (hout : (A ∩ Kᶜ).Nonempty) :
    (A ∩ frontier K).Nonempty := by
  by_contra h
  have hc : A ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hx' : x ∈ K
    · left
      by_contra hnot
      exact h ⟨x, hx, hK.frontier_eq.symm ▸ (show x ∈ K \ interior K from ⟨hx', hnot⟩)⟩
    exact Or.inr hx'
  have hd : Disjoint (interior K) Kᶜ := disjoint_compl_right.mono_left interior_subset
  have hs := hA.subset_left_of_subset_union isOpen_interior hK.isOpen_compl hd hc hin
  obtain ⟨x, hx, hnot⟩ := hout
  exact hnot (interior_subset (hs hx))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
  {G : E → X} {e₀ : E}

/-- F is the negative of the cost, hence its restriction to the boundary
has a local maximum at the chosen point. -/
theorem no_positivePlane_of_boundary (hK : IsClosed K) (hG : Continuous G)
    (hF : ContDiffAt ℝ 2 F 0) (hzero : fderiv ℝ F 0 = 0)
    (hfront : ∀ᶠ x in 𝓝 (0 : E), G x ∈ frontier K → F x ≤ F 0)
    (hside : ∀ᶠ r in 𝓝[>] (0 : ℝ), G (r • e₀) ∈ interior K ∧ G (r • (-e₀)) ∉ K)
    (v : E) : ¬PositivePlane (fderiv ℝ (fderiv ℝ F) 0) e₀ v := by
  intro hpos
  let γ := fun t : ℝ => (1 - 2 * t) • e₀ + (t * (1 - t)) • v
  have hγ : Continuous γ := by unfold γ; fun_prop
  let A := γ '' Icc (0 : ℝ) 1
  have ha : IsCompact A := isCompact_Icc.image hγ
  have hp : IsPreconnected A := isPreconnected_Icc.image _ hγ.continuousOn
  have hstart : e₀ ∈ A := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
  have hend : -e₀ ∈ A := ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num [γ]⟩
  have hstrict : ∀ w ∈ A, 0 < fderiv ℝ (fderiv ℝ F) 0 w w := by
    rintro _ ⟨t, _, rfl⟩
    apply hpos
    by_cases ht : 1 - 2 * t = 0
    · exact Or.inr (mul_ne_zero (by linarith) (by linarith))
    exact Or.inl ht
  obtain ⟨r, hr, hi, ho⟩ := ((increases_on_compact_arc hF hzero ha hstrict hfront).and hside).exists
  let g := fun w : E => G (r • w)
  have hg : Continuous g := hG.comp (continuous_const.smul continuous_id)
  have hpath := hp.image g hg.continuousOn
  obtain ⟨_, ⟨w, hw, rfl⟩, hb⟩ := connected_crossing hpath hK
    ⟨_, mem_image_of_mem g hstart, hi⟩ ⟨_, mem_image_of_mem g hend, ho⟩
  exact not_lt_of_ge ((hr w hw).2 hb) (hr w hw).1

theorem signedTrace_bound_at_boundary {ι : Type} [Fintype ι] {e : ι → E}
    (hK : IsClosed K) (hG : Continuous G) (hF : ContDiffAt ℝ 2 F 0)
    (hzero : fderiv ℝ F 0 = 0)
    (hfront : ∀ᶠ x in 𝓝 (0 : E), G x ∈ frontier K → F x ≤ F 0)
    (hside : ∀ᶠ r in 𝓝[>] (0 : ℝ), G (r • e₀) ∈ interior K ∧ G (r • (-e₀)) ∉ K)
    {c : ℝ} (hc : 0 < c) (hrow : RowBound (fderiv ℝ (fderiv ℝ F) 0) e₀ e c) :
    -fderiv ℝ (fderiv ℝ F) 0 e₀ e₀ +
      (∑ i, fderiv ℝ (fderiv ℝ F) 0 (e i) (e i)) ≤ -c :=
  signedTrace_le_of_no_positivePlane (hF.isSymmSndFDerivAt (by simp)).eq hc hrow
    (no_positivePlane_of_boundary hK hG hF hzero hfront hside)

end KneserPoulsen
