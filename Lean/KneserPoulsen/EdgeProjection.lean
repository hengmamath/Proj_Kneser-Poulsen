module

public import KneserPoulsen.Boundary
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

/-!
# §8.2–3. Projection at a boundary obstacle

The graph of simultaneous upper bounds on the height and on its cost is
closed. This avoids making a choice of projections before passing to a limit.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace KneserPoulsen

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {C : Set C(X, ℝ)} {B : C(X, ℝ) → ℝ} {v s z : C(X, ℝ)}

def ProjectedBelow (C : Set C(X, ℝ)) (B : C(X, ℝ) → ℝ) (v : C(X, ℝ)) (b : ℝ) : Prop :=
  ∃ k ∈ C, (∀ θ, k θ ≤ v θ) ∧ B k ≤ b

omit [CompactSpace X] in
theorem isClosed_projectedBelow (hC : IsCompact C) (hB : ContinuousOn B C) :
    IsClosed {p : C(X, ℝ) × ℝ | ProjectedBelow C B p.1 p.2} := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let S := {p : (C(X, ℝ) × ℝ) × C | B p.2.val ≤ p.1.2} ∩
    ⋂ θ, {p : (C(X, ℝ) × ℝ) × C | p.2.val θ ≤ p.1.1 θ}
  have hs : IsClosed S := by
    refine (isClosed_le (hB.domRestrict.comp continuous_snd) (continuous_snd.comp continuous_fst)).inter
      (isClosed_iInter ?_)
    intro θ
    exact isClosed_le
      ((continuous_eval_const θ).comp (continuous_subtypeVal.comp continuous_snd))
      ((continuous_eval_const θ).comp (continuous_fst.comp continuous_fst))
  have he : {p : C(X, ℝ) × ℝ | ProjectedBelow C B p.1 p.2} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨k, hk, hle, hb⟩
      exact ⟨⟨p, ⟨k, hk⟩⟩, ⟨hb, mem_iInter.mpr hle⟩, rfl⟩
    · rintro ⟨⟨q, k⟩, ⟨hb, hle⟩, rfl⟩
      exact ⟨k.val, k.property, fun θ => mem_iInter.mp hle θ, hb⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hs

theorem edge_projection (hC : IsCompact C) (hB : ContinuousOn B C)
    (hv : v ∈ frontier (obstacles C))
    (ht : Tendsto (fun t : ℝ => B (v + t • (1 : C(X, ℝ)))) (𝓝[>] 0) (𝓝 (B v)))
    (hproj : ∀ᶠ t : ℝ in 𝓝[>] 0, ProjectedBelow C B (v + t • (1 : C(X, ℝ)))
      (B (v + t • (1 : C(X, ℝ))))) :
    ∃ k ∈ boundaryHeights C, (∀ θ, k θ ≤ v θ) ∧ B k ≤ B v := by
  have hs : Tendsto (fun t : ℝ => v + t • (1 : C(X, ℝ))) (𝓝[>] 0) (𝓝 v) := by
    have hc : Continuous (fun t : ℝ => v + t • (1 : C(X, ℝ))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hle : ProjectedBelow C B v (B v) :=
    (isClosed_projectedBelow hC hB).mem_of_tendsto (hs.prodMk_nhds ht) hproj
  obtain ⟨k, hk, hkv, hb⟩ := hle
  exact ⟨k, boundaryHeights_of_le hv hk hkv, hkv, hb⟩

theorem boundary_minimum_le (hmin : IsMinOn B (boundaryHeights C) s)
    (hv : v ∈ frontier (obstacles C)) (hproj : ProjectedBelow C B v (B v)) :
    B s ≤ B v := by
  obtain ⟨k, hk, hle, hb⟩ := hproj
  exact (hmin (boundaryHeights_of_le hv hk hle)).trans hb

omit [CompactSpace X] in
theorem strict_boundary_minimum (hs : s ∈ C)
    (hproj : ProjectedBelow C B v (B v))
    (hle : ∀ θ, v θ ≤ s θ) (hne : v ≠ s)
    (horder : ∀ k ∈ C, ∀ t ∈ C, (∀ θ, k θ ≤ t θ) → k ≠ t → B t < B k) :
    B s < B v := by
  obtain ⟨k, hk, hkv, hb⟩ := hproj
  have hks : k ≠ s := by
    intro he
    apply hne
    ext θ
    exact le_antisymm (hle θ) (he ▸ hkv θ)
  exact (horder k hk s hs (fun θ => (hkv θ).trans (hle θ)) hks).trans_le hb

/-- Combine the boundary minimum and the two opposite shifts with the
signed trace argument. The differentiability hypotheses concern the
actual finite-parameter cost, not an arbitrary surrogate quadratic. -/
theorem signedTrace_at_minimizer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] {e₀ : E} {e : ι → E} {G : E → C(X, ℝ)}
    (hC : IsCompact C) (hmin : IsMinOn B (boundaryHeights C) s) (hs : s ∈ boundaryHeights C)
    (hz : ∀ θ, 0 < z θ) (hG : Continuous G) (hG₀ : G 0 = s)
    (haxis : ∀ r : ℝ, G (r • e₀) = s + r • z)
    (hproj : ∀ᶠ x in 𝓝 (0 : E), G x ∈ frontier (obstacles C) →
      ProjectedBelow C B (G x) (B (G x)))
    {F : E → ℝ} (heq : ∀ x, F x = -B (G x)) (hF : ContDiffAt ℝ 2 F 0)
    (hzero : fderiv ℝ F 0 = 0)
    {c : ℝ} (hc : 0 < c) (hrow : RowBound (fderiv ℝ (fderiv ℝ F) 0) e₀ e c) :
    -fderiv ℝ (fderiv ℝ F) 0 e₀ e₀ +
      (∑ i, fderiv ℝ (fderiv ℝ F) 0 (e i) (e i)) ≤ -c := by
  apply signedTrace_bound_at_boundary (isClosed_obstacles hC) hG hF hzero _ _ hc hrow
  · filter_upwards [hproj] with x hx
    intro hfront
    rw [heq, heq, hG₀]
    exact neg_le_neg (boundary_minimum_le hmin hfront (hx hfront))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [haxis, smul_neg, ← neg_smul, haxis, neg_smul, ← sub_eq_add_neg]
    exact opposite_shifts hs hz hr

end KneserPoulsen
