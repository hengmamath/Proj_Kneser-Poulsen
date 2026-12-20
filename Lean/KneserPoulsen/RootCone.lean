module

public import KneserPoulsen.HyperbolicPolynomial

/-!
# The closed and open hyperbolicity cones

Strictly negative roots characterize the interior. Nonpositive roots
characterize its closure. On each connected set of nonzero values,
membership in the strict branch propagates from any one point.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen.Garding

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable {m : ℕ} {P : E → ℝ} {e v x y : E}

theorem Direction.mem_strict_iff (h : Direction m P e) {r : Fin m → ℝ}
    (hr : ∀ t : ℝ, P (x + t • e) = P e * ∏ i, (t - r i)) :
    x ∈ strict P e ↔ ∀ i, r i < 0 := by
  constructor
  · intro hx i
    by_contra! hi
    have ht := hx _ hi
    rw [hr, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at ht
    exact lt_irrefl _ ht
  · intro hi t ht
    rw [hr]
    exact mul_pos h.positive (Finset.prod_pos fun i _ => sub_pos.mpr ((hi i).trans_le ht))

theorem Direction.mem_cone_iff (h : Direction m P e) {r : Fin m → ℝ}
    (hr : ∀ t : ℝ, P (x + t • e) = P e * ∏ i, (t - r i)) :
    x ∈ cone P e ↔ ∀ i, r i ≤ 0 := by
  constructor
  · intro hx i
    by_contra! hi
    have ht := hx _ hi
    rw [hr, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at ht
    exact lt_irrefl _ ht
  · intro hi t ht
    rw [hr]
    exact mul_pos h.positive (Finset.prod_pos fun i _ => sub_pos.mpr ((hi i).trans_lt ht))

theorem Direction.no_positive_root (h : Direction m P e) :
    x ∈ cone P e ↔ ∀ t : ℝ, 0 < t → P (x + t • e) ≠ 0 := by
  obtain ⟨p, hm, hd, hs, hp⟩ := h.roots x
  obtain ⟨r, _, rfl⟩ := RealRoots.tuple_exists hm hd hs
  simp_rw [RealRoots.product_eval] at hp
  refine ⟨fun hx t ht => (hx t ht).ne', fun hx => (h.mem_cone_iff hp).mpr ?_⟩
  intro i
  by_contra! hi
  exact hx _ hi (by rw [hp, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero])

theorem Direction.nonneg (h : Direction m P e) (hx : x ∈ cone P e) : 0 ≤ P x := by
  obtain ⟨p, hm, hd, hs, hp⟩ := h.roots x
  obtain ⟨r, _, rfl⟩ := RealRoots.tuple_exists hm hd hs
  simp_rw [RealRoots.product_eval] at hp
  have hi := (h.mem_cone_iff hp).mp hx
  have ht := hp 0
  rw [zero_smul, add_zero] at ht
  rw [ht]
  exact mul_nonneg h.positive.le (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hi i))

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

omit [ContinuousSMul ℝ E] in
theorem Direction.continuous_roots (h : Direction m P e) :
    ∃ r : E → Fin m → ℝ, Continuous r ∧
      ∀ x : E, ∀ t : ℝ, P (x + t • e) = P e * ∏ i, (t - r x i) := by
  choose p hmon hd hs hp using h.roots
  have hc (t : ℝ) : Continuous (fun x => (p x).eval t) := by
    have he (x : E) : (p x).eval t = P (x + t • e) / P e := by
      rw [hp, mul_div_cancel_left₀ _ h.positive.ne']
    simp_rw [he]
    exact (h.continuous.comp (continuous_id.add continuous_const)).div_const _
  obtain ⟨r, hr, he⟩ := RealRoots.continuous_roots hmon hd hs hc
  exact ⟨r, hr, fun x t => by rw [hp, he, RealRoots.product_eval]⟩

omit [ContinuousSMul ℝ E] in
theorem Direction.isClosed_cone (h : Direction m P e) : IsClosed (cone P e) := by
  obtain ⟨r, hr, he⟩ := h.continuous_roots
  have H : cone P e = ⋂ i, {x | r x i ≤ 0} := by
    ext x
    rw [mem_iInter]
    exact h.mem_cone_iff (he x)
  rw [H]
  exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp hr) continuous_const

omit [ContinuousSMul ℝ E] in
theorem Direction.isOpen_strict (h : Direction m P e) : IsOpen (strict P e) := by
  obtain ⟨r, hr, he⟩ := h.continuous_roots
  have H : strict P e = ⋂ i, {x | r x i < 0} := by
    ext x
    rw [mem_iInter]
    exact h.mem_strict_iff (he x)
  rw [H]
  exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).comp hr) continuous_const

theorem shift_tendsto (x e : E) :
    Tendsto (fun t : ℝ => x + t • e) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun t : ℝ => x + t • e) := by fun_prop
  exact (hc.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds

theorem Direction.interior_cone (h : Direction m P e) : interior (cone P e) = strict P e := by
  refine Set.Subset.antisymm ?_ (interior_maximal strict_subset h.isOpen_strict)
  intro x hx
  have ha := (shift_tendsto x (-e)).eventually (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨a, hax, ha⟩ := (ha.and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have he := shift_strict hax (show 0 < a from ha)
  simpa using he

theorem Direction.closure_strict (h : Direction m P e) : closure (strict P e) = cone P e := by
  refine Set.Subset.antisymm (closure_minimal strict_subset h.isClosed_cone) ?_
  intro x hx
  apply mem_closure_of_tendsto (shift_tendsto x e)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact shift_strict hx ht

omit [ContinuousSMul ℝ E] in
theorem Direction.propagate (h : Direction m P e) {s : Set E} (hs : IsPreconnected s)
    (hx : x ∈ s) (hp : x ∈ strict P e) (hn : ∀ y ∈ s, P y ≠ 0) : s ⊆ strict P e := by
  obtain ⟨r, hr, he⟩ := h.continuous_roots
  intro y hy
  apply (h.mem_strict_iff (he y)).mpr
  intro i
  by_contra! hi
  have hc : Continuous fun z => r z i := (continuous_apply i).comp hr
  obtain ⟨z, hz, hz'⟩ := hs.intermediate_value hx hy hc.continuousOn
    (show (0 : ℝ) ∈ Icc (r x i) (r y i) from ⟨((h.mem_strict_iff (he x)).mp hp i).le, hi⟩)
  have ht := he z 0
  rw [zero_smul, add_zero, Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hz'.symm),
    mul_zero] at ht
  exact hn z hz ht

end KneserPoulsen.Garding
