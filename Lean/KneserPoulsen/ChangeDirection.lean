module

public import KneserPoulsen.RootCone

/-!
# Changing the direction of hyperbolicity and convexity

For an interior direction v, the lines parallel to e through x+s v have
all roots positive for large negative s and negative for large positive s.
The exchange lemma gives splitting along v. The two open branches then
coincide by connectedness of radial segments.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen.Garding

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable {m : ℕ} {P : E → ℝ} {e v x y : E}

theorem Form.nonzero_scaled (h : Form m P) {a t : ℝ} (ha : a ≠ 0)
    (hv : v + a • x ∈ strict P e) (ht : 0 ≤ a * t) :
    P (x + a⁻¹ • v + t • e) ≠ 0 := by
  intro hz
  have hq := hv _ ht
  have he : v + a • x + (a * t) • e = a • (x + a⁻¹ • v + t • e) := by
    rw [smul_add, smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul, smul_smul,
      add_comm v]
  rw [he, h.homogeneous, hz, mul_zero] at hq
  exact lt_irrefl _ hq

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem Direction.change (h : Direction m P e) (hv : v ∈ strict P e) :
    Direction m P v := by
  refine ⟨h.toForm, Garding.positive hv, ?_⟩
  intro x
  choose p hp hd hs hx using fun s : ℝ => h.roots (x + s • v)
  choose q hq he hy using fun t : ℝ => h.toForm.normalized (x + t • e) (Garding.positive hv)
  refine ⟨q 0, hq 0, he 0, ?_, fun t => by simpa using hy 0 t⟩
  have ht : Tendsto (fun a : ℝ => v + -a • x) (𝓝[>] 0) (𝓝 v) := by
    simpa only [neg_smul, smul_neg] using shift_tendsto v (-x)
  obtain ⟨a, ha, hn, hp'⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))).and
    ((ht.eventually (h.isOpen_strict.mem_nhds hv)).and
      ((shift_tendsto v x).eventually (h.isOpen_strict.mem_nhds hv)))).exists
  change 0 < a at ha
  have hc : P v / P e ≠ 0 := div_ne_zero (Garding.positive hv).ne' h.positive.ne'
  have hab : (-a)⁻¹ ≤ a⁻¹ := by
    rw [inv_neg]
    exact neg_le_self (inv_nonneg.mpr ha.le)
  refine RealRoots.exchange_splits hc hab hp hd hs hq he ?_ ?_ ?_
  · intro s t
    rw [div_mul_eq_mul_div, eq_div_iff h.positive.ne', mul_comm _ (P e),
      ← hx, add_right_comm, hy]
  · intro t ht'
    by_contra! ht0
    exact h.toForm.nonzero_scaled (neg_ne_zero.mpr ha.ne') hn
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha.le) ht0)
      (by rw [hx, show (p (-a)⁻¹).eval t = 0 from ht', mul_zero])
  · intro t ht'
    by_contra! ht0
    exact h.toForm.nonzero_scaled ha.ne' hp' (mul_nonneg ha.le ht0)
      (by rw [hx, show (p a⁻¹).eval t = 0 from ht', mul_zero])

theorem Direction.strict_subset_of_direction (h : Direction m P e) (h' : Direction m P v)
    (hv : v ∈ strict P e) : strict P e ⊆ strict P v := by
  intro x hx
  exact h'.propagate (convex_segment x e).isPreconnected (right_mem_segment ℝ x e)
    (h.permute hv) (fun _ hy => (Garding.positive (h.segment hx hy)).ne') (left_mem_segment ℝ x e)

theorem Direction.same_strict (h : Direction m P e) (hv : v ∈ strict P e) :
    strict P e = strict P v := by
  have h' := h.change hv
  exact Set.Subset.antisymm (h.strict_subset_of_direction h' hv)
    (h'.strict_subset_of_direction h (h.permute hv))

theorem Direction.same_cone (h : Direction m P e) (hv : v ∈ strict P e) :
    cone P e = cone P v := by
  rw [← h.closure_strict, ← (h.change hv).closure_strict, h.same_strict hv]

theorem Direction.add_strict (h : Direction m P e) (hx : x ∈ strict P e)
    (hy : y ∈ strict P e) : x + y ∈ strict P e := by
  rw [h.same_strict hy] at hx ⊢
  simpa only [one_smul] using shift_strict (strict_subset hx) one_pos

theorem Direction.add (h : Direction m P e) (hx : x ∈ cone P e)
    (hy : y ∈ cone P e) : x + y ∈ cone P e := by
  rw [← h.closure_strict]
  apply mem_closure_of_tendsto ((shift_tendsto x e).add (shift_tendsto y e))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.add_strict (shift_strict hx ht) (shift_strict hy ht)

theorem Direction.convex (h : Direction m P e) : Convex ℝ (cone P e) := by
  intro x hx y hy a b ha hb _
  exact h.add (h.scale hx ha) (h.scale hy hb)

theorem Direction.convex_strict (h : Direction m P e) : Convex ℝ (strict P e) := by
  rw [← h.interior_cone]
  exact h.convex.interior

end KneserPoulsen.Garding
