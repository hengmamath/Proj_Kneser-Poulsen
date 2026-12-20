module

public import KneserPoulsen.VariationContinuity

/-!
§5. Extension to uniformly approximated heights after smooth translations

All admissible sequences are compared after moving both by the same
amount in the positive direction. Thus a limit is independent of both
the approximating sequence and the translation used to make it admissible.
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

open Metric

variable {F : C(Sphere n, ℝ) → ℝ} {x y : ℕ → C(Sphere n, ℝ)}

def afterShift (x : ℕ → C(Sphere n, ℝ)) : Prop :=
  ∃ r : ℝ, ∀ i, x i + r • P.z ∈ P.admissible

theorem afterShift_further {r t : ℝ} (hx : ∀ i, x i + r • P.z ∈ P.admissible)
    (hrt : r ≤ t) (i : ℕ) : x i + t • P.z ∈ P.admissible := by
  rw [show x i + t • P.z = x i + r • P.z + (t-r) • P.z by module]
  exact P.shift (hx i) (sub_nonneg.mpr hrt)

theorem afterShift_common (hx : P.afterShift x) (hy : P.afterShift y) :
    ∃ r : ℝ, (∀ i, x i + r • P.z ∈ P.admissible) ∧ (∀ i, y i + r • P.z ∈ P.admissible) := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨t,ht⟩ := hy
  exact ⟨max r t, P.afterShift_further hr (le_max_left _ _),
    P.afterShift_further ht (le_max_right _ _)⟩

theorem afterShift_translate (hl : P.LinearHeights) (hx : ∀ i, x i ∈ P.admissible)
    (hw : w ∈ P.smooth) : P.afterShift (fun i => x i + w) := by
  obtain ⟨r,_,hr⟩ := P.restore hl hw
  exact ⟨r, fun i => P.strictClass_subset _ (hr _ (hx i))⟩

theorem common_cauchy (hl : P.LinearHeights) (hF : P.RegularOnShifts F)
    (hx : P.afterShift x) (hy : P.afterShift y)
    (ht : Tendsto x atTop (𝓝 s)) (hu : Tendsto y atTop (𝓝 s))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, dist (F (x i)) (F (y j)) < δ := by
  obtain ⟨r, hr, hr'⟩ := P.afterShift_common hx hy
  let b := r • P.z
  let R := ‖s+b‖ + 1
  have hb := P.smul_smooth hl P.z_smooth (-r)
  rw [neg_smul] at hb
  obtain ⟨η,hη,he⟩ := uniformContinuousOn_iff.mp (hF _ hb R) _ hδ
  have hall (f : ℕ → C(Sphere n, ℝ)) (hf : ∀ i, f i+b ∈ P.admissible)
      (h : Tendsto f atTop (𝓝 s)) :
      ∀ᶠ i in atTop, f i+b ∈ P.ballClass R ∧ dist (f i+b) (s+b) < η/2 := by
    have ht := h.add_const b
    filter_upwards [ht.norm.eventually (gt_mem_nhds (lt_add_one _)),
      Metric.tendsto_nhds.mp ht (η/2) (half_pos hη)] with i h₁ h₂
    exact ⟨P.ballClass_iff.mpr ⟨hf i, le_of_lt h₁⟩, h₂⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hall _ hr ht).and (hall _ hr' hu))
  refine ⟨N, fun i hi j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := (hN i hi).1
  obtain ⟨h₃,h₄⟩ := (hN j hj).2
  have hd : dist (x i+b) (y j+b) < η := by
    rw [dist_comm _ (s+b)] at h₄
    linarith [dist_triangle (x i+b) (s+b) (y j+b)]
  simpa only [b, add_neg_cancel_right] using he _ h₁ _ h₃ hd

def HasShiftLimit (F : C(Sphere n, ℝ) → ℝ) (s : C(Sphere n, ℝ)) (a : ℝ) : Prop :=
  ∀ x, P.afterShift x → Tendsto x atTop (𝓝 s) → Tendsto (fun i => F (x i)) atTop (𝓝 a)

theorem shift_limit_exists (hl : P.LinearHeights) (hF : P.RegularOnShifts F)
    (s : C(Sphere n, ℝ)) : ∃ a, P.HasShiftLimit F s a := by
  by_cases h : ∃ x, P.afterShift x ∧ Tendsto x atTop (𝓝 s)
  · obtain ⟨x,hx,ht⟩ := h
    have hc : CauchySeq (fun i => F (x i)) :=
      cauchySeq_iff.mpr fun _ hδ => P.common_cauchy hl hF hx hx ht ht hδ
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨a, fun y hy hu => Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
    obtain ⟨N,hN⟩ := P.common_cauchy hl hF hy hx hu ht (half_pos hδ)
    filter_upwards [eventually_ge_atTop N, Metric.tendsto_nhds.mp ha _ (half_pos hδ)] with i hi h₁
    exact lt_of_le_of_lt (dist_triangle _ (F (x i)) _) (by linarith [hN i hi i hi])
  · exact ⟨0, fun x hx ht => (h ⟨x,hx,ht⟩).elim⟩

def extend (F : C(Sphere n, ℝ) → ℝ) (s : C(Sphere n, ℝ)) : ℝ := by
  classical
  exact if h : ∃ a, P.HasShiftLimit F s a then h.choose else 0

theorem extend_limit (hl : P.LinearHeights) (hF : P.RegularOnShifts F)
    (s : C(Sphere n, ℝ)) : P.HasShiftLimit F s (P.extend F s) := by
  have he := P.shift_limit_exists hl hF s
  rw [extend, dite_eq_left he]
  exact he.choose_spec

end SmoothShifts
end KneserPoulsen
