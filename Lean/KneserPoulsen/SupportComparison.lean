module

public import KneserPoulsen.SmoothSupport
public import KneserPoulsen.Euclidean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §10.1–2 and the last limit of §10.5

Tighten the thresholds on the image caps before smoothing. Use an intermediate
threshold to define the body. This gives an exact inclusion on the source
side and treats every uncovered point, including the original cap boundaries.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace

namespace KneserPoulsen

variable {n : ℕ} {ι : Type}

/-- The separation condition used to choose the time axis in the manuscript. -/
def SupportGap (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin (n + 1)), ‖x‖ < 1 ∧
    ∃ r : ℝ, 0 < r ∧ ∀ θ : Sphere n, ⟪x, θ.val⟫ + r ≤ u θ.val

theorem SupportGap.lower {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : SupportGap n u)
    (θ : Sphere n) : -1 < u θ.val := by
  obtain ⟨x, hx, r, hr, h⟩ := hu
  have hi := (abs_le.mp (abs_real_inner_le_norm x θ.val)).1
  rw [norm_eq_of_mem_sphere, mul_one] at hi
  linarith [h θ]

/-- The remaining smooth-support comparison, with the observation points
restricted to the set where the value is strictly below one. -/
def SupportComparison (n : ℕ) : Prop :=
  ∀ (f : Sphere n → Sphere n), SmoothOnSphere f → LipschitzWith 1 f →
    ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), RegularSupport u → SupportGap n u →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → Sphere n), (∀ i, u (p i).val < 1) →
    area n (⋃ i, openCap (f (p i)) (u (p i).val)) ≤ area n {θ : Sphere n | u θ.val < 1}

theorem smooth_support_for_caps [Fintype ι] [Nonempty ι] (p : ι → Sphere n) (h : ι → ℝ)
    (hh : ∀ i, h i < 1) {θ : Sphere n} (hθ : θ ∉ ⋃ i, openCap (p i) (h i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, RegularSupport u ∧ SupportGap n u ∧
      (∀ i, u (p i).val < 1) ∧ (∀ i, u (p i).val ≤ h i + ε) ∧
      {ω : Sphere n | u ω.val < 1} ⊆ ⋃ i, openCap (p i) (h i) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  let δ := min ε (1 - h j) / 2
  have hδ : 0 < δ := half_pos (lt_min hε (sub_pos.mpr (hh j)))
  have hδε : 2 * δ ≤ ε := by unfold δ; linarith [min_le_left ε (1 - h j)]
  have hδj : 2 * δ ≤ 1 - h j := by unfold δ; linarith [min_le_right ε (1 - h j)]
  let h' := fun i => h i + δ
  have hstrict (i : ι) : ⟪(p i).val, θ.val⟫ < h' i := by
    have ht : ⟪(p i).val, θ.val⟫ ≤ h i := le_of_not_gt fun hi => hθ (mem_iUnion.mpr ⟨i, hi⟩)
    exact lt_of_le_of_lt ht (lt_add_of_pos_right _ hδ)
  obtain ⟨x, hx, r, hr, _, hgap⟩ := capSupport_gap hstrict
  have hne : (capBody p h').Nonempty :=
    ⟨θ.val, (mem_capBody p h').mpr ⟨(norm_eq_of_mem_sphere θ).le, fun i => (hstrict i).le⟩⟩
  let η := min (min r δ) 1 / 8
  have hη : 0 < η := by unfold η; positivity
  have hηr : 4 * η < r := by
    unfold η
    linarith [min_le_left (min r δ) 1, min_le_left r δ]
  have hηδ : 4 * η < δ := by
    unfold η
    linarith [min_le_left (min r δ) 1, min_le_right r δ]
  have hη' : η < 1 := by unfold η; linarith [min_le_right (min r δ) 1]
  obtain ⟨u, hu, hclose, hone⟩ := smooth_capSupport hne θ hη hη'
  have hb (i : ι) : u (p i).val < h i + 2 * δ := by
    have hcenter : capSupport p h' (p i).val ≤ h i + δ := capSupport_center_le hne i
    linarith [(abs_le.mp (hclose (p i))).2]
  refine ⟨u, hu, ⟨x, hx, r - 4 * η, sub_pos.mpr hηr, ?_⟩,
    fun i => by linarith [hb i, hj i (Finset.mem_univ i)],
    fun i => by linarith [hb i], ?_⟩
  · intro ω
    linarith [hgap ω, (abs_le.mp (hclose ω)).1]
  intro ω hω
  by_contra hmiss
  apply (show u ω.val < 1 from hω).ne
  apply hone ω
  intro z hz
  refine (mem_capBody p h').mpr ⟨(norm_eq_of_mem_sphere z).le, ?_⟩
  intro i
  have hbound : ⟪(p i).val, ω.val⟫ ≤ h i :=
    le_of_not_gt fun hi => hmiss (mem_iUnion.mpr ⟨i, hi⟩)
  have hdiff := (abs_le.mp (abs_real_inner_le_norm (p i).val (z.val - ω.val))).2
  rw [inner_sub_right, norm_eq_of_mem_sphere, one_mul, ← dist_eq_norm_sub] at hdiff
  change dist z.val ω.val < 2 * η at hz
  change _ ≤ h i + δ
  linarith

theorem smoothUnion_of_supportComparison (hs : SupportComparison n) : SmoothUnion n := by
  intro f hf hl ι _ _ p h hh
  by_cases hall : (⋃ i, openCap (p i) (h i)) = univ
  · rw [hall]
    exact measure_mono (subset_univ _)
  obtain ⟨θ, hθ⟩ := Set.nonempty_compl.mpr hall
  rw [area_openUnion (fun i => f (p i)) h]
  refine iSup_le fun k => ?_
  obtain ⟨u, hu, hg, hub, hclose, hsub⟩ := smooth_support_for_caps p h (fun i => (hh i).2)
    hθ (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  refine le_trans ?_ ((hs f hf hl u hu hg ι p hub).trans (measure_mono hsub))
  exact measure_mono (iUnion_mono fun i _ hω => lt_of_le_of_lt (hclose i) hω)

theorem both_of_supportComparison (hs : ∀ n : ℕ, 2 ≤ n → SupportComparison n) :
    TheoremA ∧ TheoremB :=
  both_of_smoothUnion fun n hn => smoothUnion_of_supportComparison (hs n hn)

/-- At any point of the sphere where a 1-Lipschitz homogeneous function reaches
one, its linear lower support is fixed. Test the Lipschitz inequality far
out on the ray through that point. -/
theorem RegularSupport.inner_le_at_one {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : RegularSupport u) {θ : Sphere n} (hθ : u θ.val = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ⟪x, θ.val⟫ ≤ u x := by
  by_contra! h
  let t := (‖x‖ ^ 2 + 1) / (2 * (⟪x, θ.val⟫ - u x))
  have ht : 0 < t := div_pos (by positivity) (by linarith)
  have ht' : t * (2 * (⟪x, θ.val⟫ - u x)) = ‖x‖ ^ 2 + 1 := div_mul_cancel₀ _ (by linarith)
  have hd := hu.lipschitz.dist_le_mul x (t • θ.val)
  rw [Real.dist_eq, hu.homogeneous ht.le, hθ, mul_one, NNReal.coe_one, one_mul,
    dist_eq_norm_sub] at hd
  have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hd
  rw [sq_abs, norm_sub_sq_real, real_inner_smul_right, norm_smul_of_nonneg ht.le,
    norm_eq_of_mem_sphere, mul_one] at hs
  nlinarith [sq_nonneg (u x)]

theorem supportComparison_of_smoothUnion (hs : SmoothUnion n) : SupportComparison n := by
  intro f hf hl u hu hg ι _ _ p hp
  refine (hs f hf hl ι p (fun i => u (p i).val) (fun i => ⟨hg.lower (p i), hp i⟩)).trans ?_
  apply measure_mono
  apply iUnion_subset
  intro i θ hθ
  have hle := (abs_le.mp (hu.abs_le θ.val)).2
  rw [norm_eq_of_mem_sphere] at hle
  exact hle.lt_of_ne fun heq => not_lt_of_ge (hu.inner_le_at_one heq (p i).val) hθ

theorem theoremB_iff_supportComparison :
    TheoremB ↔ ∀ n : ℕ, 2 ≤ n → SupportComparison n :=
  theoremB_iff_smoothUnion.trans
    ⟨fun h n hn => supportComparison_of_smoothUnion (h n hn),
     fun h n hn => smoothUnion_of_supportComparison (h n hn)⟩

end KneserPoulsen
