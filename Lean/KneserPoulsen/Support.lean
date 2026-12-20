module

public import KneserPoulsen.CapLimits
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

/-!
# §10.1. The truncated ball and its support function

The support function is defined on the whole ambient space. Nonemptiness
of the body is a hypothesis wherever a maximum is used.
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped RealInnerProductSpace

namespace KneserPoulsen

variable {n : ℕ} {ι : Type} (p : ι → Sphere n) (h : ι → ℝ)

def capBody : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  closedBall 0 1 ∩ ⋂ i, {ξ | ⟪(p i).val, ξ⟫ ≤ h i}

theorem mem_capBody {ξ : EuclideanSpace ℝ (Fin (n + 1))} :
    ξ ∈ capBody p h ↔ ‖ξ‖ ≤ 1 ∧ ∀ i, ⟪(p i).val, ξ⟫ ≤ h i := by
  simp only [capBody, mem_inter_iff, mem_closedBall, dist_zero_right, mem_iInter, mem_ofPred_eq]

theorem isCompact_capBody : IsCompact (capBody p h) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).inter_right
    (isClosed_iInter fun _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const)

theorem convex_capBody : Convex ℝ (capBody p h) :=
  (convex_closedBall _ _).inter (convex_iInter fun i =>
    convex_halfSpace_le (innerSL ℝ (p i).val).toLinearMap.isLinear (h i))

/-- The positively homogeneous extension of the support function in §10.1. -/
def capSupport (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  sSup ((fun ξ => ⟪x, ξ⟫) '' capBody p h)

variable {p h}

theorem capSupport_attained (hne : (capBody p h).Nonempty)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ ξ ∈ capBody p h, capSupport p h x = ⟪x, ξ⟫ ∧
      ∀ y ∈ capBody p h, ⟪x, y⟫ ≤ ⟪x, ξ⟫ := by
  obtain ⟨ξ, hξ, hmax⟩ := (isCompact_capBody p h).exists_isMaxOn hne
    (show Continuous (fun y => ⟪x, y⟫) from continuous_const.inner continuous_id).continuousOn
  refine ⟨ξ, hξ, IsGreatest.csSup_eq ⟨mem_image_of_mem _ hξ, ?_⟩, fun _ hy => hmax hy⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

theorem inner_le_capSupport {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ capBody p h) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪x, ξ⟫ ≤ capSupport p h x := by
  obtain ⟨_, _, heq, hmax⟩ := capSupport_attained ⟨ξ, hξ⟩ x
  exact (hmax ξ hξ).trans_eq heq.symm

theorem capSupport_sub_le (hne : (capBody p h).Nonempty)
    (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    capSupport p h x - capSupport p h y ≤ ‖x - y‖ := by
  obtain ⟨ξ, hξ, heq, _⟩ := capSupport_attained hne x
  calc
    _ ≤ ⟪x, ξ⟫ - ⟪y, ξ⟫ := sub_le_sub heq.le (inner_le_capSupport hξ y)
    _ = ⟪x - y, ξ⟫ := (inner_sub_left _ _ _).symm
    _ ≤ ‖x - y‖ * ‖ξ‖ := (abs_le.mp (abs_real_inner_le_norm _ _)).2
    _ ≤ ‖x - y‖ := mul_le_of_le_one_right (norm_nonneg _) ((mem_capBody p h).mp hξ).1

theorem lipschitz_capSupport (hne : (capBody p h).Nonempty) :
    LipschitzWith 1 (capSupport p h) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm_sub]
  have hr := capSupport_sub_le hne y x
  rw [norm_sub_rev] at hr
  exact abs_le.mpr ⟨by linarith, capSupport_sub_le hne x y⟩

theorem convexOn_capSupport (hne : (capBody p h).Nonempty) :
    ConvexOn ℝ univ (capSupport p h) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  obtain ⟨ξ, hξ, heq, _⟩ := capSupport_attained hne (a • x + b • y)
  rw [heq, inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (inner_le_capSupport hξ x) ha)
    (mul_le_mul_of_nonneg_left (inner_le_capSupport hξ y) hb)

theorem capSupport_smul (hne : (capBody p h).Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    capSupport p h (t • x) = t * capSupport p h x := by
  obtain ⟨ξ, hξ, heq, _⟩ := capSupport_attained hne (t • x)
  obtain ⟨y, hy, hymax, _⟩ := capSupport_attained hne x
  apply le_antisymm
  · rw [heq, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (inner_le_capSupport hξ x) ht
  · rw [hymax, ← real_inner_smul_left]
    exact inner_le_capSupport hy _

theorem abs_capSupport_le_one (hne : (capBody p h).Nonempty) (θ : Sphere n) :
    |capSupport p h θ.val| ≤ 1 := by
  obtain ⟨ξ, hξ, heq, _⟩ := capSupport_attained hne θ.val
  rw [heq]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_eq_of_mem_sphere, one_mul]
  exact ((mem_capBody p h).mp hξ).1

/-- The estimate at a specified center uses no irredundancy hypothesis. -/
theorem capSupport_center_le (hne : (capBody p h).Nonempty) (i : ι) :
    capSupport p h (p i).val ≤ h i := by
  obtain ⟨ξ, hξ, heq, _⟩ := capSupport_attained hne (p i).val
  exact heq.trans_le (((mem_capBody p h).mp hξ).2 i)

theorem capSupport_eq_one_iff (hne : (capBody p h).Nonempty) (θ : Sphere n) :
    capSupport p h θ.val = 1 ↔ θ.val ∈ capBody p h := by
  constructor
  · intro hθ
    obtain ⟨ξ, hξ, heq, _⟩ := capSupport_attained hne θ.val
    have hnorm := ((mem_capBody p h).mp hξ).1
    have hzero : ‖θ.val - ξ‖ ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere, ← heq, hθ]
      nlinarith [norm_nonneg ξ]
    rwa [show θ.val = ξ from sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))]
  · intro hθ
    have hinner := inner_le_capSupport hθ θ.val
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow] at hinner
    exact le_antisymm (abs_le.mp (abs_capSupport_le_one hne θ)).2 hinner

theorem capSupport_lt_one (hne : (capBody p h).Nonempty) :
    {θ : Sphere n | capSupport p h θ.val < 1} = ⋃ i, openCap (p i) (h i) := by
  ext θ
  rw [mem_ofPred_eq, lt_iff_le_and_ne, and_iff_right (abs_le.mp (abs_capSupport_le_one hne θ)).2,
    Ne, capSupport_eq_one_iff hne, mem_capBody, norm_eq_of_mem_sphere, and_iff_right le_rfl]
  simp [openCap]

/-- An uncovered point for the closed caps yields a uniform support gap.
Use the closure of the open ball to allow a negative threshold. -/
theorem capSupport_gap [Finite ι] {θ : Sphere n}
    (hθ : ∀ i, ⟪(p i).val, θ.val⟫ < h i) :
    ∃ x : EuclideanSpace ℝ (Fin (n + 1)), ‖x‖ < 1 ∧
      ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ capBody p h ∧
        ∀ ω : Sphere n, ⟪x, ω.val⟫ + r ≤ capSupport p h ω.val := by
  let S := ⋂ i, {ξ | ⟪(p i).val, ξ⟫ < h i}
  have hS : IsOpen S := isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hcl : θ.val ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right, norm_eq_of_mem_sphere]
  obtain ⟨x, hx, hxS⟩ := mem_closure_iff.mp hcl S hS (mem_iInter.mpr hθ)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_ball.inter hS).mem_nhds (show x ∈ ball 0 1 ∩ S from ⟨hxS, hx⟩))
  have hsub : closedBall x r ⊆ capBody p h := by
    intro ξ hξ
    exact ⟨ball_subset_closedBall (hball hξ).1,
      mem_iInter.mpr fun i => (show ⟪(p i).val, ξ⟫ < h i from mem_iInter.mp (hball hξ).2 i).le⟩
  refine ⟨x, by simpa [mem_ball] using hxS, r, hr, hsub, ?_⟩
  intro ω
  have hω : x + r • ω.val ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm_sub, add_sub_cancel_left, norm_smul_of_nonneg hr.le,
      norm_eq_of_mem_sphere, mul_one]
  have hb := inner_le_capSupport (hsub hω) ω.val
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, one_pow, mul_one, real_inner_comm] at hb
  exact hb

end KneserPoulsen
