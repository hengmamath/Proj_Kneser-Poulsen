module

public import KneserPoulsen.Gram
public import KneserPoulsen.CapLimits
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith

/-!
# §11.1. Rigidity outside every closed hemisphere

Apply the ball extension to the antipode of each input. Adding its output to
the corresponding prescribed image gives a normal with all inner products
nonnegative. It must vanish, giving the opposite Gram inequalities.
Successive orthogonal reflections implement the resulting congruence.
-/

@[expose] public section
noncomputable section
open Metric
open scoped RealInnerProductSpace InnerProductSpace ContDiff

namespace KneserPoulsen

variable {n : ℕ} {ι : Type} [Fintype ι]

theorem gram_iff_dist (x y z w : Sphere n) :
    ⟪x.val, y.val⟫ ≤ ⟪z.val, w.val⟫ ↔ dist z w ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, Subtype.dist_eq, Subtype.dist_eq,
    dist_eq_norm_sub, dist_eq_norm_sub, norm_sub_sq_real, norm_sub_sq_real]
  simp only [norm_eq_of_mem_sphere]
  constructor <;> intro h <;> linarith

theorem gram_eq_of_no_hemisphere (p q : ι → Sphere n)
    (hpq : ∀ i j, ⟪(p i).val, (p j).val⟫ ≤ ⟪(q i).val, (q j).val⟫)
    (hno : ¬ ∃ e : Sphere n, ∀ i, 0 ≤ ⟪(q i).val, e.val⟫) :
    ∀ i j, ⟪(p i).val, (p j).val⟫ = ⟪(q i).val, (q j).val⟫ := by
  intro i j
  obtain ⟨w, _, hw⟩ := extend_to_ball (fun k => (p k).val) (fun k => (q k).val)
    hpq (-(p j).val) (by simp)
  let v := w + (q j).val
  have hv : ∀ k, 0 ≤ ⟪(q k).val, v⟫ := by
    intro k
    have hk := hw k
    rw [inner_neg_right] at hk
    unfold v
    rw [inner_add_right]
    linarith [hpq k j]
  have hz : v = 0 := by
    by_contra hne
    have hn := norm_ne_zero_iff.mpr hne
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := by
      rw [mem_sphere_zero_iff_norm]
      simp [norm_smul, hn]
    apply hno
    refine ⟨⟨_, hu⟩, fun k => ?_⟩
    change 0 ≤ ⟪(q k).val, ‖v‖⁻¹ • v⟫
    rw [real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) (hv k)
  have hi := hw i
  rw [eq_neg_of_add_eq_zero_left hz, inner_neg_right, inner_neg_right] at hi
  exact le_antisymm (hpq i j) (neg_le_neg_iff.mp hi)

theorem isometry_of_gram_eq (p q : ι → Sphere n)
    (heq : ∀ i j, ⟪(p i).val, (p j).val⟫ = ⟪(q i).val, (q j).val⟫) :
    ∃ L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ∀ i, L (p i).val = (q i).val := by
  classical
  suffices h : ∀ s : Finset ι, ∃ L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)), ∀ i ∈ s, L (p i).val = (q i).val by
    obtain ⟨L, hL⟩ := h Finset.univ
    exact ⟨L, fun i => hL i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨L, hL⟩ := ih
    let K := (ℝ ∙ (L (p i).val - (q i).val))ᗮ
    refine ⟨L.trans K.reflection, ?_⟩
    intro j hj
    rw [LinearIsometryEquiv.trans_apply]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Submodule.reflection_sub (by simp)
    · have hmem : L (p j).val ∈ K := by
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        rw [inner_sub_left, L.inner_map_map, hL j hj, heq, sub_self]
      rw [Submodule.reflection_mem_subspace_eq_self hmem, hL j hj]

/-- In this case interpolation is exact, smooth and distance preserving. -/
theorem smooth_of_no_hemisphere (p q : ι → Sphere n)
    (hpq : ∀ i j, ⟪(p i).val, (p j).val⟫ ≤ ⟪(q i).val, (q j).val⟫)
    (hno : ¬ ∃ e : Sphere n, ∀ i, 0 ≤ ⟪(q i).val, e.val⟫) :
    ∃ f : Sphere n → Sphere n, SmoothOnSphere f ∧ LipschitzWith 1 f ∧ ∀ i, f (p i) = q i := by
  obtain ⟨L, hL⟩ := isometry_of_gram_eq p q (gram_eq_of_no_hemisphere p q hpq hno)
  let f : Sphere n → Sphere n := fun x => ⟨L x.val, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  refine ⟨f, ⟨L, fun x => ⟨L.toContinuousLinearEquiv.contDiff.contDiffAt, rfl⟩⟩, ?_,
    fun i => Subtype.ext (hL i)⟩
  exact LipschitzWith.of_dist_le_mul fun x y => by
    simp only [f, Subtype.dist_eq, L.isometry.dist_eq, NNReal.coe_one, one_mul, le_refl]

end KneserPoulsen
