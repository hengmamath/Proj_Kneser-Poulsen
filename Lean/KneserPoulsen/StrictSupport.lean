module

public import KneserPoulsen.SphereInverse
public import KneserPoulsen.Lift
public import KneserPoulsen.SupportComparison
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
§3.1 and §10.2. The support function after shrinkage

The Euclidean derivative of its degree-one extension represents the
point of contact. The interior point can be chosen independently of
all sufficiently small shrinkages.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure StrictSupport (u : E → ℝ) : Prop where
  homogeneous : Radial.DegreeOne u
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ u x
  convex : ∃ η : ℝ, 0 < η ∧ ConvexOn ℝ univ (fun x => u x - η * ‖x‖)
  interior : ∀ x, x ≠ 0 → ‖fderiv ℝ u x‖ < 1

theorem RegularSupport.strict {u : E → ℝ} (hu : RegularSupport u) (k : ℕ) :
    StrictSupport (fun θ => Lift.u k (u θ)) := by
  have hp := sub_pos.mpr (Lift.ε_lt_one k)
  refine ⟨?_, fun x hx => contDiffAt_const.mul (hu.smooth x hx), ?_, ?_⟩
  · intro t ht x
    dsimp only [Lift.u, smul_eq_mul]
    rw [hu.homogeneous ht.le]
    ring
  · obtain ⟨η, hη, hc⟩ := hu.convex
    refine ⟨(1 - Lift.ε k) * η, mul_pos hp hη, ?_⟩
    simpa only [smul_eq_mul, mul_sub, mul_assoc, Lift.u] using hc.smul hp.le
  · intro x hx
    have h := (hu.smooth x hx).differentiableAt (by simp)
    unfold Lift.u
    rw [(h.hasFDerivAt.const_mul _).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact (mul_le_of_le_one_right hp.le (hu.norm_fderiv_le x)).trans_lt
      (sub_lt_self _ (Lift.ε_pos k))

theorem SupportGap.shrink {u : EuclideanSpace ℝ (Fin (n+1)) → ℝ}
    (h : SupportGap n u) (hu : RegularSupport u) :
    ∃ p : EuclideanSpace ℝ (Fin (n+1)), ‖p‖ < 1 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ θ : Sphere n, ⟪p, θ.val⟫ + r ≤ Lift.u k (u θ.val) := by
  obtain ⟨p, hp, r, hr, hg⟩ := h
  refine ⟨p, hp, r/2, half_pos hr, ?_⟩
  filter_upwards [Lift.tendsto_ε.eventually (gt_mem_nhds (half_pos hr))] with k hk
  intro θ
  have hu' := (abs_le.mp (hu.abs_le θ.val)).2
  rw [norm_eq_of_mem_sphere] at hu'
  unfold Lift.u
  linarith [hg θ, mul_le_of_le_one_right (Lift.ε_pos k).le hu']

namespace StrictSupport

variable {u : E → ℝ} (hu : StrictSupport u) {θ : E}

include hu

theorem diff (hθ : θ ≠ 0) : DifferentiableAt ℝ u θ :=
  (hu.smooth _ hθ).differentiableAt (by simp)

variable [FiniteDimensional ℝ E]

theorem contact (hθ : θ ≠ 0) : ⟪gradient u θ, θ⟫ = u θ := by
  rw [inner_gradient_left, hu.homogeneous.euler (hu.diff hθ)]

theorem norm_contact (hθ : θ ≠ 0) : ‖gradient u θ‖ < 1 := by
  rw [← (toDual ℝ E).norm_map (gradient u θ), toDual_gradient]
  exact hu.interior _ hθ

theorem smooth_gradient (hθ : θ ≠ 0) : ContDiffAt ℝ ∞ (gradient u) θ := by
  let T : StrongDual ℝ E ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv
  exact T.contDiff.contDiffAt.comp θ ((hu.smooth _ hθ).fderiv_right (by simp))

theorem gradient_zero : Radial.DegreeZero (gradient u) := by
  intro t ht x
  by_cases hx : x = 0
  · simp [hx]
  apply (toDual ℝ E).injective
  rw [toDual_gradient, toDual_gradient]
  exact hu.homogeneous.differential ht (hu.diff hx) (hu.diff (smul_ne_zero ht.ne' hx))

theorem abs_lt (hθ : ‖θ‖ = 1) : |u θ| < 1 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  rw [← hu.contact hn]
  exact (abs_real_inner_le_norm _ _).trans_lt (by rw [hθ, mul_one]; exact hu.norm_contact hn)

end StrictSupport
end KneserPoulsen
