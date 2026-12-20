module

public import KneserPoulsen.HeightValue
public import KneserPoulsen.LowerMinimum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# §§8.2 and 9.1. Upper bounds control both signs

On each smooth arc it suffices to differentiate the Wronskian with sin.
The arc need not minimize distance. Uniform approximation transfers the
result without differentiating the nonsmooth height.
-/

@[expose] public section
noncomputable section
open Set Filter Metric Real
open scoped Topology

namespace KneserPoulsen

theorem endpoint_sum_nonneg {f g h : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 π, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 π, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc 0 π, 0 ≤ h t + f t) :
    0 ≤ f π + f 0 := by
  let F := fun t => sin t * g t - cos t * f t
  have hd (t) (ht : t ∈ Icc 0 π) : HasDerivAt F (sin t * (h t + f t)) t := by
    unfold F
    convert ((hasDerivAt_sin t).mul (hg t ht)).sub ((hasDerivAt_cos t).mul (hf t ht)) using 1
    ring
  have hm : MonotoneOn F (Icc 0 π) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd _ (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => mul_nonneg (sin_nonneg_of_mem_Icc (interior_subset ht))
        (hh _ (interior_subset ht)))
  have he := hm (left_mem_Icc.mpr pi_pos.le) (right_mem_Icc.mpr pi_pos.le) pi_pos.le
  simp [F] at he
  linarith

variable {n : ℕ} {A : Set C(Sphere n, ℝ)} {s : C(Sphere n, ℝ)}

/-- Uniform approximation by heights admitting an arc of length π from
each point with the differential inequality along it. -/
def GeodesicBounds (A : Set C(Sphere n, ℝ)) : Prop :=
  ∀ s ∈ A, ∀ δ : ℝ, 0 < δ → ∃ u : C(Sphere n, ℝ), dist u s < δ ∧
    ∀ θ, ∃ γ : ℝ → Sphere n, γ 0 = θ ∧ ∃ g h : ℝ → ℝ,
      (∀ t ∈ Icc 0 π, HasDerivAt (fun r => u (γ r)) (g t) t) ∧
      (∀ t ∈ Icc 0 π, HasDerivAt g (h t) t) ∧
      (∀ t ∈ Icc 0 π, 0 ≤ h t + u (γ t))

namespace GeodesicBounds

theorem neg_le_upper (P : GeodesicBounds A) (hs : s ∈ A) {M : ℝ} (hM : ∀ θ, s θ ≤ M)
    (θ) : -s θ ≤ M := by
  by_contra! h
  obtain ⟨u, hu, ha⟩ := P _ hs _ (half_pos (sub_pos.mpr h))
  obtain ⟨γ, hγ, g, d, hg, hd, he⟩ := ha θ
  have he' := endpoint_sum_nonneg hg hd he
  rw [hγ] at he'
  have hu' (x) : u x - s x < (-s θ - M) / 2 := by
    have hdist := (ContinuousMap.dist_apply_le_dist (f := u) (g := s) x).trans_lt hu
    rw [Real.dist_eq] at hdist
    exact (abs_lt.mp hdist).2
  linarith [hu' θ, hu' (γ π), hM (γ π)]

theorem norm_le_upper (P : GeodesicBounds A) (hs : s ∈ A) {M : ℝ} (hM : ∀ θ, s θ ≤ M) :
    ‖s‖ ≤ M := by
  have hθ : Nonempty (Sphere n) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  obtain ⟨θ⟩ := hθ
  have hm : 0 ≤ M := by linarith [hM θ, P.neg_le_upper hs hM θ]
  refine (s.norm_le hm).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨neg_le.mp (P.neg_le_upper hs hM x), hM x⟩

end GeodesicBounds

/-- The precise consequence of the geodesic argument used by the
compactness and boundary proofs. It can also be proved by the maximum
principle for the first derivatives of a homogeneous height. -/
def UpperBoundControlsNorm (A : Set C(Sphere n, ℝ)) : Prop :=
  ∀ ⦃s⦄, s ∈ A → ∀ ⦃M : ℝ⦄, (∀ θ, s θ ≤ M) → ‖s‖ ≤ M

theorem GeodesicBounds.controls (P : GeodesicBounds A) : UpperBoundControlsNorm A :=
  fun _ hs _ hM => P.norm_le_upper hs hM

theorem UpperBoundControlsNorm.compact_below (P : UpperBoundControlsNorm A)
    (hc : ∀ r : ℝ, 0 < r → IsCompact (A ∩ closedBall 0 r)) (M : ℝ) :
    IsCompact {s ∈ A | ∀ θ, s θ ≤ M} := by
  have h : {s ∈ A | ∀ θ, s θ ≤ M} =
      (A ∩ closedBall 0 (|M| + 1)) ∩ {s : C(Sphere n, ℝ) | ∀ θ, s θ ≤ M} := by
    ext s
    refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [mem_closedBall, dist_zero_right]
    exact (P h.1 h.2).trans ((le_abs_self _).trans (lt_add_one _).le)
  rw [h]
  exact (hc _ (by positivity)).inter_right (isClosed_heights_below (ContinuousMap.const _ M))

theorem GeodesicBounds.compact_below (P : GeodesicBounds A)
    (hc : ∀ r : ℝ, 0 < r → IsCompact (A ∩ closedBall 0 r)) (M : ℝ) :
    IsCompact {s ∈ A | ∀ θ, s θ ≤ M} :=
  P.controls.compact_below hc M

end KneserPoulsen
