module

public import KneserPoulsen.Translations

/-!
§8.1. Uniform length bounds on the full compact set of causal directions.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u)

def causalHeight (c y : Space (n+1)) := hu.translation (rest (-c) y 1) (time (-c) y 1)

theorem causalHeight_mem (c y : Space (n+1)) : hu.causalHeight c y ∈ heights u :=
  hu.translation_mem _ _

theorem causal_norm (c y : Space (n+1)) :
    ‖rest (-c) y 1‖^2 = ‖y‖^2 - 1 + time (-c) y 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,rest_inner,real_inner_self_eq_norm_sq,one_mul,sq (time _ _ _)]

theorem causal_time_pos (c v : Space (n+1)) {y : Space (n+1)} (hy : ‖y‖ ≤ 1) :
    0 < time v (rest (-c) y 1) (time (-c) y 1) := by
  have h₁ : 0 < time (-c) y 1 := by
    rw [time,mul_one]
    exact sub_pos.mpr (inner_lt_κ _ hy)
  have h₂ : ‖rest (-c) y 1‖ ≤ time (-c) y 1 := by
    apply le_of_sq_le_sq _ h₁.le
    rw [causal_norm]
    linarith [pow_le_one₀ (norm_nonneg y) hy (n := 2)]
  refine sub_pos.mpr ((real_inner_le_norm _ _).trans_lt ?_)
  exact (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right (norm_lt_jetLength v) h₁)

theorem causal_bounds_aux {X : Type} [TopologicalSpace X] [CompactSpace X]
    {v : X → Space (n+1)} (hv' : Continuous v) (c : Space (n+1)) :
    ∃ l R : ℝ, 0 < l ∧ ∀ y : Space (n+1), ‖y‖ ≤ 1 → ∀ x : X,
      time (v x) (rest (-c) y 1) (time (-c) y 1) ∈ Icc l R := by
  let K := Metric.closedBall (0 : Space (n+1)) 1 ×ˢ (univ : Set X)
  let F := fun q : Space (n+1) × X =>
    time (v q.2) (rest (-c) q.1 1) (time (-c) q.1 1)
  have hc : Continuous F := by
    have hv : Continuous (fun q : Space (n+1) × X => v q.2) :=
      hv'.comp continuous_snd
    unfold F time rest
    exact ((continuous_κ.comp hv).mul ((continuous_const.mul continuous_const).sub
      (continuous_const.inner continuous_fst))).sub
      (hv.inner (((boostLinear (-c)).continuous.comp continuous_fst).sub continuous_const))
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨l,hl,he⟩ := hK.exists_forall_le' hc.continuousOn
    (fun q hq => causal_time_pos c (v q.2) (y := q.1) (by simpa only [Metric.mem_closedBall,dist_zero_right] using hq.1))
  obtain ⟨R,hr⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨l,R,hl,fun y hy x => ?_⟩
  have hx : (y,x) ∈ K := ⟨by simpa using hy,mem_univ _⟩
  exact ⟨he (y,x) hx,(Real.le_norm_self (F (y,x))).trans (hr (y,x) hx)⟩

theorem causal_jet (c y : Space (n+1)) (x : Sphere n) (D : Frame u x.val)
    {a : ℝ} (ha : ‖y‖^2 + a^2 ≤ 1) :
    ‖(D.jet (extension u (hu.causalHeight c y))).1‖^2 + a^2 ≤
      time (N u x.val) (rest (-c) y 1) (time (-c) y 1) ^ 2 := by
  rw [causalHeight,hu.translation_normal_norm,causal_norm]
  linarith
end StrictSupport
end KneserPoulsen
