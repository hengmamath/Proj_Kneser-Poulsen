module

public import KneserPoulsen.SphereRestriction
public import KneserPoulsen.ProxParameter

/-!
Joint continuity of the quadratic extension and its proximal coordinates.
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

open Metric

theorem direction_continuousAt {x : Space (n+1)} (hx : x ≠ 0) :
    ContinuousAt direction x := by
  rw [ContinuousAt,tendsto_subtype_rng,direction_val hx]
  exact (smooth_normalize hx).continuousAt.tendsto.congr'
    ((eventually_ne_nhds hx).mono fun _ h => (direction_val h).symm)

theorem liftTwo_bound (u : Space (n+1) → ℝ) (s : C(Sphere n,ℝ)) (x : Space (n+1)) :
    |liftTwo u s x| ≤ ‖s‖ * ‖x‖^2 := by
  have hr : r u x ≤ ‖x‖ :=
    (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg (u x)))).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hr' : 0 ≤ r u x := Real.sqrt_nonneg _
  have h := s.norm_coe_le_norm (direction x)
  rw [Real.norm_eq_abs] at h
  rw [liftTwo,extension,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr']
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hr h (abs_nonneg _) (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

theorem liftTwo_continuous (hu : StrictSupport u) : Continuous (Function.uncurry (liftTwo u)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,x⟩
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,show Function.uncurry (liftTwo u) (s,0) = 0 from by simp [liftTwo],
      tendsto_zero_iff_norm_tendsto_zero]
    have ht : Continuous (fun q : C(Sphere n,ℝ) × Space (n+1) => ‖q.1‖ * ‖q.2‖^2) :=
      continuous_fst.norm.mul (continuous_snd.norm.pow 2)
    have hb (q : C(Sphere n,ℝ) × Space (n+1)) :
        ‖Function.uncurry (liftTwo u) q‖ ≤ ‖q.1‖ * ‖q.2‖^2 := by
      rw [Real.norm_eq_abs];exact liftTwo_bound u q.1 q.2
    exact squeeze_zero (fun _ => norm_nonneg _) hb (by simpa using! ht.tendsto (s,0))
  have hd := (direction_continuousAt hx).comp
    (continuous_snd.continuousAt (x := (s,x)))
  have hr : ContinuousAt (r u ∘ Prod.snd) (s,x) :=
    (hu.r_smooth hx).continuousAt.comp (continuous_snd.continuousAt (x := (s,x)))
  exact continuous_snd.continuousAt.norm.mul (hr.mul (continuous_fst.continuousAt.eval hd))

end StrictSupport
end KneserPoulsen
