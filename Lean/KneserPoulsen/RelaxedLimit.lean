module

public import KneserPoulsen.ScalarComposition

/-!
Closedness when both the relaxation parameter and the height vary.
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


variable (hf : P.RegularFrames) (hl : P.LinearHeights)
  (hε : 0 ≤ ε) (hz : ∃ η : ℝ, 0 < η ∧ P.z ∈ P.relaxedSmooth ε (-η))

include hf hl hε

/-- A strict lower barrier is enough for right continuity at this particular
relaxation. No relation between the density floor and the height z is needed. -/
theorem relaxed_right_of_barrier
    (hb : ∃ r < t, (P.relaxedClass ε r).Nonempty)
    (hs : ∀ d : ℝ, t < d → s ∈ P.relaxedClass ε d) :
    s ∈ P.relaxedClass ε t := by
  obtain ⟨r, hr, k, hk⟩ := hb
  have hlim : Tendsto (fun a : ℝ => (1-a) • s + a • k) (𝓝[>] 0) (𝓝 s) := by
    have hc : Continuous (fun a : ℝ => (1-a) • s + a • k) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine (P.relaxedClass_closed _ _).mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
  have h := P.relaxedClass_mix hl hε
    (hs (t+a*(t-r)) (lt_add_of_pos_right _ (mul_pos ha.1 (sub_pos.mpr hr)))) hk
    (sub_nonneg.mpr ha.2.le) ha.1.le (sub_add_cancel 1 a)
  refine P.relaxedClass_mono hf.unit hε ?_ h
  nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hr.le)]

include hz

theorem relaxed_right (ht : 0 ≤ t) (hs : ∀ d : ℝ, t < d → s ∈ P.relaxedClass ε d) :
    s ∈ P.relaxedClass ε t := by
  obtain ⟨η,hη,hz⟩ := hz
  exact P.relaxed_right_of_barrier hf hl hε
    ⟨-η, (neg_neg_of_pos hη).trans_le ht, P.z, subset_closure hz⟩ hs

theorem relaxed_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → C(Sphere n, ℝ)} {r : ι → ℝ} (ht : 0 ≤ t)
    (hu : Tendsto f l (𝓝 s)) (hr : Tendsto r l (𝓝 t))
    (hs : ∀ᶠ i in l, f i ∈ P.relaxedClass ε (r i)) : s ∈ P.relaxedClass ε t := by
  refine P.relaxed_right hf hl hε hz ht (fun a ha => ?_)
  refine (P.relaxedClass_closed _ _).mem_of_tendsto hu ?_
  filter_upwards [hs,hr.eventually_lt_const ha] with i hi hi'
  exact P.relaxedClass_mono hf.unit hε hi'.le hi

theorem relaxed_joint_closed :
    IsClosed {p : C(Sphere n, ℝ) × ℝ | 0 ≤ p.2 ∧ p.1 ∈ P.relaxedClass ε p.2} := by
  refine isClosed_of_closure_subset (fun p hp => ?_)
  obtain ⟨f,hf',ht⟩ := mem_closure_iff_seq_limit.mp hp
  have ht' := ge_of_tendsto' ht.snd_nhds (fun i => (hf' i).1)
  exact ⟨ht',P.relaxed_limit hf hl hε hz ht' ht.fst_nhds ht.snd_nhds
    (.of_forall fun i => (hf' i).2)⟩

end SmoothShifts
end KneserPoulsen
