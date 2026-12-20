module

public import KneserPoulsen.RelaxedMargin

/-!
Uniform perturbation of the control inequalities with no bound on the old Hessian.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open scoped RealInnerProductSpace

variable {B : Matrix (Fin n) (Fin n) ℝ} {u v w : HeightJet n} {L α β ρ : ℝ}


theorem compact_eventually_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hk : IsCompact K) {b : X} {F G : X × Y → ℝ}
    (hf : ContinuousOn F (univ ×ˢ K)) (hg : ContinuousOn G (univ ×ˢ K))
    (h : ∀ x ∈ K, F (b,x) < G (b,x)) :
    ∀ᶠ a in 𝓝 b, ∀ x ∈ K, F (a,x) < G (a,x) := by
  have he : ∀ᶠ a in 𝓝 b, ∀ x ∈ K, x ∈ K → F (a,x) < G (a,x) := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have he := (hf (b,x) ⟨mem_univ _,hx⟩).eventually_lt
      (hg (b,x) ⟨mem_univ _,hx⟩) (h x hx)
    filter_upwards [eventually_nhdsWithin_iff.mp he] with p hp hpx
    exact hp ⟨mem_univ _,hpx⟩
  exact he.mono fun _ ha _ hx => ha _ hx hx

open Metric

theorem control_stability (hn : 2 ≤ n)
    {K : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)} (hk : IsCompact K)
    (hu : ∀ p ∈ K, IsUnit p.1 ∧ 0 < p.2) (hε : 0 ≤ ε) (ht : t < d) (R : ℝ) :
    ∀ᶠ q : ℝ × ℝ × HeightJet n in 𝓝 (1,ε,0), 0 < q.1 ∧
      ∀ p ∈ K, ∀ x : FirstJet n, ‖x‖ ≤ R → ∀ C ∈ controls n,
        φ p.1 p.2 (max q.2.1 0) (q.1 • x + q.2.2.1) C - d <
          q.1 * (φ p.1 p.2 ε x C - t) + pairing C q.2.2.2 := by
  let S := K ×ˢ (closedBall (0 : FirstJet n) R ×ˢ controls n)
  have hs : IsCompact S := hk.prod ((isCompact_closedBall _ _).prod (compact_controls n))
  let F := fun z : (ℝ × ℝ × HeightJet n) ×
      ((Matrix (Fin n) (Fin n) ℝ × ℝ) × FirstJet n × Matrix (Fin n) (Fin n) ℝ) =>
    φ z.2.1.1 z.2.1.2 (max z.1.2.1 0) (z.1.1 • z.2.2.1 + z.1.2.2.1) z.2.2.2 - d
  let G := fun z : (ℝ × ℝ × HeightJet n) ×
      ((Matrix (Fin n) (Fin n) ℝ × ℝ) × FirstJet n × Matrix (Fin n) (Fin n) ℝ) =>
    z.1.1 * (φ z.2.1.1 z.2.1.2 ε z.2.2.1 z.2.2.2 - t) + pairing z.2.2.2 z.1.2.2.2
  have hf : ContinuousOn F (univ ×ˢ S) :=
    (continuousOn_φ (s := (univ : Set (ℝ × ℝ × HeightJet n)) ×ˢ S) hn continuous_snd.fst.fst.continuousOn continuous_snd.fst.snd.continuousOn
      (continuous_fst.snd.fst.max continuous_const).continuousOn
      ((continuous_fst.fst.smul continuous_snd.snd.fst).add continuous_fst.snd.snd.fst).continuousOn
      continuous_snd.snd.snd.continuousOn (fun _ h => (hu _ h.2.1).1)
      (fun _ h => (hu _ h.2.1).2) (fun _ _ => le_max_right _ _) (fun _ h => h.2.2.2)).sub
        continuousOn_const
  have hg : ContinuousOn G (univ ×ˢ S) :=
    (continuous_fst.fst.continuousOn.mul ((continuousOn_φ (s := (univ : Set (ℝ × ℝ × HeightJet n)) ×ˢ S) hn
      continuous_snd.fst.fst.continuousOn continuous_snd.fst.snd.continuousOn
      continuousOn_const continuous_snd.snd.fst.continuousOn continuous_snd.snd.snd.continuousOn
      (fun _ h => (hu _ h.2.1).1) (fun _ h => (hu _ h.2.1).2)
      (fun _ _ => hε) (fun _ h => h.2.2.2)).sub continuousOn_const)).add
        (pairing_continuous continuous_snd.snd.snd continuous_fst.snd.snd.snd).continuousOn
  have he : ∀ x ∈ S, F ((1,ε,0),x) < G ((1,ε,0),x) := by
    rintro ⟨p,x,C⟩ _
    simp [F,G,max_eq_left hε,ht]
  have hq : ∀ᶠ q : ℝ × ℝ × HeightJet n in 𝓝 (1,ε,0), 0 < q.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [hq,compact_eventually_lt hs hf hg he] with q hq h
  refine ⟨hq,fun p hp x hx C hC => h (p,x,C) ⟨hp,?_,hC⟩⟩
  simpa using hx

end KneserPoulsen
