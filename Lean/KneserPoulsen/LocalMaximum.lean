module

public import KneserPoulsen.RoundedGlue

/-!
Closure under a maximum with a local smooth admissible test in a ball.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


open scoped Matrix.Norms.L2Operator
open Garding
open Metric

variable {q w k v : C(Sphere n,ℝ)} {ε t d δ c : ℝ} {x : Sphere n}

variable {r : ℝ}

theorem boundary_separation (hb : ∀ z ∈ sphere x r, q z < s z) :
    ∀ᶠ f : C(Sphere n,ℝ) in 𝓝 s, ∀ z ∈ sphere x r, q z < f z := by
  refine (isCompact_sphere x r).eventually_forall_of_forall_eventually fun z hz => ?_
  exact ((q.continuous.comp continuous_snd).continuousAt.eventually_lt
    continuous_eval.continuousAt (hb z hz))

theorem max_difference {a b c : ℝ} : |max c a - max c b| ≤ |a-b| := by
  rw [abs_le]
  have h := abs_nonneg (a-b)
  obtain ⟨hl,hu⟩ := abs_le.mp (le_refl |a-b|)
  constructor
  · rw [le_sub_iff_add_le,add_max]
    exact max_le (by linarith [le_max_left c a]) (by linarith [le_max_right c a])
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left c b]) (by linarith [le_max_right c b])

theorem local_maximum (hε : 0 ≤ ε)
    (hbar : ∃ r < t, ((hu.model hp hg hn).relaxedClass ε r).Nonempty)
    (hs : s ∈ (hu.model hp hg hn).relaxedClass ε t) (hq : q ∈ heights u)
    (ha : ∀ z ∈ closedBall x r,
      let M := hu.model hp hg hn
      relaxJet (M.jet q z) t ∈ admissibleJets (M.frame z) (M.γ z) ε)
    (hb : ∀ z ∈ sphere x r, q z < s z)
    (hi : ∀ z ∈ closedBall x r, w z = max (s z) (q z))
    (ho : ∀ z ∉ closedBall x r, w z = s z) :
    w ∈ (hu.model hp hg hn).relaxedClass ε t := by
  let M := hu.model hp hg hn
  refine M.relaxed_right_of_barrier (hu.regular_frames hp hg hn)
    (hu.model_linear hp hg hn) hε hbar ?_
  intro d hd
  apply Metric.mem_closure_iff.mpr
  intro ρ hρ
  obtain ⟨g,hg₁,hg₂⟩ := mem_closure_iff_seq_limit.mp hs
  obtain ⟨i,hi₁,hi₂⟩ := ((hg₂.eventually (boundary_separation hb)).and
    (hg₂.eventually (ball_mem_nhds _ (half_pos hρ)))).exists
  obtain ⟨δ,⟨f,hf,hf₁,hf₂⟩,_,hδ⟩ := ((hu.rounded_competitor hp hg hn hε hd (hg₁ i) hq ha hi₁).and
    (Ioo_mem_nhdsGT (half_pos hρ))).exists
  refine ⟨f,hf,?_⟩
  rw [dist_comm,ContinuousMap.dist_lt_iff hρ]
  intro z
  have hdist : |g i z - s z| < ρ/2 := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist z).trans_lt hi₂
  rw [Real.dist_eq]
  by_cases hz : z ∈ closedBall x r
  · rw [hi z hz,max_comm]
    exact (abs_sub_le _ (max (q z) (g i z)) _).trans_lt (by
      linarith [hf₁ z hz,max_difference (c := q z) (a := g i z) (b := s z)])
  rw [ho z hz,hf₂ z hz]
  exact hdist.trans (half_lt_self hρ)

end StrictSupport
end KneserPoulsen
