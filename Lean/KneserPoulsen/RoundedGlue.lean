module

public import KneserPoulsen.LocalConstraint

/-!
Gluing a local rounded maximum to the background height along a strict boundary inequality.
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

theorem rounded_glue (hδ : 0 < δ) (hb : ∀ z ∈ sphere x r, q z < s z) :
    ∃ f : C(Sphere n,ℝ),
      (∀ z ∈ closedBall x r, f z = roundedMax δ q s z) ∧
      (∀ z ∉ closedBall x r, f z = s z) ∧
      ∀ z, (z ∈ closedBall x r ∧ f =ᶠ[𝓝 z] roundedMax δ q s) ∨ f =ᶠ[𝓝 z] s := by
  classical
  let B := closedBall x r
  let g := roundedMax δ q s
  have he (z) (hz : z ∈ frontier B) : g z = s z :=
    roundedMax_eq hδ (hb z (frontier_closedBall_subset_sphere hz)).le
  let f : C(Sphere n,ℝ) := ⟨B.piecewise g s,continuous_piecewise he
    g.continuous.continuousOn s.continuous.continuousOn⟩
  have hi (z) (hz : z ∈ B) : f z = g z := piecewise_eq_of_mem _ _ _ hz
  have ho (z) (hz : z ∉ B) : f z = s z := piecewise_eq_of_notMem _ _ _ hz
  refine ⟨f,hi,ho,fun z => ?_⟩
  by_cases hz : z ∈ B
  · by_cases hj : B ∈ 𝓝 z
    · exact Or.inl ⟨hz,Eventually.mono hj fun z hz => hi _ hz⟩
    have hf : z ∈ frontier B := ⟨subset_closure hz, by rwa [mem_interior_iff_mem_nhds]⟩
    have hl := hb z (frontier_closedBall_subset_sphere hf)
    right
    filter_upwards [q.continuous.continuousAt.eventually_lt s.continuous.continuousAt hl]
      with y hy
    by_cases h : y ∈ B
    · exact (hi _ h).trans (roundedMax_eq hδ hy.le)
    exact ho _ h
  right
  exact Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hz)
    fun y hy => ho y hy

theorem rounded_competitor (hε : 0 ≤ ε) (ht : t < d)
    (hs : s ∈ (hu.model hp hg hn).relaxedSmooth ε t) (hq : q ∈ heights u)
    (ha : ∀ z ∈ closedBall x r,
      let M := hu.model hp hg hn
      relaxJet (M.jet q z) t ∈ admissibleJets (M.frame z) (M.γ z) ε)
    (hb : ∀ z ∈ sphere x r, q z < s z) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ f ∈ (hu.model hp hg hn).relaxedSmooth ε d,
      (∀ z ∈ closedBall x r, |f z - max (q z) (s z)| ≤ δ) ∧ ∀ z ∉ closedBall x r, f z = s z := by
  filter_upwards [hu.local_max_jet hp hg hn hε ht hq hs,self_mem_nhdsWithin] with δ he hδ
  obtain ⟨f,hi,ho,hg'⟩ := rounded_glue hδ hb
  refine ⟨f,hu.relaxed_local hp hg hn _ _ f ?_,?_,ho⟩
  · intro z
    rcases hg' z with ⟨hz,h⟩ | h
    · exact ⟨_,hu.roundedMax_mem hp hg hn δ hq hs.1,h,he z (ha _ hz)⟩
    exact ⟨s,hs.1,h,((hu.model hp hg hn).relaxedSmooth_mono
      (hu.regular_frames hp hg hn).unit hε ht.le hs).2 z⟩
  intro z hz
  rw [hi _ hz]
  exact roundedMax_close hδ _ _ _

end StrictSupport
end KneserPoulsen
