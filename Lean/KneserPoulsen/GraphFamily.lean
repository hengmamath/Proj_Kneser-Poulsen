module

public import KneserPoulsen.UniformTwo
public import KneserPoulsen.GraphCore

/-!
A compact family of heights on which one proximal parameter works at all levels up to b.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

structure GraphFamily (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p)
    (hn : 2 ≤ n) (ε b : ℝ) where
  floor : 0 ≤ ε
  M : ℝ
  K : ℝ
  δ : ℝ
  bound : 0 < K
  pos : 0 < δ
  small : δ * K ≤ 1/4
  control : ∀ s ∈ (hu.model hp hg hn).relaxedSmooth ε b, ‖s‖ ≤ M → TwoBound (liftTwo u s) K

def family (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (b M : ℝ) : GraphFamily hu hp hg hn ε b := by
  let K := (hu.uniform_two hp hg hn hε b M).choose
  have hk : 0 < K := (hu.uniform_two hp hg hn hε b M).choose_spec.1
  exact ⟨hε,M,K,1/4/K,hk,by positivity,(div_mul_cancel₀ _ hk.ne').le,
    (hu.uniform_two hp hg hn hε b M).choose_spec.2⟩

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

def smooth (t : ℝ) : Set C(Sphere n,ℝ) :=
  (hu.model hp hg hn).relaxedSmooth ε t ∩ closedBall 0 G.M

def domain (t : ℝ) := closure (G.smooth t)

theorem smooth_mono : Monotone G.smooth := fun _ _ ht =>
  fun _ hs => ⟨(hu.model hp hg hn).relaxedSmooth_mono
    (hu.regular_frames hp hg hn).unit G.floor ht hs.1, hs.2⟩

theorem monotone : Monotone G.domain := fun _ _ ht => closure_mono (G.smooth_mono ht)

theorem domain_subset (t : ℝ) :
    G.domain t ⊆ (hu.model hp hg hn).relaxedClass ε t ∩ closedBall 0 G.M :=
  closure_minimal (fun _ h => ⟨subset_closure h.1,h.2⟩)
    (((hu.model hp hg hn).relaxedClass_closed _ _).inter isClosed_closedBall)

theorem compact (t : ℝ) : IsCompact (G.domain t) :=
  (hu.relaxed_compact hp hg hn G.floor t 0 G.M).of_isClosed_subset isClosed_closure (G.domain_subset t)

theorem mem (hs : s ∈ (hu.model hp hg hn).relaxedClass ε t) (hM : ‖s‖ < G.M) :
    s ∈ G.domain t := by
  have hm : closedBall (0 : C(Sphere n,ℝ)) G.M ∈ 𝓝 s :=
    mem_of_superset (isOpen_ball.mem_nhds (by rwa [mem_ball,dist_zero_right])) ball_subset_closedBall
  exact mem_closure_iff_nhdsWithin_neBot.mpr
    (by
      rw [smooth,← nhdsWithin_restrict' _ hm]
      exact mem_closure_iff_nhdsWithin_neBot.mp hs)

theorem two (hs : s ∈ G.smooth b) : TwoBound (liftTwo u s) G.K :=
  G.control s hs.1 (by simpa using hs.2)

theorem proximal (hs : s ∈ G.domain b) : Proximal (liftTwo u s) G.δ :=
  proximal_closure (liftTwo_continuous hu) (fun _ h => (G.two h).proximal G.pos G.small) hs

end GraphFamily
end StrictSupport
end KneserPoulsen
