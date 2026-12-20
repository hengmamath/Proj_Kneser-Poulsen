module

public import KneserPoulsen.TrialDisplacement

/-!
Reduction of both main theorems to the remaining local relaxation and obstacle inputs on each fixed geometry.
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



open Observer

def levelCost (k : ℕ) :=
  let := hu.volume_finite
  let M := hu.model hp hg hn
  correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) (M.level k)

structure ObstacleInputs : Prop where
  relaxation : let M := hu.model hp hg hn
    ∀ k, ∀ s ∈ M.closedClass (M.level k), hu.ObstacleRelaxation hp hg hn k s
  boundary : let M := hu.model hp hg hn
    ∀ s ∈ closure M.admissible, ∀ᶠ k in atTop, ∀ t ∈ Icc (0:ℝ) 1,
      s+t • M.z ∈ frontier (obstacles (M.closedClass (M.level k))) →
      BoundaryInput (M.closedClass (M.level k)) (hu.levelCost hp hg hn k) M.z (s+t • M.z)
  projection : let M := hu.model hp hg hn
    ∀ s ∈ closure M.admissible, ∀ i, ∀ k ∈ M.closedClass (M.level i), (∀ x, k x < s x) →
      ∀ L : Observer.Parameters n →L[ℝ] C(Sphere n, ℝ), (∀ x, L x ∈ M.smooth) →
      ∀ᶠ x in 𝓝 0, ∀ r ∈ Ioo (0:ℝ) 1, (1-r) • k + r • M.z ≤ s + (scalar n x • s + L x) →
        ProjectionData (closure M.admissible) (M.B (dVg u)) ((1-r) • k + r • M.z)
          (s + (scalar n x • s + L x))

theorem observer_of_obstacles (h : hu.ObstacleInputs hp hg hn)
    {c D : ℝ → ℝ} {hc : ∀ t, 0 < t → 0 < c t}
    (hb : (hu.thresholdData hp hg hn c D hc).BoundaryConditions)
    {α β δ : ℝ} (hα : IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α)
    {a : C(Sphere n, ℝ)} {Q : C(Sphere n, Space (n+1))} (ho : hu.ObserverGeometry p a Q β δ) :
    (hu.heightTheory hp hg hn hb).ObserverInputs a Q α β δ := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  intro v f hf _
  refine ⟨?_,ho.variations hp hg hn hα _ rfl v hf.1 hf.2⟩
  intro i k hk hks
  have hm (x : Parameters n) : smoothMap a Q x ∈ M.smooth :=
    M.add_smooth hl (M.smul_smooth hl ho.smooth x.2.1) (ho.component_mem x.2.2)
  filter_upwards [(displacement_limit v).eventually
    (h.projection f hf.1 i k hk hks (smoothMap a Q) hm)] with z hz
  rw [trial_displacement a Q (s := f) v z,variation_def]
  exact hz

end StrictSupport

open StrictSupport

def AllObstacleInputs (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (u : Space (n+1) → ℝ) (hu : StrictSupport u)
    (p : Space (n+1)) (hp : ‖p‖ < 1) (hg : Separated u p), hu.ObstacleInputs hp hg hn

theorem model_of_obstacles (h : AllObstacleInputs n) : ModelInputs n := by
  intro hn u hu p hp hg
  have ha := h hn u hu p hp hg
  obtain ⟨c,D,hc,hd⟩ := hu.causal_constants hp hg hn
  have hb := hu.boundary_of_relaxation hp hg hn hc hd
    (fun i f hf _ => ha.relaxation i f hf.1) ha.boundary
  exact ⟨c,D,hc,hb,fun _ _ _ hα _ _ _ _ _ ho =>
    hu.observer_of_obstacles hp hg hn ha hb hα ho⟩

theorem both_of_obstacles (h : ∀ n : ℕ, 2 ≤ n → AllObstacleInputs n) : TheoremA ∧ TheoremB :=
  both_of_model fun n hn => model_of_obstacles (h n hn)

end KneserPoulsen
