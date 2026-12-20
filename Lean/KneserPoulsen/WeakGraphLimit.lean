module

public import KneserPoulsen.GraphIntegrand

/-!
Weak continuity of the actual graph density against integrable tests and continuous tests at the foot point.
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

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

variable {A B : Space (n+1) →L[ℝ] Space (n+1)}
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

open Annulus WeakJacobian
open scoped NNReal ENNReal

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {f : X → C(Sphere n,ℝ)} {a : X → ℝ} {ψ : Space (n+1) → ℝ}

theorem weak_pairing (hf : ContinuousOn f S) (hm : MapsTo f S (G.domain b))
    (ha : ContinuousOn a S) (k : C(Sphere n,ℝ)) (hψ : Integrable ψ (base n)) :
    ContinuousOn (fun z => ∫ y, ψ y *
      (k (G.point (f z) y) * G.density (a z) (f z) y) ∂base n) S := by
  let B := fun z y A => k (G.point (f z) y) * G.integrand (a z) (f z) y A
  apply continuous_weak (m := volume) (B := B) (K := 2) (P := fun z => G.P (f z))
    (compact_shell n) (fun _ h => G.lipschitz (hm h)) (fun y => (G.continuous_P y).comp hf hm)
    _ (fun _ _ _ _ => (G.stable_integrand _ _ _).smul _) hψ
  let T := S ×ˢ (shell n ×ˢ closedBall (0 : Space (n+1) →L[ℝ] Space (n+1)) (2:ℝ))
  have h₁ : ContinuousOn (fun z => f z.1) T :=
    hf.comp continuousOn_fst (fun _ h => h.1)
  have h₂ : ContinuousOn (fun z => a z.1) T :=
    ha.comp continuousOn_fst (fun _ h => h.1)
  have h₃ : MapsTo (fun z => f z.1) T (G.domain b) := fun _ h => hm h.1
  have h₄ : ∀ z ∈ T, z.2.1 ≠ 0 := fun _ h => Annulus.ne_zero h.2.1
  have hc := G.joint_point h₁ continuousOn_snd.fst h₃ h₄
  have hd := G.joint_integrand h₁ continuousOn_snd.fst h₃ h₄ h₂ continuousOn_snd.snd
  simpa only [B,Function.comp_def,Pi.mul_def,NNReal.coe_ofNat] using!
    (k.continuous.comp_continuousOn hc).mul hd

theorem weak_density (hf : ContinuousOn f S) (hm : MapsTo f S (G.domain b))
    (ha : ContinuousOn a S) (hψ : Integrable ψ (base n)) :
    ContinuousOn (fun z => ∫ y, ψ y * G.density (a z) (f z) y ∂base n) S := by
  simpa using G.weak_pairing hf hm ha 1 hψ

theorem continuous_action (k : C(Sphere n,ℝ)) (t : ℝ) :
    ContinuousOn (fun s => ∫ y, k (G.point s y) * G.density t s y ∂base n) (G.domain b) := by
  simpa only [one_mul] using! G.weak_pairing continuousOn_id (mapsTo_id (G.domain b))
    (continuousOn_const (c := t)) k (integrable_const (μ := base n) (1:ℝ))

end GraphFamily
end StrictSupport
end KneserPoulsen
