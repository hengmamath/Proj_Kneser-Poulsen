module

public import KneserPoulsen.ParameterBall

/-!
The corrected cost has the prescribed Hessian and signed trace on the full admissible closure.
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



def parameterCost (s : C(Sphere n, ℝ)) (ε : ℝ) (x : Space (n+3)) :=
  let := hu.volume_finite
  (-correctedCost ((hu.model hp hg hn).B (dVg u)) (heightIntegral (dVg u)) ε
    (s+hu.parameterMap (timeAxis p) s x))

theorem parameter_derivatives (hs : s ∈ closure (hu.model hp hg hn).admissible) (ε : ℝ) :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    let F := hu.parameterCost hp hg hn s ε
    let T := hu.parameterMap (timeAxis p) s
    ContDiffAt ℝ 2 F 0 ∧
      (∀ v, fderiv ℝ F 0 v = M.correctedVariation (dVg u) ε s (T v)) ∧
      ∀ v w, fderiv ℝ (fderiv ℝ F) 0 v w =
        M.mixedVariation (dVg u) s (parameterScale n v) (hu.parameterHeight (timeAxis p) v) (T w) := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  have hm (v : Space (n+3)) : hu.parameterHeight (timeAxis p) v ∈ M.smooth := by
    rw [hu.parameterHeight_def]
    exact M.add_smooth hl (M.smul_smooth hl M.z_smooth _) (hu.spatialHeight_mem _ _)
  exact M.parameter_hessian (dVg u) hl hv hd hb (hu.parameterMap_def (timeAxis p) s) hm
    (r := 0) (by rw [M.translated_zero]; exact hs) ε

theorem signed_hessian (hs : s ∈ closure (hu.model hp hg hn).admissible) (ε : ℝ) :
    let M := hu.model hp hg hn
    let H := fderiv ℝ (fderiv ℝ (hu.parameterCost hp hg hn s ε)) 0
    let e₀ : Space (n+3) := EuclideanSpace.single 0 1
    let e : Fin (n+2) → Space (n+3) := fun i => EuclideanSpace.single i.succ 1
    (-H e₀ e₀) + (∑ i, H (e i) (e i)) = -((n:ℝ)+1)*M.variation (dVg u) s s := by
  intro M H e₀ e
  let c := timeAxis p
  let w := fun i => hu.spatialHeight c (EuclideanSpace.basisFun (Fin (n+1)) ℝ i)
  have hd := (hu.parameter_derivatives hp hg hn hs ε).2.2
  have h₀ : H e₀ e₀ = M.mixedVariation (dVg u) s 0 M.z M.z := by
    unfold H e₀
    rw [hd,(hu.parameter_time c).1,(hu.parameter_time c).2,hu.parameterMap_time]
    rfl
  have h₁ (i : Fin (n+1)) : H (e i.castSucc) (e i.castSucc) =
      M.mixedVariation (dVg u) s 0 (w i) (w i) := by
    unfold H e
    rw [hd,(hu.parameter_space c i).1,(hu.parameter_space c i).2,hu.parameterMap_space]
  have h₂ : H (e (Fin.last (n+1))) (e (Fin.last (n+1))) =
      M.mixedVariation (dVg u) s 1 0 s := by
    unfold H e
    rw [hd,(hu.parameter_last c).1,(hu.parameter_last c).2,hu.parameterMap_last]
  rw [Fin.sum_univ_castSucc,h₀,h₂,← add_assoc]
  simp_rw [h₁]
  exact hu.extended_trace hp hg hn hs (EuclideanSpace.basisFun _ _)

def CausalConstants (c D : ℝ → ℝ) : Prop :=
  let M := hu.model hp hg hn
  ∀ t : ℝ, 0 < t → ∀ f ∈ closure M.admissible, ∀ (y : Space (n+1)) (a : ℝ),
    ‖y‖^2+a^2 ≤ 1 →
    c t*M.mass (dVg u) (f+t • M.z) - D t*M.mass (dVg u) f ≤
      M.mixedVariation (dVg u) f a (hu.causalHeight (timeAxis p) y) M.z

theorem causal_constants : ∃ c D : ℝ → ℝ, (∀ t, 0 < t → 0 < c t) ∧
    hu.CausalConstants hp hg hn c D := by
  have h := fun (t : ℝ) (ht : 0 < t) => hu.extended_causal hp hg hn ht
  dsimp only at h
  choose! c D hc he using h
  exact ⟨c,D,hc,he⟩

theorem causal_hessian {c D : ℝ → ℝ} (hc : hu.CausalConstants hp hg hn c D)
    (hs : s ∈ closure (hu.model hp hg hn).admissible) (ε : ℝ) (t : ℝ) (ht : 0 < t) :
    let M := hu.model hp hg hn
    let H := fderiv ℝ (fderiv ℝ (hu.parameterCost hp hg hn s ε)) 0
    let e₀ : Space (n+3) := EuclideanSpace.single 0 1
    let e : Fin (n+2) → Space (n+3) := fun i => EuclideanSpace.single i.succ 1
    RowBound H e₀ e (c t*M.mass (dVg u) (s+t • M.z) - D t*M.mass (dVg u) s) := by
  intro M H e₀ e a ha
  obtain ⟨hf,_,he⟩ := hu.parameter_derivatives hp hg hn hs ε
  change _ ≤ H e₀ (rowVector a)
  unfold H e₀
  rw [hf.isSymmSndFDerivAt (by simp) _ _,he,hu.parameterMap_time,hu.parameter_causal]
  exact hc t ht s hs _ _ ((rowVector_norm a).trans_le ha)

end StrictSupport
end KneserPoulsen
