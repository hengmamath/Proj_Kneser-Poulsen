module

public import KneserPoulsen.MetricLimit

/-!
Laplacian identity of §9 in the boosted orthonormal frame, including the two vertical derivatives.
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

open Observer

variable {hu : StrictSupport u} {a s : C(Sphere n, ℝ)} {Q : C(Sphere n, Space (n+1))}
  {β δ : ℝ}

namespace ObserverGeometry

variable (ho : hu.ObserverGeometry p a Q β δ)
  (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)))

include ho

def metricTerm (P : SmoothShifts n) (m : Measure (Sphere n)) (s a : C(Sphere n, ℝ))
    (Q : C(Sphere n, Space (n+1))) (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) :=
  (∑ i, P.mixedVariation m s 0 (component Q (e i)) (component Q (e i))) -
    P.mixedVariation m s 0 a a +
    ((n:ℝ)+1)*P.variation m s s + P.mixedVariation m s 1 0 s

variable (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

include hp hg hn

theorem lemma_9_2 (hs : s ∈ closure (hu.model hp hg hn).admissible) (v : Space (n+1)) :
    let M := hu.model hp hg hn
    let B := M.B (dVg u)
    let X := obstacleHeight a Q
    let Y := X v-s
    ∃ (d : Fin (n+1) → ℝ) (second : ℝ),
      (∀ i, SecondAtZero (fun t => B (trialHeight X v s (geodesic v (e i) t)
        (κ (geodesic v (e i) t) / κ v))) (d i)) ∧
      HasDerivAt (fun t : ℝ => B (s-t • Y)) (M.variation (dVg u) s Y) 0 ∧
      SecondAtZero (fun t : ℝ => B (s-t • Y)) second ∧
      -(∑ i, d i) = metricTerm M (dVg u) s a Q e +
        2/κ v * M.mixedVariation (dVg u) s 0 a Y + 1/κ v^2 * second := by
  intro M B X Y
  let F := cost s a Q B
  let H := fderiv ℝ (fderiv ℝ F) 0
  let D := fderiv ℝ F 0
  obtain ⟨hf,hd,hh⟩ := ho.parameter_derivatives hp hg hn hs
  refine ⟨fun i => angularSecond H v D (e i),-H (gap v) (gap v),
    fun i => geodesic_second s a Q v _ hf (e.orthonormal.1 i),?_,
    vertical_second s a Q v hf,?_⟩
  · have ht := vertical_first s a Q v hf
    rw [hd,variation_gap] at ht
    exact ht
  have hz : D (dilation n) = M.variation (dVg u) s s := by
    unfold D F B M
    rw [hd,variation_dilation]
  have h₀ : H (dilation n) (dilation n) = M.mixedVariation (dVg u) s 1 0 s := by
    unfold H F B M
    rw [hh,variation_dilation]
    change M.mixedVariation (dVg u) s 1 ((0:ℝ) • a + component Q 0) s = _
    simp [M]
  have h₁ (w) : H (heightAxis n) w = M.mixedVariation (dVg u) s 0 a (variationMap s a Q w) := by
    unfold H F B M
    rw [hh]
    change M.mixedVariation (dVg u) s 0 ((1:ℝ) • a + component Q 0) _ = _
    simp [M]
  have h₂ (y : Space (n+1)) : H (spatial n y) (spatial n y) =
      M.mixedVariation (dVg u) s 0 (component Q y) (component Q y) := by
    unfold H F B M
    rw [hh,variation_spatial]
    change M.mixedVariation (dVg u) s 0 ((0:ℝ) • a + component Q y) _ = _
    simp [M]
  have he := laplace_identity H v e D (hf.isSymmSndFDerivAt (by simp)).eq
    (R := -((n:ℝ)+1)*D (dilation n) - H (dilation n) (dilation n)) (sub_add_cancel _ _)
  simp only [h₁,h₂,h₀,hz,variation_axis,variation_gap] at he
  rw [he]
  unfold metricTerm Y X
  ring

end ObserverGeometry
end StrictSupport
end KneserPoulsen
