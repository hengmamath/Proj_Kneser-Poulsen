module

public import KneserPoulsen.ParameterFamily

/-!
Twice continuous differentiability and exact Hessian of the corrected cost on affine families.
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

open MeasureTheory

variable (m : Measure (Sphere n)) [IsFiniteMeasure m]

variable (hl : P.LinearHeights) (h : P.LineVariation m) (hd : Dense P.smooth)
variable (hb : P.FirstBound) {u k : C(Sphere n, ℝ)}

variable {r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T L : E →L[ℝ] C(Sphere n, ℝ)} {A : E →L[ℝ] ℝ}
  (hT : ∀ v, T v = A v • s + L v) (hL : ∀ v, L v ∈ P.smooth)

include hl h hd hb hT hL

theorem parameter_hessian (hs : s ∈ P.translated r) (ε : ℝ) :
    let F := fun x => -correctedCost (P.B m) (heightIntegral m) ε (s+T x)
    ContDiffAt ℝ 2 F 0 ∧ (∀ v, fderiv ℝ F 0 v = P.correctedVariation m ε s (T v)) ∧
      ∀ v w, fderiv ℝ (fderiv ℝ F) 0 v w = P.mixedVariation m s (A v) (L v) (T w) := by
  intro F
  obtain ⟨b,U,ho,h₀,hm,hp⟩ := P.family_domain hl hT hL hs
  let D := fun x v => P.correctedVariation m ε (s+T x) (T v)
  let M := fun x v w => P.mixedVariation m (s+T x) (A v/(1+A x))
    (L (v-(A v/(1+A x)) • x)) (T w)
  have hc : ContinuousOn (fun x => s+T x) U := by fun_prop
  have hd' (x) (hx : x ∈ U) (v) :
      HasDerivAt (fun t : ℝ => F (x+t • v)) (D x v) 0 :=
    P.parameter_first m hl h hd hT hL ε x v (hp x hx) (hm hx)
  have hc' (v) : ContinuousOn (fun x => D x v) U :=
    ((P.variation_translated m hl h hd b (T v)).comp hc hm).sub continuousOn_const
  have hm' (x) (hx : x ∈ U) (v w) :
      HasDerivAt (fun t : ℝ => D (x+t • v) w) (M x v w) 0 :=
    P.parameter_second m hl h hd hb hT hL ε x v (T w) (hp x hx) (hm hx)
  have hmc (v w) : ContinuousOn (fun x => M x v w) U := by
    have ha : ContinuousOn (fun x => A v/(1+A x)) U :=
      continuousOn_const.div (continuousOn_const.add A.continuous.continuousOn) (fun x hx => (hp x hx).ne')
    have hg : ContinuousOn (fun x => (A v/(1+A x),v-(A v/(1+A x)) • x)) U := by
      exact ha.prodMk ((show ContinuousOn (fun _ : E => v) U from continuousOn_const).sub
        (ha.smul continuousOn_id))
    have hi := P.mixed_family_continuous m hl h hd hb (F := fun x => s + T x)
      (g := fun x => (A v/(1+A x),v-(A v/(1+A x)) • x)) hL (T w) hc hm hg
    dsimp only at hi
    exact hi
  obtain ⟨hF,hF'⟩ := ContinuousLines.twice ho hd' hc' hm' hmc
  exact ⟨hF.contDiffAt (ho.mem_nhds h₀),by simpa [M,D] using hF' 0 h₀⟩

end SmoothShifts
end KneserPoulsen
