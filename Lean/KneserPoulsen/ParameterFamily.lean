module

public import KneserPoulsen.FiniteDirections

/-!
Finite-dimensional variations consisting of a scaling of the base and smooth directions.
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

include hT

omit [IsFiniteMeasure m] [FiniteDimensional ℝ E] in
theorem centered_direction (x v : E) (hx : 0 < 1+A x) :
    T v = (A v / (1+A x)) • (s+T x) + L (v - (A v/(1+A x)) • x) := by
  let a := A v / (1+A x)
  have he : a*(1+A x) = A v := div_mul_cancel₀ _ hx.ne'
  rw [hT,hT,map_sub,map_smul]
  calc
    _ = (a*(1+A x)) • s + L v := by rw [he]
    _ = _ := by unfold a; module

include hl hL

omit [IsFiniteMeasure m] in
theorem family_domain (hs : s ∈ P.translated r) :
    ∃ (b : ℝ) (U : Set E), IsOpen U ∧ (0:E) ∈ U ∧
      MapsTo (fun x => s+T x) U (P.translated b) ∧ ∀ x ∈ U, 0 < 1+A x := by
  obtain ⟨b,hb'⟩ := finite_directions P.translated_mono (P.translated_convex hl) hs T.toLinearMap
    (fun v => by
      change ∃ b, ∀ᶠ t : ℝ in 𝓝 0, s+t • T v ∈ P.translated b
      rw [hT v]
      exact P.affine_near hl hs (A v) (hL v))
  have hp : ∀ᶠ x : E in 𝓝 0, 0 < 1+A x :=
    (show Continuous (fun x : E => 1+A x) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp (hb'.and hp)
  exact ⟨b,U,ho,h₀,fun _ hx => (hU hx).1,fun _ hx => (hU hx).2⟩

include h hd

omit [FiniteDimensional ℝ E] in
theorem parameter_first (ε : ℝ) (x v : E) (hx : 0 < 1+A x) (hs : s+T x ∈ P.translated r) :
    HasDerivAt (fun t : ℝ => -correctedCost (P.B m) (heightIntegral m) ε (s+T (x+t • v)))
      (P.correctedVariation m ε (s+T x) (T v)) 0 := by
  have he := P.corrected_deriv_affine m hl h hd hs (A v/(1+A x))
    (hL (v-(A v/(1+A x)) • x)) ε
  rw [← centered_direction hT _ _ hx] at he
  simpa only [map_add,map_smul,add_assoc] using he

include hb

omit [FiniteDimensional ℝ E] in
theorem parameter_second (ε : ℝ) (x v : E) (k : C(Sphere n, ℝ))
    (hx : 0 < 1+A x) (hs : s+T x ∈ P.translated r) :
    HasDerivAt (fun t : ℝ => P.correctedVariation m ε (s+T (x+t • v)) k)
      (P.mixedVariation m (s+T x) (A v/(1+A x)) (L (v-(A v/(1+A x)) • x)) k) 0 := by
  have he := (P.variation_deriv m hl h hd hb hs (A v/(1+A x))
    (hL (v-(A v/(1+A x)) • x)) k).sub_const (ε*heightIntegral m k)
  rw [← centered_direction hT _ _ hx] at he
  simpa only [correctedVariation,map_add,map_smul,add_assoc] using he

end SmoothShifts
end KneserPoulsen
