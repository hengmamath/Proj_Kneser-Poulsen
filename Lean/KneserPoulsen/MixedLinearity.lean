module

public import KneserPoulsen.FrechetLines

/-!
Linearity and joint continuity for mixed derivatives on any finite family of smooth directions.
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

include hl

theorem mixed_line (hs : s ∈ P.smooth) (hu : u ∈ P.smooth) (hw : w ∈ P.smooth)
    (k : C(Sphere n, ℝ)) (a : ℝ) :
    P.mixed m s (u+a • w) k = P.mixed m s u k + a * P.mixed m s w k := by
  unfold mixed
  rw [← integral_const_mul,← integral_add (P.mixed_test_integrable m hl hs hu k)
    ((P.mixed_test_integrable m hl hs hw k).const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [P.linearization_line hl hu hw]
  ring

include h hd hb

theorem mixedVariation_line (hs : s ∈ P.translated r) (hu : u ∈ P.smooth)
    (hw : w ∈ P.smooth) (k : C(Sphere n, ℝ)) (a b c : ℝ) :
    P.mixedVariation m s (a+c*b) (u+c • w) k =
      P.mixedVariation m s a u k + c * P.mixedVariation m s b w k := by
  obtain ⟨f,hf,ht⟩ := P.translated_approx hs
  have he (a : ℝ) {v} (hv : v ∈ P.smooth) := P.mixed_limit m hl h hd hb a hv
    ⟨r,hf⟩ ht (tendsto_const_nhds (x := k))
  refine tendsto_nhds_unique (he _ (hl.line _ hu _ hw c))
    (((he a hu).add ((he b hw).const_mul c)).congr' (Eventually.of_forall fun i => ?_))
  have hi := P.smooth_of_shift hl (hf i)
  have hg := P.mixed_line m hl hi (P.add_smooth hl (P.smul_smooth hl hi a) hu)
    (P.add_smooth hl (P.smul_smooth hl hi b) hw) k c
  rw [show a • f i+u+c • (b • f i+w) = (a+c*b) • f i + (u+c • w) by module] at hg
  exact hg.symm

theorem mixed_on_family (hs : s ∈ P.translated r) {L : E →L[ℝ] C(Sphere n, ℝ)}
    (hL : ∀ v, L v ∈ P.smooth) (k : C(Sphere n, ℝ)) :
    ∃ T : (ℝ × E) →L[ℝ] ℝ, ∀ p, T p = P.mixedVariation m s p.1 (L p.2) k := by
  let f := fun p : ℝ × E => P.mixedVariation m s p.1 (L p.2) k
  have he (p q : ℝ × E) (a : ℝ) : f (p+a • q) = f p + a * f q := by
    simp only [f,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,map_add,map_smul,smul_eq_mul]
    exact P.mixedVariation_line m hl h hd hb hs (hL _) (hL _) _ _ _ _
  have hz : f 0 = 0 := by
    have hh := he 0 0 1
    simpa using hh.symm
  let T : (ℝ × E) →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun p q => by simpa using he p q 1
      map_smul' := fun a p => by simpa [hz] using he 0 p a }
  exact ⟨T.toContinuousLinearMap,fun _ => rfl⟩

theorem mixed_family_continuous {L : E →L[ℝ] C(Sphere n, ℝ)} (hL : ∀ v, L v ∈ P.smooth)
    (k : C(Sphere n, ℝ)) {F : E → C(Sphere n, ℝ)} {U : Set E} {g : E → ℝ × E}
    (hf : ContinuousOn F U) (hf' : MapsTo F U (P.translated r)) (hg : ContinuousOn g U) :
    ContinuousOn (fun x => P.mixedVariation m (F x) (g x).1 (L (g x).2) k) U := by
  classical
  have he (x : E) : ∃ T : (ℝ × E) →L[ℝ] ℝ, x ∈ U → ∀ p,
      T p = P.mixedVariation m (F x) p.1 (L p.2) k := by
    by_cases hx : x ∈ U
    · obtain ⟨T,hT⟩ := P.mixed_on_family m hl h hd hb (hf' hx) hL k
      exact ⟨T,fun _ => hT⟩
    exact ⟨0,fun h' => (hx h').elim⟩
  choose T hT using he
  have ht : ContinuousOn T U := continuousOn_clm_apply.mpr fun p =>
    ((P.mixed_translated m hl h hd hb p.1 r (hL p.2) k).comp hf hf').congr fun x hx => hT x hx p
  exact (ht.clm_apply hg).congr fun x hx => (hT x hx (g x)).symm

end SmoothShifts
end KneserPoulsen
