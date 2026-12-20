module

public import KneserPoulsen.StrictOrder

/-!
§5. Linearity on continuous tests at all heights in a translated class.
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

variable {r : ℝ}

theorem oneForm_add (hs : s ∈ P.smooth) (k l : C(Sphere n, ℝ)) :
    P.oneForm m s (k+l) = P.oneForm m s k + P.oneForm m s l := by
  change _ = (∫ x, k x * P.raw s x ∂m) + ∫ x, l x * P.raw s x ∂m
  rw [← integral_add (P.test_integrable m hs k) (P.test_integrable m hs l)]
  exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)

omit [IsFiniteMeasure m] in
theorem oneForm_smul (s k : C(Sphere n, ℝ)) (a : ℝ) :
    P.oneForm m s (a • k) = a * P.oneForm m s k := by
  unfold oneForm
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)

include hl h hd

theorem variation_add (hs : s ∈ P.translated r) (k l : C(Sphere n, ℝ)) :
    P.variation m s (k+l) = P.variation m s k + P.variation m s l := by
  obtain ⟨f,hf,ht⟩ := P.translated_approx hs
  have he (u : C(Sphere n, ℝ)) : Tendsto (fun i => P.oneForm m (f i) u) atTop
      (𝓝 (P.variation m s u)) :=
    P.variation_limit m hl h hd ⟨r,hf⟩ ht tendsto_const_nhds
  exact tendsto_nhds_unique (he _) (((he k).add (he l)).congr'
    (Eventually.of_forall fun i => (P.oneForm_add m (P.smooth_of_shift hl (hf i)) k l).symm))

theorem variation_smul (hs : s ∈ P.translated r) (a : ℝ) (k : C(Sphere n, ℝ)) :
    P.variation m s (a • k) = a * P.variation m s k := by
  obtain ⟨f,hf,ht⟩ := P.translated_approx hs
  have he (u : C(Sphere n, ℝ)) : Tendsto (fun i => P.oneForm m (f i) u) atTop
      (𝓝 (P.variation m s u)) :=
    P.variation_limit m hl h hd ⟨r,hf⟩ ht tendsto_const_nhds
  exact tendsto_nhds_unique (he _) (((he k).const_mul a).congr'
    (Eventually.of_forall fun i => (P.oneForm_smul m (f i) k a).symm))

def correctedLinear (hs : s ∈ P.translated r) (ε : ℝ) : C(Sphere n, ℝ) →ₗ[ℝ] ℝ where
  toFun := P.correctedVariation m ε s
  map_add' := by
    intro k l
    rw [correctedVariation,correctedVariation,correctedVariation,
      P.variation_add m hl h hd hs,map_add]
    ring
  map_smul' := by
    intro a k
    rw [correctedVariation,correctedVariation,P.variation_smul m hl h hd hs,map_smul,
      smul_eq_mul,RingHom.id_apply,smul_eq_mul]
    ring

end SmoothShifts
end KneserPoulsen
