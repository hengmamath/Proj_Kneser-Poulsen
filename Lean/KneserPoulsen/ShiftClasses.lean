module

public import KneserPoulsen.ContinuousTests

/-!
§5. Translates of the closed class as common domains for uniform convergence.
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

variable {r : ℝ} {x y : ℕ → C(Sphere n, ℝ)}

def translated (r : ℝ) := {s | s + r • P.z ∈ closure P.admissible}

theorem translated_zero : P.translated 0 = closure P.admissible := by
  ext
  simp [translated]

theorem translated_mono : Monotone P.translated := by
  intro a b hab f hf
  change f + b • P.z ∈ closure P.admissible
  rw [show f + b • P.z = f + a • P.z + (b-a) • P.z by module]
  exact P.shift_closure hf (sub_nonneg.mpr hab)

theorem translated_approx (hs : s ∈ P.translated r) :
    ∃ x : ℕ → C(Sphere n, ℝ), (∀ i, x i + r • P.z ∈ P.admissible) ∧ Tendsto x atTop (𝓝 s) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (show s + r • P.z ∈ closure P.admissible from hs)
  refine ⟨fun i => v i - r • P.z,fun i => by simpa using hv i,?_⟩
  simpa only [add_sub_cancel_right] using ht.sub_const (r • P.z)

variable (hl : P.LinearHeights)
include hl

theorem smooth_of_shift (hx : s + r • P.z ∈ P.admissible) : s ∈ P.smooth := by
  simpa using P.sub_smooth hl hx.1 (P.smul_smooth hl P.z_smooth r)

theorem translated_convex (r : ℝ) : Convex ℝ (P.translated r) := by
  intro f hf g hg a b ha hb hab
  change (a • f + b • g) + r • P.z ∈ closure P.admissible
  rw [show (a • f + b • g) + r • P.z = a • (f + r • P.z) + b • (g + r • P.z) by
    calc
      _ = a • f + b • g + (a+b) • (r • P.z) := by rw [hab,one_smul]
      _ = _ := by module]
  exact P.closedClass_convex (P.affine_of_linear hl) (le_refl 0) hf hg ha hb hab

theorem extend_translated {F : C(Sphere n, ℝ) → ℝ} (hF : P.RegularOnShifts F) (r : ℝ) :
    ContinuousOn (P.extend F) (P.translated r) := by
  have ht := P.extend_continuous hl hF (P.smul_smooth hl P.z_smooth (-r))
  have hc : Continuous (fun f => f + r • P.z) := by fun_prop
  exact (ht.comp hc.continuousOn (show MapsTo (fun f => f + r • P.z)
    (P.translated r) (closure P.admissible) from fun _ hx => hx)).congr fun f _ => by
      simp

variable (h : P.LineVariation m) (hd : Dense P.smooth)
include h

theorem B_translated (r : ℝ) : ContinuousOn (P.B m) (P.translated r) :=
  P.extend_translated hl (P.cost_regular m hl h) r

include hd

theorem variation_translated (r : ℝ) (k : C(Sphere n, ℝ)) :
    ContinuousOn (fun f => P.variation m f k) (P.translated r) :=
  P.extend_translated hl (P.variation_regular_all m hl h hd k) r

theorem variation_oneForm (hs : s ∈ P.smooth) (k : C(Sphere n, ℝ)) :
    P.variation m s k = P.oneForm m s k :=
  P.extend_smooth hl (P.variation_regular_all m hl h hd k) hs

end SmoothShifts
end KneserPoulsen
