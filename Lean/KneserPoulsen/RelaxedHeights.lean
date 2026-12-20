module

public import KneserPoulsen.RelaxedJets

/-!
Smooth and closed relaxed classes, monotonicity, and interpolation with a strict lower barrier.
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

def relaxedSmooth (ε t : ℝ) : Set C(Sphere n, ℝ) :=
  {s | s ∈ P.smooth ∧ ∀ x, relaxJet (P.jet s x) t ∈ admissibleJets (P.frame x) (P.γ x) ε}

def relaxedClass (ε t : ℝ) := closure (P.relaxedSmooth ε t)

@[simp] theorem relaxedSmooth_zero : P.relaxedSmooth ε 0 = P.smoothClass ε := by
  ext f
  simp [relaxedSmooth,smoothClass]

@[simp] theorem relaxedClass_zero : P.relaxedClass ε 0 = P.closedClass ε := by
  rw [relaxedClass, P.relaxedSmooth_zero]
  rfl

theorem relaxedClass_closed (ε t : ℝ) : IsClosed (P.relaxedClass ε t) := isClosed_closure

theorem relaxedSmooth_floor (h : d ≤ ε) :
    P.relaxedSmooth ε t ⊆ P.relaxedSmooth d t :=
  fun _ hs => ⟨hs.1,fun x => relaxJet_floor (P.factor x) (hs.2 x) h⟩

theorem relaxedClass_floor (h : d ≤ ε) :
    P.relaxedClass ε t ⊆ P.relaxedClass d t :=
  closure_mono (P.relaxedSmooth_floor h)

theorem relaxedSmooth_mono (hB : ∀ x, IsUnit (P.frame x)) (hε : 0 ≤ ε) :
    Monotone (P.relaxedSmooth ε) :=
  fun _ _ h _ hs => ⟨hs.1,fun x =>
    relaxJet_mono P.dimension (hB x) (P.factor x) hε (hs.2 x) h⟩

theorem relaxedClass_mono (hB : ∀ x, IsUnit (P.frame x)) (hε : 0 ≤ ε) :
    Monotone (P.relaxedClass ε) := fun _ _ h => closure_mono (P.relaxedSmooth_mono hB hε h)

theorem relaxedSmooth_mix (hl : P.LinearHeights) (hε : 0 ≤ ε)
    (hs : s ∈ P.relaxedSmooth ε t) (hw : w ∈ P.relaxedSmooth ε d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a • s + b • w ∈ P.relaxedSmooth ε (a*t + b*d) := by
  have hf := P.smul_smooth hl hs.1 a
  have hg := P.smul_smooth hl hw.1 b
  refine ⟨P.add_smooth hl hf hg, fun x => ?_⟩
  rw [P.add_jet hl hf hg, P.smul_jet hl hs.1, P.smul_jet hl hw.1]
  exact relaxJet_mix P.dimension (P.factor x) hε (hs.2 x) (hw.2 x) ha hb hab

theorem relaxedClass_mix (hl : P.LinearHeights) (hε : 0 ≤ ε)
    (hs : s ∈ P.relaxedClass ε t) (hw : w ∈ P.relaxedClass ε d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a • s + b • w ∈ P.relaxedClass ε (a*t + b*d) := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  obtain ⟨g,hg,hu⟩ := mem_closure_iff_seq_limit.mp hw
  exact mem_closure_of_tendsto ((ht.const_smul a).add (hu.const_smul b))
    (.of_forall fun i => P.relaxedSmooth_mix hl hε (hf i) (hg i) ha hb hab)

theorem relaxedClass_joint (hl : P.LinearHeights) (hε : 0 ≤ ε) :
    Convex ℝ {p : C(Sphere n, ℝ) × ℝ | p.1 ∈ P.relaxedClass ε p.2} :=
  fun _ hs _ hw _ _ ha hb hab => P.relaxedClass_mix hl hε hs hw ha hb hab

theorem relaxedClass_convex (hl : P.LinearHeights) (hε : 0 ≤ ε) (t : ℝ) :
    Convex ℝ (P.relaxedClass ε t) := by
  intro f hf g hg a b ha hb hab
  simpa only [← add_mul,hab,one_mul] using P.relaxedClass_mix hl hε hf hg ha hb hab

end SmoothShifts
end KneserPoulsen
