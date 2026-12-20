module

public import KneserPoulsen.ConstantTest

/-!
§§5 and 8. The uniform closures and the maximum test for the geometric model.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open Garding
open scoped Matrix.Norms.L2Operator

namespace SmoothShifts

variable (P : SmoothShifts n)

def smoothClass (ε : ℝ) : Set C(Sphere n, ℝ) :=
  {s | s ∈ P.smooth ∧ ∀ x, P.jet s x ∈ admissibleJets (P.frame x) (P.γ x) ε}

def closedClass (ε : ℝ) : Set C(Sphere n, ℝ) := closure (P.smoothClass ε)

@[simp] theorem smoothClass_zero : P.smoothClass 0 = P.admissible := rfl

@[simp] theorem closedClass_zero : P.closedClass 0 = closure P.admissible := rfl

theorem smoothClass_anti : Antitone P.smoothClass := by
  intro ε δ h s hs
  refine ⟨hs.1, fun x => ?_⟩
  obtain ⟨hΓ, hd⟩ := (admissibleJets_iff (P.factor x)).mp (hs.2 x)
  exact (admissibleJets_iff (P.factor x)).mpr ⟨hΓ, h.trans hd⟩

theorem closedClass_anti : Antitone P.closedClass :=
  fun _ _ h => closure_mono (P.smoothClass_anti h)

theorem closedClass_closed (ε : ℝ) : IsClosed (P.closedClass ε) := isClosed_closure

end SmoothShifts

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

theorem model_maximumTest {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) :
    MaximumTest (fun k => (hu.model hp hg hn).closedClass (ε k)) ε := by
  let P := hu.model hp hg hn
  refine maximumTest_of_closure (S := fun k => P.smoothClass (ε k))
    hn hε (massConstant_pos (n := n) (by omega)) (fun _ => Subset.rfl) ?_
  intro k s hs x hm
  let D := hu.basisAt x
  exact ⟨D.frame, P.γ x, (P.jet s x).1, (P.jet s x).2, D.frame_unit hu (norm_eq_of_mem_sphere x),
    P.factor x, D.volume_cancellation hu (norm_eq_of_mem_sphere x),
    hu.model_jet_height hp hg hn hs.1 x, hs.2 x, hu.maximum_hessian hs.1 x hm D⟩

theorem model_W_pos {s : C(Sphere n, ℝ)} (hs : s ∈ (hu.model hp hg hn).admissible)
    (x : Sphere n) {v : Space (n+1)} (hv : ⟪x.val,v⟫ = 0) (hne : v ≠ 0) :
    0 < W u (extension u s) x.val v v := by
  let D := hu.basisAt x
  have hh := norm_eq_of_mem_sphere x
  apply D.W_positive hu hh _ hv hne
  rw [← D.hessian_eq hu (ne_zero_of_mem_unit_sphere x) hs.1]
  exact hessian_lower hn (D.frame_unit hu hh) (hs.2 x)

end StrictSupport
end KneserPoulsen
