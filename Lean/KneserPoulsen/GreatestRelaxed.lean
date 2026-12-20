module

public import KneserPoulsen.RelaxedMaximum

/-!
Existence, maximality, and Lipschitz dependence of the obstacle projection in the concrete geometric model.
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


variable {ε a b η : ℝ} {k v : C(Sphere n, ℝ)}
variable (hε : 0 ≤ ε) (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z)
  (ha : 0 ≤ a) (hab : a ≤ b) (hη : 0 < η)
  (hk : k ∈ (hu.model hp hg hn).relaxedClass ε (a-η)) (hkv : k ≤ v)

def obstaclePath : RelaxedPath k v where
  A := (hu.model hp hg hn).relaxedClass ε
  a := a
  b := b
  η := η
  pos := hη
  range := hab
  below := hkv
  barrier := hk
  monotone := (hu.model hp hg hn).relaxedClass_mono (hu.model_frame_unit hp hg hn) hε
  convex := (hu.model hp hg hn).relaxedClass_joint (hu.model_linear hp hg hn) hε
  compact := fun t _ r _ => hu.relaxed_compact hp hg hn hε t 0 r
  maximum := fun _ ht _ hs _ hw => hu.relaxed_maximum_of_barrier hp hg hn hε
    ⟨a-η, (sub_lt_self _ hη).trans_le ht.1, k, hk⟩ hs hw

include hε he ha in
theorem greatest_relaxed (h : k ∈ (hu.model hp hg hn).relaxedClass ε a) (hle : k ≤ v) :
    ∃ w, IsGreatest ((hu.model hp hg hn).relaxedClass ε a ∩ Iic v) w :=
  exists_greatest_below (fun r _ => hu.relaxed_compact hp hg hn hε a 0 r)
    (fun _ hs _ hw => hu.relaxed_maximum hp hg hn hε he ha hs hw) h hle

include hε hab hη hk hkv in
theorem obstacle_path :
    let M := hu.model hp hg hn
    ∃ f : ℝ → C(Sphere n, ℝ),
      (∀ t ∈ Icc a b, IsGreatest (M.relaxedClass ε t ∩ Iic v) (f t)) ∧
      MonotoneOn f (Icc a b) ∧ LipschitzOnWith ⟨‖v-k‖/η,by positivity⟩ f (Icc a b) ∧
      (v ∈ M.relaxedClass ε b → f b = v) := by
  let P := hu.obstaclePath hp hg hn hε hab hη hk hkv
  exact ⟨P.h,fun _ ht => P.greatest ht,P.path_mono,P.lipschitz,P.endpoint⟩

end StrictSupport
end KneserPoulsen
