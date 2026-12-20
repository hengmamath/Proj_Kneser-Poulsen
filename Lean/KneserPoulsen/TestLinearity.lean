module

public import KneserPoulsen.SmoothCausal

/-!
§§8–9. Linear identities on smooth test heights.

The auxiliary extension is used only for finite linear combinations
of smooth directions, where its values are prescribed by the jets.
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


variable (hl : P.LinearHeights)
include hl

theorem smooth_zero : (0 : C(Sphere n, ℝ)) ∈ P.smooth := by
  simpa using P.smul_smooth hl P.z_smooth 0

theorem smooth_sum {ι : Type*} {f : ι → C(Sphere n, ℝ)} {I : Finset ι}
    (hf : ∀ i ∈ I, f i ∈ P.smooth) : ∑ i ∈ I, f i ∈ P.smooth := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact P.smooth_zero hl
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact P.add_smooth hl (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem linear_agree {V : Type} [AddCommGroup V] [Module ℝ V]
    (F : C(Sphere n, ℝ) → V) (hf : ∀ k ∈ P.smooth, ∀ l ∈ P.smooth, ∀ a : ℝ,
      F (k+a • l) = F k + a • F l) :
    ∃ L : C(Sphere n, ℝ) →ₗ[ℝ] V, ∀ k ∈ P.smooth, L k = F k := by
  let S : Submodule ℝ C(Sphere n, ℝ) :=
    { carrier := P.smooth
      zero_mem' := P.smooth_zero hl
      add_mem' := fun hk hl' => P.add_smooth hl hk hl'
      smul_mem' := fun r _ hk => P.smul_smooth hl hk r }
  have h₀ : F 0 = 0 := by
    have hh := hf _ (P.smooth_zero hl) _ (P.smooth_zero hl) 1
    simp only [one_smul,add_zero] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  let M : S →ₗ[ℝ] V :=
    { toFun := fun k => F k
      map_add' := fun k l => by simpa using hf _ k.property _ l.property 1
      map_smul' := fun r k => by simpa [h₀] using hf _ (P.smooth_zero hl) _ k.property r }
  obtain ⟨L,hL⟩ := M.exists_extend
  exact ⟨L, fun k hk => LinearMap.congr_fun hL (⟨k,hk⟩ : S)⟩

theorem linearization_line (hs : s ∈ P.smooth) (hw : w ∈ P.smooth)
    (f : C(Sphere n, ℝ)) (x : Sphere n) (a : ℝ) :
    P.linearization f (s+a • w) x = P.linearization f s x + a * P.linearization f w x := by
  simp only [linearization,jetLinearization,hl.jet_line _ hs _ hw]
  rw [show ((0,0,P.jet s x + a • P.jet w x) :
      Matrix (Fin n) (Fin n) ℝ × ℝ × HeightJet n) =
      (0,0,P.jet s x) + a • (0,0,P.jet w x) by ext1 <;> simp,
    map_add,map_smul,smul_eq_mul]

theorem linearization_agree (s : C(Sphere n, ℝ)) (x : Sphere n) :
    ∃ L : C(Sphere n, ℝ) →ₗ[ℝ] ℝ, ∀ k ∈ P.smooth, L k = P.linearization s k x :=
  P.linear_agree hl _ (fun _ hf _ hg => P.linearization_line hl hf hg s x)

end SmoothShifts
end KneserPoulsen
