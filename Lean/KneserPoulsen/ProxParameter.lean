module

public import KneserPoulsen.AmbientProx

/-!
Closedness and continuous dependence of proximal minimizers, without smoothness in the parameters.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

variable {δ K : ℝ} {y z : E}

open Metric

variable {X : Type} [TopologicalSpace X] {S : Set X} {L : X → E → ℝ} [FiniteDimensional ℝ E]

theorem closed_minimum (hc : Continuous (Function.uncurry L)) (δ : ℝ)
    (y : E) {C : Set E} (hC : IsClosed C) :
    IsClosed {p | ∃ x ∈ C, StrongMinimum (L p) δ y x} := by
  let B := closedBall (0 : E) (2 * ‖y‖)
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := {q : X × B | q.2.val ∈ C ∧ StrongMinimum (L q.1) δ y q.2.val}
  have hx : Continuous (fun q : X × B => q.2.val) := continuous_subtypeVal.comp continuous_snd
  have hf (g : X × B → E) (hg : Continuous g) :
      Continuous (fun q => objective (L q.1) δ y (g q)) :=
    (((hg.norm.pow 2).div_const 2).add
      (continuous_const.mul (hc.comp (continuous_fst.prodMk hg)))).sub (continuous_const.inner hg)
  have ht : IsClosed T := by
    simp only [T,StrongMinimum,Set.ofPred_and,Set.ofPred_forall]
    exact (hC.preimage hx).inter ((isClosed_le hx.norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_const.mul hx.norm)).inter
        (isClosed_iInter fun z => isClosed_le ((hf _ hx).add
          (((continuous_const.sub hx).norm.pow 2).div_const 4)) (hf (fun _ => z) continuous_const))))
  have he : {p | ∃ x ∈ C, StrongMinimum (L p) δ y x} = Prod.fst '' T := by
    ext p
    constructor
    · rintro ⟨x,hx,hm⟩
      have hB : x ∈ B := by simpa [B,mem_closedBall] using hm.1
      exact ⟨⟨p,⟨x,hB⟩⟩,⟨hx,hm⟩,rfl⟩
    · rintro ⟨⟨p,x⟩,⟨hx,hm⟩,rfl⟩
      exact ⟨x.val,hx,hm⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ht

theorem proximal_closure (hc : Continuous (Function.uncurry L))
    (hp : ∀ p ∈ S, Proximal (L p) δ) {p : X} (h : p ∈ closure S) : Proximal (L p) δ := by
  obtain ⟨q,_,hq⟩ := mem_closure_iff.mp h univ isOpen_univ (mem_univ p)
  refine ⟨(hp q hq).1, fun y => ?_⟩
  have he := closure_minimal (s := S) (t := {p | ∃ x ∈ univ, StrongMinimum (L p) δ y x})
    (fun z hz => ⟨_,mem_univ _,(hp z hz).strong y⟩) (closed_minimum hc δ y isClosed_univ) h
  exact ⟨he.choose,he.choose_spec.2⟩

theorem continuousOn_prox (hc : Continuous (Function.uncurry L))
    (hp : ∀ p ∈ S, Proximal (L p) δ) (y : E) :
    ContinuousOn (fun p => prox (L p) δ y) S := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
  intro C hC
  have he : S.domRestrict (fun p => prox (L p) δ y) ⁻¹' C =
      Subtype.val ⁻¹' {p | ∃ x ∈ C, StrongMinimum (L p) δ y x} := by
    ext p
    constructor
    · exact fun h => ⟨_,h,(hp _ p.property).strong y⟩
    rintro ⟨x,hx,hm⟩
    change prox (L p.val) δ y ∈ C
    rwa [((hp _ p.property).strong _).unique hm]
  rw [he]
  exact (closed_minimum hc δ y hC).preimage continuous_subtypeVal

end Radial
end KneserPoulsen
