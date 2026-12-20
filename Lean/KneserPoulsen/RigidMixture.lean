module

public import KneserPoulsen.DensityLimit
public import KneserPoulsen.PositiveLimitIntegral

/-!
§6.3. A zero excess density in an interior mixture forces equality at a point.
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

variable {f g : ℕ → C(Sphere n, ℝ)}

structure FirstBound : Prop where
  height : ∀ k ∈ P.admissible, ∀ x, (P.jet k x).1 0 = k x
  bound : ∀ k ∈ P.admissible, ∀ x, ‖(P.jet k x).1‖ ≤ ‖k‖

theorem first_subsequence (h : P.FirstBound)
    (hf : ∀ i, f i ∈ P.admissible) (ht : Tendsto f atTop (𝓝 s)) (x : Sphere n) :
    ∃ (y : FirstJet n) (a : ℕ → ℕ), StrictMono a ∧
      Tendsto (fun i => (P.jet (f (a i)) x).1) atTop (𝓝 y) ∧ y 0 = s x := by
  obtain ⟨K,hK⟩ := ht.norm.bddAbove_range
  have hb (i) : (P.jet (f i) x).1 ∈ Metric.closedBall (0 : FirstJet n) K := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (h.bound _ (hf i) x).trans (hK (mem_range_self i))
  obtain ⟨y,_,a,ha,hy⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  refine ⟨y,a,ha,hy,?_⟩
  have he := ((PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) 0).tendsto y).comp hy
  have hs := ((continuous_eval_const x).tendsto s).comp (ht.comp ha.tendsto_atTop)
  exact tendsto_nhds_unique he (hs.congr' (Eventually.of_forall fun i => (h.height _ (hf _) _).symm))

theorem rigid_mixture (hl : P.LinearHeights) (h : P.FirstBound) (hε : 0 ≤ ε)
    (hf : ∀ i, f i ∈ P.smoothClass ε) (hg : ∀ i, g i ∈ P.smoothClass ε)
    (hs : Tendsto f atTop (𝓝 s)) (hw : Tendsto g atTop (𝓝 w))
    (ht : t ∈ Ioo (0:ℝ) 1) (x : Sphere n)
    (he : Tendsto (fun i => (w x-s x) * (P.raw (f i + t • (g i - f i)) x - ε)) atTop (𝓝 0)) :
    s x = w x := by
  by_contra hne
  have hc : Tendsto (fun i => P.raw (f i + t • (g i - f i)) x) atTop (𝓝 ε) := by
    have hh := (he.div_const (w x-s x)).add_const ε
    rw [zero_div,zero_add] at hh
    refine hh.congr' (Eventually.of_forall fun i => ?_)
    have hx := sub_ne_zero.mpr (Ne.symm hne)
    field_simp
    ring
  obtain ⟨y,a,ha,hy,hy₀⟩ := P.first_subsequence h
    (fun i => P.smoothClass_anti hε (hf i)) hs x
  obtain ⟨z,b,hb,hz,hz₀⟩ := P.first_subsequence h
    (fun i => P.smoothClass_anti hε (hg (a i))) (hw.comp ha.tendsto_atTop) x
  have hh := density_limit_rigid P.dimension (P.factor x) hε
    (f := fun i => P.jet (f (a (b i))) x) (g := fun i => P.jet (g (a (b i))) x)
    (fun i => (hf _).2 x) (fun i => (hg _).2 x) (hy.comp hb.tendsto_atTop) hz
    (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have heq : y = z := by
    apply hh
    refine (hc.comp (ha.comp hb).tendsto_atTop).congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply,raw,
      (P.affine_of_linear hl _ (hf _).1 _ (hg _).1 t (Ioo_subset_Icc_self ht)).2]
  exact hne (hy₀.symm.trans ((congrArg (fun q : FirstJet n => q 0) heq).trans hz₀))

end SmoothShifts

open Flat

theorem StrictSupport.model_firstBound {u : Space (n+1) → ℝ} {p : Space (n+1)}
    (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : StrictSupport.Separated u p) (hn : 2 ≤ n) :
    (hu.model hp hg hn).FirstBound where
  height := fun _ hs => hu.model_jet_height hp hg hn hs.1
  bound := fun s hs x => hu.first_bound hp hg hn hs
    (fun y => (Real.le_norm_self _).trans (s.norm_coe_le_norm y)) x (hu.basisAt x)

end KneserPoulsen
