module

public import KneserPoulsen.SmoothMaximum

/-!
Taking pointwise maxima in the relaxed class by a smooth convex rounding and a limit from larger relaxations.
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


open scoped Matrix.Norms.L2Operator
open Garding

variable {w k v : C(Sphere n, ℝ)} {ε t d : ℝ}

theorem smoothSup_relaxed (hε : 0 ≤ ε) (ht : t < d)
    (hs : s ∈ (hu.model hp hg hn).relaxedSmooth ε t)
    (hw : w ∈ (hu.model hp hg hn).relaxedSmooth ε t) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, smoothSup δ s w ∈ (hu.model hp hg hn).relaxedSmooth ε d := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hf := hu.regular_frames hp hg hn
  have hb := hu.model_firstBound hp hg hn
  obtain ⟨K,hK,hK'⟩ := M.jet_norm_bound hl (w := 1) hu.one_mem
  obtain ⟨R,_,hr⟩ := M.relaxed_first hf hb hε t (max ‖s‖ ‖w‖)
  obtain ⟨ρ,hρ,he⟩ := M.stable_jets hf hε ht R
  filter_upwards [Ioo_mem_nhdsGT (div_pos hρ hK)] with δ hδ
  refine ⟨hu.smoothSup_mem hp hg hn hδ.1 hs.1 hw.1,fun x => ?_⟩
  obtain ⟨a,ha,c,hc,V,hV,hh⟩ := hu.smoothSup_jet hp hg hn hδ.1 hs.1 hw.1 x
  let f := a • s + (1-a) • w
  have hfa : a + (1-a) = 1 := by ring
  have ha' := sub_nonneg.mpr ha.2
  have hfm : f ∈ M.relaxedSmooth ε t := by
    have h := M.relaxedSmooth_mix hl hε hs hw ha.1 ha' hfa
    rwa [← add_mul,hfa,one_mul] at h
  have hfn : ‖f‖ ≤ max ‖s‖ ‖w‖ := by
    have h := convex_closedBall (0 : C(Sphere n, ℝ)) (max ‖s‖ ‖w‖)
      (x := s) (y := w) (by simp)
      (by simp) ha.1 ha' hfa
    simpa only [Metric.mem_closedBall,dist_zero_right] using h
  have hfj : M.jet f x = a • M.jet s x + (1-a) • M.jet w x := by
    rw [show f = a • s + (1-a) • w from rfl,
      M.add_jet hl (M.smul_smooth hl hs.1 _) (M.smul_smooth hl hw.1 _),
      M.smul_jet hl hs.1,M.smul_jet hl hw.1]
  have hj := he x _ (hr _ hfm hfn x) (hfm.2 x) 1 ε (by simpa) hε (by simpa)
    (c • M.jet 1 x) (by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul hc (hK' x) (norm_nonneg _) hδ.1.le).trans_lt
        ((lt_div_iff₀ hK).mp hδ.2))
  rw [one_smul,hfj] at hj
  rw [hh]
  exact relaxJet_add_psd (hf.unit x) (M.factor x) hε hj V hV

theorem relaxed_max_smooth (hε : 0 ≤ ε) (ht : t < d)
    (hs : s ∈ (hu.model hp hg hn).relaxedSmooth ε t)
    (hw : w ∈ (hu.model hp hg hn).relaxedSmooth ε t) :
    s ⊔ w ∈ (hu.model hp hg hn).relaxedClass ε d :=
  mem_closure_of_tendsto (smoothSup_limit s w) (hu.smoothSup_relaxed hp hg hn hε ht hs hw)

theorem relaxed_maximum_of_barrier (hε : 0 ≤ ε)
    (hbar : ∃ r < t, ((hu.model hp hg hn).relaxedClass ε r).Nonempty)
    (hs : s ∈ (hu.model hp hg hn).relaxedClass ε t)
    (hw : w ∈ (hu.model hp hg hn).relaxedClass ε t) :
    s ⊔ w ∈ (hu.model hp hg hn).relaxedClass ε t := by
  let M := hu.model hp hg hn
  refine M.relaxed_right_of_barrier (hu.regular_frames hp hg hn)
    (hu.model_linear hp hg hn) hε hbar ?_
  intro d hd
  obtain ⟨f,hf,hf'⟩ := mem_closure_iff_seq_limit.mp hs
  obtain ⟨g,hg',hg''⟩ := mem_closure_iff_seq_limit.mp hw
  have hc : Continuous (fun p : C(Sphere n, ℝ) × C(Sphere n, ℝ) => p.1 ⊔ p.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).max
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))
  have ht' : Tendsto (fun i => f i ⊔ g i) atTop (𝓝 (s ⊔ w)) :=
    (hc.tendsto _).comp (hf'.prodMk_nhds hg'')
  exact (M.relaxedClass_closed _ _).mem_of_tendsto ht'
    (.of_forall fun i => hu.relaxed_max_smooth hp hg hn hε hd (hf i) (hg' i))

theorem relaxed_maximum (hε : 0 ≤ ε)
    (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z) (ht : 0 ≤ t)
    (hs : s ∈ (hu.model hp hg hn).relaxedClass ε t)
    (hw : w ∈ (hu.model hp hg hn).relaxedClass ε t) :
    s ⊔ w ∈ (hu.model hp hg hn).relaxedClass ε t := by
  obtain ⟨η, hη, hz⟩ := hu.z_margin hp hg hn hε he
  exact hu.relaxed_maximum_of_barrier hp hg hn hε
    ⟨-η, (neg_neg_of_pos hη).trans_le ht, _, subset_closure hz⟩ hs hw

end StrictSupport
end KneserPoulsen
