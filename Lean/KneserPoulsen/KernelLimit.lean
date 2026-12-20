module

public import KneserPoulsen.KernelHeight

/-!
Uniform convergence of the normalized spherical heights as the kernel support shrinks.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t₀ t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

variable {K η : ℝ} (hu : StrictSupport u) {s : C(Sphere n,ℝ)}

include hu in
theorem sample_close (s : C(Sphere n,ℝ)) (hρ : 0 < ρ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ y in 𝓝 (0 : Space (n+1)), ∀ x ∈ (univ : Set (Sphere n)),
      dist (sample u s ρ y x) (s x) < d/2 := by
  have hc := hu.continuous_sample s ρ
  refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
  have h : Continuous (fun z : Space (n+1) × Sphere n =>
        dist (sample u s ρ z.1 z.2) (s z.2)) :=
      hc.dist (s.continuous.comp continuous_snd)
  have he := h.tendsto (0,x)
  rw [hu.sample_zero s hρ,dist_self] at he
  exact he.eventually (gt_mem_nhds (half_pos hd))

theorem kernel_close (s : C(Sphere n,ℝ)) (hρ : 0 < ρ) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η, η ≤ δ → ∀ φ : RadialKernel (Space (n+1)) η,
      dist (hu.kernelHeight s ρ φ) s < d := by
  have hc := hu.continuous_sample s ρ
  have ht := hu.sample_close s hρ hd
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨δ,hδ,fun η hη φ => (ContinuousMap.dist_lt_iff hd).mpr fun x => ?_⟩
  have hc' : Continuous (fun y => sample u s ρ y x) := by
    simpa only [Function.comp_def,id_eq] using
      hc.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hi := φ.integrable_mul hc'
  have he : (∫ y, φ.density y * s x) = s x := by rw [integral_mul_const,φ.mass,one_mul]
  rw [hu.kernel_eval,dist_eq_norm]
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← integral_sub hi (φ.integrable.mul_const _)]
  refine (norm_integral_le_of_norm_le (φ.integrable.mul_const (d/2)) ?_).trans_lt ?_
  · filter_upwards with y
    by_cases hy : φ.density y = 0
    · simp [hy]
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (φ.nonneg y),← dist_eq_norm]
    have hy' : y ∈ ball 0 δ := by
      rw [mem_ball,dist_zero_right]
      exact (φ.small y hy).trans_le hη
    exact mul_le_mul_of_nonneg_left (hδ' hy' x trivial).le (φ.nonneg y)
  rw [integral_mul_const,φ.mass,one_mul]
  exact half_lt_self hd

theorem annular_relaxed (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
    (hε : 0 ≤ ε) (hs : AnnularControl u s ε t₀ K) (ht : t₀ < t) :
    s ∈ (hu.model hp hg hn).relaxedClass ε t := by
  apply Metric.mem_closure_iff.mpr
  intro d hd
  obtain ⟨δ,hδ,hδ'⟩ := hu.kernel_relaxed hp hg hn hε hs ht
    (show (3/2 : ℝ) ∈ Ioo 1 2 from ⟨by norm_num,by norm_num⟩)
  obtain ⟨δ',hδ₁,hδ₂⟩ := hu.kernel_close s (show (0:ℝ) < 3/2 by norm_num) hd
  obtain ⟨φ⟩ := RadialKernel.exists_of_pos (Space (n+1)) (lt_min hδ hδ₁)
  exact ⟨_,hδ' _ (min_le_left _ _) φ,(dist_comm _ _).trans_lt (hδ₂ _ (min_le_right _ _) φ)⟩

theorem annular_closed (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
    (hε : 0 ≤ ε) (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z)
    (hs : AnnularControl u s ε 0 K) :
    s ∈ (hu.model hp hg hn).closedClass ε := by
  let M := hu.model hp hg hn
  rw [← M.relaxedClass_zero]
  exact M.relaxed_right (hu.regular_frames hp hg hn) (hu.model_linear hp hg hn) hε
    (hu.z_margin hp hg hn hε he) le_rfl (fun _ ht => hu.annular_relaxed hp hg hn hε hs ht)

end StrictSupport
end KneserPoulsen
