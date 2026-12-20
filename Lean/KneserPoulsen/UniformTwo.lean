module

public import KneserPoulsen.AmbientCompactBound

/-!
One quadratic bound and one proximal parameter per bounded family of relaxed heights.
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


variable {ε b M : ℝ}

theorem uniform_two (hε : 0 ≤ ε) (b M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s ∈ (hu.model hp hg hn).relaxedSmooth ε b, ‖s‖ ≤ M →
      TwoBound (liftTwo u s) K := by
  let P := hu.model hp hg hn
  have hf := hu.regular_frames hp hg hn
  obtain ⟨d,_,hd⟩ := P.relaxed_restore hf hε b
  obtain ⟨B,hB,hb⟩ := P.relaxed_first hf (hu.model_firstBound hp hg hn) hε b M
  obtain ⟨L,hL⟩ := hu.lowerExpression_bound (G := extension u P.z) P.z_smooth d B
  let K := |M| + 2 * B + |L|
  have hK : 0 < K := by unfold K;positivity
  refine ⟨K,hK,fun s hs hM => ?_⟩
  have hgrad (x : Sphere n) : ‖gradient (extension u s) x.val‖ ≤ B := by
    have hh : ‖((hu.basisAt x).jet (extension u s)).1‖ ≤ B := hb _ hs hM x
    apply le_of_sq_le_sq _ hB.le
    have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [Frame.energy_eq,energy] at ht
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans ht
  refine ⟨hK,fun ρ hρ => hu.liftTwo_scale hρ s,fun _ hx => liftTwo_smooth hs.1 hx,
    fun x hx => ?_,fun x hx => ?_,fun x hx v hv => ?_⟩
  · have he := liftTwo_bound u s x
    rw [hx,one_pow,mul_one] at he
    unfold K
    linarith [le_abs_self M,abs_nonneg L]
  · let z : Sphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    have hz : ‖gradient (extension u s) x‖ ≤ B := hgrad z
    have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
    rw [liftTwo_gradient hs.1 hn,hx,one_smul,normalize_eq_self_of_norm_eq_one hx]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,hx,mul_one,← SmoothOne.contact hs.1 hn]
    have hi := abs_real_inner_le_norm (gradient (extension u s) x) x
    rw [hx,mul_one] at hi
    unfold K
    linarith [abs_nonneg L,abs_nonneg M]
  · let z : Sphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    let w : Sphere n := ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
    exact le_trans (show -K ≤ -L by
      unfold K;linarith [le_abs_self L,abs_nonneg M])
      ((hL z w _ (hgrad z)).trans
        (hu.lowerExpression_le hp hg hn hs.1 P.z_smooth (hd s hs) z v))

end StrictSupport
end KneserPoulsen
