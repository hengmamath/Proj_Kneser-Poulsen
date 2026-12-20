module

public import KneserPoulsen.MixedEstimate

/-!
Continuous extension of the mixed pairing on every translated admissible class.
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

variable (hl : P.LinearHeights) (h : P.LineVariation m) (hd : Dense P.smooth)
variable (hb : P.FirstBound) {u k : C(Sphere n, ℝ)}

include hl

omit [IsFiniteMeasure m] in
theorem regular_affine {F : C(Sphere n, ℝ) → ℝ} (hF : P.RegularOnShifts F)
    (R : ℝ) {a : ℝ} (ha : 0 ≤ a) (hu : u ∈ P.smooth) :
    UniformContinuousOn (fun f => F (a • f + u)) (P.ballClass R) := by
  obtain ⟨r,hr,he⟩ := P.restore_affine hl ha hu
  let g := fun f : C(Sphere n, ℝ) => a • f + u + r • P.z
  have hg : UniformContinuous g :=
    ((uniformContinuous_const_smul a).add uniformContinuous_const).add uniformContinuous_const
  have hm : MapsTo g (P.ballClass R) (P.ballClass (a*R+‖u‖+‖r • P.z‖)) := by
    intro f hf
    obtain ⟨hf,hf'⟩ := P.ballClass_iff.mp hf
    refine P.ballClass_iff.mpr ⟨he _ hf,(norm_add_le _ _).trans (add_le_add ?_ le_rfl)⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (norm_smul_of_nonneg ha f).trans_le (mul_le_mul_of_nonneg_left hf' ha)
  refine ((hF _ (P.smul_smooth hl P.z_smooth (-r)) _).comp hg.uniformContinuousOn hm).congr ?_
  intro f _
  simp [g]

def mixedVariation (s : C(Sphere n, ℝ)) (a : ℝ) (w k : C(Sphere n, ℝ)) :=
  P.extend (fun f => P.mixed m f (a • f+w) k) s

include h hd hb

theorem mixed_regular (a : ℝ) (hw : w ∈ P.smooth) (k : C(Sphere n, ℝ)) :
    P.RegularOnShifts (fun f => P.mixed m f (a • f+w) k) := by
  intro u hu R
  have hF := P.variation_regular_all m hl h hd k
  apply (P.mixed_uniform_limit m hl h hb a R hu hw k).uniformContinuousOn
  apply Eventually.frequently
  have hp : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < 1+t*a :=
    mem_nhdsWithin_of_mem_nhds ((show Continuous (fun t : ℝ => 1+t*a) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp)))
  filter_upwards [hp] with t ht
  have he : UniformContinuousOn (fun f => P.oneForm m (f+u+t • (a • (f+u)+w)) k)
      (P.ballClass R) := by
    refine (P.regular_affine hl hF R ht.le (hl.line _ hu _
      (P.add_smooth hl (P.smul_smooth hl hu a) hw) t)).congr ?_
    intro f _
    dsimp only
    rw [show (1+t*a) • f + (u+t • (a • u+w)) = f+u+t • (a • (f+u)+w) by module]
  have ht' : UniformContinuous (fun x : ℝ => x/t) := by
    simp_rw [div_eq_inv_mul]
    exact uniformContinuous_const_smul (M := ℝ) (X := ℝ) t⁻¹
  exact UniformContinuousOn.of_restrict
    (ht'.comp (he.restrict.sub (hF u hu R).restrict))

theorem mixed_translated (a r : ℝ) (hw : w ∈ P.smooth) (k : C(Sphere n, ℝ)) :
    ContinuousOn (fun f => P.mixedVariation m f a w k) (P.translated r) :=
  P.extend_translated hl (P.mixed_regular m hl h hd hb a hw k) r

theorem mixed_smooth (a : ℝ) (hs : s ∈ P.smooth) (hw : w ∈ P.smooth) (k : C(Sphere n, ℝ)) :
    P.mixedVariation m s a w k = P.mixed m s (a • s+w) k :=
  P.extend_smooth hl (P.mixed_regular m hl h hd hb a hw k) hs

omit h hd hb in
theorem mixed_sub_test (hs : s ∈ P.smooth) (hw : w ∈ P.smooth) (k l : C(Sphere n, ℝ)) :
    P.mixed m s w (k-l) = P.mixed m s w k - P.mixed m s w l := by
  unfold mixed
  rw [← integral_sub (P.mixed_test_integrable m hl hs hw k)
    (P.mixed_test_integrable m hl hs hw l)]
  exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)

theorem mixed_limit {x y : ℕ → C(Sphere n, ℝ)} (a : ℝ) (hw : w ∈ P.smooth)
    (hx : P.afterShift x) (ht : Tendsto x atTop (𝓝 s)) (hy : Tendsto y atTop (𝓝 k)) :
    Tendsto (fun i => P.mixed m (x i) (a • x i+w) (y i)) atTop
      (𝓝 (P.mixedVariation m s a w k)) := by
  have hf := P.extend_limit hl (P.mixed_regular m hl h hd hb a hw k) _ _ hx ht
  obtain ⟨r,hr⟩ := hx
  let R := ‖s+r • P.z‖ + 1
  obtain ⟨C,hC,hb'⟩ := P.mixed_bound m hl h hb a R (P.smul_smooth hl P.z_smooth (-r)) hw
  have ht' : Tendsto (fun i => C * dist (y i) k) atTop (𝓝 0) := by
    simpa using (hy.dist (tendsto_const_nhds (x := k))).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  have hzero := ht'.add (tendsto_iff_dist_tendsto_zero.mp hf)
  rw [zero_add] at hzero
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hzero
  filter_upwards [((ht.add_const (r • P.z)).norm).eventually
    (gt_mem_nhds (show ‖s+r • P.z‖ < R by unfold R; linarith))] with i hi
  have he := hb' _ (hr i) (le_of_lt hi) (y i-k)
  have hs : x i ∈ P.smooth := by
    simpa only [add_sub_cancel_right] using
      P.sub_smooth hl (hr i).1 (P.smul_smooth hl P.z_smooth r)
  refine (dist_triangle _ (P.mixed m (x i) (a • x i+w) k) _).trans (add_le_add ?_ le_rfl)
  rw [Real.dist_eq,← P.mixed_sub_test m hl hs (P.add_smooth hl (P.smul_smooth hl hs a) hw),
    dist_eq_norm]
  simpa only [neg_smul,add_neg_cancel_right] using he

end SmoothShifts
end KneserPoulsen
