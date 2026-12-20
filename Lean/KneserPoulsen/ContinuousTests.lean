module

public import KneserPoulsen.DenseHeights

/-!
§5. Weak convergence of the variation against arbitrary continuous tests.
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

theorem oneForm_sub (hs : s ∈ P.smooth) (k l : C(Sphere n, ℝ)) :
    P.oneForm m s (k-l) = P.oneForm m s k - P.oneForm m s l := by
  change _ = (∫ x, k x * P.raw s x ∂m) - ∫ x, l x * P.raw s x ∂m
  rw [← integral_sub (P.test_integrable m hs k) (P.test_integrable m hs l)]
  exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)

include hl h

theorem oneForm_test_bound (R : ℝ) (hw : w ∈ P.smooth) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ P.ballClass R, ∀ k l : C(Sphere n, ℝ),
      dist (P.oneForm m (s+w) k) (P.oneForm m (s+w) l) ≤ C * dist k l := by
  obtain ⟨C,hC,hb⟩ := P.perturbed_variation m hl h R hw hw
  refine ⟨C,hC,fun f hf k l => ?_⟩
  obtain ⟨hf,hf'⟩ := P.ballClass_iff.mp hf
  rw [Real.dist_eq, ← P.oneForm_sub m (P.add_smooth hl hf.1 hw), dist_eq_norm]
  exact (hb _ hf hf' 0 (by simp) (k-l)).1

include hd

theorem variation_regular_all (k : C(Sphere n, ℝ)) :
    P.RegularOnShifts (fun f => P.oneForm m f k) := by
  intro u hu R
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hd k)
  obtain ⟨C,hC,hb⟩ := P.oneForm_test_bound m hl h R hu
  have hlim : TendstoUniformlyOn (fun i : ℕ => fun f => P.oneForm m (f+u) (v i))
      (fun f => P.oneForm m (f+u) k) atTop (P.ballClass R) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro r hr
    have ht' : Tendsto (fun i => C * dist k (v i)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := k)).dist ht).const_mul C
    filter_upwards [ht'.eventually (gt_mem_nhds hr)] with i hi
    exact fun f hf => (hb f hf k (v i)).trans_lt hi
  exact hlim.uniformContinuousOn
    (Frequently.of_forall fun i => P.oneForm_uniform m hl h R hu (hv i))

theorem variation_limit {x y : ℕ → C(Sphere n, ℝ)}
    (hx : P.afterShift x) (ht : Tendsto x atTop (𝓝 s)) (hy : Tendsto y atTop (𝓝 w)) :
    Tendsto (fun i => P.oneForm m (x i) (y i)) atTop (𝓝 (P.variation m s w)) := by
  have hf := P.extend_limit hl (P.variation_regular_all m hl h hd w) _ _ hx ht
  obtain ⟨r,hr⟩ := hx
  let R := ‖s+r • P.z‖ + 1
  obtain ⟨C,hC,hb⟩ := P.oneForm_test_bound m hl h R (P.smul_smooth hl P.z_smooth (-r))
  have ht' : Tendsto (fun i => C * dist (y i) w) atTop (𝓝 0) := by
    simpa using (hy.dist (tendsto_const_nhds (x := w))).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  have hzero := ht'.add (tendsto_iff_dist_tendsto_zero.mp hf)
  rw [zero_add] at hzero
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hzero
  filter_upwards [((ht.add_const (r • P.z)).norm).eventually
    (gt_mem_nhds (show ‖s+r • P.z‖ < R by unfold R; linarith))] with i hi
  have he := hb _ (P.ballClass_iff.mpr ⟨hr i,le_of_lt hi⟩) (y i) w
  refine (dist_triangle _ (P.oneForm m (x i) w) _).trans (add_le_add ?_ le_rfl)
  simpa only [neg_smul,add_neg_cancel_right] using he

end SmoothShifts
end KneserPoulsen
