module

public import KneserPoulsen.GraphFamily

/-!
Proximal coordinates for the whole closed family. Contact is preserved under raising a height.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

def P (s : C(Sphere n,ℝ)) := prox (liftTwo u s) G.δ

def point (s : C(Sphere n,ℝ)) (y : Space (n+1)) := direction (G.P s y)

theorem nonzero (hs : s ∈ G.domain b) (hy : y ≠ 0) : G.P s y ≠ 0 :=
  (G.proximal hs).nonzero hy

theorem lipschitz (hs : s ∈ G.domain b) : LipschitzWith 2 (G.P s) :=
  (G.proximal hs).lipschitz

theorem continuous_P (y : Space (n+1)) : ContinuousOn (fun s => G.P s y) (G.domain b) :=
  continuousOn_prox (liftTwo_continuous hu) (fun _ h => G.proximal h) y

theorem continuous_point (y : Space (n+1)) :
    ContinuousOn (fun s => G.point s y) (G.domain b) := by
  by_cases hy : y = 0
  · exact (continuousOn_const (c := direction (0 : Space (n+1)))).congr fun s hs =>
      congrArg direction (by rw [hy,P,(G.proximal hs).zero])
  intro s hs
  have ht := (G.continuous_P y s hs).tendsto
  exact (direction_continuousAt (G.nonzero hs hy)).tendsto.comp ht

theorem joint_P {X : Type} [TopologicalSpace X] {S : Set X} {f : X → C(Sphere n,ℝ)}
    {v : X → Space (n+1)} (hf : ContinuousOn f S) (hv : ContinuousOn v S)
    (hm : MapsTo f S (G.domain b)) :
    ContinuousOn (fun a => G.P (f a) (v a)) S := by
  intro a ha
  have he : Tendsto (fun z => dist (G.P (f z) (v z)) (G.P (f z) (v a)))
      (𝓝[S] a) (𝓝 0) := by
    have hh := (tendsto_iff_dist_tendsto_zero.mp (hv a ha)).const_mul (2:ℝ)
    rw [mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using (G.lipschitz (hm hz)).dist_le_mul (v z) (v a)
  exact (tendsto_iff_of_dist he).mpr ((G.continuous_P (v a)).comp hf hm a ha)

theorem fixed (hs : s ∈ G.domain b) (hw : w ∈ G.domain b) (hle : s ≤ w)
    (he : s (G.point s y) = w (G.point s y)) : G.P w y = G.P s y := by
  have hm (x : Space (n+1)) : objective (liftTwo u s) G.δ y x ≤
      objective (liftTwo u w) G.δ y x := by
    have hr : 0 ≤ r u x := Real.sqrt_nonneg _
    exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle (direction x)) hr)
        (norm_nonneg _)) G.pos.le)) le_rfl
  have h₁ := ((G.proximal hs).strong y).2.2 (G.P w y)
  have h₂ := ((G.proximal hw).strong y).2.2 (G.P s y)
  change objective _ _ _ (G.P s y) + ‖G.P w y - G.P s y‖^2 / 4 ≤ _ at h₁
  change objective _ _ _ (G.P w y) + ‖G.P s y - G.P w y‖^2 / 4 ≤ _ at h₂
  have h₃ : objective (liftTwo u s) G.δ y (G.P s y) =
      objective (liftTwo u w) G.δ y (G.P s y) := by
    unfold point at he
    rw [objective,liftTwo,extension,he]
    rfl
  rw [norm_sub_rev] at h₂
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (by nlinarith [hm (G.P w y),norm_nonneg (G.P w y - G.P s y)])

end GraphFamily
end StrictSupport
end KneserPoulsen
