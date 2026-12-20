module

public import KneserPoulsen.JetLinearization

/-!
# Uniform bounds for the linearization on height rectangles

Compact sets of frame representatives provide the majorants for
differentiating the integrated one-form. The estimates include singular
points of the translated Hessian.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s k w v : C(Sphere n, ℝ)}

theorem compact_plane (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) {I J : Set ℝ} (hi : IsCompact I) (hj : IsCompact J) :
    ∃ K : Set (Ray.Data n), IsCompact K ∧
      ∀ r ∈ I, ∀ t ∈ J, ∀ p, P.data (s + r • k + t • w) p ∈ K := by
  obtain ⟨U,hu,_,hm⟩ := P.compact_line h hs hk hi
  obtain ⟨V,hv,_,hn⟩ := P.compact_representation h.height (h.bound w hw)
  refine ⟨_, ((hu.prod hv).prod hj).image Ray.continuous_advance, fun r hr t ht p => ?_⟩
  exact ⟨((P.data (s+r • k) p, P.data w p), t), ⟨⟨hm _ hr p, hn p⟩, ht⟩,
    (P.data_line h (h.line _ hs _ hk _) hw t p).symm⟩

theorem uniform_linearization (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) (hv : v ∈ P.smooth) (l : C(Sphere n, ℝ))
    {I J : Set ℝ} (hi : IsCompact I) (hj : IsCompact J) :
    ∃ M : ℝ, ∀ r ∈ I, ∀ t ∈ J, ∀ p, ‖l p * P.linearization (s + r • k + t • w) v p‖ ≤ M := by
  obtain ⟨U, hu, hm⟩ := P.compact_plane h hs hk hw hi hj
  obtain ⟨V, hV, _, hn⟩ := P.compact_representation h.height (h.bound v hv)
  let F := fun x : Ray.Data n × Ray.Data n × Sphere n => l x.2.2 *
    jetLinearization x.1.1 (x.1.2.1 / P.z x.2.2) x.1.2.2.1 x.2.1.2.2.1
  have hc : Continuous F :=
    (l.continuous.comp continuous_snd.snd).mul
      (continuous_jetLinearization continuous_fst.fst
        (continuous_fst.snd.fst.div (P.z.continuous.comp continuous_snd.snd)
          (fun _ => (P.positive _).ne')) continuous_fst.snd.snd.fst continuous_snd.fst.snd.snd.fst)
  obtain ⟨M,hM⟩ := (hu.prod (hV.prod isCompact_univ)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun r hr t ht p => ?_⟩
  have hb := hM (_,_,_) ⟨hm r hr t ht p, hn p, mem_univ p⟩
  simpa only [F, data, mul_div_cancel_left₀ _ (P.positive p).ne', linearization] using hb

theorem plane_continuous (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (hw : w ∈ P.smooth) (v l : C(Sphere n, ℝ)) (p : Sphere n) :
    Continuous (fun x : ℝ × ℝ => l p * P.linearization (s+x.1 • k+x.2 • w) v p) := by
  simp only [linearization, h.jet_line _ (h.line _ hs _ hk _) _ hw, h.jet_line _ hs _ hk]
  apply continuous_const.mul
  exact continuous_jetLinearization continuous_const continuous_const
    ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)) continuous_const

end SmoothShifts
end KneserPoulsen
