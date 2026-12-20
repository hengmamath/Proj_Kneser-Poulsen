module

public import KneserPoulsen.ShellLimit

/-!
§7.1. The first-jet limit in the translated polar coordinates

The first derivative has a canonical Euclidean representative. Its
norm is independent of the choice of moving orthonormal frame.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat
open scoped RealInnerProductSpace

namespace PointCap

open Radial
open scoped ENNReal

open StrictSupport Hyperbolic

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)} {s : C(Sphere n, ℝ)}

open InnerProductSpace
variable {F G : Space (n+1) → ℝ}

theorem moving_boost {x : ℕ → Space (n+1)} {b : Space (n+1)}
    (hu : StrictSupport u) (hh : ‖θ‖ = 1) (v : Space (n+1))
    (hx : Tendsto x atTop (𝓝 b)) :
    Tendsto (fun k => boostLinear (N u (direction (offset θ v k)).val) (x k)) atTop
      (𝓝 (boostLinear (N u θ) b)) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have ht := (hu.N_smooth hn).continuousAt.tendsto.comp (offset_direction hh v)
  have hc := (boost_continuous (continuous_fst (X := Space (n+1)))
    (continuous_snd (Y := Space (n+1)))).tendsto (N u θ,b)
  have h := hc.comp (ht.prodMk_nhds hx)
  simp only [Function.comp_def] at h
  exact h

theorem offset_extension (hu : StrictSupport u) (hh : ‖θ‖ = 1)
    {w : C(Sphere n, ℝ)} (hs : s ∈ heights u) (hw : w ∈ heights u) (v : Space (n+1)) :
    Tendsto (fun k => boostLinear (N u (direction (offset θ v k)).val)
      (gradient (extension u (s + Lift.L k • hu.ambientHeight (N u θ) +
        (‖offset θ v k‖ - Lift.L k) • w)) (direction (offset θ v k)).val)) atTop
      (𝓝 (limitJet u θ (extension u s) (extension u w) v)) := by
  have hx := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have hf : SmoothOne (extension u s) := hs
  have hg : SmoothOne (extension u w) := hw
  have ha := (hf.diff_gradient hx).continuousAt.tendsto.comp (offset_direction hh v)
  have hb := (hg.diff_gradient hx).continuousAt.tendsto.comp (offset_direction hh v)
  rw [limitJet_eq]
  apply moving_boost hu hh v
  refine ((ha.add (offset_contact hu hh v)).add ((offset_time hh v).smul hb)).congr fun k => ?_
  have hy := ne_zero_of_mem_unit_sphere (direction (offset θ v k))
  rw [extension_line, extension_line, hu.extension_ambient,
    gradient_line (hf.add ((hu.ambient_smooth _).smul _)) hg hy,
    gradient_line hf (hu.ambient_smooth _) hy]
  rfl

theorem jet_length_eq (D : Frame u θ) (F : Space (n+1) → ℝ) :
    jetLength (D.jet F).1 = jetLength (boostLinear (N u θ) (gradient F θ)) := by
  change jetLength (D.basis.repr _) = _
  rw [jetLength, LinearIsometryEquiv.norm_map]
  rfl

theorem offset_length (hu : StrictSupport u) (hh : ‖θ‖ = 1)
    {w : C(Sphere n, ℝ)} (hs : s ∈ heights u) (hw : w ∈ heights u) (v : Space (n+1)) :
    Tendsto (fun k => jetLength ((hu.basisAt (direction (offset θ v k))).jet
      (extension u (s + Lift.L k • hu.ambientHeight (N u θ) +
        (‖offset θ v k‖-Lift.L k) • w))).1) atTop
      (𝓝 (jetLength (limitJet u θ (extension u s) (extension u w) v))) := by
  simp_rw [jet_length_eq]
  exact ((jetLength_continuous n).tendsto _).comp (offset_extension hu hh hs hw v)

theorem offset_point (x : Sphere n) (v : Space (n+1)) :
    Tendsto (fun k => direction (offset x.val v k)) atTop (𝓝 x) :=
  tendsto_subtype_rng.mpr (offset_direction (norm_eq_of_mem_sphere x) v)

theorem contact_length (hu : StrictSupport u) (x : Sphere n) :
    jetLength ((hu.basisAt x).jet (extension u (hu.ambientHeight (N u x.val)))).1 = 1 := by
  have hx := ne_zero_of_mem_unit_sphere x
  rw [jet_length_eq, hu.extension_ambient, hu.ambient_gradient hx,
    show κ (N u x.val) • gradient u x.val - N u x.val = 0 from sub_eq_zero.mpr (hu.N_eq hx).symm,
    map_zero]
  simp [jetLength]

end PointCap
end KneserPoulsen
