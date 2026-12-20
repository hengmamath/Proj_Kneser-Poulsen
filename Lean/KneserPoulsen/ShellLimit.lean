module

public import KneserPoulsen.PointIntegral

/-!
§7.1. Translation of the shell about the point of contact

The radial increment tends to the normal component. Homogeneity moves
a directional difference quotient on the sphere to the corresponding
Euclidean line without differentiating the normalization.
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

def offset (θ v : Space (n+1)) (k : ℕ) := Lift.L k • θ + v

theorem offset_eq (θ v : Space (n+1)) (k : ℕ) :
    offset θ v k = Lift.L k • (θ + (Lift.L k)⁻¹ • v) := by
  rw [offset, smul_add, smul_inv_smul₀ (Lift.L_pos k).ne']

theorem tendsto_offset (θ v : Space (n+1)) :
    Tendsto (fun k => θ + (Lift.L k)⁻¹ • v) atTop (𝓝 θ) := by
  simpa only [zero_smul, add_zero] using!
    (((tendsto_inv_atTop_zero.comp Lift.tendsto_L).smul_const v).const_add θ)

theorem offset_norm (hh : ‖θ‖ = 1) (v : Space (n+1)) :
    Tendsto (fun k => ‖offset θ v k‖ / Lift.L k) atTop (𝓝 1) := by
  have h := (tendsto_offset θ v).norm
  rw [hh] at h
  exact h.congr fun k => by
    rw [offset_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Lift.L_pos k),
      mul_div_cancel_left₀ _ (Lift.L_pos k).ne']

theorem offset_time (hh : ‖θ‖ = 1) (v : Space (n+1)) :
    Tendsto (fun k => ‖offset θ v k‖ - Lift.L k) atTop (𝓝 ⟪θ,v⟫) := by
  have hd := norm_derivative_unit hh
  have h := (Stokes.directional hd.differentiableAt v).tendsto_slope_zero_right
  rw [hd.fderiv, innerSL_apply_apply] at h
  refine (h.comp (tendsto_inv_atTop_nhdsGT_zero.comp Lift.tendsto_L)).congr ?_
  intro k
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, inv_inv, smul_eq_mul,
    hh, offset_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Lift.L_pos k)]
  ring

theorem offset_direction (hh : ‖θ‖ = 1) (v : Space (n+1)) :
    Tendsto (fun k => (direction (offset θ v k)).val) atTop (𝓝 θ) := by
  have hx := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have ht := tendsto_offset θ v
  have hn := ht.norm.inv₀ (norm_ne_zero_iff.mpr hx)
  have ha := hn.smul ht
  rw [hh, inv_one, one_smul] at ha
  refine ha.congr' ?_
  filter_upwards [ht.eventually (eventually_ne_nhds hx)] with k hk
  rw [offset_eq, direction_val (smul_ne_zero (Lift.L_pos k).ne' hk),
    normalize_smul_of_pos (Lift.L_pos k)]
  rfl

theorem offset_gradient (hu : StrictSupport u) (hh : ‖θ‖ = 1) (v : Space (n+1)) :
    Tendsto (fun k => Lift.L k •
      (gradient u (direction (offset θ v k)).val - gradient u θ)) atTop
        (𝓝 (fderiv ℝ (gradient u) θ v)) := by
  have hx := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have h := (Stokes.directional (hu.diff_gradient hx) v).tendsto_slope_zero_right
  refine (h.comp (tendsto_inv_atTop_nhdsGT_zero.comp Lift.tendsto_L)).congr' ?_
  filter_upwards [(tendsto_offset θ v).eventually (eventually_ne_nhds hx)] with k hk
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, inv_inv]
  rw [offset_eq, direction_val (smul_ne_zero (Lift.L_pos k).ne' hk),
    normalize_smul_of_pos (Lift.L_pos k), NormedSpace.normalize, hu.gradient_zero _
      (inv_pos.mpr (norm_pos_iff.mpr hk))]

theorem offset_contact (hu : StrictSupport u) (hh : ‖θ‖ = 1) (v : Space (n+1)) :
    Tendsto (fun k => Lift.L k •
      gradient (ambient u (N u θ)) (direction (offset θ v k)).val) atTop
        (𝓝 (κ (N u θ) • fderiv ℝ (gradient u) θ v)) := by
  have hx := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  refine ((offset_gradient hu hh v).const_smul (κ (N u θ))).congr fun k => ?_
  rw [hu.ambient_gradient (ne_zero_of_mem_unit_sphere _), smul_comm,
    smul_sub, ← hu.N_eq hx]

end PointCap
end KneserPoulsen
