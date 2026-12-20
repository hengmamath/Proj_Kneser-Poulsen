module

public import KneserPoulsen.PolarBox

/-!
Radial change of variables on an angular box

A direction on the parameter box is multiplied by a positive radius.
The image covers the punctured unit ball outside a null hyperplane.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory WithLp
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace Stokes

open scoped Real

namespace PolarBox

variable (P : PolarBox n)

def domain := openBox (head 0 P.a) (head 1 P.b)

def cone (x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  x 0 • (P.point (x ∘ Fin.succ)).val.ofLp

theorem cone_head (t : ℝ) (y : Fin n → ℝ) :
    P.cone (head t y) = t • (P.point y).val.ofLp := by simp [cone]

theorem cone_lift (t : ℝ) (y : Fin n → ℝ) :
    toLp 2 (P.cone (head t y)) = t • (P.point y).val := by
  rw [P.cone_head]
  rfl

theorem cone_smooth : ContDiff ℝ ∞ P.cone := by
  have ht : ContDiff ℝ ∞ (fun x : Fin (n+1) → ℝ => x ∘ Fin.succ) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) i.succ
  have hv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).contDiff.comp
    (P.smooth.comp ht)
  exact (contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) 0).smul hv

theorem cone_norm {t : ℝ} (ht : 0 < t) (y : Fin n → ℝ) :
    ‖toLp 2 (P.cone (head t y))‖ = t := by
  rw [P.cone_lift, norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_eq_of_mem_sphere, mul_one]

theorem cone_direction {t : ℝ} (ht : 0 < t) (y : Fin n → ℝ) :
    direction (toLp 2 (P.cone (head t y))) = P.point y := by
  apply Subtype.ext
  rw [P.cone_lift, direction_val (smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere _)),
    normalize_smul_of_pos ht, normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)]

theorem cone_inj : InjOn P.cone P.domain := by
  intro x hx y hy he
  obtain ⟨r,a,rfl⟩ := exists_head x
  obtain ⟨s,b,rfl⟩ := exists_head y
  obtain ⟨hr,ha⟩ := head_mem_openBox.mp hx
  obtain ⟨hs,hb⟩ := head_mem_openBox.mp hy
  have ht : r = s := by rw [← P.cone_norm hr.1 a, he, P.cone_norm hs.1]
  have hp : P.point a = P.point b := by rw [← P.cone_direction hr.1, he, P.cone_direction hs.1]
  rw [ht, P.inj ha hb hp]

theorem cone_ae :
    P.cone '' P.domain =ᵐ[volume] (@toLp 2 (Fin (n+1) → ℝ)) ⁻¹' sector (univ : Set (Sphere n)) := by
  have hm : ∀ᵐ x : Fin (n+1) → ℝ ∂volume, x (Fin.last n) ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) _ _
  filter_upwards [hm] with x hx
  rw [mem_preimage, mem_sector_iff, and_iff_left (mem_univ _)]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨r,y,rfl⟩ := exists_head z
    have ht := (head_mem_openBox.mp hz).1
    rwa [P.cone_norm ht.1]
  intro ht
  have hn := norm_pos_iff.mp ht.1
  have he : (direction (toLp 2 x)).val (Fin.last n) ≠ 0 := by
    rw [direction_val hn, NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero ht.1.ne') hx
  obtain ⟨y,hy,heq⟩ := P.covers _ he
  refine ⟨head ‖toLp 2 x‖ y, head_mem_openBox.mpr ⟨ht,hy⟩, ?_⟩
  apply (WithLp.toLp_injective 2)
  rw [P.cone_lift, heq, direction_val hn, norm_smul_normalize]

end PolarBox
end Stokes
end KneserPoulsen
