module

public import KneserPoulsen.SecondCurve

/-!
A common finite parameter space for the vertical and geodesic variations of §9.
-/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}


open scoped RealInnerProductSpace
open Flat Hyperbolic

namespace Observer

abbrev Parameters (n : ℕ) := ℝ × ℝ × Space (n+1)

def dilation (n : ℕ) : Parameters n := (1,0,0)
def heightAxis (n : ℕ) : Parameters n := (0,1,0)
def spatial (n : ℕ) : Space (n+1) →L[ℝ] Parameters n := (0 : Space (n+1) →L[ℝ] ℝ).prod
  ((0 : Space (n+1) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))

def scalar (n : ℕ) : Parameters n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _

variable (s a : C(Sphere n, ℝ)) (Q : C(Sphere n, Space (n+1))) (v y : Space (n+1))

def gap := κ v • heightAxis n + spatial n v - dilation n

def adjusted := heightAxis n - (κ v)⁻¹ • gap v

def velocity := ⟪v,y⟫ • adjusted v + spatial n (boost v y)

theorem diagonal : κ v • adjusted v + spatial n v = dilation n := by
  rw [adjusted,smul_sub,smul_inv_smul₀ (κ_pos v).ne',gap]
  abel

def component : Space (n+1) →L[ℝ] C(Sphere n, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ⟨fun x => -⟪w,Q x⟫,(continuous_const.inner Q.continuous).neg⟩
      map_add' := fun y z => by
        ext x
        simp [inner_add_left,add_comm]
      map_smul' := fun t w => by
        ext x
        simp [real_inner_smul_left] }

theorem component_apply (x : Sphere n) : component Q y x = -⟪y,Q x⟫ := rfl

def smoothMap : Parameters n →L[ℝ] C(Sphere n, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => p.2.1 • a + component Q p.2.2
      map_add' := fun x y => by simp only [Prod.snd_add,Prod.fst_add,map_add,add_smul]; abel
      map_smul' := fun t x => by
        simp only [Prod.smul_snd,Prod.smul_fst,map_smul,smul_add,smul_smul,smul_eq_mul,RingHom.id_apply] }

def variationMap : Parameters n →L[ℝ] C(Sphere n, ℝ) :=
  (scalar n).smulRight s + smoothMap a Q

theorem variation_def (x : Parameters n) :
    variationMap s a Q x = scalar n x • s + smoothMap a Q x := rfl

theorem variation_dilation : variationMap s a Q (dilation n) = s := by
  change (1:ℝ) • s + ((0:ℝ) • a + component Q 0) = _
  simp

theorem variation_axis : variationMap s a Q (heightAxis n) = a := by
  change (0:ℝ) • s + ((1:ℝ) • a + component Q 0) = _
  simp

theorem variation_spatial : variationMap s a Q (spatial n y) = component Q y := by
  change (0:ℝ) • s + ((0:ℝ) • a + component Q y) = _
  simp

theorem obstacle_eq : obstacleHeight a Q v = κ v • a + component Q v := by
  ext x
  change κ v * a x - ⟪v,Q x⟫ = κ v * a x + -⟪v,Q x⟫
  ring

theorem variation_gap : variationMap s a Q (gap v) = obstacleHeight a Q v - s := by
  rw [gap,map_sub,map_add,map_smul,variation_axis,variation_spatial,variation_dilation,obstacle_eq]

theorem variation_adjusted :
    variationMap s a Q (adjusted v) = a - (κ v)⁻¹ • (obstacleHeight a Q v - s) := by
  rw [adjusted,map_sub,map_smul,variation_axis,variation_gap]

end Observer
end KneserPoulsen
