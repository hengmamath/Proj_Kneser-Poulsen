module

public import KneserPoulsen.CircleBox

/-!
Spherical coordinates in all positive dimensions

The new faces at angles 0 and π collapse. Each previous face either
retains its period or has the same collapsed direction as before.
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

theorem step_boundary (hn : 0 < n) :
    Boundary (suspend P.point) (head 0 P.a) (head π P.b) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    right
    let j : Fin n := ⟨0,hn⟩
    refine ⟨j.succ, Fin.succ_ne_zero _, ?_⟩
    intro z hz v
    obtain ⟨t,y,rfl⟩ := exists_head z
    simp only [head_zero] at hz
    rw [head_translate, suspend_head, suspend_head]
    apply Subtype.ext
    rcases hz with rfl | rfl <;> simp [latitude]
  | succ i =>
    rcases P.boundary i with he | ⟨j,hj,h⟩
    · left
      intro z hz
      obtain ⟨t,y,rfl⟩ := exists_head z
      simp only [head_succ] at hz
      rw [head_translate, suspend_head, suspend_head, head_succ, head_succ, he y hz]
    · right
      refine ⟨j.succ, fun h => hj (Fin.succ_inj.mp h), ?_⟩
      intro z hz v
      obtain ⟨t,y,rfl⟩ := exists_head z
      simp only [head_succ] at hz
      rw [head_translate, suspend_head, suspend_head, h y hz v]

theorem step_inj :
    InjOn (suspend P.point) (openBox (head 0 P.a) (head π P.b)) := by
  intro x hx x' hx' he
  obtain ⟨t,y,rfl⟩ := exists_head x
  obtain ⟨t',y',rfl⟩ := exists_head x'
  obtain ⟨ht,hy⟩ := head_mem_openBox.mp hx
  obtain ⟨ht',hy'⟩ := head_mem_openBox.mp hx'
  rw [suspend_head, suspend_head] at he
  obtain ⟨rfl, hp⟩ := latitude_injective ht ht' he
  rw [P.inj hy hy' hp]

theorem step_covers (x : Sphere (n+1)) (hx : x.val (Fin.last (n+1)) ≠ 0) :
    x ∈ suspend P.point '' openBox (head 0 P.a) (head π P.b) := by
  obtain ⟨t,ht,z,hz,he⟩ := latitude_covers x hx
  obtain ⟨y,hy,rfl⟩ := P.covers z hz
  exact ⟨head t y, head_mem_openBox.mpr ⟨ht,hy⟩, (suspend_head _ _ _).trans he⟩

def step (P : PolarBox n) (hn : 0 < n) : PolarBox (n+1) where
  a := head 0 P.a
  b := head π P.b
  le := head_le.mpr ⟨Real.pi_pos.le, P.le⟩
  point := suspend P.point
  smooth := suspend_smooth P.smooth
  boundary := P.step_boundary hn
  nonneg := by
    intro x hx
    obtain ⟨t,y,rfl⟩ := exists_head x
    obtain ⟨ht,hy⟩ := head_mem_openBox.mp hx
    rw [suspend_jacobian P.smooth]
    exact mul_nonneg (pow_pos (Real.sin_pos_of_mem_Ioo ht) _).le (P.nonneg _ hy)
  inj := P.step_inj
  covers := P.step_covers

def sphereBox : (k : ℕ) → PolarBox (k+1)
  | 0 => circleBox
  | k+1 => (sphereBox k).step (Nat.succ_pos _)

end PolarBox

def sphereChart : {n : ℕ} → 0 < n → RoundChart n
  | 0, h => (Nat.not_lt_zero _ h).elim
  | k+1, _ => (PolarBox.sphereBox k).chart

end Stokes
end KneserPoulsen
