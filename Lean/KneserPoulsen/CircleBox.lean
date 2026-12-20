module

public import KneserPoulsen.AngleDeterminant

/-!
Spherical coordinates in dimension one

The angle ranges from −π to π. Both endpoints agree. For coverage
we only need points with nonzero second coordinate.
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

def pole : Sphere 0 :=
  ⟨toLp 2 (fun _ => (1:ℝ)), mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq]
    simp)⟩

theorem sphere_zero_cases (x : Sphere 0) : x = pole ∨ x.val = -pole.val := by
  have h : ‖x.val‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h
  simp at h
  rcases h with he | he
  · left
    apply Subtype.ext
    ext i
    rw [show i = 0 by omega, he]
    rfl
  · right
    ext i
    rw [show i = 0 by omega, he]
    rfl

def circlePoint : (Fin 1 → ℝ) → Sphere 1 := suspend fun _ => pole

theorem circle_eq (y : Fin 1 → ℝ) : circlePoint y = latitude (y 0) pole := rfl

theorem circle_inj : InjOn circlePoint (openBox (fun _ => -π) (fun _ => π)) := by
  intro x hx y hy he
  have h (z : Fin 1 → ℝ) (hz : z ∈ openBox (fun _ => -π) (fun _ => π)) :
      Complex.arg ((circlePoint z).val 0 + (circlePoint z).val (0 : Fin 1).succ * Complex.I) = z 0 := by
    have hi := Complex.arg_cos_add_sin_mul_I (Ioo_subset_Ioc_self (mem_openBox.mp hz 0))
    simp only [circle_eq, latitude, prepend_succ, prepend_zero]
    simpa [pole] using hi
  ext i
  rw [Subsingleton.elim i 0, ← h x hx, ← h y hy, he]

theorem circle_covers (x : Sphere 1) (hx : x.val (Fin.last 1) ≠ 0) :
    x ∈ circlePoint '' openBox (fun _ => -π) (fun _ => π) := by
  obtain ⟨t,ht,y,_,he⟩ := latitude_covers x hx
  rcases sphere_zero_cases y with h | h
  · subst y
    exact ⟨fun _ => t, mem_openBox.mpr fun _ => ⟨by linarith [ht.1,Real.pi_pos], ht.2⟩, he⟩
  · refine ⟨fun _ => -t, mem_openBox.mpr fun _ =>
      ⟨by linarith [ht.2], by linarith [ht.1,Real.pi_pos]⟩, ?_⟩
    rw [circle_eq, ← he]
    apply Subtype.ext
    simp [latitude, h]

theorem circle_boundary : Boundary circlePoint (fun _ => -π) (fun _ => π) := by
  intro i
  left
  intro y hy
  have h : (y + (π - -π) • basisVector i) 0 = π := by
    rw [Subsingleton.elim (0 : Fin 1) i, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      basisVector, Pi.single_eq_same, hy]
    ring
  rw [circle_eq, circle_eq, h, Subsingleton.elim (0 : Fin 1) i, hy]
  apply Subtype.ext
  simp [latitude]

theorem circle_jacobian (y : Fin 1 → ℝ) : roundJacobian circlePoint y = 1 := by
  obtain ⟨t,z,rfl⟩ := exists_head y
  have hc : ContDiff ℝ ∞ (Subtype.val ∘ (fun _ : Fin 0 → ℝ => pole)) := contDiff_const
  rw [circlePoint, suspend_jacobian hc]
  simp [roundJacobian, radialRows, pole]

def circleBox : PolarBox 1 where
  a := fun _ => -π
  b := fun _ => π
  le := fun _ => by linarith [Real.pi_pos]
  point := circlePoint
  smooth := suspend_smooth contDiff_const
  boundary := circle_boundary
  nonneg := fun y _ => by rw [circle_jacobian]; exact zero_le_one
  inj := circle_inj
  covers := circle_covers

end Stokes
end KneserPoulsen
