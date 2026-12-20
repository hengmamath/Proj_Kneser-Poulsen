module

public import KneserPoulsen.RealRoots
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuity of ordered roots and closedness of real splitting

Interpolation at fixed real nodes controls every linear observation of
a polynomial of bounded degree. The root bound at i then gives compactness.
Uniqueness of sorted tuples gives continuity even where roots coincide.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen.RealRoots

variable {m : ℕ} {p : ℝ[X]} {α : Type*} {l : Filter α}

def basis (m : ℕ) (i : ℕ) : ℝ[X] :=
  Lagrange.basis (Finset.range (m + 1)) (fun j => (j : ℝ)) i

theorem interpolate (hp : p.natDegree ≤ m) :
    p = ∑ i ∈ Finset.range (m + 1), (p.eval (i : ℝ)) • basis m i := by
  have hd : p.degree < ↑(Finset.range (m + 1)).card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have h := Lagrange.eq_interpolate (Nat.cast_injective (R := ℝ)).injOn hd
  simpa only [Lagrange.interpolate_apply, C_mul', basis] using h

theorem observe {A : Type*} [AddCommMonoid A] [Module ℝ A] (L : ℝ[X] →ₗ[ℝ] A)
    (hp : p.natDegree ≤ m) :
    L p = ∑ i ∈ Finset.range (m + 1), (p.eval (i : ℝ)) • L (basis m i) := by
  simpa only [map_sum, map_smul] using congrArg L (interpolate hp)

theorem tendsto_observe {A : Type*} [AddCommMonoid A] [Module ℝ A]
    [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul ℝ A]
    (L : ℝ[X] →ₗ[ℝ] A) {q : α → ℝ[X]} (hp : p.natDegree ≤ m)
    (hq : ∀ x, (q x).natDegree ≤ m)
    (h : ∀ t : ℝ, Tendsto (fun x => (q x).eval t) l (𝓝 (p.eval t))) :
    Tendsto (fun x => L (q x)) l (𝓝 (L p)) := by
  simp_rw [observe L hp, fun x => observe L (hq x)]
  exact tendsto_finsetSum _ fun i _ => (h _).smul tendsto_const_nhds

variable {u : α → Fin m → ℝ} {r : Fin m → ℝ}

theorem eventually_bounded (hp : p.natDegree ≤ m)
    (h : ∀ t : ℝ, Tendsto (fun x => (product (u x)).eval t) l (𝓝 (p.eval t))) :
    ∃ a b : Fin m → ℝ, ∀ᶠ x in l, u x ∈ Icc a b := by
  let L := (aeval (R := ℝ) Complex.I).toLinearMap
  let B := ‖L p‖ + 1
  have ht := tendsto_observe L hp (fun x => (product_degree (u x)).le) h
  refine ⟨fun _ => -B, fun _ => B, ?_⟩
  filter_upwards [ht.norm.eventually (gt_mem_nhds (show ‖L p‖ < B by
    exact lt_add_one _))] with x hx
  have hb (i : Fin m) : |u x i| ≤ B := (tuple_bound (u x) i).trans (le_of_lt hx)
  exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩

theorem cluster_factorization (hc : MapClusterPt r l u)
    (h : ∀ t : ℝ, Tendsto (fun x => (product (u x)).eval t) l (𝓝 (p.eval t))) :
    p = product r := by
  let : (𝓝 r ⊓ Filter.map u l).NeBot := hc
  apply Polynomial.funext
  intro t
  have ht : Tendsto (fun s : Fin m → ℝ => (product s).eval t) (Filter.map u l)
      (𝓝 (p.eval t)) := tendsto_map'_iff.mpr (h t)
  have ha : Continuous (fun s : Fin m → ℝ => (product s).eval t) := by
    simp_rw [product_eval]
    fun_prop
  exact tendsto_nhds_unique (tendsto_inf_right ht)
    (tendsto_inf_left (ha.tendsto r))

theorem product_limit [l.NeBot] (hp : p.natDegree ≤ m)
    (h : ∀ t : ℝ, Tendsto (fun x => (product (u x)).eval t) l (𝓝 (p.eval t))) :
    ∃ r : Fin m → ℝ, p = product r := by
  obtain ⟨a, b, hb⟩ := eventually_bounded hp h
  obtain ⟨r, _, hc⟩ := isCompact_Icc.exists_mapClusterPt (tendsto_principal.mpr hb)
  exact ⟨r, cluster_factorization hc h⟩

theorem tuple_tendsto (hr : Monotone r) (hu : ∀ x, Monotone (u x))
    (h : ∀ t : ℝ, Tendsto (fun x => (product (u x)).eval t) l (𝓝 ((product r).eval t))) :
    Tendsto u l (𝓝 r) := by
  obtain ⟨a, b, hb⟩ := eventually_bounded (product_degree r).le h
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hb
  intro s _ hc
  refine tuple_unique ?_ hr (cluster_factorization hc h).symm
  let : (𝓝 s ⊓ Filter.map u l).NeBot := hc
  intro i j hij
  have hij' : ∀ᶠ v in Filter.map u l, v i ≤ v j := by
    rw [eventually_map]
    exact Eventually.of_forall fun x => hu x hij
  exact le_of_tendsto_of_tendsto
    (tendsto_inf_left ((continuous_apply i).tendsto s))
    (tendsto_inf_left ((continuous_apply j).tendsto s))
    (hij'.filter_mono inf_le_right)

theorem tuple_continuous [TopologicalSpace α] (hu : ∀ x, Monotone (u x))
    (h : ∀ t : ℝ, Continuous (fun x => (product (u x)).eval t)) : Continuous u :=
  continuous_iff_continuousAt.mpr fun x =>
    tuple_tendsto (hu x) hu (fun t => (h t).tendsto x)

end KneserPoulsen.RealRoots
