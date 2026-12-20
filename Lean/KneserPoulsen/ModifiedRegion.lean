module

public import KneserPoulsen.CostReduction

/-!
§10.3. Uniform limits on the moving region Z ≥ L

The filter records the point as well as the index. A proof of eventual
membership is uniform over the whole region, including empty regions.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open Filter
open scoped Filter

def modified (u : Space (n+1) → ℝ) : Filter (ℕ × Sphere n) :=
  (atTop ×ˢ ⊤) ⊓ 𝓟 {j | Lift.L j.1 ≤ Lift.Z j.1 (u j.2.val)}

theorem eventually_modified {P : ℕ × Sphere n → Prop} :
    (∀ᶠ j in modified u, P j) ↔
      ∀ᶠ k in atTop, ∀ x : Sphere n, Lift.L k ≤ Lift.Z k (u x.val) → P (k,x) := by
  rw [modified, eventually_inf_principal, eventually_prod_iff]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact ha.mono fun k hk x => h hk (eventually_top.mp hb x)
  · intro h
    exact ⟨_, h, fun _ => True, Eventually.of_forall fun _ => trivial, fun {_} hk {y} _ => hk y⟩

theorem modified_index (u : Space (n+1) → ℝ) :
    Tendsto Prod.fst (modified u) atTop := tendsto_fst.mono_left inf_le_left

theorem modified_large (u : Space (n+1) → ℝ) :
    ∀ᶠ j in modified u, Lift.L j.1 ≤ Lift.Z j.1 (u j.2.val) :=
  eventually_modified.mpr (Eventually.of_forall fun _ _ h => h)

theorem modified_Z (u : Space (n+1) → ℝ) :
    Tendsto (fun j => Lift.Z j.1 (u j.2.val)) (modified u) atTop :=
  tendsto_atTop_mono' _ (modified_large u) (Lift.tendsto_L.comp (modified_index u))

theorem modified_a (u : Space (n+1) → ℝ) :
    Tendsto (fun j => Lift.a j.1 (u j.2.val)) (modified u) atTop :=
  tendsto_atTop_mono (fun _ => Lift.Z_le_a _ _) (modified_Z u)

variable (hu : RegularSupport u)
include hu

theorem abs_unit (x : Sphere n) : |u x.val| ≤ 1 :=
  (hu.abs_le _).trans_eq (norm_eq_of_mem_sphere x)

theorem modified_r :
    Tendsto (fun j => r (shrunk u j.1) j.2.val) (modified u) (𝓝 0) := by
  have h := (modified_Z u).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun j =>
    ((hu.strict_shrunk j.1).r_pos (ne_zero_of_mem_unit_sphere j.2)).le) ?_ h
  filter_upwards [modified_large u] with j hj
  have hx := hu.abs_unit j.2
  rw [shrunk_r _ _ (norm_eq_of_mem_sphere _), Pi.inv_apply, ← one_div,
    le_div_iff₀ ((Lift.L_pos j.1).trans_le hj), Lift.r_mul_Z _ hx]
  exact (_root_.abs_lt.mp (Lift.abs_u_lt _ hx)).2.le

theorem modified_shrunk :
    Tendsto (fun j => shrunk u j.1 j.2.val) (modified u) (𝓝 1) := by
  have h : Tendsto (fun j => 1 - r (shrunk u j.1) j.2.val ^ 2) (modified u) (𝓝 1) := by
    simpa using (hu.modified_r.pow 2).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [modified_large u] with j hj
    have hx := hu.abs_unit j.2
    have h₁ := Lift.half_le_u_of_large hx hj
    have h₂ := (_root_.abs_lt.mp (Lift.abs_u_lt j.1 hx)).2
    rw [shrunk_r _ _ (norm_eq_of_mem_sphere _), Lift.r_sq _ hx, shrunk]
    nlinarith
  · exact Eventually.of_forall fun j => (_root_.abs_lt.mp
      (Lift.abs_u_lt j.1 (hu.abs_unit j.2))).2.le

theorem modified_level :
    Tendsto (fun j => u j.2.val) (modified u) (𝓝 1) := by
  have h : Tendsto (fun j => 1 - Lift.ε j.1) (modified u) (𝓝 1) := by
    simpa using (Lift.tendsto_ε.comp (modified_index u)).const_sub 1
  have he := hu.modified_shrunk.div h one_ne_zero
  rw [div_one] at he
  exact he.congr fun j => mul_div_cancel_left₀ _ (sub_pos.mpr (Lift.ε_lt_one j.1)).ne'

theorem modified_near {P : Sphere n → Prop}
    (h : ∀ x : Sphere n, u x.val = 1 → ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ j in modified u, P j.2 := by
  let s := (interior {y | P y})ᶜ
  by_cases he : s.Nonempty
  · have hs : IsCompact s := isOpen_interior.isClosed_compl.isCompact
    obtain ⟨x,hx,hm⟩ := hs.exists_isMaxOn he
      (hu.lipschitz.continuous.comp continuous_subtypeVal).continuousOn
    have ht : u x.val < 1 := ((_root_.abs_le.mp (hu.abs_unit x)).2).lt_of_ne
      (fun hx' => hx (mem_interior_iff_mem_nhds.mpr (h x hx')))
    filter_upwards [hu.modified_level.eventually (lt_mem_nhds ht)] with j hj
    apply interior_subset (s := {y | P y})
    exact not_not.mp (fun (hf : j.2 ∈ s) => hj.not_ge (hm hf))
  · exact Eventually.of_forall fun j => interior_subset (s := {y | P y})
      (not_not.mp fun hj => he ⟨j.2,hj⟩)

end RegularSupport
end KneserPoulsen
