module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import SphericalSoftPacking.Defs
public import SphericalSoftPacking.GramEnergy

/-!
# Orthonormal Frames, Elementary Gordan Separation, and Case A Vertex Peeling

Pure finite-dimensional linear algebra and convexity primitives used by the spherical soft-packing
converse (`LowerBound.lean`):

1. `exists_orthonormal_frame`: every subspace `U ≤ (Fin N → ℝ)` of dimension `d` admits an
   explicit orthonormal frame `e : Fin d → (Fin N → ℝ)` spanning `U`.
2. `gordan_separation_on_finset`: if `U_I ≤ (Fin s → ℝ)` is supported on a nonempty `I` and
   contains no nonzero nonnegative vector (`Case B`), then there exists `u : Fin s → ℝ`
   orthogonal to `U_I` with `0 < u a` for every `a ∈ I` (proved directly via minimum-norm
   optimality on the projected simplex, avoiding Hahn–Banach imports).
3. `caseA_vertex_peeling`: if `U_I` satisfies the cross-cut log inequality `(*)` and contains a
   nonzero nonnegative vector (`Case A`), then some active vertex `a* ∈ I` has
   `∑ b ∈ I.erase a*, exp (H a* b) ≥ dim(U_I) - 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace SphericalSoftPacking

open Finset

/-- Orthogonal complement of a subspace `U ≤ (Fin N → ℝ)` with respect to `innerProd`. -/
def orthoComp {N : ℕ} (U : Submodule ℝ (Fin N → ℝ)) : Submodule ℝ (Fin N → ℝ) where
  carrier := { x | ∀ y ∈ U, innerProd x y = 0 }
  add_mem' hx hy y hyU := by rw [innerProd_add_left, hx y hyU, hy y hyU, add_zero]
  zero_mem' y _ := innerProd_zero_left y
  smul_mem' c x hx y hyU := by rw [innerProd_smul_left, hx y hyU, mul_zero]

/-- Explicit orthogonal projection onto the span of an orthonormal frame `e : Fin d → (Fin N → ℝ)`. -/
def projFrame {N d : ℕ} (e : Fin d → (Fin N → ℝ)) (x : Fin N → ℝ) : Fin N → ℝ :=
  ∑ r : Fin d, innerProd x (e r) • e r

theorem projFrame_ortho {N d : ℕ} {e : Fin d → (Fin N → ℝ)}
    (he : ∀ r t : Fin d, innerProd (e r) (e t) = if r = t then 1 else 0)
    (x : Fin N → ℝ) (r : Fin d) :
    innerProd (x - projFrame e x) (e r) = 0 := by
  rw [innerProd_sub_left, projFrame, innerProd_sum_left, Finset.sum_eq_single r]
  · rw [innerProd_smul_left, he r r, ite_eq_left rfl, mul_one, sub_self]
  · intro t _ htr
    rw [innerProd_smul_left, he t r, ite_eq_right htr, mul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

theorem innerProd_projFrame_self {N d : ℕ} {e : Fin d → (Fin N → ℝ)}
    (he : ∀ r t : Fin d, innerProd (e r) (e t) = if r = t then 1 else 0)
    (x : Fin N → ℝ) :
    innerProd (projFrame e x) (projFrame e x) = ∑ r : Fin d, (innerProd x (e r)) ^ 2 := by
  unfold projFrame
  rw [innerProd_sum_left]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [innerProd_sum_right, Finset.sum_eq_single r]
  · rw [innerProd_smul_left, innerProd_smul_right, he r r, ite_eq_left rfl]; ring
  · intro t _ htr
    rw [innerProd_smul_left, innerProd_smul_right, he r t, ite_eq_right htr.symm, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

theorem innerProd_eq_projFrame_add_perp {N d : ℕ} {e : Fin d → (Fin N → ℝ)}
    (he : ∀ r t : Fin d, innerProd (e r) (e t) = if r = t then 1 else 0)
    (x y : Fin N → ℝ) :
    innerProd x y =
      ∑ r : Fin d, innerProd x (e r) * innerProd y (e r) +
      innerProd (x - projFrame e x) (y - projFrame e y) := by
  have hx_perp : innerProd (x - projFrame e x) (projFrame e y) = 0 := by
    change innerProd (x - projFrame e x) (∑ r : Fin d, innerProd y (e r) • e r) = 0
    rw [innerProd_sum_right]
    exact Finset.sum_eq_zero fun r _ => by rw [innerProd_smul_right, projFrame_ortho he x r, mul_zero]
  have hy_perp : innerProd (projFrame e x) (y - projFrame e y) = 0 := by
    rw [innerProd_comm]
    change innerProd (y - projFrame e y) (∑ r : Fin d, innerProd x (e r) • e r) = 0
    rw [innerProd_sum_right]
    exact Finset.sum_eq_zero fun r _ => by rw [innerProd_smul_right, projFrame_ortho he y r, mul_zero]
  have hpp : innerProd (projFrame e x) (projFrame e y) =
      ∑ r : Fin d, innerProd x (e r) * innerProd y (e r) := by
    unfold projFrame
    rw [innerProd_sum_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [innerProd_sum_right, Finset.sum_eq_single r]
    · rw [innerProd_smul_left, innerProd_smul_right, he r r, ite_eq_left rfl]; ring
    · intro t _ htr
      rw [innerProd_smul_left, innerProd_smul_right, he r t, ite_eq_right htr.symm, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hdecomp : x = projFrame e x + (x - projFrame e x) := by abel
  have hdecomp_y : y = projFrame e y + (y - projFrame e y) := by abel
  conv_lhs => rw [hdecomp, hdecomp_y]
  rw [innerProd_add_left, innerProd_add_right, innerProd_add_right,
    hpp, hy_perp, hx_perp, add_zero, zero_add]

theorem projFrame_eq_self_of_span {N d : ℕ} {e : Fin d → (Fin N → ℝ)}
    (he : ∀ r t : Fin d, innerProd (e r) (e t) = if r = t then 1 else 0)
    (c : Fin d → ℝ) :
    projFrame e (∑ r : Fin d, c r • e r) = ∑ r : Fin d, c r • e r := by
  unfold projFrame
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [innerProd_sum_left, Finset.sum_eq_single r]
  · rw [innerProd_smul_left, he r r, ite_eq_left rfl, mul_one]
  · intro t _ htr
    rw [innerProd_smul_left, he t r, ite_eq_right htr, mul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Every subspace `U ≤ (Fin N → ℝ)` of `finrank d` admits an explicit orthonormal frame
`e : Fin d → (Fin N → ℝ)` whose linear combinations equal `U`. -/
theorem exists_orthonormal_frame {N : ℕ} (U : Submodule ℝ (Fin N → ℝ)) :
    ∃ e : Fin (Module.finrank ℝ U) → (Fin N → ℝ),
      (∀ r t, innerProd (e r) (e t) = if r = t then 1 else 0) ∧
      (∀ x : Fin N → ℝ, x ∈ U ↔ ∃ c : Fin (Module.finrank ℝ U) → ℝ, x = ∑ r, c r • e r) := by
  suffices h : ∀ d : ℕ, ∀ U : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ U = d →
      ∃ e : Fin d → (Fin N → ℝ),
        (∀ r t, innerProd (e r) (e t) = if r = t then 1 else 0) ∧
        (∀ x : Fin N → ℝ, x ∈ U ↔ ∃ c : Fin d → ℝ, x = ∑ r, c r • e r) from
    h (Module.finrank ℝ U) U rfl
  intro d
  induction d with
  | zero =>
    intro U hU
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hU
    refine ⟨Fin.elim0, fun r => r.elim0, fun x => ?_⟩
    rw [hbot, Submodule.mem_bot]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, by simp⟩
    · rintro ⟨_, rfl⟩; simp
  | succ d ih =>
    intro U hU
    -- Since `finrank U = d + 1 > 0`, pick a nonzero `v ∈ U` and normalize it to `e0`.
    have hne_bot : U ≠ ⊥ := by
      intro hbot
      have := Submodule.finrank_eq_zero.mpr hbot
      omega
    obtain ⟨v, hvU, hv0⟩ : ∃ v ∈ U, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne_bot
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      exact hall x hx
    have hnv_pos : 0 < innerProd v v :=
      lt_of_le_of_ne (innerProd_self_nonneg v) (Ne.symm (mt innerProd_self_eq_zero.mp hv0))
    let s : ℝ := Real.sqrt (innerProd v v)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hnv_pos
    let e0 : Fin N → ℝ := s⁻¹ • v
    have he0U : e0 ∈ U := U.smul_mem _ hvU
    have he0_unit : innerProd e0 e0 = 1 := by
      rw [innerProd_smul_left, innerProd_smul_right]
      have hsq : s * s = innerProd v v := Real.mul_self_sqrt (le_of_lt hnv_pos)
      field_simp [ne_of_gt hs_pos]
      linarith
    -- Linear functional `φ : U →ₗ[ℝ] ℝ` given by `x ↦ ⟨x, e0⟩`.
    let φ : U →ₗ[ℝ] ℝ :=
      { toFun := fun x => innerProd x.1 e0
        map_add' := fun x y => innerProd_add_left x.1 y.1 e0
        map_smul' := fun c x => innerProd_smul_left c x.1 e0 }
    let U' : Submodule ℝ (Fin N → ℝ) := U ⊓ orthoComp (Submodule.span ℝ {e0})
    -- Show `finrank U' = d` via rank-nullity on `φ`.
    have hφ_surj : Function.Surjective φ := by
      intro a
      refine ⟨⟨a • e0, U.smul_mem a he0U⟩, ?_⟩
      change innerProd (a • e0) e0 = a
      rw [innerProd_smul_left, he0_unit, mul_one]
    have hrange_φ : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_φ, hU] at hrn
    have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = d := by omega
    -- Identify `LinearMap.ker φ` linearly with `U'`.
    have hmem_U' : ∀ x : Fin N → ℝ, x ∈ U' ↔ x ∈ U ∧ innerProd x e0 = 0 := by
      intro x
      simp only [U', Submodule.mem_inf, orthoComp, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxU, hxo⟩
        exact ⟨hxU, hxo e0 (Submodule.subset_span (Set.mem_singleton e0))⟩
      · rintro ⟨hxU, hx0⟩
        refine ⟨hxU, fun y hy => ?_⟩
        rw [Submodule.mem_span_singleton] at hy
        obtain ⟨c, rfl⟩ := hy
        rw [innerProd_smul_right, hx0, mul_zero]
    let equivU' : LinearMap.ker φ ≃ₗ[ℝ] U' :=
      { toFun := fun ⟨⟨x, hxU⟩, hxker⟩ => ⟨x, (hmem_U' x).mpr ⟨hxU, hxker⟩⟩
        invFun := fun ⟨x, hxU'⟩ => ⟨⟨x, ((hmem_U' x).mp hxU').1⟩, ((hmem_U' x).mp hxU').2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hU'_dim : Module.finrank ℝ U' = d := by
      rw [← equivU'.finrank_eq, hker_dim]
    obtain ⟨e', he'_ortho, he'_span⟩ := ih U' hU'_dim
    have he'_in_U' : ∀ r : Fin d, e' r ∈ U' := fun r =>
      (he'_span (e' r)).mpr ⟨fun t => if t = r then 1 else 0, by simp⟩
    -- Combine `e0` and `e'` via `Fin.cons e0 e'`.
    let e : Fin (d + 1) → (Fin N → ℝ) := Fin.cons e0 e'
    refine ⟨e, ?_, ?_⟩
    · intro r t
      refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun t' => ?_) t
      · simp [e, he0_unit]
      · simp only [e, Fin.cons_zero, Fin.cons_succ]
        rw [ite_eq_right (Fin.succ_ne_zero t').symm, innerProd_comm]
        exact ((hmem_U' (e' t')).mp (he'_in_U' t')).2
      · simp only [e, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
        exact ((hmem_U' (e' r')).mp (he'_in_U' r')).2
      · simp only [e, Fin.cons_succ, Fin.succ_inj]
        exact he'_ortho r' t'
    · intro x
      constructor
      · intro hxU
        let x' : Fin N → ℝ := x - innerProd x e0 • e0
        have hx'_U' : x' ∈ U' := (hmem_U' x').mpr
          ⟨U.sub_mem hxU (U.smul_mem _ he0U), by
            rw [innerProd_sub_left, innerProd_smul_left, he0_unit, mul_one, sub_self]⟩
        obtain ⟨c', hc'⟩ := (he'_span x').mp hx'_U'
        refine ⟨Fin.cons (innerProd x e0) c', ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [e, Fin.cons_zero, Fin.cons_succ]
        rw [← hc']
        simp only [x']
        abel
      · rintro ⟨c, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [e, Fin.cons_zero, Fin.cons_succ]
        refine U.add_mem (U.smul_mem _ he0U) ?_
        have hsumU' : (∑ r : Fin d, c r.succ • e' r) ∈ U' :=
          (he'_span _).mpr ⟨fun r => c r.succ, rfl⟩
        exact ((hmem_U' _).mp hsumU').1

/-- **Elementary Gordan separation on a coordinate subset `I ⊆ Fin s`**:
if `U_I` is supported on `I` and contains no nonzero nonnegative vector (`Case B`),
then there exists `u ∈ orthoComp U_I` with `0 < u a` for every `a ∈ I`. -/
theorem gordan_separation_on_finset {s : ℕ} {I : Finset (Fin s)} (hI : I.Nonempty)
    (U_I : Submodule ℝ (Fin s → ℝ))
    (hcaseB : ∀ α ∈ U_I, (∀ a ∈ I, 0 ≤ α a) → (∀ a, a ∉ I → α a = 0) → α = 0) :
    ∃ u : Fin s → ℝ, (∀ α ∈ U_I, innerProd u α = 0) ∧ (∀ a ∈ I, 0 < u a) := by
  classical
  -- Obtain an orthonormal frame for `U_I` so `P_⊥ x = x - projFrame e x` is continuous and linear.
  obtain ⟨e, he_ortho, he_span⟩ := exists_orthonormal_frame U_I
  let Pperp : (Fin s → ℝ) → (Fin s → ℝ) := fun x => x - projFrame e x
  have hPperp_cont : Continuous Pperp := by
    unfold Pperp projFrame
    refine continuous_id.sub (continuous_finsetSum _ fun r _ => ?_)
    have hdot : Continuous (fun x : Fin s → ℝ => innerProd x (e r)) := by
      unfold innerProd
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    exact hdot.smul continuous_const
  have hPperp_add : ∀ x y, Pperp (x + y) = Pperp x + Pperp y := fun x y => by
    unfold Pperp projFrame
    simp only [innerProd_add_left, add_smul, Finset.sum_add_distrib]
    abel
  have hPperp_smul : ∀ (c : ℝ) (x : Fin s → ℝ), Pperp (c • x) = c • Pperp x := fun c x => by
    unfold Pperp projFrame
    simp only [innerProd_smul_left, mul_smul, ← Finset.smul_sum, smul_sub]
  have hPperp_ortho : ∀ x, ∀ α ∈ U_I, innerProd (Pperp x) α = 0 := by
    intro x α hα
    obtain ⟨c, rfl⟩ := (he_span α).mp hα
    rw [innerProd_sum_right]
    exact Finset.sum_eq_zero fun r _ => by
      rw [innerProd_smul_right, projFrame_ortho he_ortho x r, mul_zero]
  have hPperp_self : ∀ x y, innerProd (Pperp x) (Pperp y) = innerProd (Pperp x) y := by
    intro x y
    unfold Pperp
    rw [innerProd_sub_right]
    have h0 : innerProd (x - projFrame e x) (projFrame e y) = 0 := by
      change innerProd (x - projFrame e x) (∑ r, innerProd y (e r) • e r) = 0
      rw [innerProd_sum_right]
      exact Finset.sum_eq_zero fun r _ => by
        rw [innerProd_smul_right, projFrame_ortho he_ortho x r, mul_zero]
    rw [h0, sub_zero]
  -- Define the probability simplex `Δ_I ⊆ Fin s → ℝ`.
  let Δ : Set (Fin s → ℝ) :=
    { x | (∀ a ∈ I, 0 ≤ x a) ∧ (∀ a, a ∉ I → x a = 0) ∧ ∑ a ∈ I, x a = 1 }
  have hΔ_conv : Convex ℝ Δ := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i hi => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.1 i hi, hy.1 i hi],
      fun i hi => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.1 i hi, hy.2.1 i hi, mul_zero, add_zero],
      ?_⟩
    calc ∑ i ∈ I, (a • x + b • y) i
        = a * ∑ i ∈ I, x i + b * ∑ i ∈ I, y i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = a * 1 + b * 1 := by rw [hx.2.2, hy.2.2]
      _ = 1 := by linarith
  have hΔ_sub_box : Δ ⊆ Set.pi Set.univ (fun _ : Fin s => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    by_cases hi : i ∈ I
    · refine ⟨hx.1 i hi, ?_⟩
      have hle := Finset.single_le_sum (fun j hj => hx.1 j hj) hi
      linarith [hx.2.2]
    · rw [hx.2.1 i hi]; exact ⟨le_refl 0, zero_le_one⟩
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { x : Fin s → ℝ | ∀ a ∈ I, 0 ≤ x a } := by
      have heq : { x : Fin s → ℝ | ∀ a ∈ I, 0 ≤ x a } =
          ⋂ a ∈ I, { x : Fin s → ℝ | (0 : ℝ) ≤ x a } := by
        ext x; simp
      rw [heq]
      exact isClosed_biInter fun a _ => isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed { x : Fin s → ℝ | ∀ a, a ∉ I → x a = 0 } := by
      have heq : { x : Fin s → ℝ | ∀ a, a ∉ I → x a = 0 } =
          ⋂ a : Fin s, ⋂ (_ : a ∉ I), { x : Fin s → ℝ | x a = 0 } := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply a) continuous_const
    have h3 : IsClosed { x : Fin s → ℝ | ∑ a ∈ I, x a = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
    exact h1.inter (h2.inter h3)
  have hΔ_cpt : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub_box
  obtain ⟨a0, ha0⟩ := hI
  let std : Fin s → (Fin s → ℝ) := fun a b => if b = a then 1 else 0
  have hstd_mem : ∀ a ∈ I, std a ∈ Δ := by
    intro a ha
    refine ⟨fun b _ => by by_cases h : b = a <;> simp [std, h],
      fun b hb => by
        have hba : b ≠ a := fun h => hb (h ▸ ha)
        simp [std, hba],
      ?_⟩
    rw [Finset.sum_eq_single a]
    · simp [std]
    · intro b _ hba; simp [std, hba]
    · intro h; exact absurd ha h
  -- Projected simplex `K = Pperp '' Δ` is nonempty, compact, convex, and excludes `0`.
  let K : Set (Fin s → ℝ) := Pperp '' Δ
  have hK_ne : K.Nonempty := ⟨Pperp (std a0), std a0, hstd_mem a0 ha0, rfl⟩
  have hK_cpt : IsCompact K := hΔ_cpt.image hPperp_cont
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hΔ_conv hx hy ha hb hab, ?_⟩
    rw [hPperp_add, hPperp_smul, hPperp_smul]
  obtain ⟨u, huK, hu_min⟩ := hK_cpt.exists_isMinOn hK_ne continuous_normSq.continuousOn
  obtain ⟨x_min, hx_min_Δ, rfl⟩ := huK
  have hu_ne : Pperp x_min ≠ 0 := by
    intro h0
    have hmem : x_min ∈ U_I := by
      have heq : x_min = projFrame e x_min := sub_eq_zero.mp h0
      rw [heq]
      exact (he_span _).mpr ⟨fun r => innerProd x_min (e r), rfl⟩
    have hx0 : x_min = 0 := hcaseB x_min hmem hx_min_Δ.1 hx_min_Δ.2.1
    have hsum := hx_min_Δ.2.2
    rw [hx0] at hsum
    simp at hsum
  have hu_pos : 0 < innerProd (Pperp x_min) (Pperp x_min) :=
    lt_of_le_of_ne (innerProd_self_nonneg _) (Ne.symm (mt innerProd_self_eq_zero.mp hu_ne))
  refine ⟨Pperp x_min, hPperp_ortho x_min, fun a ha => ?_⟩
  have hopt := innerProd_minNorm_le hK_conv ⟨x_min, hx_min_Δ, rfl⟩
    (fun y hy => hu_min hy) (Pperp (std a)) ⟨std a, hstd_mem a ha, rfl⟩
  rw [hPperp_self x_min (std a)] at hopt
  have hdot_std : innerProd (Pperp x_min) (std a) = Pperp x_min a := by
    unfold innerProd std
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hdot_std] at hopt
  exact lt_of_lt_of_le hu_pos hopt

/-- **Case A Vertex-Peeling Lemma (Step 5)**:
Let `U_I ≤ (Fin s → ℝ)` be a subspace supported in `I` of dimension `d' ≥ 2` satisfying the
cross-cut inequality `hstar` for a real matrix `H`, and suppose `U_I` contains a nonzero
nonnegative vector (`Case A`). Then some vertex `a* ∈ I` is active on `U_I` and satisfies
`∑ b ∈ I.erase a*, exp (H a* b) ≥ d' - 1`. -/
theorem caseA_vertex_peeling {s : ℕ} {I : Finset (Fin s)}
    (U_I : Submodule ℝ (Fin s → ℝ))
    (hsupp : ∀ α ∈ U_I, ∀ a, a ∉ I → α a = 0)
    (hdim : 2 ≤ Module.finrank ℝ U_I)
    (H : Fin s → Fin s → ℝ)
    (hstar : ∀ α ∈ U_I, (∃ a ∈ I, 0 < α a) → (∃ b ∈ I, α b < 0) →
      0 ≤ ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * H a b)
    (hcaseA : ∃ lam ∈ U_I, (∀ a ∈ I, 0 ≤ lam a) ∧ (∃ a ∈ I, 0 < lam a)) :
    ∃ a ∈ I, (∃ lam ∈ U_I, lam a ≠ 0) ∧
      ((Module.finrank ℝ U_I : ℝ) - 1) ≤ ∑ b ∈ I.erase a, Real.exp (H a b) := by
  classical
  -- Choose `lam ∈ U_I ∩ ℝ_{≥ 0}^I \ {0}` with minimal support size `|T|`.
  let hasSize (m : ℕ) : Prop :=
    ∃ v ∈ U_I, (∀ a ∈ I, 0 ≤ v a) ∧ (∃ a ∈ I, 0 < v a) ∧
      (I.filter (fun a => 0 < v a)).card = m
  have hex_size : ∃ m, hasSize m := by
    obtain ⟨v, hvU, hvnn, hvpos⟩ := hcaseA
    exact ⟨(I.filter (fun a => 0 < v a)).card, v, hvU, hvnn, hvpos, rfl⟩
  let m0 := Nat.find hex_size
  have hm0 : hasSize m0 := Nat.find_spec hex_size
  have hm0_min : ∀ m < m0, ¬ hasSize m := fun m hm => Nat.find_min hex_size hm
  obtain ⟨lam0, hlam0_U, hlam0_nn, hlam0_pos, hlam0_card⟩ := hm0
  let T : Finset (Fin s) := I.filter (fun a => 0 < lam0 a)
  have hT_sub : T ⊆ I := Finset.filter_subset _ _
  have hT_ne : T.Nonempty := by
    obtain ⟨a, haI, hapos⟩ := hlam0_pos
    exact ⟨a, Finset.mem_filter.mpr ⟨haI, hapos⟩⟩
  have hsum0_pos : 0 < ∑ a ∈ T, lam0 a := by
    obtain ⟨a, haT⟩ := hT_ne
    have hapos : 0 < lam0 a := (Finset.mem_filter.mp haT).2
    exact lt_of_lt_of_le hapos
      (Finset.single_le_sum (fun b hb => le_of_lt (Finset.mem_filter.mp hb).2) haT)
  -- Normalize `lam := (∑ a ∈ T, lam0 a)⁻¹ • lam0`.
  let lam : Fin s → ℝ := (∑ a ∈ T, lam0 a)⁻¹ • lam0
  have hlam_U : lam ∈ U_I := U_I.smul_mem _ hlam0_U
  have hlam_pos : ∀ a ∈ T, 0 < lam a := fun a ha => by
    simp only [lam, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hsum0_pos) (Finset.mem_filter.mp ha).2
  have hlam_zero : ∀ a, a ∉ T → lam a = 0 := fun a ha => by
    simp only [lam, Pi.smul_apply, smul_eq_mul]
    have h0 : lam0 a = 0 := by
      by_cases haI : a ∈ I
      · have hnot : ¬ (0 < lam0 a) := fun hp => ha (Finset.mem_filter.mpr ⟨haI, hp⟩)
        exact le_antisymm (not_lt.mp hnot) (hlam0_nn a haI)
      · exact hsupp lam0 hlam0_U a haI
    rw [h0, mul_zero]
  have hlam_sum : ∑ a ∈ T, lam a = 1 := by
    have h1 : ∑ a ∈ T, lam a = (∑ a ∈ T, lam0 a)⁻¹ * ∑ a ∈ T, lam0 a := by
      rw [Finset.mul_sum]; rfl
    rw [h1, inv_mul_cancel₀ (ne_of_gt hsum0_pos)]
  -- Coordinate projection `π : U_I →ₗ[ℝ] (Fin s → ℝ)` onto `Tbar := I \ T`.
  let Tbar : Finset (Fin s) := I \ T
  let π : U_I →ₗ[ℝ] (Fin s → ℝ) :=
    { toFun := fun α b => if b ∈ Tbar then α.1 b else 0
      map_add' := fun α₁ α₂ => by funext b; by_cases hb : b ∈ Tbar <;> simp [hb]
      map_smul' := fun c α => by funext b; by_cases hb : b ∈ Tbar <;> simp [hb] }
  -- Show `ker π` is spanned by `⟨lam, hlam_U⟩`, hence `finrank (ker π) = 1`.
  have hker_eq_span : ∀ β : U_I, β ∈ LinearMap.ker π → ∃ c : ℝ, β.1 = c • lam := by
    intro ⟨β, hβU⟩ hβker
    have hβ_zero_Tbar : ∀ b ∈ Tbar, β b = 0 := fun b hb => by
      have h0 := congrFun hβker b
      simpa only [π, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hb, Pi.zero_apply] using h0
    have hβ_zero_offT : ∀ a, a ∉ T → β a = 0 := fun a ha => by
      by_cases haI : a ∈ I
      · exact hβ_zero_Tbar a (Finset.mem_sdiff.mpr ⟨haI, ha⟩)
      · exact hsupp β hβU a haI
    -- Pick `a0 ∈ T` and set `c = β a0 / lam a0`. If `δ := β - c • lam ≠ 0`, contradict minimality of `|T|`.
    obtain ⟨a0, ha0T⟩ := hT_ne
    let c : ℝ := β a0 / lam a0
    refine ⟨c, ?_⟩
    let δ : Fin s → ℝ := β - c • lam
    have hδU : δ ∈ U_I := U_I.sub_mem hβU (U_I.smul_mem c hlam_U)
    have hδ_offT : ∀ a, a ∉ T → δ a = 0 := fun a ha => by
      simp only [δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hβ_zero_offT a ha, hlam_zero a ha,
        mul_zero, sub_zero]
    have hδ_a0 : δ a0 = 0 := by
      simp only [δ, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt (hlam_pos a0 ha0T)]
      ring
    by_contra hne
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
    -- Pick `η ∈ {δ, -δ}` having at least one strictly positive coordinate in `T`.
    have hex_pos_η : ∃ η ∈ U_I, (∀ a, a ∉ T → η a = 0) ∧ η a0 = 0 ∧ (∃ a ∈ T, 0 < η a) := by
      have hex_nz : ∃ a ∈ T, δ a ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hδ_ne
        funext a
        by_cases ha : a ∈ T
        · exact hall a ha
        · exact hδ_offT a ha
      obtain ⟨a, haT, hda⟩ := hex_nz
      rcases lt_or_gt_of_ne hda with hlt | hgt
      · exact ⟨-δ, U_I.neg_mem hδU, fun b hb => by simp [hδ_offT b hb],
          by simp [hδ_a0], a, haT, by simp [hlt]⟩
      · exact ⟨δ, hδU, hδ_offT, hδ_a0, a, haT, hgt⟩
    obtain ⟨η, hηU, hη_offT, hη_a0, a_pos, ha_pos_T, hη_pos⟩ := hex_pos_η
    -- Let `P = T.filter (fun a => 0 < η a)` and minimize `lam a / η a` over `P`.
    let P : Finset (Fin s) := T.filter (fun a => 0 < η a)
    have hP_ne : P.Nonempty := ⟨a_pos, Finset.mem_filter.mpr ⟨ha_pos_T, hη_pos⟩⟩
    obtain ⟨a_min, ha_min_P, ha_min_le⟩ := Finset.exists_min_image P (fun a => lam a / η a) hP_ne
    have ha_min_T : a_min ∈ T := (Finset.mem_filter.mp ha_min_P).1
    have hη_min_pos : 0 < η a_min := (Finset.mem_filter.mp ha_min_P).2
    let t : ℝ := lam a_min / η a_min
    have ht_pos : 0 < t := div_pos (hlam_pos a_min ha_min_T) hη_min_pos
    let lam' : Fin s → ℝ := lam - t • η
    have hlam'_U : lam' ∈ U_I := U_I.sub_mem hlam_U (U_I.smul_mem t hηU)
    have hlam'_nn : ∀ a ∈ I, 0 ≤ lam' a := by
      intro a haI
      by_cases haT : a ∈ T
      · simp only [lam', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hpos : 0 < η a
        · have haP : a ∈ P := Finset.mem_filter.mpr ⟨haT, hpos⟩
          have hle : t ≤ lam a / η a := ha_min_le a haP
          have hmul : t * η a ≤ lam a := (le_div_iff₀ hpos).mp hle
          linarith
        · have hle0 : η a ≤ 0 := not_lt.mp hpos
          have hlam_a : 0 < lam a := hlam_pos a haT
          nlinarith
      · simp only [lam', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          hlam_zero a haT, hη_offT a haT, mul_zero, sub_zero, le_refl]
    have hlam'_a0_pos : 0 < lam' a0 := by
      simp only [lam', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hη_a0, mul_zero, sub_zero]
      exact hlam_pos a0 ha0T
    have hlam'_amin_zero : lam' a_min = 0 := by
      simp only [lam', t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hη_min_pos]
      ring
    have hsupp_ssub : I.filter (fun a => 0 < lam' a) ⊂ T := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨a_min, ha_min_T, ?_⟩
        simp [hlam'_amin_zero]
      · intro a ha
        have hapos := (Finset.mem_filter.mp ha).2
        by_contra haT
        have h0 : lam' a = 0 := by
          simp only [lam', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            hlam_zero a haT, hη_offT a haT, mul_zero, sub_zero]
        linarith
    have hcard_lt : (I.filter (fun a => 0 < lam' a)).card < m0 := by
      rw [← hlam0_card]
      exact Finset.card_lt_card hsupp_ssub
    exact hm0_min _ hcard_lt ⟨lam', hlam'_U, hlam'_nn, ⟨a0, hT_sub ha0T, hlam'_a0_pos⟩, rfl⟩
  -- Compute `finrank (LinearMap.range π) ≥ finrank U_I - 1`.
  have hker_le : Module.finrank ℝ (LinearMap.ker π) ≤ 1 := by
    let ψ : ℝ →ₗ[ℝ] LinearMap.ker π :=
      { toFun := fun c => ⟨⟨c • lam, U_I.smul_mem c hlam_U⟩, by
          funext b
          by_cases hb : b ∈ Tbar
          · have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
            simp [π, hb, hlam_zero b hbT]
          · simp [π, hb]⟩
        map_add' := fun c₁ c₂ => by
          apply Subtype.ext; apply Subtype.ext
          simp only [add_smul, Submodule.coe_add]
        map_smul' := fun r c => by
          apply Subtype.ext; apply Subtype.ext
          simp only [smul_eq_mul, mul_smul, SetLike.val_smul, RingHom.id_apply] }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨β, hβker⟩
      obtain ⟨c, hc⟩ := hker_eq_span β hβker
      refine ⟨c, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact hc.symm
    have h1 := LinearMap.finrank_le_finrank_of_surjective hψ_surj
    simpa only [Module.finrank_self] using h1
  have hrange_dim : Module.finrank ℝ U_I - 1 ≤ Module.finrank ℝ (LinearMap.range π) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    omega
  -- Define `h b = ∑ a ∈ T, lam a * H a b` for `b ∈ Tbar` and prove `0 ≤ ∑_{b ∈ Tbar} max 0 (-γ b) * h b`.
  let h : Fin s → ℝ := fun b => ∑ a ∈ T, lam a * H a b
  have hγ_neg_bound : ∀ γ ∈ LinearMap.range π, (∃ b ∈ Tbar, γ b < 0) →
      0 ≤ ∑ b ∈ Tbar, max 0 (-γ b) * h b := by
    intro γ hγ_mem hγ_neg
    obtain ⟨⟨α, hαU⟩, hπα⟩ := hγ_mem
    have hγ_eq : ∀ b ∈ Tbar, γ b = α b := fun b hb => by
      have := congrFun hπα b
      simpa only [π, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hb] using this.symm
    -- If `S := ∑ b ∈ Tbar, max 0 (-γ b) * h b < 0`, pick explicit large `R > 0` to contradict `hstar (R • lam + α)`.
    by_contra hlt
    push Not at hlt
    set S := ∑ b ∈ Tbar, max 0 (-γ b) * h b
    have hS_neg : S < 0 := hlt
    -- Bound `|α a| / lam a` on `T` and the remaining constant term `C`.
    let M0 : ℝ := ∑ a ∈ T, |α a| / lam a
    have hM0_nn : 0 ≤ M0 := Finset.sum_nonneg fun a ha => div_nonneg (abs_nonneg _) (le_of_lt (hlam_pos a ha))
    let C : ℝ :=
      (∑ a ∈ T, ∑ b ∈ Tbar, |α a| * max 0 (-γ b) * |H a b|) +
      (∑ a ∈ Tbar, ∑ b ∈ Tbar, max 0 (α a) * max 0 (-γ b) * H a b)
    let R : ℝ := max (M0 + 1) ((|C| + 1) / (-S))
    have hR_gt_M0 : M0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR_pos : 0 < R := lt_of_le_of_lt hM0_nn hR_gt_M0
    have hR_big : |C| < R * (-S) := by
      have h1 : (|C| + 1) / (-S) ≤ R := le_max_right _ _
      have h2 : |C| + 1 ≤ R * (-S) := (div_le_iff₀ (neg_pos.mpr hS_neg)).mp h1
      linarith
    let β : Fin s → ℝ := R • lam + α
    have hβU : β ∈ U_I := U_I.add_mem (U_I.smul_mem R hlam_U) hαU
    have hβ_pos_on_T : ∀ a ∈ T, 0 < β a := by
      intro a haT
      have hratio : |α a| / lam a ≤ M0 :=
        Finset.single_le_sum (fun x hx => div_nonneg (abs_nonneg _) (le_of_lt (hlam_pos x hx))) haT
      have hlt_R : |α a| / lam a < R := lt_of_le_of_lt hratio hR_gt_M0
      have hmul : |α a| < R * lam a := (div_lt_iff₀ (hlam_pos a haT)).mp hlt_R
      have hneg_le : -|α a| ≤ α a := neg_abs_le (α a)
      simp only [β, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hβ_on_Tbar : ∀ b ∈ Tbar, β b = γ b := fun b hb => by
      have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
      simp only [β, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlam_zero b hbT, mul_zero, zero_add]
      exact (hγ_eq b hb).symm
    have hex_pos : ∃ a ∈ I, 0 < β a := by
      obtain ⟨a, haT⟩ := hT_ne
      exact ⟨a, hT_sub haT, hβ_pos_on_T a haT⟩
    have hex_neg : ∃ b ∈ I, β b < 0 := by
      obtain ⟨b, hbTbar, hbneg⟩ := hγ_neg
      exact ⟨b, (Finset.mem_sdiff.mp hbTbar).1, by rw [hβ_on_Tbar b hbTbar]; exact hbneg⟩
    have hst := hstar β hβU hex_pos hex_neg
    -- Every `b ∈ T` has `max 0 (-β b) = 0`, so the inner sum collapses to `b ∈ Tbar`.
    have hinner_eq : ∀ a ∈ I,
        ∑ b ∈ I, max 0 (β a) * max 0 (-β b) * H a b =
        ∑ b ∈ Tbar, max 0 (β a) * max 0 (-γ b) * H a b := by
      intro a _
      rw [← Finset.sum_subset Finset.sdiff_subset]
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [hβ_on_Tbar b hb]
      · intro b hbI hbnot
        have hbT : b ∈ T := by
          by_contra hnotT
          exact hbnot (Finset.mem_sdiff.mpr ⟨hbI, hnotT⟩)
        have hpos := hβ_pos_on_T b hbT
        have hmax0 : max (0 : ℝ) (-β b) = 0 := max_eq_left (by linarith)
        rw [hmax0, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hinner_eq] at hst
    -- Split outer sum over `I = T ∪ Tbar`.
    have hI_union : T ∪ Tbar = I := Finset.union_sdiff_of_subset hT_sub
    have hTTbar_disj : Disjoint T Tbar := Finset.disjoint_sdiff
    rw [← hI_union, Finset.sum_union hTTbar_disj] at hst
    -- Evaluate `T` part: `R * S + ∑_{a ∈ T, b ∈ Tbar} α a * max 0 (-γ b) * H a b`.
    have hT_part :
        ∑ a ∈ T, ∑ b ∈ Tbar, max 0 (β a) * max 0 (-γ b) * H a b =
        R * S + ∑ a ∈ T, ∑ b ∈ Tbar, α a * max 0 (-γ b) * H a b := by
      have h1 : ∀ a ∈ T, ∑ b ∈ Tbar, max 0 (β a) * max 0 (-γ b) * H a b =
          R * (∑ b ∈ Tbar, lam a * max 0 (-γ b) * H a b) +
          ∑ b ∈ Tbar, α a * max 0 (-γ b) * H a b := by
        intro a haT
        have hmax : max (0 : ℝ) (β a) = R * lam a + α a :=
          max_eq_right (le_of_lt (hβ_pos_on_T a haT))
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hmax]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    -- Bound the `Tbar` part + error part by `C ≤ |C|`.
    have herr_le :
        (∑ a ∈ T, ∑ b ∈ Tbar, α a * max 0 (-γ b) * H a b) +
        (∑ a ∈ Tbar, ∑ b ∈ Tbar, max 0 (β a) * max 0 (-γ b) * H a b) ≤ C := by
      have hTbar_eq :
          ∑ a ∈ Tbar, ∑ b ∈ Tbar, max 0 (β a) * max 0 (-γ b) * H a b =
          ∑ a ∈ Tbar, ∑ b ∈ Tbar, max 0 (α a) * max 0 (-γ b) * H a b := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
        rw [hβ_on_Tbar a ha, hγ_eq a ha]
      rw [hTbar_eq]
      have h1 : ∑ a ∈ T, ∑ b ∈ Tbar, α a * max 0 (-γ b) * H a b ≤
          ∑ a ∈ T, ∑ b ∈ Tbar, |α a| * max 0 (-γ b) * |H a b| := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have hnn : 0 ≤ max (0 : ℝ) (-γ b) := le_max_left _ _
        calc α a * max 0 (-γ b) * H a b
            = max 0 (-γ b) * (α a * H a b) := by ring
          _ ≤ max 0 (-γ b) * |α a * H a b| := mul_le_mul_of_nonneg_left (le_abs_self _) hnn
          _ = |α a| * max 0 (-γ b) * |H a b| := by rw [abs_mul]; ring
      exact add_le_add h1 (le_refl _)
    rw [hT_part] at hst
    have hCle : C ≤ |C| := le_abs_self C
    linarith
  -- Step 4: Count `B+ = Tbar.filter (fun b => 0 ≤ h b)` has cardinality `≥ finrank (range π) ≥ finrank U_I - 1`.
  let Bpos : Finset (Fin s) := Tbar.filter (fun b => 0 ≤ h b)
  have hBpos_card : Module.finrank ℝ U_I - 1 ≤ Bpos.card := by
    by_contra hlt
    push Not at hlt
    have hlt_range : Bpos.card < Module.finrank ℝ (LinearMap.range π) := lt_of_lt_of_le hlt hrange_dim
    let ρ : LinearMap.range π →ₗ[ℝ] (Bpos → ℝ) :=
      { toFun := fun γ b => γ.1 b.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker ρ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ρ
      have hrg : Module.finrank ℝ (LinearMap.range ρ) ≤ Bpos.card := by
        have h1 := Submodule.finrank_le (LinearMap.range ρ)
        simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using h1
      omega
    have hker_ne : LinearMap.ker ρ ≠ ⊥ := fun hbot => by
      have := Submodule.finrank_eq_zero.mpr hbot; omega
    obtain ⟨⟨γ, hγ_mem⟩, hγ_ker, hγ_nz⟩ : ∃ x ∈ LinearMap.ker ρ, x ≠ 0 := by
      by_contra hall; push Not at hall
      apply hker_ne; rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; exact hall x hx
    have hγ_zero_Bpos : ∀ b ∈ Bpos, γ b = 0 := fun b hb => congrFun hγ_ker ⟨b, hb⟩
    have hγ_zero_off : ∀ b, b ∉ Tbar → γ b = 0 := by
      obtain ⟨⟨α, _⟩, hπα⟩ := hγ_mem
      intro b hb
      have := congrFun hπα b
      simpa only [π, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hb] using this.symm
    have hγ_ne_zero : γ ≠ 0 := fun h0 => hγ_nz (Subtype.ext h0)
    have hex_nz_Tbar : ∃ b ∈ Tbar, γ b ≠ 0 := by
      by_contra hall; push Not at hall; apply hγ_ne_zero; funext b
      by_cases hb : b ∈ Tbar
      · exact hall b hb
      · exact hγ_zero_off b hb
    -- Choose `γ' ∈ {γ, -γ}` with at least one strictly negative entry in `Tbar`.
    obtain ⟨b0, hb0_Tbar, hb0_nz⟩ := hex_nz_Tbar
    have hex_neg_γ' : ∃ γ' ∈ LinearMap.range π,
        (∀ b ∈ Bpos, γ' b = 0) ∧ (∃ b ∈ Tbar, γ' b < 0) := by
      rcases lt_or_gt_of_ne hb0_nz with hlt0 | hgt0
      · exact ⟨γ, hγ_mem, hγ_zero_Bpos, b0, hb0_Tbar, hlt0⟩
      · exact ⟨-γ, (LinearMap.range π).neg_mem hγ_mem,
          fun b hb => by simp [hγ_zero_Bpos b hb], b0, hb0_Tbar, by simp [hgt0]⟩
    obtain ⟨γ', hγ'_mem, hγ'_Bpos, b1, hb1_Tbar, hb1_neg⟩ := hex_neg_γ'
    have hge0 := hγ_neg_bound γ' hγ'_mem ⟨b1, hb1_Tbar, hb1_neg⟩
    have hle_zero : ∀ b ∈ Tbar, max 0 (-γ' b) * h b ≤ 0 := by
      intro b hb
      by_cases hbB : b ∈ Bpos
      · rw [hγ'_Bpos b hbB, neg_zero, max_self, zero_mul]
      · have hhb : h b < 0 := not_le.mp fun hge => hbB (Finset.mem_filter.mpr ⟨hb, hge⟩)
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (le_of_lt hhb)
    have hb1_not_Bpos : b1 ∉ Bpos := fun hB => by
      have := hγ'_Bpos b1 hB; linarith
    have hhb1_neg : h b1 < 0 := not_le.mp fun hge => hb1_not_Bpos (Finset.mem_filter.mpr ⟨hb1_Tbar, hge⟩)
    have hstrict_b1 : max 0 (-γ' b1) * h b1 < 0 := by
      have hpos : 0 < max (0 : ℝ) (-γ' b1) := lt_of_lt_of_le (neg_pos.mpr hb1_neg) (le_max_right _ _)
      exact mul_neg_of_pos_of_neg hpos hhb1_neg
    have hsum_neg : ∑ b ∈ Tbar, max 0 (-γ' b) * h b < 0 := by
      calc ∑ b ∈ Tbar, max 0 (-γ' b) * h b
          < ∑ _b ∈ Tbar, (0 : ℝ) := Finset.sum_lt_sum hle_zero ⟨b1, hb1_Tbar, hstrict_b1⟩
        _ = 0 := by simp
    linarith
  -- Step 5: Jensen on `Real.exp` over `T` for each `b ∈ Bpos`, then average over `a ∈ T`.
  have hBpos_ge1 : ∀ b ∈ Bpos, (1 : ℝ) ≤ ∑ a ∈ T, lam a * Real.exp (H a b) := by
    intro b hb
    have hhb : 0 ≤ h b := (Finset.mem_filter.mp hb).2
    have hj := convexOn_exp.map_sum_le (t := T) (w := lam) (p := fun a => H a b)
      (fun a ha => le_of_lt (hlam_pos a ha)) hlam_sum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hj
    have hexp_ge : (1 : ℝ) ≤ Real.exp (h b) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hhb
    exact le_trans hexp_ge hj
  have havg : ((Module.finrank ℝ U_I : ℝ) - 1) ≤
      ∑ a ∈ T, lam a * ∑ b ∈ I.erase a, Real.exp (H a b) := by
    have hcast : ((Module.finrank ℝ U_I : ℝ) - 1) ≤ (Bpos.card : ℝ) := by
      have h1 : (Module.finrank ℝ U_I - 1 : ℕ) ≤ Bpos.card := hBpos_card
      have h2 : ((Module.finrank ℝ U_I - 1 : ℕ) : ℝ) ≤ (Bpos.card : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ U_I), Nat.cast_one] at h2
      exact h2
    calc ((Module.finrank ℝ U_I : ℝ) - 1)
        ≤ (Bpos.card : ℝ) := hcast
      _ = ∑ _b ∈ Bpos, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ b ∈ Bpos, ∑ a ∈ T, lam a * Real.exp (H a b) := Finset.sum_le_sum hBpos_ge1
      _ = ∑ a ∈ T, ∑ b ∈ Bpos, lam a * Real.exp (H a b) := Finset.sum_comm
      _ = ∑ a ∈ T, lam a * ∑ b ∈ Bpos, Real.exp (H a b) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a ∈ T, lam a * ∑ b ∈ I.erase a, Real.exp (H a b) := by
          refine Finset.sum_le_sum fun a haT =>
            mul_le_mul_of_nonneg_left ?_ (le_of_lt (hlam_pos a haT))
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_of_lt (Real.exp_pos _))
          intro b hb
          have hbTbar : b ∈ Tbar := (Finset.mem_filter.mp hb).1
          rw [Finset.mem_erase]
          exact ⟨fun hba => (Finset.mem_sdiff.mp hbTbar).2 (hba ▸ haT),
            (Finset.mem_sdiff.mp hbTbar).1⟩
  obtain ⟨a_star, ha_star_T, ha_star_max⟩ :=
    Finset.exists_max_image T (fun a => ∑ b ∈ I.erase a, Real.exp (H a b)) hT_ne
  refine ⟨a_star, hT_sub ha_star_T, ⟨lam, hlam_U, ne_of_gt (hlam_pos a_star ha_star_T)⟩, ?_⟩
  have hle_max :
      ∑ a ∈ T, lam a * ∑ b ∈ I.erase a, Real.exp (H a b) ≤
        ∑ b ∈ I.erase a_star, Real.exp (H a_star b) := by
    calc ∑ a ∈ T, lam a * ∑ b ∈ I.erase a, Real.exp (H a b)
        ≤ ∑ a ∈ T, lam a * ∑ b ∈ I.erase a_star, Real.exp (H a_star b) :=
          Finset.sum_le_sum fun a haT =>
            mul_le_mul_of_nonneg_left (ha_star_max a haT) (le_of_lt (hlam_pos a haT))
      _ = (∑ a ∈ T, lam a) * ∑ b ∈ I.erase a_star, Real.exp (H a_star b) :=
          (Finset.sum_mul _ _ _).symm
      _ = ∑ b ∈ I.erase a_star, Real.exp (H a_star b) := by rw [hlam_sum, one_mul]
  exact le_trans havg hle_max

end SphericalSoftPacking
