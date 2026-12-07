module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import SphericalSoftPacking.SubspacePeeling

/-!
# Unconditional Subspace Cross-Cut Log-Energy Lower Bound

This module settles `subspace_crosscut_log_energy_lower_bound` in full
generality by pure finite-dimensional linear algebra and convexity, with no spherical geometry,
no compactness, and no Gordan separation:

- `caseB_exists_saturated_vector`: if `U_I ≤ (Fin s → ℝ)` contains no nonzero vector nonnegative
  on `I` (`Case B`), then a finite rank-nullity iteration produces a vector `α ∈ U_I` with
  `α a ≤ 1` for all `a ∈ I` and at least `dim(U_I)` coordinates equal to `1`.
- `caseB_vertex_peeling_bilinear`: plugging that single saturated vector `α` into any symmetric
  nonnegative weight matrix `W` satisfying the bilinear cross-cut inequality
  `‖α⁺‖₁ ‖α⁻‖₁ ≤ ∑ a, b ∈ I, α⁺_a α⁻_b W a b` forces some active vertex `b* ∈ I` to satisfy
  `dim(U_I) ≤ ∑ a ∈ I.erase b*, W b* a`.
- `caseB_vertex_peeling`: applying Jensen's inequality for `Real.exp` yields the same degree lower
  bound `dim(U_I) ≤ ∑ a ∈ I.erase b*, exp (H b* a)` under the logarithmic cross-cut hypothesis.
- `subspace_crosscut_log_energy_lower_bound_caseB`: peeling induction in `Case B` gives the
  stronger sharp bound `d * (d + 1) ≤ ∑_{a ≠ b ∈ I} exp (H a b)` (attained on `s = d + 1` with
  `U = {α | ∑ α_a = 0}` and `H = 0`).
- `subspace_crosscut_log_energy_lower_bound`: combining `caseA_vertex_peeling` and
  `caseB_vertex_peeling` yields `d * (d - 1) ≤ ∑_{a ≠ b} exp (H a b)` unconditionally for every
  subspace `U ≤ (Fin s → ℝ)` and symmetric real matrix `H`.
-/

set_option autoImplicit false

@[expose] public section

namespace SphericalSoftPacking

open Finset

/-! ## Saturated vectors and Case B vertex peeling -/

/-- **Case B Saturated-Vector Lemma**:
If `U_I ≤ (Fin s → ℝ)` contains no nonzero vector nonnegative on `I`, then for every
`k ≤ dim(U_I)` there exists `α ∈ U_I` with `α a ≤ 1` for all `a ∈ I` and at least `k` coordinates
in `I` equal to `1`. -/
theorem caseB_exists_saturated_vector {s : ℕ} {I : Finset (Fin s)}
    (U_I : Submodule ℝ (Fin s → ℝ))
    (hcaseB : ∀ α ∈ U_I, (∀ a ∈ I, 0 ≤ α a) → α = 0) :
    ∀ k : ℕ, k ≤ Module.finrank ℝ U_I →
      ∃ α ∈ U_I, (∀ a ∈ I, α a ≤ 1) ∧ k ≤ (I.filter (fun a => α a = 1)).card := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, U_I.zero_mem, fun _ _ => by simp, Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨α, hαU, hαle, hcard⟩ := ih (Nat.le_of_succ_le hk)
    let T : Finset (Fin s) := I.filter (fun a => α a = 1)
    by_cases halready : k + 1 ≤ T.card
    · exact ⟨α, hαU, hαle, halready⟩
    · have hT_lt : T.card < Module.finrank ℝ U_I := by omega
      -- Restriction map `ρ : U_I →ₗ[ℝ] (T → ℝ)` has nontrivial kernel since `|T| < dim U_I`.
      let ρ : U_I →ₗ[ℝ] (T → ℝ) :=
        { toFun := fun v a => v.1 a.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker ρ) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ρ
        have hrg : Module.finrank ℝ (LinearMap.range ρ) ≤ T.card := by
          have h1 := Submodule.finrank_le (LinearMap.range ρ)
          simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using h1
        omega
      have hker_ne : LinearMap.ker ρ ≠ ⊥ := fun hbot => by
        have := Submodule.finrank_eq_zero.mpr hbot
        omega
      obtain ⟨⟨β, hβU⟩, hβker, hβnz⟩ : ∃ x ∈ LinearMap.ker ρ, x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hker_ne
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        exact hall x hx
      have hβ_zero_T : ∀ a ∈ T, β a = 0 := fun a ha => congrFun hβker ⟨a, ha⟩
      have hβ_ne : β ≠ 0 := fun h0 => hβnz (Subtype.ext h0)
      -- By Case B, `β` must have at least one strictly positive coordinate in `I`.
      have hex_pos : ∃ b ∈ I, 0 < β b := by
        by_contra hall
        push Not at hall
        have hneg_nn : ∀ a ∈ I, 0 ≤ (-β) a := fun a ha => by
          simp only [Pi.neg_apply]
          linarith [hall a ha]
        have hneg_zero : -β = 0 := hcaseB (-β) (U_I.neg_mem hβU) hneg_nn
        exact hβ_ne (neg_eq_zero.mp hneg_zero)
      let P : Finset (Fin s) := I.filter (fun b => 0 < β b)
      have hP_ne : P.Nonempty := by
        obtain ⟨b, hbI, hbpos⟩ := hex_pos
        exact ⟨b, Finset.mem_filter.mpr ⟨hbI, hbpos⟩⟩
      obtain ⟨b_star, hb_star_P, hb_star_min⟩ :=
        Finset.exists_min_image P (fun b => (1 - α b) / β b) hP_ne
      have hb_star_I : b_star ∈ I := (Finset.mem_filter.mp hb_star_P).1
      have hβ_star_pos : 0 < β b_star := (Finset.mem_filter.mp hb_star_P).2
      have hb_star_not_T : b_star ∉ T := fun hT => by
        have := hβ_zero_T b_star hT
        linarith
      have hα_star_lt : α b_star < 1 := by
        have hle := hαle b_star hb_star_I
        have hne : α b_star ≠ 1 := fun heq =>
          hb_star_not_T (Finset.mem_filter.mpr ⟨hb_star_I, heq⟩)
        exact lt_of_le_of_ne hle hne
      let t : ℝ := (1 - α b_star) / β b_star
      have ht_pos : 0 < t := div_pos (by linarith) hβ_star_pos
      let α' : Fin s → ℝ := α + t • β
      have hα'U : α' ∈ U_I := U_I.add_mem hαU (U_I.smul_mem t hβU)
      have hα'le : ∀ a ∈ I, α' a ≤ 1 := by
        intro a haI
        simp only [α', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hpos : 0 < β a
        · have haP : a ∈ P := Finset.mem_filter.mpr ⟨haI, hpos⟩
          have hle : t ≤ (1 - α a) / β a := hb_star_min a haP
          have hmul : t * β a ≤ 1 - α a := (le_div_iff₀ hpos).mp hle
          linarith
        · have hle0 : β a ≤ 0 := not_lt.mp hpos
          have hle1 : α a ≤ 1 := hαle a haI
          nlinarith
      have hα'_star : α' b_star = 1 := by
        simp only [α', t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hβ_star_pos]
        ring
      have hT_sub_T' : insert b_star T ⊆ I.filter (fun a => α' a = 1) := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haT
        · exact Finset.mem_filter.mpr ⟨hb_star_I, hα'_star⟩
        · have haI : a ∈ I := (Finset.mem_filter.mp haT).1
          have ha1 : α a = 1 := (Finset.mem_filter.mp haT).2
          refine Finset.mem_filter.mpr ⟨haI, ?_⟩
          simp only [α', Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha1, hβ_zero_T a haT,
            mul_zero, add_zero]
      have hcard' : k + 1 ≤ (I.filter (fun a => α' a = 1)).card := by
        calc k + 1 ≤ T.card + 1 := Nat.add_le_add_right hcard 1
          _ = (insert b_star T).card := (Finset.card_insert_of_notMem hb_star_not_T).symm
          _ ≤ (I.filter (fun a => α' a = 1)).card := Finset.card_le_card hT_sub_T'
      exact ⟨α', hα'U, hα'le, hcard'⟩

/-- **Case B Bilinear Vertex-Peeling Lemma**:
If `U_I ≤ (Fin s → ℝ)` has dimension `d ≥ 1` and contains no nonzero vector nonnegative on `I`,
and if `W : Fin s → Fin s → ℝ` is symmetric, nonnegative, and satisfies the bilinear cross-cut
inequality `‖α⁺‖₁ ‖α⁻‖₁ ≤ ∑ a, b ∈ I, α⁺_a α⁻_b W a b` for every sign-changing `α ∈ U_I`, then
some active vertex `b* ∈ I` satisfies `d ≤ ∑ a ∈ I.erase b*, W b* a`. -/
theorem caseB_vertex_peeling_bilinear {s : ℕ} {I : Finset (Fin s)}
    (U_I : Submodule ℝ (Fin s → ℝ))
    (hdim : 1 ≤ Module.finrank ℝ U_I)
    (hcaseB : ∀ α ∈ U_I, (∀ a ∈ I, 0 ≤ α a) → α = 0)
    (W : Fin s → Fin s → ℝ)
    (hW_symm : ∀ a b, W a b = W b a)
    (hW_nn : ∀ a b, 0 ≤ W a b)
    (hW_cut : ∀ α ∈ U_I, (∃ a ∈ I, 0 < α a) → (∃ b ∈ I, α b < 0) →
      (∑ a ∈ I, max 0 (α a)) * (∑ b ∈ I, max 0 (-α b)) ≤
        ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * W a b) :
    ∃ b ∈ I, (∃ α ∈ U_I, α b ≠ 0) ∧
      (Module.finrank ℝ U_I : ℝ) ≤ ∑ a ∈ I.erase b, W b a := by
  classical
  obtain ⟨α, hαU, hαle, hcard⟩ :=
    caseB_exists_saturated_vector U_I hcaseB (Module.finrank ℝ U_I) le_rfl
  let T : Finset (Fin s) := I.filter (fun a => α a = 1)
  have hT_sub : T ⊆ I := Finset.filter_subset _ _
  have hT_pos : 0 < T.card := lt_of_lt_of_le (by omega) hcard
  obtain ⟨a0, ha0T⟩ := Finset.card_pos.mp hT_pos
  have ha0I : a0 ∈ I := hT_sub ha0T
  have hα_a0 : α a0 = 1 := (Finset.mem_filter.mp ha0T).2
  have hex_pos : ∃ a ∈ I, 0 < α a := ⟨a0, ha0I, by linarith⟩
  have hα_ne : α ≠ 0 := fun h0 => by
    have := congrFun h0 a0
    simp [hα_a0] at this
  have hex_neg : ∃ b ∈ I, α b < 0 := by
    by_contra hall
    push Not at hall
    exact hα_ne (hcaseB α hαU hall)
  let N : Finset (Fin s) := I.filter (fun b => α b < 0)
  have hN_ne : N.Nonempty := by
    obtain ⟨b, hbI, hbneg⟩ := hex_neg
    exact ⟨b, Finset.mem_filter.mpr ⟨hbI, hbneg⟩⟩
  set Spos : ℝ := ∑ a ∈ I, max 0 (α a)
  set Sneg : ℝ := ∑ b ∈ I, max 0 (-α b)
  have hSpos_ge : (Module.finrank ℝ U_I : ℝ) ≤ Spos := by
    have h1 : (Module.finrank ℝ U_I : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    have h2 : (T.card : ℝ) = ∑ a ∈ T, max (0 : ℝ) (α a) := by
      rw [Finset.sum_congr rfl fun a ha => by
        rw [(Finset.mem_filter.mp ha).2, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]]
      simp
    have h3 : ∑ a ∈ T, max (0 : ℝ) (α a) ≤ ∑ a ∈ I, max (0 : ℝ) (α a) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun _ _ _ => le_max_left _ _)
    linarith
  have hSneg_eq : Sneg = ∑ b ∈ N, max 0 (-α b) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b hbI hbN => ?_
    have hge : 0 ≤ α b := not_lt.mp fun hlt => hbN (Finset.mem_filter.mpr ⟨hbI, hlt⟩)
    exact max_eq_left (by linarith)
  have hSneg_pos : 0 < Sneg := by
    obtain ⟨b0, hb0N⟩ := hN_ne
    have hb0I : b0 ∈ I := (Finset.mem_filter.mp hb0N).1
    have hb0neg : α b0 < 0 := (Finset.mem_filter.mp hb0N).2
    have hpos0 : 0 < max (0 : ℝ) (-α b0) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact lt_of_lt_of_le hpos0
      (Finset.single_le_sum (fun b _ => le_max_left (0 : ℝ) (-α b)) hb0I)
  have hcut := hW_cut α hαU hex_pos hex_neg
  -- Upper-bound the cross-cut sum using `max 0 (α a) ≤ 1` and `max 0 (α b) * max 0 (-α b) = 0`.
  have hupper :
      ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * W a b ≤
        ∑ b ∈ N, max 0 (-α b) * ∑ a ∈ I.erase b, W b a := by
    rw [Finset.sum_comm]
    have hrestrict :
        ∑ b ∈ I, ∑ a ∈ I, max 0 (α a) * max 0 (-α b) * W a b =
          ∑ b ∈ N, ∑ a ∈ I, max 0 (α a) * max 0 (-α b) * W a b := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b hbI hbN => ?_
      have hge : 0 ≤ α b := not_lt.mp fun hlt => hbN (Finset.mem_filter.mpr ⟨hbI, hlt⟩)
      have hmax0 : max (0 : ℝ) (-α b) = 0 := max_eq_left (by linarith)
      simp [hmax0]
    rw [hrestrict]
    refine Finset.sum_le_sum fun b hbN => ?_
    have hbI : b ∈ I := (Finset.mem_filter.mp hbN).1
    have hbneg : α b < 0 := (Finset.mem_filter.mp hbN).2
    have hdiag0 : max (0 : ℝ) (α b) * max (0 : ℝ) (-α b) * W b b = 0 := by
      have h0 : max (0 : ℝ) (α b) = 0 := max_eq_left (le_of_lt hbneg)
      simp [h0]
    have hdrop :
        ∑ a ∈ I, max 0 (α a) * max 0 (-α b) * W a b =
          ∑ a ∈ I.erase b, max 0 (α a) * max 0 (-α b) * W a b := by
      rw [← Finset.add_sum_erase I _ hbI, hdiag0, zero_add]
    rw [hdrop, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have haI : a ∈ I := (Finset.mem_erase.mp ha).2
    have hmax_le1 : max (0 : ℝ) (α a) ≤ 1 := max_le (by norm_num) (hαle a haI)
    have hneg_nn : 0 ≤ max (0 : ℝ) (-α b) := le_max_left _ _
    have hW_nn_ab : 0 ≤ W a b := hW_nn a b
    rw [hW_symm b a]
    calc max 0 (α a) * max 0 (-α b) * W a b
        ≤ 1 * max 0 (-α b) * W a b := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmax_le1 hneg_nn) hW_nn_ab
      _ = max 0 (-α b) * W a b := by ring
  obtain ⟨b_star, hb_star_N, hb_star_max⟩ :=
    Finset.exists_max_image N (fun b => ∑ a ∈ I.erase b, W b a) hN_ne
  have hb_star_I : b_star ∈ I := (Finset.mem_filter.mp hb_star_N).1
  have hb_star_neg : α b_star < 0 := (Finset.mem_filter.mp hb_star_N).2
  have hbound_prod :
      (Module.finrank ℝ U_I : ℝ) * Sneg ≤ Sneg * ∑ a ∈ I.erase b_star, W b_star a := by
    calc (Module.finrank ℝ U_I : ℝ) * Sneg
        ≤ Spos * Sneg := mul_le_mul_of_nonneg_right hSpos_ge (le_of_lt hSneg_pos)
      _ ≤ ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * W a b := hcut
      _ ≤ ∑ b ∈ N, max 0 (-α b) * ∑ a ∈ I.erase b, W b a := hupper
      _ ≤ ∑ b ∈ N, max 0 (-α b) * ∑ a ∈ I.erase b_star, W b_star a := by
          refine Finset.sum_le_sum fun b hbN =>
            mul_le_mul_of_nonneg_left (hb_star_max b hbN) (le_max_left _ _)
      _ = (∑ b ∈ N, max 0 (-α b)) * ∑ a ∈ I.erase b_star, W b_star a := (Finset.sum_mul _ _ _).symm
      _ = Sneg * ∑ a ∈ I.erase b_star, W b_star a := by rw [← hSneg_eq]
  refine ⟨b_star, hb_star_I, ⟨α, hαU, ne_of_lt hb_star_neg⟩, ?_⟩
  nlinarith

/-- Helper: under the logarithmic cross-cut inequality `hstar`, the exponential weights
`W a b = exp (H a b)` satisfy the bilinear cross-cut inequality by Jensen's inequality. -/
theorem exp_bilinear_crosscut_of_log {s : ℕ} {I : Finset (Fin s)}
    {H : Fin s → Fin s → ℝ} {α : Fin s → ℝ}
    (hex_pos : ∃ a ∈ I, 0 < α a)
    (hex_neg : ∃ b ∈ I, α b < 0)
    (hcut : 0 ≤ ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * H a b) :
    (∑ a ∈ I, max 0 (α a)) * (∑ b ∈ I, max 0 (-α b)) ≤
      ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * Real.exp (H a b) := by
  set Spos : ℝ := ∑ a ∈ I, max 0 (α a)
  set Sneg : ℝ := ∑ b ∈ I, max 0 (-α b)
  have hSpos_pos : 0 < Spos := by
    obtain ⟨a, haI, hapos⟩ := hex_pos
    have h0 : 0 < max (0 : ℝ) (α a) := lt_of_lt_of_le hapos (le_max_right _ _)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun x _ => le_max_left _ _) haI)
  have hSneg_pos : 0 < Sneg := by
    obtain ⟨b, hbI, hbneg⟩ := hex_neg
    have h0 : 0 < max (0 : ℝ) (-α b) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun x _ => le_max_left (0 : ℝ) (-α x)) hbI)
  have hSprod_pos : 0 < Spos * Sneg := mul_pos hSpos_pos hSneg_pos
  let w : Fin s × Fin s → ℝ := fun p => (max 0 (α p.1) * max 0 (-α p.2)) / (Spos * Sneg)
  have hw_nn : ∀ p ∈ I ×ˢ I, 0 ≤ w p := fun p _ =>
    div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) (le_of_lt hSprod_pos)
  have hw_sum : ∑ p ∈ I ×ˢ I, w p = 1 := by
    rw [Finset.sum_product]
    have hnum : ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) = Spos * Sneg := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
    have hpull :
        ∑ a ∈ I, ∑ b ∈ I, w (a, b) =
          (∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b)) * (Spos * Sneg)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [w, div_eq_mul_inv]
    rw [hpull, hnum, mul_inv_cancel₀ (ne_of_gt hSprod_pos)]
  have hj := convexOn_exp.map_sum_le (t := I ×ˢ I) (w := w) (p := fun p => H p.1 p.2)
    hw_nn hw_sum (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  have havg_nn : 0 ≤ ∑ p ∈ I ×ˢ I, w p * H p.1 p.2 := by
    rw [Finset.sum_product]
    have hrewrite :
        ∑ a ∈ I, ∑ b ∈ I, w (a, b) * H a b =
          (∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * H a b) * (Spos * Sneg)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [w, div_eq_mul_inv]; ring
    rw [hrewrite]
    exact mul_nonneg hcut (inv_nonneg.mpr (le_of_lt hSprod_pos))
  have hone_le : (1 : ℝ) ≤ ∑ p ∈ I ×ˢ I, w p * Real.exp (H p.1 p.2) := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (∑ p ∈ I ×ˢ I, w p * H p.1 p.2) := Real.exp_le_exp.mpr havg_nn
      _ ≤ ∑ p ∈ I ×ˢ I, w p * Real.exp (H p.1 p.2) := hj
  rw [Finset.sum_product] at hone_le
  have hrewrite_exp :
      ∑ a ∈ I, ∑ b ∈ I, w (a, b) * Real.exp (H a b) =
        (∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * Real.exp (H a b)) / (Spos * Sneg) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [w, div_eq_mul_inv]; ring
  rw [hrewrite_exp, one_le_div hSprod_pos] at hone_le
  exact hone_le

/-- **Case B Vertex-Peeling Lemma (Log-Energy Form)**:
In Case B (`U_I` contains no nonzero vector nonnegative on `I`), some active vertex `b* ∈ I`
satisfies `dim(U_I) ≤ ∑ a ∈ I.erase b*, exp (H b* a)`. -/
theorem caseB_vertex_peeling {s : ℕ} {I : Finset (Fin s)}
    (U_I : Submodule ℝ (Fin s → ℝ))
    (hdim : 1 ≤ Module.finrank ℝ U_I)
    (hcaseB : ∀ α ∈ U_I, (∀ a ∈ I, 0 ≤ α a) → α = 0)
    (H : Fin s → Fin s → ℝ)
    (hH_symm : ∀ a b, H a b = H b a)
    (hstar : ∀ α ∈ U_I, (∃ a ∈ I, 0 < α a) → (∃ b ∈ I, α b < 0) →
      0 ≤ ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * H a b) :
    ∃ b ∈ I, (∃ α ∈ U_I, α b ≠ 0) ∧
      (Module.finrank ℝ U_I : ℝ) ≤ ∑ a ∈ I.erase b, Real.exp (H b a) :=
  caseB_vertex_peeling_bilinear U_I hdim hcaseB
    (fun a b => Real.exp (H a b))
    (fun a b => congrArg Real.exp (hH_symm a b))
    (fun _ _ => le_of_lt (Real.exp_pos _))
    (fun α hαU hpos hneg => exp_bilinear_crosscut_of_log hpos hneg (hstar α hαU hpos hneg))

/-! ## Coordinate restriction and peeling inductions -/

/-- Subspace of vectors in `U_I` vanishing at coordinate `v`. -/
def coordZeroSub {s : ℕ} (U_I : Submodule ℝ (Fin s → ℝ)) (v : Fin s) :
    Submodule ℝ (Fin s → ℝ) where
  carrier := { α | α ∈ U_I ∧ α v = 0 }
  add_mem' h1 h2 := ⟨U_I.add_mem h1.1 h2.1, by simp [h1.2, h2.2]⟩
  zero_mem' := ⟨U_I.zero_mem, rfl⟩
  smul_mem' c _ h := ⟨U_I.smul_mem c h.1, by simp [h.2]⟩

/-- Restricting a subspace `U_I` to vectors vanishing at an active coordinate `v` drops `finrank`
by exactly `1`. -/
theorem finrank_coord_zero_sub {s : ℕ} (U_I : Submodule ℝ (Fin s → ℝ)) (v : Fin s)
    (hact : ∃ α ∈ U_I, α v ≠ 0) :
    Module.finrank ℝ (coordZeroSub U_I v) + 1 = Module.finrank ℝ U_I := by
  let ev : U_I →ₗ[ℝ] ℝ :=
    { toFun := fun α => α.1 v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_surj : Function.Surjective ev := by
    obtain ⟨α, hαU, hαv⟩ := hact
    intro r
    refine ⟨⟨(r / α v) • α, U_I.smul_mem _ hαU⟩, ?_⟩
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    field_simp [hαv]
  have hrg : Module.finrank ℝ (LinearMap.range ev) = 1 := by
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_self]
  let e : LinearMap.ker ev ≃ₗ[ℝ] coordZeroSub U_I v :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_eq : Module.finrank ℝ (LinearMap.ker ev) = Module.finrank ℝ (coordZeroSub U_I v) :=
    e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  omega

/-- Peeling off a single vertex `v ∈ I` splits the off-diagonal symmetric double sum into
`2 * (row sum at v)` plus the double sum over `I.erase v`. -/
theorem sum_offdiag_erase_split {s : ℕ} (I : Finset (Fin s)) {v : Fin s} (hv : v ∈ I)
    (W : Fin s → Fin s → ℝ) (hW_symm : ∀ a b, W a b = W b a) :
    ∑ a ∈ I, ∑ b ∈ I.erase a, W a b =
      2 * (∑ b ∈ I.erase v, W v b) +
        ∑ a ∈ I.erase v, ∑ b ∈ (I.erase v).erase a, W a b := by
  classical
  rw [← Finset.add_sum_erase I _ hv]
  have hinner :
      ∑ a ∈ I.erase v, ∑ b ∈ I.erase a, W a b =
        (∑ a ∈ I.erase v, W v a) + ∑ a ∈ I.erase v, ∑ b ∈ (I.erase v).erase a, W a b := by
    have hterm : ∀ a ∈ I.erase v,
        ∑ b ∈ I.erase a, W a b = W v a + ∑ b ∈ (I.erase v).erase a, W a b := by
      intro a ha
      have hav : a ≠ v := (Finset.mem_erase.mp ha).1
      have hv_in : v ∈ I.erase a := Finset.mem_erase.mpr ⟨hav.symm, hv⟩
      rw [← Finset.add_sum_erase (I.erase a) _ hv_in, hW_symm a v, Finset.erase_right_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rw [hinner]
  ring

/-- **Stronger Case B Log-Energy Lower Bound**:
If `U_I` contains no nonzero vector nonnegative on `I`, then every symmetric real matrix `H`
satisfying the cross-cut inequality on `U_I` obeys
`dim(U_I) * (dim(U_I) + 1) ≤ ∑_{a ≠ b ∈ I} exp (H a b)`. -/
theorem subspace_crosscut_log_energy_lower_bound_caseB {s : ℕ} :
    ∀ (d : ℕ) (I : Finset (Fin s)) (U_I : Submodule ℝ (Fin s → ℝ)),
      Module.finrank ℝ U_I = d →
      (∀ α ∈ U_I, (∀ a ∈ I, 0 ≤ α a) → α = 0) →
      ∀ (H : Fin s → Fin s → ℝ),
        (∀ a b, H a b = H b a) →
        (∀ α ∈ U_I, (∃ a ∈ I, 0 < α a) → (∃ b ∈ I, α b < 0) →
          0 ≤ ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * H a b) →
        (d : ℝ) * ((d : ℝ) + 1) ≤ ∑ a ∈ I, ∑ b ∈ I.erase a, Real.exp (H a b) := by
  classical
  intro d
  induction d with
  | zero =>
    intro I _ _ _ H _ _
    simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
  | succ d ih =>
    intro I U_I hdim hcaseB H hH_symm hstar
    obtain ⟨v, hvI, hvact, hvdeg⟩ :=
      caseB_vertex_peeling U_I (by omega) hcaseB H hH_symm hstar
    rw [hdim] at hvdeg
    let I' : Finset (Fin s) := I.erase v
    let U' : Submodule ℝ (Fin s → ℝ) := coordZeroSub U_I v
    have hdim' : Module.finrank ℝ U' = d := by
      have h1 : Module.finrank ℝ U' + 1 = Module.finrank ℝ U_I :=
        finrank_coord_zero_sub U_I v hvact
      omega
    have hcaseB' : ∀ α ∈ U', (∀ a ∈ I', 0 ≤ α a) → α = 0 := by
      intro α hα hnn
      refine hcaseB α hα.1 fun a haI => ?_
      by_cases hav : a = v
      · rw [hav, hα.2]
      · exact hnn a (Finset.mem_erase.mpr ⟨hav, haI⟩)
    have hstar' : ∀ α ∈ U', (∃ a ∈ I', 0 < α a) → (∃ b ∈ I', α b < 0) →
        0 ≤ ∑ a ∈ I', ∑ b ∈ I', max 0 (α a) * max 0 (-α b) * H a b := by
      intro α hα ⟨a, haI', hapos⟩ ⟨b, hbI', hbneg⟩
      have hge := hstar α hα.1 ⟨a, (Finset.mem_erase.mp haI').2, hapos⟩
        ⟨b, (Finset.mem_erase.mp hbI').2, hbneg⟩
      have heq :
          ∑ x ∈ I, ∑ y ∈ I, max 0 (α x) * max 0 (-α y) * H x y =
            ∑ x ∈ I', ∑ y ∈ I', max 0 (α x) * max 0 (-α y) * H x y := by
        have hv0 : α v = 0 := hα.2
        rw [← Finset.add_sum_erase I _ hvI]
        have hrow0 : ∑ y ∈ I, max (0 : ℝ) (α v) * max (0 : ℝ) (-α y) * H v y = 0 := by
          simp [hv0]
        rw [hrow0, zero_add]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.add_sum_erase I _ hvI]
        simp [hv0, I']
      linarith
    have hIH := ih I' U' hdim' hcaseB' H hH_symm hstar'
    have hsplit := sum_offdiag_erase_split I hvI (fun a b => Real.exp (H a b))
      (fun a b => congrArg Real.exp (hH_symm a b))
    rw [hsplit]
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hvdeg ⊢
    nlinarith

/-- **Unconditional Subspace Cross-Cut Log-Energy Lower Bound on a Finset**:
For every subset `I ⊆ Fin s`, every subspace `U_I ≤ (Fin s → ℝ)` supported on `I`, and every
symmetric real matrix `H` satisfying the cross-cut inequality on `U_I`,
`dim(U_I) * (dim(U_I) - 1) ≤ ∑_{a ≠ b ∈ I} exp (H a b)`. -/
theorem subspace_crosscut_log_energy_lower_bound_on_finset {s : ℕ} :
    ∀ (d : ℕ) (I : Finset (Fin s)) (U_I : Submodule ℝ (Fin s → ℝ)),
      Module.finrank ℝ U_I = d →
      (∀ α ∈ U_I, ∀ a, a ∉ I → α a = 0) →
      ∀ (H : Fin s → Fin s → ℝ),
        (∀ a b, H a b = H b a) →
        (∀ α ∈ U_I, (∃ a ∈ I, 0 < α a) → (∃ b ∈ I, α b < 0) →
          0 ≤ ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) * H a b) →
        (d : ℝ) * ((d : ℝ) - 1) ≤ ∑ a ∈ I, ∑ b ∈ I.erase a, Real.exp (H a b) := by
  classical
  intro d
  induction d with
  | zero =>
    intro I _ _ _ H _ _
    simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
  | succ d ih =>
    intro I U_I hdim hsupp H hH_symm hstar
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1)) = 0 := by norm_num
      rw [h0]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
    · by_cases hcaseA : ∃ lam ∈ U_I, (∀ a ∈ I, 0 ≤ lam a) ∧ (∃ a ∈ I, 0 < lam a)
      · -- Case A: peel via `caseA_vertex_peeling` and apply IH.
        obtain ⟨v, hvI, hvact, hvdeg⟩ :=
          caseA_vertex_peeling U_I hsupp (by omega) H hstar hcaseA
        rw [hdim] at hvdeg
        let I' : Finset (Fin s) := I.erase v
        let U' : Submodule ℝ (Fin s → ℝ) := coordZeroSub U_I v
        have hdim' : Module.finrank ℝ U' = d := by
          have h1 : Module.finrank ℝ U' + 1 = Module.finrank ℝ U_I :=
            finrank_coord_zero_sub U_I v hvact
          omega
        have hsupp' : ∀ α ∈ U', ∀ a, a ∉ I' → α a = 0 := by
          intro α hα a ha
          by_cases hav : a = v
          · exact hav ▸ hα.2
          · exact hsupp α hα.1 a (fun haI => ha (Finset.mem_erase.mpr ⟨hav, haI⟩))
        have hstar' : ∀ α ∈ U', (∃ a ∈ I', 0 < α a) → (∃ b ∈ I', α b < 0) →
            0 ≤ ∑ a ∈ I', ∑ b ∈ I', max 0 (α a) * max 0 (-α b) * H a b := by
          intro α hα ⟨a, haI', hapos⟩ ⟨b, hbI', hbneg⟩
          have hge := hstar α hα.1 ⟨a, (Finset.mem_erase.mp haI').2, hapos⟩
            ⟨b, (Finset.mem_erase.mp hbI').2, hbneg⟩
          have heq :
              ∑ x ∈ I, ∑ y ∈ I, max 0 (α x) * max 0 (-α y) * H x y =
                ∑ x ∈ I', ∑ y ∈ I', max 0 (α x) * max 0 (-α y) * H x y := by
            have hv0 : α v = 0 := hα.2
            rw [← Finset.add_sum_erase I _ hvI]
            have hrow0 : ∑ y ∈ I, max (0 : ℝ) (α v) * max (0 : ℝ) (-α y) * H v y = 0 := by
              simp [hv0]
            rw [hrow0, zero_add]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.add_sum_erase I _ hvI]
            simp [hv0, I']
          linarith
        have hIH := ih I' U' hdim' hsupp' H hH_symm hstar'
        have hsplit := sum_offdiag_erase_split I hvI (fun a b => Real.exp (H a b))
          (fun a b => congrArg Real.exp (hH_symm a b))
        rw [hsplit]
        have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hvdeg ⊢
        nlinarith
      · -- Case B: directly obtain the stronger `(d + 1)(d + 2)` bound.
        have hcaseB : ∀ α ∈ U_I, (∀ a ∈ I, 0 ≤ α a) → α = 0 := by
          intro α hαU hnn
          by_contra hne
          have hex : ∃ a ∈ I, 0 < α a := by
            by_contra hall
            push Not at hall
            apply hne
            funext a
            by_cases haI : a ∈ I
            · exact le_antisymm (hall a haI) (hnn a haI)
            · exact hsupp α hαU a haI
          exact hcaseA ⟨α, hαU, hnn, hex⟩
        have hB := subspace_crosscut_log_energy_lower_bound_caseB
          (d + 1) I U_I hdim hcaseB H hH_symm hstar
        have hnn_d : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by positivity
        nlinarith

/-- **Main Theorem (`SubspaceCrossCutLogEnergyLowerBound`)**:
For any `s : ℕ`, any subspace `U ≤ (Fin s → ℝ)`, and any symmetric real `s × s` matrix `H`
satisfying the cross-cut inequality for every sign-changing `α ∈ U`,
`dim(U) * (dim(U) - 1) ≤ ∑_{a ≠ b} exp (H a b)`. -/
theorem subspace_crosscut_log_energy_lower_bound {s : ℕ}
    (U : Submodule ℝ (Fin s → ℝ)) (H : Fin s → Fin s → ℝ)
    (hH_symm : ∀ a b, H a b = H b a)
    (hstar : ∀ α ∈ U, (∃ a, 0 < α a) → (∃ b, α b < 0) →
      0 ≤ ∑ a : Fin s, ∑ b : Fin s, max 0 (α a) * max 0 (-α b) * H a b) :
    (Module.finrank ℝ U : ℝ) * ((Module.finrank ℝ U : ℝ) - 1) ≤
      ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, Real.exp (H a b) :=
  subspace_crosscut_log_energy_lower_bound_on_finset
    (Module.finrank ℝ U) Finset.univ U rfl
    (fun _ _ a ha => absurd (Finset.mem_univ a) ha)
    H hH_symm
    (fun α hαU ⟨a, _, hapos⟩ ⟨b, _, hbneg⟩ => hstar α hαU ⟨a, hapos⟩ ⟨b, hbneg⟩)

end SphericalSoftPacking
