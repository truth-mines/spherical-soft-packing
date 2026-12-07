module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import SphericalSoftPacking.Defs

/-!
# Convex-Kernel Gram Energy Lower Bound

Standalone discrete-geometry theorem: for any `r, s : ℕ` with `r + 1 ≤ s`, any points
`x : Fin s → (Fin r → ℝ)`, and any convex, monotone, nonnegative function `f : ℝ → ℝ`,
```
  ∑_{a ≠ b} f (⟨x a, x b⟩) ≥ f 0 * (s - r) * (s - r - 1).
```
Specializing to `f u = max 0 (1 + u)` and `f u = Real.exp u` yields the sharp ReLU and
exponential Gram-energy lower bounds.

The proof uses minimum-norm optimality on the compact convex hull of `{x a}` together with
Carathéodory's theorem (`convexHull_eq_union`), Jensen's inequality (`ConvexOn.map_sum_le`),
and vertex-peeling induction on `s - r`.
-/

set_option autoImplicit false

@[expose] public section

namespace SphericalSoftPacking

open Finset

/-- Continuity of `innerProd x x` on `Fin r → ℝ`. -/
theorem continuous_normSq {r : ℕ} : Continuous (fun x : Fin r → ℝ => innerProd x x) := by
  unfold innerProd
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

/-- First-order optimality of a minimum-norm point `v` in a convex set `K ⊆ ℝ^r`:
`⟨v, y⟩ ≥ ⟨v, v⟩` for every `y ∈ K`. -/
theorem innerProd_minNorm_le {r : ℕ} {K : Set (Fin r → ℝ)} (hK : Convex ℝ K)
    {v : Fin r → ℝ} (hvK : v ∈ K)
    (hmin : ∀ y ∈ K, innerProd v v ≤ innerProd y y) :
    ∀ y ∈ K, innerProd v v ≤ innerProd v y := by
  intro y hyK
  by_contra hlt
  push Not at hlt
  set d := innerProd v v - innerProd v y with hd_def
  have hd_pos : 0 < d := sub_pos.mpr hlt
  set a := innerProd (y - v) (y - v) with ha_def
  have ha_nonneg : 0 ≤ a := innerProd_self_nonneg (y - v)
  have hinner_diff : innerProd v (y - v) = -d := by
    rw [innerProd_sub_right, hd_def]
    ring
  -- Choose `t ∈ (0, 1]` small enough that `t * a < 2 * d`.
  let t : ℝ := min 1 (d / (a + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hd_pos (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ d / (a + 1) := min_le_right _ _
  have hta_lt : t * a < 2 * d := by
    have h1 : t * (a + 1) ≤ d := (le_div_iff₀ (by linarith : (0 : ℝ) < a + 1)).mp ht_le_div
    nlinarith
  have hseg : (1 - t) • v + t • y ∈ K := hK hvK hyK (by linarith) (le_of_lt ht_pos) (by ring)
  have hrew : (1 - t) • v + t • y = v + t • (y - v) := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hnorm_seg : innerProd ((1 - t) • v + t • y) ((1 - t) • v + t • y) =
      innerProd v v - 2 * t * d + t ^ 2 * a := by
    rw [hrew, innerProd_add_left, innerProd_add_right, innerProd_add_right,
      innerProd_smul_left, innerProd_smul_right, innerProd_smul_left, innerProd_smul_right,
      innerProd_comm (y - v) v, hinner_diff, ha_def]
    ring
  have hle := hmin _ hseg
  rw [hnorm_seg] at hle
  nlinarith [sq_nonneg t]

/-- Compactness of the convex hull of a finite family of points in `Fin r → ℝ`. -/
theorem isCompact_convexHull_range {r s : ℕ} (x : Fin s → (Fin r → ℝ)) :
    IsCompact (convexHull ℝ (Set.range x)) :=
  (Set.finite_range x).isCompact_convexHull (𝕜 := ℝ)

/-- Vertex-degree lemma: among `s ≥ r + 1` points in `ℝ^r`, some point `a*` has
`∑_{b ≠ a*} f ⟨x a*, x b⟩ ≥ f 0 * (s - r - 1)` for every convex, monotone, nonnegative `f`. -/
theorem exists_vertex_gram_energy_ge {r s : ℕ} (hs : r + 1 ≤ s)
    (x : Fin s → (Fin r → ℝ)) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_mono : Monotone f) (hf_nonneg : ∀ u, 0 ≤ f u) :
    ∃ a : Fin s,
      f 0 * ((s : ℝ) - (r : ℝ) - 1) ≤
        ∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b)) := by
  have hne_s : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  -- Compact convex hull `K` of `{x a}`.
  set K : Set (Fin r → ℝ) := convexHull ℝ (Set.range x)
  have hK_ne : K.Nonempty := (Set.range_nonempty x).convexHull
  have hK_cpt : IsCompact K := isCompact_convexHull_range x
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  -- Minimum-norm point `v ∈ K`.
  obtain ⟨v, hvK, hv_min⟩ := hK_cpt.exists_isMinOn hK_ne continuous_normSq.continuousOn
  have hv_opt : ∀ b : Fin s, innerProd v v ≤ innerProd v (x b) := fun b =>
    innerProd_minNorm_le hK_conv hvK (fun y hy => hv_min hy) (x b)
      (subset_convexHull ℝ _ ⟨b, rfl⟩)
  -- Carathéodory's theorem represents `v` as a convex combination of at most `r + 1` points.
  have hv_union : v ∈ ⋃ (t : Finset (Fin r → ℝ))
      (_ : (t : Set (Fin r → ℝ)) ⊆ Set.range x)
      (_ : AffineIndependent ℝ ((↑) : t → Fin r → ℝ)),
      convexHull ℝ (t : Set (Fin r → ℝ)) := by
    rwa [← convexHull_eq_union]
  simp only [Set.mem_iUnion, exists_prop] at hv_union
  obtain ⟨t_pts, ht_sub, ht_indep, hv_in_t⟩ := hv_union
  -- Cardinality bound `t_pts.card ≤ r + 1` from affine independence in `Fin r → ℝ`.
  have hcard_pts : t_pts.card ≤ r + 1 := by
    have hfin := AffineIndependent.card_le_finrank_succ ht_indep
    simp only [Fintype.card_coe] at hfin
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t_pts → Fin r → ℝ))) ≤ r := by
      simpa only [Module.finrank_fin_fun] using
        Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t_pts → Fin r → ℝ)))
    omega
  -- Express `v` as a Finset centerMass over `t_pts`.
  rw [Finset.convexHull_eq] at hv_in_t
  obtain ⟨w_pts, hw_nonneg, hw_sum, hw_eq⟩ := hv_in_t
  -- Lift each point `y ∈ t_pts` to a chosen index `idx y : Fin s` with `x (idx y) = y`.
  classical
  have hchoose : ∀ y ∈ t_pts, ∃ a : Fin s, x a = y := fun y hy => ht_sub hy
  choose idx hidx using fun y : t_pts => hchoose y.1 y.2
  have hidx_inj : Function.Injective idx := by
    intro y₁ y₂ heq
    apply Subtype.ext
    rw [← hidx y₁, ← hidx y₂, heq]
  let T : Finset (Fin s) := Finset.univ.image idx
  have hT_card : T.card ≤ r + 1 := by
    have h1 : T.card = Fintype.card t_pts := Finset.card_image_of_injective _ hidx_inj
    rw [h1, Fintype.card_coe]
    exact hcard_pts
  -- Define weights `λ : Fin s → ℝ` supported on `T`.
  let lam : Fin s → ℝ := fun a =>
    if h : ∃ y : t_pts, idx y = a then w_pts (Classical.choose h).1 else 0
  have hlam_idx : ∀ y : t_pts, lam (idx y) = w_pts y.1 := by
    intro y
    have hex : ∃ y' : t_pts, idx y' = idx y := ⟨y, rfl⟩
    simp only [lam, dite_eq_left hex]
    have hEq : Classical.choose hex = y := hidx_inj (Classical.choose_spec hex)
    rw [hEq]
  have hlam_nonneg : ∀ a ∈ T, 0 ≤ lam a := by
    intro a ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
    rw [hlam_idx y]
    exact hw_nonneg y.1 y.2
  have hlam_sum : ∑ a ∈ T, lam a = 1 := by
    rw [Finset.sum_image (fun y₁ _ y₂ _ h => hidx_inj h)]
    calc ∑ y : t_pts, lam (idx y) = ∑ y : t_pts, w_pts y.1 :=
          Finset.sum_congr rfl fun y _ => hlam_idx y
      _ = ∑ y ∈ t_pts, w_pts y := Finset.sum_coe_sort t_pts w_pts
      _ = 1 := hw_sum
  have hv_repr : ∑ a ∈ T, lam a • x a = v := by
    rw [Finset.sum_image (fun y₁ _ y₂ _ h => hidx_inj h)]
    calc ∑ y : t_pts, lam (idx y) • x (idx y)
        = ∑ y : t_pts, w_pts y.1 • y.1 :=
          Finset.sum_congr rfl fun y _ => by rw [hlam_idx y, hidx y]
      _ = ∑ y ∈ t_pts, w_pts y • y := Finset.sum_coe_sort t_pts (fun y => w_pts y • y)
      _ = t_pts.centerMass w_pts id := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]; rfl
      _ = v := hw_eq
  -- For every `b ∉ T`, Jensen + optimality gives `∑ a ∈ T, lam a * f ⟨x a, x b⟩ ≥ f 0`.
  have h_out : ∀ b ∈ (Finset.univ \ T), f 0 ≤ ∑ a ∈ T, lam a * f (innerProd (x a) (x b)) := by
    intro b _
    have hj := hf_conv.map_sum_le hlam_nonneg hlam_sum (p := fun a => innerProd (x a) (x b))
      (fun _ _ => Set.mem_univ _)
    have hlin : ∑ a ∈ T, lam a • innerProd (x a) (x b) = innerProd v (x b) := by
      calc ∑ a ∈ T, lam a • innerProd (x a) (x b)
          = ∑ a ∈ T, innerProd (lam a • x a) (x b) :=
            Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, innerProd_smul_left]
        _ = innerProd (∑ a ∈ T, lam a • x a) (x b) := (innerProd_sum_left T _ _).symm
        _ = innerProd v (x b) := by rw [hv_repr]
    rw [hlin] at hj
    have h0le : (0 : ℝ) ≤ innerProd v (x b) := le_trans (innerProd_self_nonneg v) (hv_opt b)
    exact le_trans (hf_mono h0le) (by simpa only [smul_eq_mul] using hj)
  -- Sum over `b ∈ univ \ T` and swap sums.
  have havg : f 0 * ((s : ℝ) - (r : ℝ) - 1) ≤
      ∑ a ∈ T, lam a * (∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b))) := by
    have hcard_sdiff : ((s : ℝ) - (r : ℝ) - 1) ≤ ((Finset.univ \ T).card : ℝ) := by
      have h1 : (Finset.univ \ T).card = s - T.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      have hTle : T.card ≤ s := by
        calc T.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = s := Fintype.card_fin s
      rw [Nat.cast_sub hTle]
      have hcast : (T.card : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hT_card
      linarith
    calc f 0 * ((s : ℝ) - (r : ℝ) - 1)
        ≤ f 0 * ((Finset.univ \ T).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_sdiff (hf_nonneg 0)
      _ = ∑ _b ∈ Finset.univ \ T, f 0 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ Finset.univ \ T, ∑ a ∈ T, lam a * f (innerProd (x a) (x b)) :=
          Finset.sum_le_sum h_out
      _ = ∑ a ∈ T, ∑ b ∈ Finset.univ \ T, lam a * f (innerProd (x a) (x b)) :=
          Finset.sum_comm
      _ = ∑ a ∈ T, lam a * ∑ b ∈ Finset.univ \ T, f (innerProd (x a) (x b)) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a ∈ T, lam a * ∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hlam_nonneg a ha)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf_nonneg _)
          intro b hb
          rw [Finset.mem_erase]
          exact ⟨fun hba => (Finset.mem_sdiff.mp hb).2 (hba ▸ ha), Finset.mem_univ b⟩
  -- Pick `a ∈ T` maximizing the degree (averaging over the convex weights `lam`).
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hlam_sum
    norm_num at hlam_sum
  obtain ⟨a, haT, ha_max⟩ := Finset.exists_max_image T
    (fun a => ∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b))) hT_ne
  refine ⟨a, ?_⟩
  have hle_max :
      ∑ a' ∈ T, lam a' * (∑ b ∈ Finset.univ.erase a', f (innerProd (x a') (x b)))
        ≤ ∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b)) := by
    calc ∑ a' ∈ T, lam a' * (∑ b ∈ Finset.univ.erase a', f (innerProd (x a') (x b)))
        ≤ ∑ a' ∈ T, lam a' * (∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b))) :=
          Finset.sum_le_sum fun a' ha' =>
            mul_le_mul_of_nonneg_left (ha_max a' ha') (hlam_nonneg a' ha')
      _ = (∑ a' ∈ T, lam a') * (∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b))) :=
          (Finset.sum_mul _ _ _).symm
      _ = ∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b)) := by rw [hlam_sum, one_mul]
  exact le_trans havg hle_max

/-- Reindexing helper: removing one vertex `a : Fin (s + 1)` splits the ordered off-diagonal sum
into `2 * (row sum at a)` plus the ordered off-diagonal sum on `Fin s` via `a.succAbove`. -/
theorem sum_offDiag_split {s : ℕ} (a : Fin (s + 1)) (F : Fin (s + 1) → Fin (s + 1) → ℝ)
    (hF_symm : ∀ i j, F i j = F j i) :
    ∑ i : Fin (s + 1), ∑ j ∈ Finset.univ.erase i, F i j =
      2 * (∑ j ∈ Finset.univ.erase a, F a j) +
      ∑ i : Fin s, ∑ j ∈ Finset.univ.erase i, F (a.succAbove i) (a.succAbove j) := by
  classical
  have h1 : ∑ i : Fin (s + 1), ∑ j ∈ Finset.univ.erase i, F i j =
      (∑ j ∈ Finset.univ.erase a, F a j) +
      ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase i, F i j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)).symm
  have h2 : ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase i, F i j =
      (∑ i ∈ Finset.univ.erase a, F i a) +
      ∑ i ∈ Finset.univ.erase a, ∑ j ∈ (Finset.univ.erase i).erase a, F i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ha_mem : a ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ a⟩
    exact (Finset.add_sum_erase _ _ ha_mem).symm
  have h3 : ∑ i ∈ Finset.univ.erase a, F i a = ∑ j ∈ Finset.univ.erase a, F a j :=
    Finset.sum_congr rfl fun i _ => hF_symm i a
  have himg : Finset.univ.image a.succAbove = Finset.univ.erase a := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact Fin.exists_succAbove_eq_iff
  have h4 : ∑ i ∈ Finset.univ.erase a, ∑ j ∈ (Finset.univ.erase i).erase a, F i j =
      ∑ i : Fin s, ∑ j ∈ Finset.univ.erase i, F (a.succAbove i) (a.succAbove j) := by
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => a.succAbove_right_injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have himg_i : (Finset.univ.erase i).image a.succAbove =
        (Finset.univ.erase (a.succAbove i)).erase a := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨j, hji, rfl⟩
        exact ⟨a.succAbove_ne j, fun h => hji (a.succAbove_right_injective h)⟩
      · rintro ⟨hxa, hxi⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxa
        exact ⟨j, fun hji => hxi (congrArg a.succAbove hji), rfl⟩
    rw [← himg_i, Finset.sum_image (fun _ _ _ _ h => a.succAbove_right_injective h)]
  linarith

/-- **Convex-Kernel Gram Energy Lower Bound**:
For every `r, s : ℕ` with `r + 1 ≤ s`, every `x : Fin s → (Fin r → ℝ)`, and every convex,
monotone, nonnegative `f : ℝ → ℝ`:
```
  ∑_{a ≠ b} f (⟨x a, x b⟩) ≥ f 0 * (s - r) * (s - r - 1).
``` -/
theorem convex_kernel_gram_energy_lower_bound {r s : ℕ} (hs : r + 1 ≤ s)
    (x : Fin s → (Fin r → ℝ)) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_mono : Monotone f) (hf_nonneg : ∀ u, 0 ≤ f u) :
    f 0 * ((s : ℝ) - (r : ℝ)) * ((s : ℝ) - (r : ℝ) - 1) ≤
      ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero =>
    have hzero : f 0 * (((r + 1 + 0 : ℕ) : ℝ) - (r : ℝ)) *
        (((r + 1 + 0 : ℕ) : ℝ) - (r : ℝ) - 1) = 0 := by
      push_cast; ring
    rw [hzero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf_nonneg _
  | succ k ih =>
    have hs' : r + 1 ≤ r + 1 + (k + 1) := by omega
    obtain ⟨a, ha⟩ := exists_vertex_gram_energy_ge hs' x hf_conv hf_mono hf_nonneg
    have hsplit := sum_offDiag_split (s := r + 1 + k) a
      (fun i j => f (innerProd (x i) (x j)))
      (fun i j => by rw [innerProd_comm])
    have hih := ih (by omega) (fun i => x (a.succAbove i))
    have hcalc : f 0 * (((r + 1 + (k + 1) : ℕ) : ℝ) - (r : ℝ)) *
        (((r + 1 + (k + 1) : ℕ) : ℝ) - (r : ℝ) - 1) =
        2 * (f 0 * (((r + 1 + (k + 1) : ℕ) : ℝ) - (r : ℝ) - 1)) +
        f 0 * (((r + 1 + k : ℕ) : ℝ) - (r : ℝ)) *
          (((r + 1 + k : ℕ) : ℝ) - (r : ℝ) - 1) := by
      push_cast; ring
    calc f 0 * (((r + 1 + (k + 1) : ℕ) : ℝ) - (r : ℝ)) *
          (((r + 1 + (k + 1) : ℕ) : ℝ) - (r : ℝ) - 1)
        = 2 * (f 0 * (((r + 1 + (k + 1) : ℕ) : ℝ) - (r : ℝ) - 1)) +
          f 0 * (((r + 1 + k : ℕ) : ℝ) - (r : ℝ)) *
            (((r + 1 + k : ℕ) : ℝ) - (r : ℝ) - 1) := hcalc
      _ ≤ 2 * (∑ j ∈ Finset.univ.erase a, f (innerProd (x a) (x j))) +
          ∑ i : Fin (r + 1 + k), ∑ j ∈ Finset.univ.erase i,
            f (innerProd (x (a.succAbove i)) (x (a.succAbove j))) := by linarith
      _ = ∑ i : Fin (r + 1 + (k + 1)), ∑ j ∈ Finset.univ.erase i, f (innerProd (x i) (x j)) :=
          hsplit.symm

/-- ReLU specialization: `∑_{a ≠ b} max 0 (1 + ⟨x a, x b⟩) ≥ (s - r) * (s - r - 1)`. -/
theorem relu_gram_energy_lower_bound {r s : ℕ} (hs : r + 1 ≤ s)
    (x : Fin s → (Fin r → ℝ)) :
    ((s : ℝ) - (r : ℝ)) * ((s : ℝ) - (r : ℝ) - 1) ≤
      ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, max 0 (1 + innerProd (x a) (x b)) := by
  have hconv : ConvexOn ℝ Set.univ (fun u : ℝ => max (0 : ℝ) (1 + u)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    apply max_le
    · positivity
    · have h1 : (1 : ℝ) + (a * u + b * v) = a * (1 + u) + b * (1 + v) := by
        calc (1 : ℝ) + (a * u + b * v) = (a + b) * 1 + (a * u + b * v) := by rw [hab, one_mul]
          _ = a * (1 + u) + b * (1 + v) := by ring
      rw [h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  have hmono : Monotone (fun u : ℝ => max (0 : ℝ) (1 + u)) := fun _ _ h =>
    max_le_max_left 0 (by linarith)
  have hnn : ∀ u : ℝ, 0 ≤ max (0 : ℝ) (1 + u) := fun _ => le_max_left _ _
  have h := convex_kernel_gram_energy_lower_bound hs x hconv hmono hnn
  have h0 : max (0 : ℝ) (1 + 0) = 1 := by norm_num
  simpa only [h0, one_mul] using h

/-- Exponential specialization: `∑_{a ≠ b} exp ⟨x a, x b⟩ ≥ (s - r) * (s - r - 1)`. -/
theorem exp_gram_energy_lower_bound {r s : ℕ} (hs : r + 1 ≤ s)
    (x : Fin s → (Fin r → ℝ)) :
    ((s : ℝ) - (r : ℝ)) * ((s : ℝ) - (r : ℝ) - 1) ≤
      ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, Real.exp (innerProd (x a) (x b)) := by
  have h := convex_kernel_gram_energy_lower_bound hs x convexOn_exp Real.exp_monotone
    (fun u => le_of_lt (Real.exp_pos u))
  simpa only [Real.exp_zero, one_mul] using h

end SphericalSoftPacking
