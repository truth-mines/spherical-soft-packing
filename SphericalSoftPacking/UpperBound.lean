module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Field
public import SphericalSoftPacking.Defs

/-!
# Constructive Upper Bound in the Orthoplex-Bound Range

For every `n ≥ 2` and `2 ≤ k ≤ n`, we construct explicit spherical codebooks `C_t ∈ (S^{n-1})^{n+k}`
whose Gaussian soft-packing energy converges to `4 k (k - 1)` as `t → +∞`:
- At the terminal endpoint `k = n`, the fixed full cross-polytope `{±e_1, ..., ±e_n}` has
  `softPackingEnergy t = 4 n (n - 1) + 2 n * exp (-t) → 4 n (n - 1)`.
- For `2 ≤ k < n`, with `d = n - k ≥ 1` and scale `q(t) = (√t * √(√t))⁻¹ = t^(-3/4)`,
  the multiscale family (Zlatanov, Prop. 5) built from equicorrelated auxiliary vectors
  `a_i = α e_i - β ∑_{j < d} e_j` (`⟨a_i, a_j⟩ = -q(t)`) and shifted antipodal pairs
  `v_t ± r_t e_{d+a}` achieves `softPackingEnergy t → 4 k (k - 1)`.
-/

set_option autoImplicit false

@[expose] public section

namespace SphericalSoftPacking

open Filter Finset

/-- Standard basis vector `e_a` in `Fin n → ℝ`. -/
def stdBasis {n : ℕ} (a : Fin n) : Fin n → ℝ :=
  fun j => if j = a then 1 else 0

theorem innerProd_stdBasis_self {n : ℕ} (a : Fin n) :
    innerProd (stdBasis a) (stdBasis a) = 1 := by
  unfold innerProd stdBasis
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem innerProd_stdBasis_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    innerProd (stdBasis a) (stdBasis b) = 0 := by
  unfold innerProd stdBasis
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hja : j = a
  · subst hja; simp [hab]
  · simp [hja]

/-! ## Case `k = n`: Full cross-polytope -/

/-- The `2n`-point full cross-polytope `{±e_1, ..., ±e_n}` in `ℝ^n`. -/
def crossPolytope (n : ℕ) : SphericalCode (n + n) n :=
  ⟨fun i j =>
      if i.1 < n then
        if j.1 = i.1 then 1 else 0
      else
        if j.1 = i.1 - n then -1 else 0,
   by
    intro i
    unfold innerProd
    by_cases hi : i.1 < n
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp [hi]
      · intro b _ hb
        have hne : b.1 ≠ i.1 := fun h => hb (Fin.ext h)
        simp [hi, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi' : i.1 - n < n := by omega
      rw [Finset.sum_eq_single ⟨i.1 - n, hi'⟩]
      · simp [hi]
      · intro b _ hb
        have hne : b.1 ≠ i.1 - n := fun h => hb (Fin.ext h)
        simp [hi, hne]
      · intro h; exact absurd (Finset.mem_univ _) h⟩

theorem crossPolytope_innerProd_row {n : ℕ} (i : Fin (n + n)) (t : ℝ) :
    ∑ j ∈ Finset.univ.erase i, Real.exp (t * innerProd ((crossPolytope n).1 i) ((crossPolytope n).1 j)) =
      2 * ((n : ℝ) - 1) + Real.exp (-t) := by
  classical
  -- Identify the unique antipodal partner `opp` of `i`.
  let opp : Fin (n + n) :=
    if h : i.1 < n then ⟨i.1 + n, by omega⟩ else ⟨i.1 - n, by omega⟩
  have hopp_ne : opp ≠ i := by
    intro h
    have hval := congrArg Fin.val h
    by_cases hi : i.1 < n
    · simp only [opp, dite_eq_left hi] at hval; omega
    · simp only [opp, dite_eq_right hi] at hval; omega
  have hopp_mem : opp ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hopp_ne, Finset.mem_univ _⟩
  have hinner_opp : innerProd ((crossPolytope n).1 i) ((crossPolytope n).1 opp) = -1 := by
    unfold innerProd crossPolytope
    by_cases hi : i.1 < n
    · have hopp_not : ¬ (opp.1 < n) := by simp only [opp, dite_eq_left hi]; omega
      have hopp_sub : opp.1 - n = i.1 := by simp only [opp, dite_eq_left hi]; omega
      rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp [hi, hopp_not, hopp_sub]
      · intro b _ hb
        have hne : b.1 ≠ i.1 := fun h => hb (Fin.ext h)
        simp [hi, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi' : i.1 - n < n := by omega
      have hopp_val : opp.1 = i.1 - n := by simp only [opp, dite_eq_right hi]
      rw [Finset.sum_eq_single ⟨i.1 - n, hi'⟩]
      · simp [hi, hi', hopp_val]
      · intro b _ hb
        have hne : b.1 ≠ i.1 - n := fun h => hb (Fin.ext h)
        simp [hi, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hinner_other : ∀ j ∈ (Finset.univ.erase i).erase opp,
      innerProd ((crossPolytope n).1 i) ((crossPolytope n).1 j) = 0 := by
    intro j hj
    have hj_ne_opp : j ≠ opp := (Finset.mem_erase.mp hj).1
    have hj_ne_i : j ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
    unfold innerProd crossPolytope
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hi : i.1 < n <;> by_cases hjlt : j.1 < n
    · by_cases hbi : b.1 = i.1
      · have hne : i.1 ≠ j.1 := fun h => hj_ne_i (Fin.ext h.symm)
        simp [hi, hjlt, hbi, hne]
      · simp [hi, hbi]
    · by_cases hbi : b.1 = i.1
      · have hne : i.1 ≠ j.1 - n := by
          intro h
          apply hj_ne_opp
          apply Fin.ext
          simp only [opp, dite_eq_left hi]
          omega
        simp [hi, hjlt, hbi, hne]
      · simp [hi, hbi]
    · by_cases hbi : b.1 = i.1 - n
      · have hne : i.1 - n ≠ j.1 := by
          intro h
          apply hj_ne_opp
          apply Fin.ext
          simp only [opp, dite_eq_right hi]
          omega
        simp [hi, hjlt, hbi, hne]
      · simp [hi, hbi]
    · by_cases hbi : b.1 = i.1 - n
      · have hne : i.1 - n ≠ j.1 - n := fun h => hj_ne_i (Fin.ext (by omega))
        simp [hi, hjlt, hbi, hne]
      · simp [hi, hbi]
  rw [← Finset.add_sum_erase _ _ hopp_mem]
  have hsum_rest :
      ∑ j ∈ (Finset.univ.erase i).erase opp,
        Real.exp (t * innerProd ((crossPolytope n).1 i) ((crossPolytope n).1 j)) =
      2 * ((n : ℝ) - 1) := by
    have hcongr :
        ∑ j ∈ (Finset.univ.erase i).erase opp,
          Real.exp (t * innerProd ((crossPolytope n).1 i) ((crossPolytope n).1 j)) =
        ∑ _j ∈ (Finset.univ.erase i).erase opp, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hinner_other j hj, mul_zero, Real.exp_zero]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ.erase i).erase opp).card = n + n - 2 := by
      rw [Finset.card_erase_of_mem hopp_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hn1 : 1 ≤ n := by omega
    rw [hcard]
    have hcast : ((n + n - 2 : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring
    exact hcast
  rw [hinner_opp, mul_neg_one, hsum_rest, add_comm]

theorem softPackingEnergy_crossPolytope (n : ℕ) (t : ℝ) :
    softPackingEnergy t (crossPolytope n) =
      4 * (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * Real.exp (-t) := by
  unfold softPackingEnergy
  have hrow : ∀ i : Fin (n + n),
      ∑ j ∈ Finset.univ.erase i,
        Real.exp (t * innerProd ((crossPolytope n).1 i) ((crossPolytope n).1 j)) =
      2 * ((n : ℝ) - 1) + Real.exp (-t) := fun i => crossPolytope_innerProd_row i t
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ## Case `2 ≤ k < n`: Multiscale construction -/

/-- Parameter `q(t) = (√t * √(√t))⁻¹ = t^(-3/4)` separating scales `1/t ≪ q(t) ≪ 1/√t`. -/
noncomputable def multiscaleQ (t : ℝ) : ℝ :=
  (Real.sqrt t * Real.sqrt (Real.sqrt t))⁻¹

theorem tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx => by
    have h0 : 0 ≤ max b 0 := le_max_right _ _
    calc b ≤ max b 0 := le_max_left _ _
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx⟩

theorem tendsto_multiscaleQ_zero : Tendsto multiscaleQ atTop (nhds 0) := by
  unfold multiscaleQ
  have h1 : Tendsto (fun t : ℝ => Real.sqrt t * Real.sqrt (Real.sqrt t)) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 1 (max b 0 ^ 2), fun x hx => ?_⟩
    have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    have hxb : max b 0 ^ 2 ≤ x := le_trans (le_max_right _ _) hx
    have h0 : 0 ≤ max b 0 := le_max_right _ _
    have hs1 : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    have hss1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
    have hsb : b ≤ Real.sqrt x :=
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq h0).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hxb
    nlinarith
  exact h1.inv_tendsto_atTop

theorem tendsto_mul_multiscaleQ_atTop : Tendsto (fun t : ℝ => t * multiscaleQ t) atTop atTop := by
  have h4 : Tendsto (fun t : ℝ => Real.sqrt (Real.sqrt t)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold multiscaleQ
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hss : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hs
  have hsq1 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht)
  have hsq2 : Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t) = Real.sqrt t :=
    Real.mul_self_sqrt (le_of_lt hs)
  field_simp [ne_of_gt hs, ne_of_gt hss]
  nlinarith

theorem tendsto_mul_multiscaleQ_sq_zero :
    Tendsto (fun t : ℝ => t * (multiscaleQ t) ^ 2) atTop (nhds 0) := by
  have hinv : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (nhds 0) :=
    tendsto_sqrt_atTop.inv_tendsto_atTop
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold multiscaleQ
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hss : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hs
  have hsq1 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht)
  have hsq2 : Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t) = Real.sqrt t :=
    Real.mul_self_sqrt (le_of_lt hs)
  field_simp [ne_of_gt hs, ne_of_gt hss]
  nlinarith

/-- Underlying raw vectors of Zlatanov's multiscale codebook for `d = n - k`. -/
noncomputable def multiscaleVec (n k : ℕ) (q : ℝ) : Fin (n + k) → (Fin n → ℝ) :=
  let d : ℕ := n - k
  let h : ℝ := 1 - ((d : ℝ) - 1) * q
  let α : ℝ := Real.sqrt (1 + q)
  let sH : ℝ := Real.sqrt h
  let β : ℝ := (α - sH) / (d : ℝ)
  let p : ℝ := (d : ℝ) * q ^ 2 / h
  let r : ℝ := Real.sqrt (1 - p)
  fun i j =>
    if i.1 < d then
      if j.1 < d then (if j.1 = i.1 then α else 0) - β else 0
    else
      if j.1 < d then -(q / sH)
      else if j.1 = d + (i.1 - d) / 2 then
        if (i.1 - d) % 2 = 0 then r else -r
      else 0

/-- Explicit `(n + k)`-point multiscale spherical codebook for `2 ≤ k < n` and any
`0 < q < 1 / (2 * (n - k))`. -/
noncomputable def multiscaleCode {n k : ℕ} (hk : k < n) {q : ℝ}
    (hq0 : 0 < q) (hq : q < 1 / (2 * ((n - k : ℕ) : ℝ))) :
    SphericalCode (n + k) n := by
  refine ⟨multiscaleVec n k q, ?_⟩
  let d : ℕ := n - k
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hk
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have h1q : 0 < 1 + q := by linarith
  let h : ℝ := 1 - ((d : ℝ) - 1) * q
  have hh_gt : (1 : ℝ) / 2 < h := by
    have hq_mul : (d : ℝ) * q < 1 / 2 := by
      have h2d : (0 : ℝ) < 2 * (d : ℝ) := by positivity
      have := (lt_div_iff₀ h2d).mp hq
      linarith
    have : ((d : ℝ) - 1) * q < 1 / 2 := by nlinarith
    linarith
  have hh_pos : 0 < h := by linarith
  let α : ℝ := Real.sqrt (1 + q)
  let sH : ℝ := Real.sqrt h
  let β : ℝ := (α - sH) / (d : ℝ)
  let p : ℝ := (d : ℝ) * q ^ 2 / h
  have hp_lt_half : p < 1 / 2 := by
    have hq_mul : (d : ℝ) * q < 1 / 2 := by
      have h2d : (0 : ℝ) < 2 * (d : ℝ) := by positivity
      have := (lt_div_iff₀ h2d).mp hq
      linarith
    have hq_le_half : q < 1 / 2 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      nlinarith
    have hnum : (d : ℝ) * q ^ 2 < 1 / 4 := by nlinarith
    rw [div_lt_iff₀ hh_pos]
    linarith
  have h1p_pos : 0 < 1 - p := by linarith
  let r : ℝ := Real.sqrt (1 - p)
  have hα_sq : α ^ 2 = 1 + q := Real.sq_sqrt (le_of_lt h1q)
  have hsH_sq : sH ^ 2 = h := Real.sq_sqrt (le_of_lt hh_pos)
  have hα_sub_dβ : α - (d : ℝ) * β = sH := by
    simp only [β]
    field_simp [ne_of_gt hd_rpos]
    ring
  have hquad_neg : -2 * α * β + (d : ℝ) * β ^ 2 = -q := by
    have h1 : (d : ℝ) * (-2 * α * β + (d : ℝ) * β ^ 2) = (α - (d : ℝ) * β) ^ 2 - α ^ 2 := by ring
    rw [hα_sub_dβ, hsH_sq, hα_sq] at h1
    have h2 : h - (1 + q) = -(d : ℝ) * q := by simp only [h]; ring
    rw [h2] at h1
    have h3 : (d : ℝ) * (-2 * α * β + (d : ℝ) * β ^ 2 + q) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with hd0 | hz
    · exact absurd hd0 (ne_of_gt hd_rpos)
    · linarith
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 < d)
  have hScard : S.card = d := by
    have hbij : S = Finset.univ.image (fun m : Fin d => (⟨m.1, by omega⟩ : Fin n)) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
      · rintro ⟨m, rfl⟩; exact m.2
    rw [hbij, Finset.card_image_of_injective]
    · exact Fintype.card_fin d
    · intro a b hab; cases a; cases b; simp_all
  intro i
  unfold innerProd
  by_cases hi : i.1 < d
  · have hi_mem : (⟨i.1, by omega⟩ : Fin n) ∈ S := by simp [S, hi]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.add_sum_erase S _ hi_mem]
      have hdiag : multiscaleVec n k q i ⟨i.1, by omega⟩ *
          multiscaleVec n k q i ⟨i.1, by omega⟩ = (α - β) ^ 2 := by
        simp [multiscaleVec, hi, d, h, α, sH, β, sq]
      have hoff : ∀ j ∈ S.erase ⟨i.1, by omega⟩,
          multiscaleVec n k q i j * multiscaleVec n k q i j = β ^ 2 := by
        intro j hj
        have hjlt : j.1 < d := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        have hjne : j.1 ≠ i.1 := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        simp [multiscaleVec, hi, hjlt, hjne, d, h, α, sH, β, sq]
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hi_mem, hScard, Nat.cast_sub hd_pos, Nat.cast_one]
      have hfinal : (α - β) ^ 2 + ((d : ℝ) - 1) * β ^ 2 = α ^ 2 + (-2 * α * β + (d : ℝ) * β ^ 2) := by
        ring
      rw [hfinal, hα_sq, hquad_neg]; ring
    · intro j _ hjS
      have hjnot : ¬ (j.1 < d) := by simpa [S] using hjS
      simp [multiscaleVec, hi, hjnot, d]
  · let ax : Fin n := ⟨d + (i.1 - d) / 2, by omega⟩
    have hax_not_S : ax ∉ S := by simp [S, ax]
    rw [← Finset.sum_subset (Finset.subset_univ (insert ax S))]
    · rw [Finset.sum_insert hax_not_S]
      have hax_term : multiscaleVec n k q i ax * multiscaleVec n k q i ax = r ^ 2 := by
        have hnot : ¬ (ax.1 < d) := by simp [ax]
        by_cases hmod : (i.1 - d) % 2 = 0 <;>
          simp [multiscaleVec, hi, ax, hnot, hmod, d, h, p, r, sq]
      have hS_term : ∀ j ∈ S, multiscaleVec n k q i j * multiscaleVec n k q i j = (q / sH) ^ 2 := by
        intro j hj
        have hjlt : j.1 < d := (Finset.mem_filter.mp hj).2
        simp [multiscaleVec, hi, hjlt, d, h, sH, sq]
      rw [hax_term, Finset.sum_congr rfl hS_term, Finset.sum_const, nsmul_eq_mul, hScard]
      have hr_sq : r ^ 2 = 1 - p := Real.sq_sqrt (le_of_lt h1p_pos)
      have hqs : (d : ℝ) * (q / sH) ^ 2 = p := by
        simp only [p, div_pow, hsH_sq]; ring
      rw [hr_sq, hqs]; ring
    · intro j _ hj
      have hj_ne_ax : j.1 ≠ d + (i.1 - d) / 2 := fun h =>
        hj (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have hj_not_lt : ¬ (j.1 < d) := fun h =>
        hj (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      simp [multiscaleVec, hi, hj_not_lt, hj_ne_ax, d]

theorem multiscaleCode_val {n k : ℕ} (hk : k < n) {q : ℝ}
    (hq0 : 0 < q) (hq : q < 1 / (2 * ((n - k : ℕ) : ℝ))) :
    (multiscaleCode hk hq0 hq).1 = multiscaleVec n k q := rfl

/-- Exact Gaussian soft-packing energy formula for `multiscaleCode`. -/
theorem softPackingEnergy_multiscaleCode {n k : ℕ} (hk2 : 2 ≤ k) (hk : k < n)
    {q : ℝ} (hq0 : 0 < q) (hq : q < 1 / (2 * ((n - k : ℕ) : ℝ))) (t : ℝ) :
    let d : ℕ := n - k
    let p : ℝ := (d : ℝ) * q ^ 2 / (1 - ((d : ℝ) - 1) * q)
    softPackingEnergy t (multiscaleCode hk hq0 hq) =
      4 * (k : ℝ) * ((k : ℝ) - 1) * Real.exp (t * p) +
      2 * (k : ℝ) * Real.exp (t * (2 * p - 1)) +
      (d : ℝ) * ((d : ℝ) + 4 * (k : ℝ) - 1) * Real.exp (-t * q) := by
  classical
  set d : ℕ := n - k
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hk
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have h1q : 0 < 1 + q := by linarith
  set h : ℝ := 1 - ((d : ℝ) - 1) * q
  have hh_gt : (1 : ℝ) / 2 < h := by
    have h2d : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    have hq_mul : (d : ℝ) * q < 1 / 2 := by have := (lt_div_iff₀ h2d).mp hq; linarith
    have : ((d : ℝ) - 1) * q < 1 / 2 := by nlinarith
    linarith
  have hh_pos : 0 < h := by linarith
  set α : ℝ := Real.sqrt (1 + q)
  set sH : ℝ := Real.sqrt h
  have hsH_pos : 0 < sH := Real.sqrt_pos.mpr hh_pos
  set β : ℝ := (α - sH) / (d : ℝ)
  set p : ℝ := (d : ℝ) * q ^ 2 / h
  have hp_lt_half : p < 1 / 2 := by
    have h2d : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    have hq_mul : (d : ℝ) * q < 1 / 2 := by have := (lt_div_iff₀ h2d).mp hq; linarith
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hq_le_half : q < 1 / 2 := by nlinarith
    have hnum : (d : ℝ) * q ^ 2 < 1 / 4 := by nlinarith
    rw [div_lt_iff₀ hh_pos]; linarith
  have h1p_pos : 0 < 1 - p := by linarith
  set r : ℝ := Real.sqrt (1 - p)
  have hα_sq : α ^ 2 = 1 + q := Real.sq_sqrt (le_of_lt h1q)
  have hsH_sq : sH ^ 2 = h := Real.sq_sqrt (le_of_lt hh_pos)
  have hr_sq : r ^ 2 = 1 - p := Real.sq_sqrt (le_of_lt h1p_pos)
  have hα_sub_dβ : α - (d : ℝ) * β = sH := by
    simp only [β]; field_simp [ne_of_gt hd_rpos]; ring
  have hquad_neg : -2 * α * β + (d : ℝ) * β ^ 2 = -q := by
    have h1 : (d : ℝ) * (-2 * α * β + (d : ℝ) * β ^ 2) = (α - (d : ℝ) * β) ^ 2 - α ^ 2 := by ring
    rw [hα_sub_dβ, hsH_sq, hα_sq] at h1
    have h2 : h - (1 + q) = -(d : ℝ) * q := by simp only [h]; ring
    rw [h2] at h1
    have h3 : (d : ℝ) * (-2 * α * β + (d : ℝ) * β ^ 2 + q) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with hd0 | hz
    · exact absurd hd0 (ne_of_gt hd_rpos)
    · linarith
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 < d)
  have hScard : S.card = d := by
    have hbij : S = Finset.univ.image (fun m : Fin d => (⟨m.1, by omega⟩ : Fin n)) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
      · rintro ⟨m, rfl⟩; exact m.2
    rw [hbij, Finset.card_image_of_injective]
    · exact Fintype.card_fin d
    · intro a b hab; cases a; cases b; simp_all
  let c := multiscaleVec n k q
  -- Pairwise inner products between all distinct codewords.
  have hinner_aux_aux : ∀ i j : Fin (n + k), i.1 < d → j.1 < d → i ≠ j →
      innerProd (c i) (c j) = -q := by
    intro i j hi hj hij
    unfold innerProd
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · let fi : Fin n := ⟨i.1, by omega⟩
      let fj : Fin n := ⟨j.1, by omega⟩
      have hfi : fi ∈ S := by simp [S, fi, hi]
      have hfj : fj ∈ S.erase fi :=
        Finset.mem_erase.mpr ⟨fun heq => hij (Fin.ext (by simpa [fi, fj] using congrArg Fin.val heq.symm)),
          by simp [S, fj, hj]⟩
      rw [← Finset.add_sum_erase S _ hfi, ← Finset.add_sum_erase (S.erase fi) _ hfj]
      have hti : c i fi * c j fi = (α - β) * (-β) := by
        have hne : i.1 ≠ j.1 := fun heq => hij (Fin.ext heq)
        simp [c, multiscaleVec, fi, hi, hj, hne, d, h, α, sH, β]
      have htj : c i fj * c j fj = (-β) * (α - β) := by
        have hne : j.1 ≠ i.1 := fun heq => hij (Fin.ext heq.symm)
        simp [c, multiscaleVec, fj, hi, hj, hne, d, h, α, sH, β]
      have hrest : ∀ l ∈ (S.erase fi).erase fj, c i l * c j l = β ^ 2 := by
        intro l hl
        have hlt : l.1 < d := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))).2
        have hlj : l.1 ≠ j.1 := fun heq => (Finset.mem_erase.mp hl).1 (Fin.ext heq)
        have hli : l.1 ≠ i.1 := fun heq => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1 (Fin.ext heq)
        simp [c, multiscaleVec, hi, hj, hlt, hli, hlj, d, h, α, sH, β, sq]
      rw [hti, htj, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hfj, Finset.card_erase_of_mem hfi, hScard]
      have hd2 : 2 ≤ d := by omega
      rw [Nat.cast_sub (by omega), Nat.cast_sub hd_pos, Nat.cast_one]
      have halg : (α - β) * (-β) + ((-β) * (α - β) + ((d : ℝ) - 1 - 1) * β ^ 2) =
          -2 * α * β + (d : ℝ) * β ^ 2 := by ring
      rw [halg, hquad_neg]
    · intro l _ hlS
      have hlnot : ¬ (l.1 < d) := by simpa [S] using hlS
      simp [c, multiscaleVec, hi, hlnot, d]
  have hinner_aux_shift : ∀ i j : Fin (n + k), i.1 < d → ¬ (j.1 < d) →
      innerProd (c i) (c j) = -q := by
    intro i j hi hj
    unfold innerProd
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · let fi : Fin n := ⟨i.1, by omega⟩
      have hfi : fi ∈ S := by simp [S, fi, hi]
      rw [← Finset.add_sum_erase S _ hfi]
      have hti : c i fi * c j fi = (α - β) * (-(q / sH)) := by
        simp [c, multiscaleVec, fi, hi, hj, d, h, α, sH, β]
      have hrest : ∀ l ∈ S.erase fi, c i l * c j l = (-β) * (-(q / sH)) := by
        intro l hl
        have hlt : l.1 < d := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).2
        have hli : l.1 ≠ i.1 := fun heq => (Finset.mem_erase.mp hl).1 (Fin.ext heq)
        simp [c, multiscaleVec, hi, hj, hlt, hli, d, h, α, sH, β]
      rw [hti, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hfi, hScard, Nat.cast_sub hd_pos, Nat.cast_one]
      have halg : (α - β) * -(q / sH) + ((d : ℝ) - 1) * (-β * -(q / sH)) =
          -(α - (d : ℝ) * β) * (q / sH) := by ring
      rw [halg, hα_sub_dβ]
      field_simp [ne_of_gt hsH_pos]
    · intro l _ hlS
      have hlnot : ¬ (l.1 < d) := by simpa [S] using hlS
      simp [c, multiscaleVec, hi, hlnot, d]
  have hinner_shift_shift : ∀ i j : Fin (n + k), ¬ (i.1 < d) → ¬ (j.1 < d) → i ≠ j →
      innerProd (c i) (c j) =
        if (i.1 - d) / 2 = (j.1 - d) / 2 then 2 * p - 1 else p := by
    intro i j hi hj hij
    unfold innerProd
    let axi : Fin n := ⟨d + (i.1 - d) / 2, by omega⟩
    have haxi_not : axi ∉ S := by simp [S, axi]
    have hS_sum : ∑ l ∈ S, c i l * c j l = p := by
      have hterm : ∀ l ∈ S, c i l * c j l = (q / sH) ^ 2 := by
        intro l hl
        have hlt : l.1 < d := (Finset.mem_filter.mp hl).2
        simp [c, multiscaleVec, hi, hj, hlt, d, h, sH, sq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hScard]
      simp only [p, div_pow, hsH_sq]; ring
    rw [← Finset.sum_subset (Finset.subset_univ (insert axi S))]
    · rw [Finset.sum_insert haxi_not, hS_sum]
      by_cases hax : (i.1 - d) / 2 = (j.1 - d) / 2
      · rw [ite_eq_left hax]
        have hmod_ne : (i.1 - d) % 2 ≠ (j.1 - d) % 2 := by
          intro hm; apply hij; apply Fin.ext; omega
        have hnot_lt : ¬ (axi.1 < d) := by simp [axi]
        have hprod : c i axi * c j axi = -(r ^ 2) := by
          by_cases hm : (i.1 - d) % 2 = 0
          · have hm2 : (j.1 - d) % 2 ≠ 0 := by omega
            simp [c, multiscaleVec, hi, hj, axi, hax, hm, hm2, d, h, p, r, sq]
          · have hm2 : (j.1 - d) % 2 = 0 := by omega
            simp [c, multiscaleVec, hi, hj, axi, hax, hm, hm2, d, h, p, r, sq]
        rw [hprod, hr_sq]; ring
      · rw [ite_eq_right hax]
        have hzero : c i axi * c j axi = 0 := by
          simp [c, multiscaleVec, hi, hj, axi, hax, d]
        rw [hzero, zero_add]
    · intro l _ hl
      have hl_not_S : ¬ (l.1 < d) := fun hlt =>
        hl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      have hl_ne_axi : l.1 ≠ d + (i.1 - d) / 2 := fun heq =>
        hl (Finset.mem_insert.mpr (Or.inl (Fin.ext heq)))
      simp [c, multiscaleVec, hi, hl_not_S, hl_ne_axi, d]
  -- Evaluate the double sum by splitting `Fin (n + k)` into auxiliary (`i.1 < d`) and shifted (`d ≤ i.1`).
  let A : Finset (Fin (n + k)) := Finset.univ.filter (fun i : Fin (n + k) => i.1 < d)
  let B : Finset (Fin (n + k)) := Finset.univ.filter (fun i : Fin (n + k) => ¬ (i.1 < d))
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB; exact (Finset.mem_filter.mp hiB).2 (Finset.mem_filter.mp hiA).2
  have hAB_union : A ∪ B = Finset.univ := by
    ext i; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hAcard : A.card = d := by
    have hbij : A = Finset.univ.image (fun m : Fin d => (⟨m.1, by omega⟩ : Fin (n + k))) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨m, rfl⟩; exact m.2
    rw [hbij, Finset.card_image_of_injective]
    · exact Fintype.card_fin d
    · intro a b hab; cases a; cases b; simp_all
  have hBcard : B.card = 2 * k := by
    have hsum : A.card + B.card = n + k := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ, Fintype.card_fin]
    omega
  -- Row sum for `i ∈ A`.
  have hrowA : ∀ i ∈ A,
      ∑ j ∈ Finset.univ.erase i, Real.exp (t * innerProd (c i) (c j)) =
        ((n + k - 1 : ℕ) : ℝ) * Real.exp (-t * q) := by
    intro i hiA
    have hi : i.1 < d := (Finset.mem_filter.mp hiA).2
    have hconst : ∀ j ∈ Finset.univ.erase i,
        Real.exp (t * innerProd (c i) (c j)) = Real.exp (-t * q) := by
      intro j hj
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      by_cases hjlt : j.1 < d
      · rw [hinner_aux_aux i j hi hjlt hji]; congr 1; ring
      · rw [hinner_aux_shift i j hi hjlt]; congr 1; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  -- Row sum for `i ∈ B`.
  have hrowB : ∀ i ∈ B,
      ∑ j ∈ Finset.univ.erase i, Real.exp (t * innerProd (c i) (c j)) =
        (d : ℝ) * Real.exp (-t * q) +
        Real.exp (t * (2 * p - 1)) +
        2 * ((k : ℝ) - 1) * Real.exp (t * p) := by
    intro i hiB
    have hi : ¬ (i.1 < d) := (Finset.mem_filter.mp hiB).2
    have hi_lt : i.1 < n + k := i.2
    have hd_eq : d = n - k := rfl
    let opp : Fin (n + k) :=
      if hm : (i.1 - d) % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
    have hopp_ne : opp ≠ i := by
      intro heq
      have hval := congrArg Fin.val heq
      by_cases hm : (i.1 - d) % 2 = 0
      · simp only [opp, dite_eq_left hm] at hval; omega
      · simp only [opp, dite_eq_right hm] at hval; omega
    have hopp_B : opp ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : (i.1 - d) % 2 = 0
      · simp only [opp, dite_eq_left hm]; omega
      · simp only [opp, dite_eq_right hm]; omega
    have hopp_ax : (i.1 - d) / 2 = (opp.1 - d) / 2 := by
      by_cases hm : (i.1 - d) % 2 = 0
      · simp only [opp, dite_eq_left hm]; omega
      · simp only [opp, dite_eq_right hm]; omega
    have hdisj : Disjoint A (B.erase i) := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hjB)).2 (Finset.mem_filter.mp hjA).2
    have hunion : A ∪ B.erase i = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, A, B,
        Finset.mem_filter, true_and]
      constructor
      · rintro (hjlt | ⟨hne, _⟩)
        · intro heq; subst heq; exact hi hjlt
        · exact hne
      · intro hne
        by_cases hjlt : j.1 < d
        · exact Or.inl hjlt
        · exact Or.inr ⟨hne, hjlt⟩
    rw [← hunion, Finset.sum_union hdisj]
    have hsumA : ∑ j ∈ A, Real.exp (t * innerProd (c i) (c j)) = (d : ℝ) * Real.exp (-t * q) := by
      have hconst : ∀ j ∈ A, Real.exp (t * innerProd (c i) (c j)) = Real.exp (-t * q) := by
        intro j hjA
        have hjlt : j.1 < d := (Finset.mem_filter.mp hjA).2
        rw [innerProd_comm, hinner_aux_shift j i hjlt hi]; congr 1; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hAcard]
    have hopp_mem : opp ∈ B.erase i := Finset.mem_erase.mpr ⟨hopp_ne, hopp_B⟩
    rw [hsumA, ← Finset.add_sum_erase (B.erase i) _ hopp_mem]
    have hterm_opp : Real.exp (t * innerProd (c i) (c opp)) = Real.exp (t * (2 * p - 1)) := by
      have hopp_not : ¬ (opp.1 < d) := (Finset.mem_filter.mp hopp_B).2
      rw [hinner_shift_shift i opp hi hopp_not hopp_ne.symm, ite_eq_left hopp_ax]
    have hsum_rest :
        ∑ j ∈ (B.erase i).erase opp, Real.exp (t * innerProd (c i) (c j)) =
          2 * ((k : ℝ) - 1) * Real.exp (t * p) := by
      have hconst : ∀ j ∈ (B.erase i).erase opp,
          Real.exp (t * innerProd (c i) (c j)) = Real.exp (t * p) := by
        intro j hj
        have hj_ne_opp : j ≠ opp := (Finset.mem_erase.mp hj).1
        have hj_ne_i : j ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        have hj_not : ¬ (j.1 < d) :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).2
        have hax_ne : (i.1 - d) / 2 ≠ (j.1 - d) / 2 := by
          intro hax
          by_cases hm : (i.1 - d) % 2 = 0
          · have hjm : (j.1 - d) % 2 ≠ 0 := fun h0 => hj_ne_i (Fin.ext (by omega))
            apply hj_ne_opp; apply Fin.ext; simp only [opp, dite_eq_left hm]; omega
          · have hjm : (j.1 - d) % 2 = 0 := by
              by_contra h0; exact hj_ne_i (Fin.ext (by omega))
            apply hj_ne_opp; apply Fin.ext; simp only [opp, dite_eq_right hm]; omega
        rw [hinner_shift_shift i j hi hj_not hj_ne_i.symm, ite_eq_right hax_ne]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hopp_mem, Finset.card_erase_of_mem hiB, hBcard]
      have hcast : ((2 * k - 1 - 1 : ℕ) : ℝ) = 2 * ((k : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
    rw [hterm_opp, hsum_rest]
    ring
  -- Combine `A` and `B` row sums.
  unfold softPackingEnergy
  rw [multiscaleCode_val]
  have houter :
      ∑ i : Fin (n + k), ∑ j ∈ Finset.univ.erase i, Real.exp (t * innerProd (c i) (c j)) =
      ∑ i ∈ A ∪ B, ∑ j ∈ Finset.univ.erase i, Real.exp (t * innerProd (c i) (c j)) := by
    rw [hAB_union]
  change ∑ i : Fin (n + k), ∑ j ∈ Finset.univ.erase i, Real.exp (t * innerProd (c i) (c j)) = _
  rw [houter, Finset.sum_union hAB_disj,
    Finset.sum_congr rfl hrowA, Finset.sum_congr rfl hrowB,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hAcard, hBcard]
  have hn_cast : ((n + k - 1 : ℕ) : ℝ) = (d : ℝ) + 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    have hdk : (d : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hk)
    push_cast; linarith
  rw [hn_cast]
  push_cast
  ring

/-- Unified constructive upper bound for ALL `2 ≤ k ≤ n`:
`∀ ε > 0, ∀ᶠ t in atTop, minSoftPackingEnergy (n + k) n t ≤ 4 * k * (k - 1) + ε`. -/
theorem eventually_minSoftPackingEnergy_le {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      minSoftPackingEnergy (n + k) n t ≤ 4 * (k : ℝ) * ((k : ℝ) - 1) + ε := by
  intro ε hε
  by_cases hkeq : k = n
  · subst hkeq
    have hlim : Tendsto (fun t : ℝ => softPackingEnergy t (crossPolytope k)) atTop
        (nhds (4 * (k : ℝ) * ((k : ℝ) - 1))) := by
      have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h1 : Tendsto (fun t : ℝ => 4 * (k : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) * Real.exp (-t))
          atTop (nhds (4 * (k : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
      simpa only [mul_zero, add_zero, softPackingEnergy_crossPolytope] using h1
    have hev : ∀ᶠ t in atTop,
        softPackingEnergy t (crossPolytope k) < 4 * (k : ℝ) * ((k : ℝ) - 1) + ε :=
      hlim.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hev] with t ht
    exact le_trans (minSoftPackingEnergy_le t (crossPolytope k)) (le_of_lt ht)
  · have hk : k < n := lt_of_le_of_ne hkn hkeq
    set d : ℕ := n - k
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hk
    have hbound_pos : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
    -- Define the closed-form energy expression as a function of `t`.
    let p_fn : ℝ → ℝ := fun t =>
      (d : ℝ) * (multiscaleQ t) ^ 2 / (1 - ((d : ℝ) - 1) * multiscaleQ t)
    let E_fn : ℝ → ℝ := fun t =>
      4 * (k : ℝ) * ((k : ℝ) - 1) * Real.exp (t * p_fn t) +
      2 * (k : ℝ) * Real.exp (t * (2 * p_fn t - 1)) +
      (d : ℝ) * ((d : ℝ) + 4 * (k : ℝ) - 1) * Real.exp (-t * multiscaleQ t)
    -- Show `E_fn t → 4 k (k - 1)`.
    have hdenom_lim : Tendsto (fun t : ℝ => 1 - ((d : ℝ) - 1) * multiscaleQ t) atTop (nhds 1) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.mul tendsto_multiscaleQ_zero)
    have htp_lim : Tendsto (fun t : ℝ => t * p_fn t) atTop (nhds 0) := by
      have hrew : (fun t : ℝ => t * p_fn t) =
          (fun t : ℝ => (d : ℝ) * (t * (multiscaleQ t) ^ 2) / (1 - ((d : ℝ) - 1) * multiscaleQ t)) := by
        funext t; simp only [p_fn]; ring
      rw [hrew]
      have hnum : Tendsto (fun t : ℝ => (d : ℝ) * (t * (multiscaleQ t) ^ 2)) atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_mul_multiscaleQ_sq_zero
      have hdiv : Tendsto
          (fun t : ℝ => (d : ℝ) * (t * (multiscaleQ t) ^ 2) / (1 - ((d : ℝ) - 1) * multiscaleQ t))
          atTop (nhds (0 / 1)) := hnum.div hdenom_lim one_ne_zero
      rwa [zero_div] at hdiv
    have hexp_tp : Tendsto (fun t : ℝ => Real.exp (t * p_fn t)) atTop (nhds 1) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (t * p_fn t)) atTop (nhds (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp htp_lim
      rwa [Real.exp_zero] at h1
    have hexp_opp : Tendsto (fun t : ℝ => Real.exp (t * (2 * p_fn t - 1))) atTop (nhds 0) := by
      have hneg : Tendsto (fun t : ℝ => t * (2 * p_fn t - 1)) atTop atBot := by
        have hrew : (fun t : ℝ => t * (2 * p_fn t - 1)) = fun t => 2 * (t * p_fn t) - t := by
          funext t; ring
        rw [hrew]
        have h2tp : Tendsto (fun t : ℝ => 2 * (t * p_fn t)) atTop (nhds 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul htp_lim
        exact Filter.tendsto_atBot_mono' atTop
          (by filter_upwards [h2tp.eventually (Iio_mem_nhds zero_lt_one)] with t ht; linarith)
          (tendsto_atBot_add_const_left atTop (1 : ℝ) tendsto_neg_atTop_atBot)
      exact Real.tendsto_exp_atBot.comp hneg
    have hexp_q : Tendsto (fun t : ℝ => Real.exp (-t * multiscaleQ t)) atTop (nhds 0) := by
      have hrew : (fun t : ℝ => Real.exp (-t * multiscaleQ t)) =
          fun t => Real.exp (-(t * multiscaleQ t)) := by
        funext t; congr 1; ring
      rw [hrew]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_mul_multiscaleQ_atTop)
    have hE_lim : Tendsto E_fn atTop (nhds (4 * (k : ℝ) * ((k : ℝ) - 1))) := by
      have h1 : Tendsto E_fn atTop
          (nhds (4 * (k : ℝ) * ((k : ℝ) - 1) * 1 + 2 * (k : ℝ) * 0 +
            (d : ℝ) * ((d : ℝ) + 4 * (k : ℝ) - 1) * 0)) :=
        ((tendsto_const_nhds.mul hexp_tp).add (tendsto_const_nhds.mul hexp_opp)).add
          (tendsto_const_nhds.mul hexp_q)
      simpa only [mul_one, mul_zero, add_zero] using h1
    have hq_small : ∀ᶠ t in atTop, multiscaleQ t < 1 / (2 * (d : ℝ)) :=
      tendsto_multiscaleQ_zero.eventually (Iio_mem_nhds hbound_pos)
    have ht_pos : ∀ᶠ t in atTop, (0 : ℝ) < t := eventually_gt_atTop 0
    have hE_small : ∀ᶠ t in atTop, E_fn t < 4 * (k : ℝ) * ((k : ℝ) - 1) + ε :=
      hE_lim.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [ht_pos, hq_small, hE_small] with t ht hqlt hElt
    have hq0 : 0 < multiscaleQ t := by
      unfold multiscaleQ
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hss : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hs
      positivity
    have heq := softPackingEnergy_multiscaleCode hk2 hk hq0 hqlt t
    have hle := minSoftPackingEnergy_le t (multiscaleCode hk hq0 hqlt)
    rw [heq] at hle
    exact le_trans hle (le_of_lt hElt)

end SphericalSoftPacking
