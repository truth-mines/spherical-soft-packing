module

public import SphericalSoftPacking.ChallengeDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Elementary Inner-Product and Soft-Packing Energy Lemmas

Basic Euclidean inner-product, Cauchy–Schwarz, and infimum lemmas building on
`SphericalSoftPacking.ChallengeDefs`.
-/

set_option autoImplicit false

@[expose] public section

namespace SphericalSoftPacking

/-- Squared Euclidean norm `‖x‖² = ⟨x, x⟩`. -/
def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  innerProd x x

/-! ## Elementary inner product lemmas -/

theorem innerProd_comm {n : ℕ} (x y : Fin n → ℝ) : innerProd x y = innerProd y x := by
  simp only [innerProd, mul_comm]

theorem innerProd_zero_left {n : ℕ} (y : Fin n → ℝ) : innerProd 0 y = 0 := by
  simp [innerProd]

theorem innerProd_zero_right {n : ℕ} (x : Fin n → ℝ) : innerProd x 0 = 0 := by
  simp [innerProd]

theorem innerProd_add_left {n : ℕ} (x₁ x₂ y : Fin n → ℝ) :
    innerProd (x₁ + x₂) y = innerProd x₁ y + innerProd x₂ y := by
  simp [innerProd, add_mul, Finset.sum_add_distrib]

theorem innerProd_add_right {n : ℕ} (x y₁ y₂ : Fin n → ℝ) :
    innerProd x (y₁ + y₂) = innerProd x y₁ + innerProd x y₂ := by
  simp [innerProd, mul_add, Finset.sum_add_distrib]

theorem innerProd_sub_left {n : ℕ} (x₁ x₂ y : Fin n → ℝ) :
    innerProd (x₁ - x₂) y = innerProd x₁ y - innerProd x₂ y := by
  simp [innerProd, sub_mul, Finset.sum_sub_distrib]

theorem innerProd_sub_right {n : ℕ} (x y₁ y₂ : Fin n → ℝ) :
    innerProd x (y₁ - y₂) = innerProd x y₁ - innerProd x y₂ := by
  simp [innerProd, mul_sub, Finset.sum_sub_distrib]

theorem innerProd_neg_left {n : ℕ} (x y : Fin n → ℝ) :
    innerProd (-x) y = -innerProd x y := by
  simp [innerProd, Finset.sum_neg_distrib]

theorem innerProd_neg_right {n : ℕ} (x y : Fin n → ℝ) :
    innerProd x (-y) = -innerProd x y := by
  simp [innerProd, Finset.sum_neg_distrib]

theorem innerProd_smul_left {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    innerProd (a • x) y = a * innerProd x y := by
  simp [innerProd, Finset.mul_sum, mul_assoc]

theorem innerProd_smul_right {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    innerProd x (a • y) = a * innerProd x y := by
  rw [innerProd_comm, innerProd_smul_left, innerProd_comm]

theorem innerProd_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (y : Fin n → ℝ) :
    innerProd (∑ i ∈ s, f i) y = ∑ i ∈ s, innerProd (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, innerProd_add_left, ih, Finset.sum_insert ha]

theorem innerProd_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (x : Fin n → ℝ) (f : ι → Fin n → ℝ) :
    innerProd x (∑ i ∈ s, f i) = ∑ i ∈ s, innerProd x (f i) := by
  rw [innerProd_comm, innerProd_sum_left]
  exact Finset.sum_congr rfl fun i _ => innerProd_comm _ _

theorem innerProd_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ innerProd x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem innerProd_self_eq_zero {n : ℕ} {x : Fin n → ℝ} : innerProd x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hle : x i * x i ≤ ∑ j : Fin n, x j * x j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hsq : x i * x i = 0 := le_antisymm (h ▸ hle) (mul_self_nonneg (x i))
    exact mul_self_eq_zero.mp hsq
  · rintro rfl
    exact innerProd_zero_left 0

/-- Cauchy–Schwarz inequality in squared form: `⟨x, y⟩² ≤ ⟨x, x⟩ ⟨y, y⟩`. -/
theorem innerProd_sq_le {n : ℕ} (x y : Fin n → ℝ) :
    innerProd x y ^ 2 ≤ innerProd x x * innerProd y y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n))) x y
  simpa only [innerProd, sq] using h

theorem coord_sq_le_innerProd_self {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (x i) ^ 2 ≤ innerProd x x := by
  have h := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  simpa only [innerProd, sq] using h

theorem abs_coord_le_one_of_unit {n : ℕ} {x : Fin n → ℝ} (hx : innerProd x x = 1) (i : Fin n) :
    |x i| ≤ 1 := by
  have h1 : (x i) ^ 2 ≤ 1 := hx ▸ coord_sq_le_innerProd_self x i
  have h2 : |x i| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using h1
  nlinarith [abs_nonneg (x i)]

theorem abs_innerProd_le_one_of_unit {n : ℕ} {x y : Fin n → ℝ}
    (hx : innerProd x x = 1) (hy : innerProd y y = 1) :
    |innerProd x y| ≤ 1 := by
  have h1 : innerProd x y ^ 2 ≤ 1 := by
    have h := innerProd_sq_le x y
    rw [hx, hy, one_mul] at h
    exact h
  have h2 : |innerProd x y| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using h1
  nlinarith [abs_nonneg (innerProd x y)]

theorem neg_one_le_innerProd_of_unit {n : ℕ} {x y : Fin n → ℝ}
    (hx : innerProd x x = 1) (hy : innerProd y y = 1) :
    -1 ≤ innerProd x y :=
  (abs_le.mp (abs_innerProd_le_one_of_unit hx hy)).1

theorem innerProd_le_one_of_unit {n : ℕ} {x y : Fin n → ℝ}
    (hx : innerProd x x = 1) (hy : innerProd y y = 1) :
    innerProd x y ≤ 1 :=
  (abs_le.mp (abs_innerProd_le_one_of_unit hx hy)).2

/-! ## Elementary energy and infimum lemmas -/

theorem softPackingEnergy_nonneg {M n : ℕ} (t : ℝ) (c : SphericalCode M n) :
    0 ≤ softPackingEnergy t c :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)

theorem bddBelow_range_softPackingEnergy (M n : ℕ) (t : ℝ) :
    BddBelow (Set.range (softPackingEnergy (M := M) (n := n) t)) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact softPackingEnergy_nonneg t c⟩

theorem nonempty_sphericalCode {M n : ℕ} (hn : 1 ≤ n) : Nonempty (SphericalCode M n) := by
  let e0 : Fin n → ℝ := fun j => if j.1 = 0 then 1 else 0
  have he0 : innerProd e0 e0 = 1 := by
    have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [innerProd, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [e0]
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
      simp [e0, hb0]
    · intro h; exact absurd h0 h
  exact ⟨⟨fun _ => e0, fun _ => he0⟩⟩

theorem minSoftPackingEnergy_le {M n : ℕ} (t : ℝ) (c : SphericalCode M n) :
    minSoftPackingEnergy M n t ≤ softPackingEnergy t c :=
  csInf_le (bddBelow_range_softPackingEnergy M n t) ⟨c, rfl⟩

theorem exists_sphericalCode_lt_min_add {M n : ℕ} (hn : 1 ≤ n) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : SphericalCode M n, softPackingEnergy t c < minSoftPackingEnergy M n t + ε := by
  obtain ⟨c0⟩ := nonempty_sphericalCode (M := M) hn
  have hne : (Set.range (softPackingEnergy (M := M) (n := n) t)).Nonempty :=
    ⟨softPackingEnergy t c0, c0, rfl⟩
  obtain ⟨y, ⟨c, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨c, hy⟩


end SphericalSoftPacking
