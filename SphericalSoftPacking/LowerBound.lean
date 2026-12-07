module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sequences
public import SphericalSoftPacking.Defs
public import SphericalSoftPacking.NegativeGram
public import SphericalSoftPacking.SubspacePeeling

/-!
# Asymptotic Converse in the Orthoplex-Bound Range

For every `n ≥ 2` and `2 ≤ k ≤ n`, we prove the sharp asymptotic lower bound
```
  ∀ ε > 0, ∀ᶠ t in atTop, 4 * k * (k - 1) - ε ≤ minSoftPackingEnergy (n + k) n t.
```

The proof follows four stages:
1. **Compactness & Balanced Components**: Any sequence `(t_j, C_j)` with `t_j → +∞` and bounded
   energy admits a convergent subsequence `C_j → u` with nonpositive off-diagonal Gram matrix and
   limiting pairwise weights `exp (t_j ⟨c_i^{(j)}, c_h^{(j)}⟩) → L_{ih} ≥ 0`. Applying
   `buildBalancedDecomposition` yields `s ≥ k` disjoint balanced components `V_a` with canonical
   probability vectors `p_a` (`p_a i ≤ 1 / 2`) spanning `ker (evalLinMap u)`.
2. **Sign-Consistent Cross-Cut Inequality**: For any `δ > 0` and finite real matrix
   `H_δ a b = log ((M_{ab} + δ) / 4)`, every sign-consistent subspace `U_I` satisfies the
   cross-cut inequality `0 ≤ ∑ a, b ∈ I, max 0 (α a) * max 0 (-α b) * H_δ a b`, obtained
   directly from `0 ≤ ∑ w_i^+ w_h^- log (X_{ih}^{(j)} + δ / 4)` and blockwise concavity of `log`.
3. **Case B Dimension Boost**: Whenever `U_I` has no nonzero nonnegative vector, elementary Gordan
   separation (`gordan_separation_on_finset`) produces a strictly positive separating direction
   `u_vec ∈ orthoComp U_0`, which pulls back via the adjoint of the projected operator
   `projOp c_j v_j` to a new orthogonal direction `v_new^{(j)}` that raises the kernel dimension
   by `+1` while staying inside `ker (evalLinMap u)`.
4. **Peeling Induction**: Combining the inner dimension-boost loop (terminating on `D.s - d`) with
   `caseA_vertex_peeling` yields `∑_{a ≠ b} (M_{ab} + δ) / 4 ≥ k (k - 1)` for every `δ > 0`,
   hence `∑_{i ≠ h} L_{ih} ≥ 4 k (k - 1)`.
-/

set_option autoImplicit false

@[expose] public section

namespace SphericalSoftPacking

open Filter Finset

/-! ## Section 1: Elementary sequential compactness and pigeonhole helpers -/

/-- Elementary pigeonhole extraction: any sequence `f : ℕ → Fin K` has a constant strictly
increasing subsequence. -/
theorem exists_subseq_const_fin {K : ℕ} (f : ℕ → Fin K) :
    ∃ (c : Fin K) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ j, f (φ j) = c := by
  induction K with
  | zero => exact Fin.elim0 (f 0)
  | succ K ih =>
    by_cases hinf : ∀ N : ℕ, ∃ j ≥ N, (f j).1 = K
    · -- Infinitely many indices hit `K`; recursively pick a strictly increasing sequence.
      choose next hnext_ge hnext_eq using hinf
      let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
        change φ j < next (φ j + 1)
        have := hnext_ge (φ j + 1)
        omega
      refine ⟨⟨K, Nat.lt_succ_self K⟩, φ, hφ_mono, fun j => Fin.ext ?_⟩
      cases j with
      | zero => exact hnext_eq 0
      | succ j => exact hnext_eq (φ j + 1)
    · push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      let g : ℕ → Fin K := fun j => ⟨(f (j + N)).1, by
        have hlt : (f (j + N)).1 < K + 1 := (f (j + N)).2
        have hne : (f (j + N)).1 ≠ K := hN (j + N) (Nat.le_add_left N j)
        omega⟩
      obtain ⟨c, ψ, hψ_mono, hψ_eq⟩ := ih g
      refine ⟨⟨c.1, Nat.lt_succ_of_lt c.2⟩, fun j => ψ j + N,
        fun a b hab => Nat.add_lt_add_right (hψ_mono hab) N, fun j => Fin.ext ?_⟩
      exact congrArg (Fin.val (n := K)) (hψ_eq j)

/-- Sequential compactness on a finite product of closed intervals `Set.Icc (lo i) (hi i)`. -/
theorem exists_subseq_box {ι : Type*} [Fintype ι]
    (lo hi : ι → ℝ) (x : ℕ → (ι → ℝ))
    (hx : ∀ j i, x j i ∈ Set.Icc (lo i) (hi i)) :
    ∃ (y : ι → ℝ) (φ : ℕ → ℕ),
      (∀ i, y i ∈ Set.Icc (lo i) (hi i)) ∧
      StrictMono φ ∧
      ∀ i, Tendsto (fun j => x (φ j) i) atTop (nhds (y i)) := by
  let S : Set (ι → ℝ) := Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))
  have hS : IsCompact S := isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨y, hyS, φ, hφ_mono, hφ_lim⟩ := hS.tendsto_subseq (x := x) (fun j i _ => hx j i)
  refine ⟨y, φ, fun i => hyS i (Set.mem_univ i), hφ_mono, fun i => ?_⟩
  exact ((continuous_apply i).tendsto y).comp hφ_lim

/-- Coordinatewise convergence implies convergence of `innerProd`. -/
theorem tendsto_innerProd {N : ℕ} {x y : ℕ → (Fin N → ℝ)} {x0 y0 : Fin N → ℝ}
    (hx : ∀ i, Tendsto (fun j => x j i) atTop (nhds (x0 i)))
    (hy : ∀ i, Tendsto (fun j => y j i) atTop (nhds (y0 i))) :
    Tendsto (fun j => innerProd (x j) (y j)) atTop (nhds (innerProd x0 y0)) := by
  unfold innerProd
  exact tendsto_finsetSum _ fun i _ => (hx i).mul (hy i)

/-- Coordinatewise convergence implies convergence of `evalLinMap`. -/
theorem tendsto_evalLinMap {M n : ℕ}
    {c : ℕ → Fin M → (Fin n → ℝ)} {u : Fin M → (Fin n → ℝ)}
    {w : ℕ → (Fin M → ℝ)} {w0 : Fin M → ℝ}
    (hc : ∀ i a, Tendsto (fun j => c j i a) atTop (nhds (u i a)))
    (hw : ∀ i, Tendsto (fun j => w j i) atTop (nhds (w0 i))) :
    ∀ a : Fin n, Tendsto (fun j => evalLinMap (c j) (w j) a) atTop (nhds (evalLinMap u w0 a)) := by
  intro a
  have heq : ∀ (c' : Fin M → (Fin n → ℝ)) (w' : Fin M → ℝ),
      evalLinMap c' w' a = ∑ i : Fin M, w' i * c' i a := by
    intro c' w'
    simp only [evalLinMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  simp_rw [heq]
  exact tendsto_finsetSum _ fun i _ => (hw i).mul (hc i a)

theorem max_zero_mul_max_zero_neg (x : ℝ) :
    max (0 : ℝ) x * max (0 : ℝ) (-x) = 0 := by
  rcases le_total 0 x with h | h
  · have hneg : -x ≤ 0 := by linarith
    rw [max_eq_left hneg, mul_zero]
  · rw [max_eq_left h, zero_mul]

/-! ## Section 2: Projected linear operator, adjoint, and rank-one kernel boost -/

/-- Orthogonal complement projection `x ↦ x - projFrame v x`. -/
def projPerp {n m : ℕ} (v : Fin m → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - projFrame v x

theorem projPerp_add {n m : ℕ} (v : Fin m → (Fin n → ℝ)) (x y : Fin n → ℝ) :
    projPerp v (x + y) = projPerp v x + projPerp v y := by
  unfold projPerp projFrame
  simp only [innerProd_add_left, add_smul, Finset.sum_add_distrib]
  abel

theorem projPerp_smul {n m : ℕ} (v : Fin m → (Fin n → ℝ)) (a : ℝ) (x : Fin n → ℝ) :
    projPerp v (a • x) = a • projPerp v x := by
  unfold projPerp projFrame
  simp only [innerProd_smul_left, mul_smul, ← Finset.smul_sum, smul_sub]

theorem innerProd_projPerp_comm {n m : ℕ} (v : Fin m → (Fin n → ℝ)) (x y : Fin n → ℝ) :
    innerProd (projPerp v x) y = innerProd x (projPerp v y) := by
  unfold projPerp projFrame
  rw [innerProd_sub_left, innerProd_sub_right, innerProd_sum_left, innerProd_sum_right]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [innerProd_smul_left, innerProd_smul_right, innerProd_comm (v l) y, mul_comm]

theorem projPerp_idem {n m : ℕ} {v : Fin m → (Fin n → ℝ)}
    (hv : ∀ l₁ l₂, innerProd (v l₁) (v l₂) = if l₁ = l₂ then 1 else 0)
    (x : Fin n → ℝ) :
    projPerp v (projPerp v x) = projPerp v x := by
  change projPerp v x - projFrame v (projPerp v x) = projPerp v x
  have h0 : projFrame v (projPerp v x) = 0 := by
    unfold projFrame projPerp
    exact Finset.sum_eq_zero fun l _ => by rw [projFrame_ortho hv x l, zero_smul]
  rw [h0, sub_zero]

/-- Projected evaluation operator `A(c, v)(w) = projPerp v (evalLinMap c w)`. -/
def projOp {M n m : ℕ} (c : Fin M → (Fin n → ℝ)) (v : Fin m → (Fin n → ℝ)) :
    (Fin M → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w := projPerp v (evalLinMap c w)
  map_add' w₁ w₂ := by rw [(evalLinMap c).map_add, projPerp_add]
  map_smul' a w := by simp only [(evalLinMap c).map_smul, projPerp_smul, RingHom.id_apply]

/-- Formal adjoint `A^*(c, v)(y)_i = ⟨c_i, projPerp v y⟩`. -/
def projOpAdj {M n m : ℕ} (c : Fin M → (Fin n → ℝ)) (v : Fin m → (Fin n → ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun y i := innerProd (c i) (projPerp v y)
  map_add' y₁ y₂ := by
    funext i
    simp only [projPerp_add, innerProd_add_right, Pi.add_apply]
  map_smul' a y := by
    funext i
    simp only [projPerp_smul, innerProd_smul_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem innerProd_projOp_eq_adj {M n m : ℕ} (c : Fin M → (Fin n → ℝ))
    (v : Fin m → (Fin n → ℝ)) (w : Fin M → ℝ) (y : Fin n → ℝ) :
    innerProd (projOp c v w) y = innerProd w (projOpAdj c v y) := by
  change innerProd (projPerp v (∑ i : Fin M, w i • c i)) y =
    ∑ i : Fin M, w i * innerProd (c i) (projPerp v y)
  rw [innerProd_projPerp_comm, innerProd_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [innerProd_smul_left]

/-- Dimension formula `finrank (orthoComp U) + finrank U = N`. -/
theorem finrank_orthoComp_add {N : ℕ} (U : Submodule ℝ (Fin N → ℝ)) :
    Module.finrank ℝ (orthoComp U) + Module.finrank ℝ U = N := by
  obtain ⟨e, he_ortho, he_span⟩ := exists_orthonormal_frame U
  let d := Module.finrank ℝ U
  let L : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x r => innerProd x (e r)
      map_add' := fun x y => by funext r; exact innerProd_add_left x y (e r)
      map_smul' := fun c x => by
        funext r
        simp only [innerProd_smul_left, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hL_surj : Function.Surjective L := by
    intro a
    refine ⟨∑ r : Fin d, a r • e r, ?_⟩
    funext r
    change innerProd (∑ t : Fin d, a t • e t) (e r) = a r
    rw [innerProd_sum_left, Finset.sum_eq_single r]
    · rw [innerProd_smul_left, he_ortho r r, ite_eq_left rfl, mul_one]
    · intro t _ htr; rw [innerProd_smul_left, he_ortho t r, ite_eq_right htr, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hker_eq : LinearMap.ker L = orthoComp U := by
    ext x
    simp only [LinearMap.mem_ker, orthoComp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hx y hy
      obtain ⟨c, rfl⟩ := (he_span y).mp hy
      rw [innerProd_sum_right]
      exact Finset.sum_eq_zero fun r _ => by
        have hxr : innerProd x (e r) = 0 := congrFun hx r
        rw [innerProd_smul_right, hxr, mul_zero]
    · intro hx
      funext r
      have her : e r ∈ U := (he_span (e r)).mpr ⟨fun t => if t = r then 1 else 0, by simp⟩
      exact hx (e r) her
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, hker_eq,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  omega

/-- Fundamental theorem of linear algebra for `projOp`: `projOpAdj c v` maps
`range (projOp c v)` onto `orthoComp (ker (projOp c v))`. -/
theorem exists_range_preimage_projOpAdj {M n m : ℕ}
    (c : Fin M → (Fin n → ℝ)) (v : Fin m → (Fin n → ℝ))
    {z : Fin M → ℝ} (hz : z ∈ orthoComp (LinearMap.ker (projOp c v))) :
    ∃ y ∈ LinearMap.range (projOp c v), projOpAdj c v y = z := by
  let ψ : LinearMap.range (projOp c v) →ₗ[ℝ] orthoComp (LinearMap.ker (projOp c v)) :=
    { toFun := fun y => ⟨projOpAdj c v y.1, fun w hw => by
        rw [innerProd_comm, ← innerProd_projOp_eq_adj, hw, innerProd_zero_left]⟩
      map_add' := fun y₁ y₂ => by apply Subtype.ext; exact (projOpAdj c v).map_add y₁.1 y₂.1
      map_smul' := fun a y => by apply Subtype.ext; exact (projOpAdj c v).map_smul a y.1 }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, ⟨w, rfl⟩⟩ hy
    apply Subtype.ext
    have hadj0 : projOpAdj c v (projOp c v w) = 0 := congrArg Subtype.val hy
    have hnorm0 : innerProd (projOp c v w) (projOp c v w) = 0 := by
      rw [innerProd_projOp_eq_adj, hadj0, innerProd_zero_right]
    exact innerProd_self_eq_zero.mp hnorm0
  have hdim_eq :
      Module.finrank ℝ (LinearMap.range (projOp c v)) =
      Module.finrank ℝ (orthoComp (LinearMap.ker (projOp c v))) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (projOp c v)
    rw [Module.finrank_fin_fun] at h1
    have h2 := finrank_orthoComp_add (LinearMap.ker (projOp c v))
    omega
  have hrange_dim :
      Module.finrank ℝ (LinearMap.range ψ) =
      Module.finrank ℝ (orthoComp (LinearMap.ker (projOp c v))) := by
    rw [LinearMap.finrank_range_of_inj hψ_inj, hdim_eq]
  have htop : LinearMap.range ψ = ⊤ := Submodule.eq_top_of_finrank_eq hrange_dim
  have hmem : (⟨z, hz⟩ : orthoComp (LinearMap.ker (projOp c v))) ∈ LinearMap.range ψ := by
    rw [htop]; trivial
  obtain ⟨⟨y, hy⟩, hyz⟩ := hmem
  exact ⟨y, hy, congrArg Subtype.val hyz⟩

/-- Adding a unit vector `v_new ∈ range (projOp c v)` to an orthonormal frame `v` keeps the frame
orthonormal, enlarges the kernel, and raises its dimension by exactly `+1`. -/
theorem finrank_ker_projOp_cons {M n m : ℕ}
    (c : Fin M → (Fin n → ℝ)) {v : Fin m → (Fin n → ℝ)}
    (hv : ∀ l₁ l₂, innerProd (v l₁) (v l₂) = if l₁ = l₂ then 1 else 0)
    {v_new : Fin n → ℝ} (hv_new_range : v_new ∈ LinearMap.range (projOp c v))
    (hv_new_unit : innerProd v_new v_new = 1) :
    let v' : Fin (m + 1) → (Fin n → ℝ) := Fin.cons v_new v
    (∀ l₁ l₂ : Fin (m + 1), innerProd (v' l₁) (v' l₂) = if l₁ = l₂ then 1 else 0) ∧
    (LinearMap.ker (projOp c v) ≤ LinearMap.ker (projOp c v')) ∧
    Module.finrank ℝ (LinearMap.ker (projOp c v')) =
      Module.finrank ℝ (LinearMap.ker (projOp c v)) + 1 := by
  obtain ⟨w0, hw0⟩ := hv_new_range
  have hv_new_perp : ∀ l : Fin m, innerProd v_new (v l) = 0 := fun l => by
    rw [← hw0]
    exact projFrame_ortho hv (evalLinMap c w0) l
  have hv_new_fix : projPerp v v_new = v_new := by
    rw [← hw0]
    exact projPerp_idem hv (evalLinMap c w0)
  let v' : Fin (m + 1) → (Fin n → ℝ) := Fin.cons v_new v
  have hv'_ortho : ∀ l₁ l₂ : Fin (m + 1),
      innerProd (v' l₁) (v' l₂) = if l₁ = l₂ then 1 else 0 := by
    intro l₁ l₂
    refine Fin.cases ?_ (fun r₁ => ?_) l₁ <;> refine Fin.cases ?_ (fun r₂ => ?_) l₂
    · simp [v', hv_new_unit]
    · simp only [v', Fin.cons_zero, Fin.cons_succ]
      rw [ite_eq_right (Fin.succ_ne_zero r₂).symm]
      exact hv_new_perp r₂
    · simp only [v', Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
      rw [innerProd_comm]
      exact hv_new_perp r₁
    · simp only [v', Fin.cons_succ, Fin.succ_inj]
      exact hv r₁ r₂
  have hproj_cons : ∀ x : Fin n → ℝ,
      projPerp (Fin.cons v_new v) x = projPerp v x - innerProd x v_new • v_new := by
    intro x
    unfold projPerp projFrame
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    abel
  have hdot_eq : ∀ w : Fin M → ℝ,
      innerProd (evalLinMap c w) v_new = innerProd (projOp c v w) v_new := by
    intro w
    change innerProd (evalLinMap c w) v_new = innerProd (projPerp v (evalLinMap c w)) v_new
    rw [innerProd_projPerp_comm, hv_new_fix]
  have hker_le : LinearMap.ker (projOp c v) ≤ LinearMap.ker (projOp c (Fin.cons v_new v)) := by
    intro w hw
    change projPerp (Fin.cons v_new v) (evalLinMap c w) = 0
    rw [hproj_cons, hdot_eq]
    have hw0' : projOp c v w = 0 := hw
    change projOp c v w - innerProd (projOp c v w) v_new • v_new = 0
    rw [hw0', innerProd_zero_left, zero_smul, sub_self]
  let φ : LinearMap.ker (projOp c (Fin.cons v_new v)) →ₗ[ℝ] ℝ :=
    { toFun := fun w => innerProd (projOp c v w.1) v_new
      map_add' := fun w₁ w₂ => by
        simp only [Submodule.coe_add, (projOp c v).map_add, innerProd_add_left]
      map_smul' := fun a w => by
        simp only [SetLike.val_smul, (projOp c v).map_smul, innerProd_smul_left,
          smul_eq_mul, RingHom.id_apply] }
  have hw0_ker' : w0 ∈ LinearMap.ker (projOp c (Fin.cons v_new v)) := by
    change projPerp (Fin.cons v_new v) (evalLinMap c w0) = 0
    rw [hproj_cons, hdot_eq]
    change projOp c v w0 - innerProd (projOp c v w0) v_new • v_new = 0
    rw [hw0, hv_new_unit, one_smul, sub_self]
  have hφ_surj : Function.Surjective φ := by
    intro a
    refine ⟨⟨a • w0, (LinearMap.ker (projOp c (Fin.cons v_new v))).smul_mem a hw0_ker'⟩, ?_⟩
    change innerProd (projOp c v (a • w0)) v_new = a
    rw [(projOp c v).map_smul, innerProd_smul_left, hw0, hv_new_unit, mul_one]
  have hrange_φ : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self]
  let equivKer : LinearMap.ker φ ≃ₗ[ℝ] LinearMap.ker (projOp c v) :=
    { toFun := fun ⟨⟨w, hw'⟩, hwφ⟩ => ⟨w, by
        have h1 : projPerp (Fin.cons v_new v) (evalLinMap c w) = 0 := hw'
        rw [hproj_cons, hdot_eq] at h1
        have h2 : innerProd (projOp c v w) v_new = 0 := hwφ
        change projOp c v w - innerProd (projOp c v w) v_new • v_new = 0 at h1
        rw [h2, zero_smul, sub_zero] at h1
        exact h1⟩
      invFun := fun ⟨w, hw⟩ => ⟨⟨w, hker_le hw⟩, by
        change innerProd (projOp c v w) v_new = 0
        have hw0' : projOp c v w = 0 := hw
        rw [hw0', innerProd_zero_left]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_φ, equivKer.finrank_eq] at hrn
  exact ⟨hv'_ortho, hker_le, by omega⟩

/-! ## Section 3: Balanced-component coordinate map and `BoostState` -/

/-- Canonical embedding `α ↦ ∑ a, α a • D.p a` of component coordinates into `ker (evalLinMap u)`. -/
def coordMap {M n : ℕ} {u : Fin M → (Fin n → ℝ)} (D : BalancedDecomposition u) :
    (Fin D.s → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun α := ∑ a : Fin D.s, α a • D.p a
  map_add' α₁ α₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c α := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem coordMap_injective {M n : ℕ} {u : Fin M → (Fin n → ℝ)} (D : BalancedDecomposition u) :
    Function.Injective (coordMap D) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  funext b
  have h0 : innerProd (∑ a : Fin D.s, α a • D.p a) (D.p b) = 0 := by
    change innerProd (coordMap D α) (D.p b) = 0
    rw [hα, innerProd_zero_left]
  rw [D.innerProd_comb_p α b] at h0
  rcases mul_eq_zero.mp h0 with hαb | hp0
  · exact hαb
  · exact absurd hp0 (ne_of_gt (D.innerProd_p_pos b))

/-- Inductive state tracking a subsequence of codebooks, orthogonalized directions `v_l` with
positive scaling limits `σ_l (C_j)^T v_l → z_l`, and a converging orthonormal frame `e_j → e0`
spanning `ker (projOp c_j v_j)` with limit inside `ker (evalLinMap u)`. -/
structure BoostState {M n : ℕ} (u : Fin M → (Fin n → ℝ)) (D : BalancedDecomposition u)
    (L : Fin M → Fin M → ℝ) (I : Finset (Fin D.s)) where
  t : ℕ → ℝ
  ht_pos : ∀ j, 0 < t j
  c : ℕ → Fin M → (Fin n → ℝ)
  hc_unit : ∀ j i, innerProd (c j i) (c j i) = 1
  hc_lim : ∀ i a, Tendsto (fun j => c j i a) atTop (nhds (u i a))
  hX_lim : ∀ i h, i ≠ h →
    Tendsto (fun j => Real.exp (t j * innerProd (c j i) (c j h))) atTop (nhds (L i h))
  m : ℕ
  v : ℕ → Fin m → (Fin n → ℝ)
  hv_ortho : ∀ j l₁ l₂, innerProd (v j l₁) (v j l₂) = if l₁ = l₂ then 1 else 0
  σ : ℕ → Fin m → ℝ
  hσ_pos : ∀ j l, 0 < σ j l
  z : Fin m → (Fin M → ℝ)
  hz_lim : ∀ l i, Tendsto (fun j => σ j l * innerProd (c j i) (v j l)) atTop (nhds (z l i))
  hz_pos : ∀ l, ∀ a ∈ I, 0 < innerProd (D.p a) (z l)
  d : ℕ
  e : ℕ → Fin d → (Fin M → ℝ)
  e0 : Fin d → (Fin M → ℝ)
  he_ortho : ∀ j r₁ r₂, innerProd (e j r₁) (e j r₂) = if r₁ = r₂ then 1 else 0
  he_span : ∀ j w, w ∈ LinearMap.ker (projOp (c j) (v j)) ↔ ∃ γ : Fin d → ℝ, w = ∑ r, γ r • e j r
  he_lim : ∀ r i, Tendsto (fun j => e j r i) atTop (nhds (e0 r i))
  he0_ker : ∀ r, evalLinMap u (e0 r) = 0

namespace BoostState

variable {M n : ℕ} {u : Fin M → (Fin n → ℝ)} {D : BalancedDecomposition u}
  {L : Fin M → Fin M → ℝ} {I : Finset (Fin D.s)}

theorem he0_ortho (st : BoostState u D L I) (r₁ r₂ : Fin st.d) :
    innerProd (st.e0 r₁) (st.e0 r₂) = if r₁ = r₂ then 1 else 0 := by
  have h1 : Tendsto (fun j => innerProd (st.e j r₁) (st.e j r₂)) atTop
      (nhds (innerProd (st.e0 r₁) (st.e0 r₂))) :=
    tendsto_innerProd (st.he_lim r₁) (st.he_lim r₂)
  have h2 : Tendsto (fun j => innerProd (st.e j r₁) (st.e j r₂)) atTop
      (nhds (if r₁ = r₂ then 1 else 0)) := by
    simp_rw [st.he_ortho]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

/-- Limiting `d`-dimensional subspace `U0Full ≤ ker (evalLinMap u)` spanned by `st.e0`. -/
def U0Full (st : BoostState u D L I) : Submodule ℝ (Fin M → ℝ) where
  carrier := { w | ∃ γ : Fin st.d → ℝ, w = ∑ r : Fin st.d, γ r • st.e0 r }
  add_mem' := by
    rintro _ _ ⟨γ₁, rfl⟩ ⟨γ₂, rfl⟩
    exact ⟨γ₁ + γ₂, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨γ, rfl⟩
    exact ⟨c • γ, by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]⟩

/-- Limiting subspace `U0 ≤ (Fin D.s → ℝ)` in balanced-component coordinates. -/
def U0 (st : BoostState u D L I) : Submodule ℝ (Fin D.s → ℝ) :=
  st.U0Full.comap (coordMap D)

/-- Coordinate-restricted subspace `U_I = {α ∈ U0 | ∀ a ∉ I, α a = 0}`. -/
def U_I (st : BoostState u D L I) : Submodule ℝ (Fin D.s → ℝ) where
  carrier := { α | α ∈ st.U0 ∧ ∀ a, a ∉ I → α a = 0 }
  add_mem' := by
    rintro α₁ α₂ ⟨h₁, hz₁⟩ ⟨h₂, hz₂⟩
    exact ⟨st.U0.add_mem h₁ h₂, fun a ha => by simp [hz₁ a ha, hz₂ a ha]⟩
  zero_mem' := ⟨st.U0.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c α ⟨h, hz⟩
    exact ⟨st.U0.smul_mem c h, fun a ha => by simp [hz a ha]⟩

theorem finrank_U0Full (st : BoostState u D L I) : Module.finrank ℝ st.U0Full = st.d := by
  let ψ : (Fin st.d → ℝ) →ₗ[ℝ] st.U0Full :=
    { toFun := fun γ => ⟨∑ r : Fin st.d, γ r • st.e0 r, ⟨γ, rfl⟩⟩
      map_add' := fun γ₁ γ₂ => by
        apply Subtype.ext
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
      map_smul' := fun c γ => by
        apply Subtype.ext
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
          SetLike.val_smul, RingHom.id_apply] }
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro γ hγ
      funext r
      have h0 : innerProd (∑ t : Fin st.d, γ t • st.e0 t) (st.e0 r) = 0 := by
        have hval : ∑ t : Fin st.d, γ t • st.e0 t = 0 := congrArg Subtype.val hγ
        rw [hval, innerProd_zero_left]
      rw [innerProd_sum_left, Finset.sum_eq_single r] at h0
      · rw [innerProd_smul_left, st.he0_ortho r r, ite_eq_left rfl, mul_one] at h0; exact h0
      · intro t _ htr; rw [innerProd_smul_left, st.he0_ortho t r, ite_eq_right htr, mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    · rintro ⟨w, ⟨γ, rfl⟩⟩; exact ⟨γ, rfl⟩
  rw [← (LinearEquiv.ofBijective ψ hbij).finrank_eq, Module.finrank_fin_fun]

theorem finrank_U0 (st : BoostState u D L I) : Module.finrank ℝ st.U0 = st.d := by
  let ψ : st.U0 →ₗ[ℝ] st.U0Full :=
    { toFun := fun α => ⟨coordMap D α.1, α.2⟩
      map_add' := fun α₁ α₂ => by apply Subtype.ext; exact (coordMap D).map_add α₁.1 α₂.1
      map_smul' := fun c α => by apply Subtype.ext; exact (coordMap D).map_smul c α.1 }
  have hbij : Function.Bijective ψ := by
    refine ⟨fun α₁ α₂ h => Subtype.ext (coordMap_injective D (congrArg Subtype.val h)), ?_⟩
    rintro ⟨w, ⟨γ, rfl⟩⟩
    have hw_ker : ∑ i : Fin M, (∑ r : Fin st.d, γ r • st.e0 r) i • u i = 0 := by
      change evalLinMap u (∑ r : Fin st.d, γ r • st.e0 r) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero fun r _ => by rw [map_smul, st.he0_ker r, smul_zero]
    obtain ⟨α, hα⟩ := (D.ker_iff _).mp hw_ker
    refine ⟨⟨α, ⟨γ, hα.symm⟩⟩, Subtype.ext hα.symm⟩
  rw [(LinearEquiv.ofBijective ψ hbij).finrank_eq, st.finrank_U0Full]

theorem d_le_s (st : BoostState u D L I) : st.d ≤ D.s := by
  have h := Submodule.finrank_le st.U0
  rw [st.finrank_U0, Module.finrank_fin_fun] at h
  exact h

/-- Restrict a `BoostState` to a smaller active subset `I' ⊆ I`. -/
def restrictSubset (st : BoostState u D L I) {I' : Finset (Fin D.s)} (hsub : I' ⊆ I) :
    BoostState u D L I' where
  t := st.t
  ht_pos := st.ht_pos
  c := st.c
  hc_unit := st.hc_unit
  hc_lim := st.hc_lim
  hX_lim := st.hX_lim
  m := st.m
  v := st.v
  hv_ortho := st.hv_ortho
  σ := st.σ
  hσ_pos := st.hσ_pos
  z := st.z
  hz_lim := st.hz_lim
  hz_pos := fun l a ha => st.hz_pos l a (hsub ha)
  d := st.d
  e := st.e
  e0 := st.e0
  he_ortho := st.he_ortho
  he_span := st.he_span
  he_lim := st.he_lim
  he0_ker := st.he0_ker

/-- Component energy matrix `M_ab = ∑_{i ∈ V_a, h ∈ V_b} L_{ih}` and finite real `δ`-perturbed
log matrix `H_δ a b = log ((M_ab + δ) / 4)`. -/
def compEnergy (D : BalancedDecomposition u) (L : Fin M → Fin M → ℝ) (a b : Fin D.s) : ℝ :=
  ∑ i ∈ D.V a, ∑ h ∈ D.V b, L i h

noncomputable def perturbedLogMatrix (D : BalancedDecomposition u) (L : Fin M → Fin M → ℝ)
    (δ : ℝ) (a b : Fin D.s) : ℝ :=
  Real.log ((compEnergy D L a b + δ) / 4)

/-! ## Section 4: Step 3 — Four-line sign-consistent cross-cut inequality -/

/-- **Step 3 (`sign_consistent_implies_star`)**: For any `δ > 0` and any sign-changing vector
`α ∈ st.U_I`, the cross-cut sum against `H_δ a b = log ((M_{ab} + δ) / 4)` is nonnegative. -/
theorem sign_consistent_implies_star (st : BoostState u D L I)
    (hL_nn : ∀ i h, i ≠ h → 0 ≤ L i h)
    {δ : ℝ} (hδ : 0 < δ)
    {α : Fin D.s → ℝ} (hα : α ∈ st.U_I)
    (hpos : ∃ a ∈ I, 0 < α a) (hneg : ∃ b ∈ I, α b < 0) :
    0 ≤ ∑ a ∈ I, ∑ b ∈ I,
      max 0 (α a) * max 0 (-α b) * perturbedLogMatrix D L δ a b := by
  classical
  -- Lift `w0 = coordMap D α ∈ st.U0Full` to approximating kernel vectors `w j ∈ ker (projOp c_j v_j)`.
  obtain ⟨γ, hγ⟩ := hα.1
  let w0 : Fin M → ℝ := coordMap D α
  let w : ℕ → (Fin M → ℝ) := fun j => ∑ r : Fin st.d, γ r • st.e j r
  have hw_ker : ∀ j, w j ∈ LinearMap.ker (projOp (st.c j) (st.v j)) :=
    fun j => (st.he_span j (w j)).mpr ⟨γ, rfl⟩
  have hw_lim : ∀ i : Fin M, Tendsto (fun j => w j i) atTop (nhds (w0 i)) := by
    intro i
    have h1 : ∀ j, w j i = ∑ r : Fin st.d, γ r * st.e j r i := fun j => by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : w0 i = ∑ r : Fin st.d, γ r * st.e0 r i := by
      change (coordMap D α) i = _
      rw [hγ]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [h1, h0]
    exact tendsto_finsetSum _ fun r _ => tendsto_const_nhds.mul (st.he_lim r i)
  -- Coordinate decomposition of `w0` on each balanced component `V_a` (`a ∈ I`) and outside.
  have hw0_on : ∀ a ∈ I, ∀ i ∈ D.V a, w0 i = α a * D.p a i := by
    intro a _ i hi
    simp only [w0, coordMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · intro b _ hba
      have hi_not : i ∉ D.V b := Finset.disjoint_left.mp (D.disjoint a b hba.symm) hi
      rw [D.zero_off b i hi_not, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hw0_off : ∀ i : Fin M, (∀ a ∈ I, i ∉ D.V a) → w0 i = 0 := by
    intro i hi
    simp only [w0, coordMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases haI : a ∈ I
    · rw [D.zero_off a i (hi a haI), mul_zero]
    · rw [hα.2 a haI, zero_mul]
  have hmax_pos_on : ∀ a ∈ I, ∀ i ∈ D.V a, max 0 (w0 i) = max 0 (α a) * D.p a i := by
    intro a haI i hi
    rw [hw0_on a haI i hi]
    have hp : 0 ≤ D.p a i := le_of_lt (D.pos_on a i hi)
    rcases le_or_gt (α a) 0 with hle | hgt
    · have hmul : α a * D.p a i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hp
      rw [max_eq_left hmul, max_eq_left hle, zero_mul]
    · have hmul : 0 ≤ α a * D.p a i := mul_nonneg (le_of_lt hgt) hp
      rw [max_eq_right hmul, max_eq_right (le_of_lt hgt)]
  have hmax_neg_on : ∀ a ∈ I, ∀ i ∈ D.V a, max 0 (-w0 i) = max 0 (-α a) * D.p a i := by
    intro a haI i hi
    rw [hw0_on a haI i hi]
    have hp : 0 ≤ D.p a i := le_of_lt (D.pos_on a i hi)
    rcases le_or_gt (-α a) 0 with hle | hgt
    · have hmul : -(α a * D.p a i) ≤ 0 := by nlinarith
      rw [max_eq_left hmul, max_eq_left hle, zero_mul]
    · have hmul : 0 ≤ -(α a * D.p a i) := by nlinarith
      rw [max_eq_right hmul, max_eq_right (le_of_lt hgt)]; ring
  -- Positive and negative parts of `w j`.
  let wp : ℕ → (Fin M → ℝ) := fun j i => max 0 (w j i)
  let wm : ℕ → (Fin M → ℝ) := fun j i => max 0 (-w j i)
  have hwp_lim : ∀ i, Tendsto (fun j => wp j i) atTop (nhds (max 0 (w0 i))) := fun i =>
    (continuous_const.max continuous_id).tendsto (w0 i) |>.comp (hw_lim i)
  have hwm_lim : ∀ i, Tendsto (fun j => wm j i) atTop (nhds (max 0 (-w0 i))) := fun i =>
    (continuous_const.max continuous_neg).tendsto (w0 i) |>.comp (hw_lim i)
  have hw_split : ∀ j, w j = wp j - wm j := fun j => by
    funext i
    simp only [wp, wm, Pi.sub_apply]
    rcases le_total 0 (w j i) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  -- Helper: collapse `∑ i : Fin M, max 0 (w0 i) * f i` over `a ∈ I, i ∈ D.V a`.
  have hsum_pos_collapse : ∀ f : Fin M → ℝ,
      ∑ i : Fin M, max 0 (w0 i) * f i =
      ∑ a ∈ I, max 0 (α a) * ∑ i ∈ D.V a, D.p a i * f i := by
    intro f
    have hdisj : (I : Set (Fin D.s)).PairwiseDisjoint D.V :=
      fun a _ b _ hab => D.disjoint a b hab
    rw [← Finset.sum_subset (Finset.subset_univ (I.biUnion D.V))]
    · rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun a haI => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hmax_pos_on a haI i hi, mul_assoc]
    · intro i _ hi
      have hnot : ∀ a ∈ I, i ∉ D.V a := fun a haI hin =>
        hi (Finset.mem_biUnion.mpr ⟨a, haI, hin⟩)
      rw [hw0_off i hnot, max_self, zero_mul]
  have hsum_neg_collapse : ∀ f : Fin M → ℝ,
      ∑ i : Fin M, max 0 (-w0 i) * f i =
      ∑ a ∈ I, max 0 (-α a) * ∑ i ∈ D.V a, D.p a i * f i := by
    intro f
    have hdisj : (I : Set (Fin D.s)).PairwiseDisjoint D.V :=
      fun a _ b _ hab => D.disjoint a b hab
    rw [← Finset.sum_subset (Finset.subset_univ (I.biUnion D.V))]
    · rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun a haI => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hmax_neg_on a haI i hi, mul_assoc]
    · intro i _ hi
      have hnot : ∀ a ∈ I, i ∉ D.V a := fun a haI hin =>
        hi (Finset.mem_biUnion.mpr ⟨a, haI, hin⟩)
      rw [hw0_off i hnot, neg_zero, max_self, zero_mul]
  -- Step 3a: For all sufficiently large `j`, `0 ≤ ⟨C_j wp_j, C_j wm_j⟩`.
  have hdot_nonneg : ∀ᶠ j in atTop,
      0 ≤ innerProd (evalLinMap (st.c j) (wp j)) (evalLinMap (st.c j) (wm j)) := by
    have hdir_pos : ∀ l : Fin st.m, ∀ᶠ j in atTop,
        0 < innerProd (evalLinMap (st.c j) (wp j)) (st.v j l) *
            innerProd (evalLinMap (st.c j) (wm j)) (st.v j l) := by
      intro l
      have hlp : Tendsto (fun j => st.σ j l * innerProd (evalLinMap (st.c j) (wp j)) (st.v j l))
          atTop (nhds (∑ a ∈ I, max 0 (α a) * innerProd (D.p a) (st.z l))) := by
        have heq_j : ∀ j, st.σ j l * innerProd (evalLinMap (st.c j) (wp j)) (st.v j l) =
            ∑ i : Fin M, wp j i * (st.σ j l * innerProd (st.c j i) (st.v j l)) := fun j => by
          change st.σ j l * innerProd (∑ i : Fin M, wp j i • st.c j i) (st.v j l) = _
          rw [innerProd_sum_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [innerProd_smul_left]; ring
        have hlim_eq : ∑ i : Fin M, max 0 (w0 i) * st.z l i =
            ∑ a ∈ I, max 0 (α a) * innerProd (D.p a) (st.z l) := by
          rw [hsum_pos_collapse]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          unfold innerProd
          rw [← Finset.sum_subset (Finset.subset_univ (D.V a))]
          intro i _ hi; rw [D.zero_off a i hi, zero_mul]
        simp_rw [heq_j, ← hlim_eq]
        exact tendsto_finsetSum _ fun i _ => (hwp_lim i).mul (st.hz_lim l i)
      have hlm : Tendsto (fun j => st.σ j l * innerProd (evalLinMap (st.c j) (wm j)) (st.v j l))
          atTop (nhds (∑ b ∈ I, max 0 (-α b) * innerProd (D.p b) (st.z l))) := by
        have heq_j : ∀ j, st.σ j l * innerProd (evalLinMap (st.c j) (wm j)) (st.v j l) =
            ∑ i : Fin M, wm j i * (st.σ j l * innerProd (st.c j i) (st.v j l)) := fun j => by
          change st.σ j l * innerProd (∑ i : Fin M, wm j i • st.c j i) (st.v j l) = _
          rw [innerProd_sum_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [innerProd_smul_left]; ring
        have hlim_eq : ∑ i : Fin M, max 0 (-w0 i) * st.z l i =
            ∑ b ∈ I, max 0 (-α b) * innerProd (D.p b) (st.z l) := by
          rw [hsum_neg_collapse]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          unfold innerProd
          rw [← Finset.sum_subset (Finset.subset_univ (D.V b))]
          intro i _ hi; rw [D.zero_off b i hi, zero_mul]
        simp_rw [heq_j, ← hlim_eq]
        exact tendsto_finsetSum _ fun i _ => (hwm_lim i).mul (st.hz_lim l i)
      have hp_pos : 0 < ∑ a ∈ I, max 0 (α a) * innerProd (D.p a) (st.z l) := by
        obtain ⟨a, haI, ha⟩ := hpos
        have hterm : 0 < max 0 (α a) * innerProd (D.p a) (st.z l) :=
          mul_pos (lt_of_lt_of_le ha (le_max_right _ _)) (st.hz_pos l a haI)
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (f := fun x => max 0 (α x) * innerProd (D.p x) (st.z l))
          (fun x hx => mul_nonneg (le_max_left _ _) (le_of_lt (st.hz_pos l x hx))) haI)
      have hm_pos : 0 < ∑ b ∈ I, max 0 (-α b) * innerProd (D.p b) (st.z l) := by
        obtain ⟨b, hbI, hb⟩ := hneg
        have hterm : 0 < max 0 (-α b) * innerProd (D.p b) (st.z l) :=
          mul_pos (lt_of_lt_of_le (neg_pos.mpr hb) (le_max_right _ _)) (st.hz_pos l b hbI)
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (f := fun x => max 0 (-α x) * innerProd (D.p x) (st.z l))
          (fun x hx => mul_nonneg (le_max_left _ _) (le_of_lt (st.hz_pos l x hx))) hbI)
      filter_upwards [hlp.eventually (Ioi_mem_nhds hp_pos), hlm.eventually (Ioi_mem_nhds hm_pos)]
        with j hjp hjm
      have hσ_pos := st.hσ_pos j l
      have h1 : 0 < innerProd (evalLinMap (st.c j) (wp j)) (st.v j l) :=
        pos_of_mul_pos_right hjp (le_of_lt hσ_pos)
      have h2 : 0 < innerProd (evalLinMap (st.c j) (wm j)) (st.v j l) :=
        pos_of_mul_pos_right hjm (le_of_lt hσ_pos)
      exact mul_pos h1 h2
    have hall : ∀ᶠ j in atTop, ∀ l : Fin st.m,
        0 < innerProd (evalLinMap (st.c j) (wp j)) (st.v j l) *
            innerProd (evalLinMap (st.c j) (wm j)) (st.v j l) :=
      Filter.eventually_all.mpr hdir_pos
    filter_upwards [hall] with j hj
    rw [innerProd_eq_projFrame_add_perp (st.hv_ortho j)]
    have hsum_nn : 0 ≤ ∑ l : Fin st.m,
        innerProd (evalLinMap (st.c j) (wp j)) (st.v j l) *
        innerProd (evalLinMap (st.c j) (wm j)) (st.v j l) :=
      Finset.sum_nonneg fun l _ => le_of_lt (hj l)
    have hperp_eq :
        evalLinMap (st.c j) (wp j) - projFrame (st.v j) (evalLinMap (st.c j) (wp j)) =
        evalLinMap (st.c j) (wm j) - projFrame (st.v j) (evalLinMap (st.c j) (wm j)) := by
      have hsub : projOp (st.c j) (st.v j) (wp j) - projOp (st.c j) (st.v j) (wm j) = 0 := by
        rw [← (projOp (st.c j) (st.v j)).map_sub, ← hw_split j]
        exact hw_ker j
      exact sub_eq_zero.mp hsub
    rw [hperp_eq]
    exact add_nonneg hsum_nn (innerProd_self_nonneg _)
  -- Step 3b: Multiply by `t j > 0`, apply `log X ≤ log (X + δ / 4)`, and pass to `j → ∞`.
  have hlog_ev : ∀ᶠ j in atTop,
      0 ≤ ∑ i : Fin M, ∑ h ∈ Finset.univ.erase i,
        wp j i * wm j h * Real.log (Real.exp (st.t j * innerProd (st.c j i) (st.c j h)) + δ / 4) := by
    filter_upwards [hdot_nonneg] with j hj
    have hmul_t : 0 ≤ st.t j *
        innerProd (evalLinMap (st.c j) (wp j)) (evalLinMap (st.c j) (wm j)) :=
      mul_nonneg (le_of_lt (st.ht_pos j)) hj
    have hexpand :
        st.t j * innerProd (evalLinMap (st.c j) (wp j)) (evalLinMap (st.c j) (wm j)) =
        ∑ i : Fin M, ∑ h ∈ Finset.univ.erase i,
          wp j i * wm j h * (st.t j * innerProd (st.c j i) (st.c j h)) := by
      change st.t j * innerProd (∑ i : Fin M, wp j i • st.c j i)
        (∑ h : Fin M, wm j h • st.c j h) = _
      rw [innerProd_sum_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [innerProd_sum_right, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag0 : wp j i * wm j i = 0 := max_zero_mul_max_zero_neg (w j i)
      have hdiag : st.t j * innerProd (wp j i • st.c j i) (wm j i • st.c j i) = 0 := by
        rw [innerProd_smul_left, innerProd_smul_right]
        calc st.t j * (wp j i * (wm j i * innerProd (st.c j i) (st.c j i)))
            = st.t j * (wp j i * wm j i) * innerProd (st.c j i) (st.c j i) := by ring
          _ = 0 := by rw [hdiag0, mul_zero, zero_mul]
      rw [hdiag, zero_add]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [innerProd_smul_left, innerProd_smul_right]; ring
    rw [hexpand] at hmul_t
    refine le_trans hmul_t (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => ?_)
    have hnn : 0 ≤ wp j i * wm j h := mul_nonneg (le_max_left _ _) (le_max_left _ _)
    refine mul_le_mul_of_nonneg_left ?_ hnn
    conv_lhs => rw [← Real.log_exp (st.t j * innerProd (st.c j i) (st.c j h))]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hlog_lim :
      Tendsto (fun j => ∑ i : Fin M, ∑ h ∈ Finset.univ.erase i,
        wp j i * wm j h * Real.log (Real.exp (st.t j * innerProd (st.c j i) (st.c j h)) + δ / 4))
      atTop
      (nhds (∑ i : Fin M, ∑ h ∈ Finset.univ.erase i,
        max 0 (w0 i) * max 0 (-w0 h) * Real.log (L i h + δ / 4))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun h hh => ?_
    have hih : i ≠ h := (Finset.mem_erase.mp hh).1.symm
    have hpos_arg : 0 < L i h + δ / 4 := by linarith [hL_nn i h hih]
    have harg : Tendsto (fun j => Real.exp (st.t j * innerProd (st.c j i) (st.c j h)) + δ / 4)
        atTop (nhds (L i h + δ / 4)) :=
      (st.hX_lim i h hih).add tendsto_const_nhds
    exact ((hwp_lim i).mul (hwm_lim h)).mul ((Real.continuousAt_log (ne_of_gt hpos_arg)).tendsto.comp harg)
  have hlim_nn :
      0 ≤ ∑ i : Fin M, ∑ h ∈ Finset.univ.erase i,
        max 0 (w0 i) * max 0 (-w0 h) * Real.log (L i h + δ / 4) :=
    ge_of_tendsto hlog_lim hlog_ev
  -- Step 3c: Group by balanced components `a, b ∈ I` and apply blockwise concavity of `Real.log`.
  have hblock_eq :
      ∑ i : Fin M, ∑ h ∈ Finset.univ.erase i,
        max 0 (w0 i) * max 0 (-w0 h) * Real.log (L i h + δ / 4) =
      ∑ a ∈ I, ∑ b ∈ I, max 0 (α a) * max 0 (-α b) *
        ∑ i ∈ D.V a, ∑ h ∈ D.V b, D.p a i * D.p b h * Real.log (L i h + δ / 4) := by
    -- Restore diagonal `h = i` safely (since `max 0 (w0 i) * max 0 (-w0 i) = 0`), then collapse both sums.
    have hrestore : ∀ i : Fin M,
        ∑ h ∈ Finset.univ.erase i, max 0 (w0 i) * max 0 (-w0 h) * Real.log (L i h + δ / 4) =
        ∑ h : Fin M, max 0 (w0 i) * max 0 (-w0 h) * Real.log (L i h + δ / 4) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      rw [max_zero_mul_max_zero_neg (w0 i), zero_mul, zero_add]
    simp_rw [hrestore]
    have houter :
        ∑ i : Fin M, ∑ h : Fin M, max 0 (w0 i) * max 0 (-w0 h) * Real.log (L i h + δ / 4) =
        ∑ i : Fin M, max 0 (w0 i) * ∑ h : Fin M, max 0 (-w0 h) * Real.log (L i h + δ / 4) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [houter, hsum_pos_collapse]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner :
        ∑ i ∈ D.V a, D.p a i * ∑ h : Fin M, max 0 (-w0 h) * Real.log (L i h + δ / 4) =
        ∑ b ∈ I, max 0 (-α b) * ∑ i ∈ D.V a, ∑ h ∈ D.V b,
          D.p a i * D.p b h * Real.log (L i h + δ / 4) := by
      have h1 : ∀ i ∈ D.V a,
          D.p a i * ∑ h : Fin M, max 0 (-w0 h) * Real.log (L i h + δ / 4) =
          ∑ b ∈ I, max 0 (-α b) * ∑ h ∈ D.V b, D.p a i * D.p b h * Real.log (L i h + δ / 4) := by
        intro i _
        rw [hsum_neg_collapse, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        calc D.p a i * (max 0 (-α b) * ∑ h ∈ D.V b, D.p b h * Real.log (L i h + δ / 4))
            = max 0 (-α b) * (D.p a i * ∑ h ∈ D.V b, D.p b h * Real.log (L i h + δ / 4)) := by ring
          _ = max 0 (-α b) * ∑ h ∈ D.V b, D.p a i * D.p b h * Real.log (L i h + δ / 4) := by
              rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun h _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hblock_eq] at hlim_nn
  refine le_trans hlim_nn (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
  by_cases hab : a = b
  · subst hab
    rw [max_zero_mul_max_zero_neg (α a), zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_max_left _ _) (le_max_left _ _))
    -- Apply Jensen (`strictConcaveOn_log_Ioi.concaveOn.le_map_sum`) on `D.V a ×ˢ D.V b`.
    let S := D.V a ×ˢ D.V b
    let q : Fin M × Fin M → ℝ := fun ih => D.p a ih.1 * D.p b ih.2
    let x : Fin M × Fin M → ℝ := fun ih => L ih.1 ih.2 + δ / 4
    have hq_nn : ∀ ih ∈ S, 0 ≤ q ih := fun ih hih => by
      obtain ⟨hi, hh⟩ := Finset.mem_product.mp hih
      exact mul_nonneg (le_of_lt (D.pos_on a ih.1 hi)) (le_of_lt (D.pos_on b ih.2 hh))
    have hq_sum : ∑ ih ∈ S, q ih = 1 := by
      rw [Finset.sum_product]
      calc ∑ i ∈ D.V a, ∑ h ∈ D.V b, D.p a i * D.p b h
          = (∑ i ∈ D.V a, D.p a i) * (∑ h ∈ D.V b, D.p b h) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 1 * 1 := by rw [D.sum_one a, D.sum_one b]
        _ = 1 := one_mul 1
    have hx_mem : ∀ ih ∈ S, x ih ∈ Set.Ioi (0 : ℝ) := fun ih hih => by
      obtain ⟨hi, hh⟩ := Finset.mem_product.mp hih
      have hne : ih.1 ≠ ih.2 := fun heq =>
        Finset.disjoint_left.mp (D.disjoint a b hab) hi (heq ▸ hh)
      change 0 < L ih.1 ih.2 + δ / 4
      linarith [hL_nn ih.1 ih.2 hne]
    have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hq_nn hq_sum hx_mem
    simp only [smul_eq_mul] at hj
    have hlhs : ∑ i ∈ D.V a, ∑ h ∈ D.V b, D.p a i * D.p b h * Real.log (L i h + δ / 4) =
        ∑ ih ∈ S, q ih * Real.log (x ih) :=
      (Finset.sum_product (D.V a) (D.V b) (fun ih => q ih * Real.log (x ih))).symm
    have hsum_le : ∑ ih ∈ S, q ih * x ih ≤ (compEnergy D L a b + δ) / 4 := by
      have hsplit : ∑ ih ∈ S, q ih * x ih =
          (∑ ih ∈ S, q ih * L ih.1 ih.2) + δ / 4 := by
        calc ∑ ih ∈ S, q ih * (L ih.1 ih.2 + δ / 4)
            = ∑ ih ∈ S, (q ih * L ih.1 ih.2 + q ih * (δ / 4)) :=
                Finset.sum_congr rfl fun ih _ => by ring
          _ = (∑ ih ∈ S, q ih * L ih.1 ih.2) + (∑ ih ∈ S, q ih) * (δ / 4) := by
                rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ = (∑ ih ∈ S, q ih * L ih.1 ih.2) + δ / 4 := by rw [hq_sum, one_mul]
      rw [hsplit]
      have hle_M : ∑ ih ∈ S, q ih * L ih.1 ih.2 ≤ (1 / 4) * compEnergy D L a b := by
        unfold compEnergy
        rw [Finset.mul_sum]
        have hrhs : ∑ i ∈ D.V a, (1 / 4 : ℝ) * ∑ h ∈ D.V b, L i h =
            ∑ ih ∈ S, (1 / 4 : ℝ) * L ih.1 ih.2 := by
          rw [Finset.sum_product]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        rw [hrhs]
        refine Finset.sum_le_sum fun ih hih => ?_
        obtain ⟨hi, hh⟩ := Finset.mem_product.mp hih
        have hne : ih.1 ≠ ih.2 := fun heq =>
          Finset.disjoint_left.mp (D.disjoint a b hab) hi (heq ▸ hh)
        have hq_le : q ih ≤ 1 / 4 := by
          have hpa := D.le_half a ih.1 hi
          have hpb := D.le_half b ih.2 hh
          have hpa0 := le_of_lt (D.pos_on a ih.1 hi)
          have hpb0 := le_of_lt (D.pos_on b ih.2 hh)
          change D.p a ih.1 * D.p b ih.2 ≤ 1 / 4
          nlinarith
        exact mul_le_mul_of_nonneg_right hq_le (hL_nn ih.1 ih.2 hne)
      linarith
    have hsum_pos : 0 < ∑ ih ∈ S, q ih * x ih := by
      have h1 : ∀ ih ∈ S, q ih * (δ / 4) ≤ q ih * x ih := fun ih hih => by
        obtain ⟨hi, hh⟩ := Finset.mem_product.mp hih
        have hne : ih.1 ≠ ih.2 := fun heq =>
          Finset.disjoint_left.mp (D.disjoint a b hab) hi (heq ▸ hh)
        exact mul_le_mul_of_nonneg_left (by change δ / 4 ≤ L ih.1 ih.2 + δ / 4; linarith [hL_nn ih.1 ih.2 hne])
          (hq_nn ih hih)
      have hge : δ / 4 ≤ ∑ ih ∈ S, q ih * x ih := by
        calc δ / 4 = (∑ ih ∈ S, q ih) * (δ / 4) := by rw [hq_sum, one_mul]
          _ = ∑ ih ∈ S, q ih * (δ / 4) := Finset.sum_mul _ _ _
          _ ≤ ∑ ih ∈ S, q ih * x ih := Finset.sum_le_sum h1
      linarith
    rw [hlhs]
    exact le_trans hj (Real.log_le_log hsum_pos hsum_le)

/-! ## Section 5: Step 4 — Case B Dimension Boost -/

/-- **Step 4 (`caseB_dimension_boost`)**: When `st.U_I` contains no nonzero nonnegative vector
(`Case B`) and `I` is nonempty, extracting one new orthogonal direction via Gordan separation
and adjoint preimage yields a new `BoostState` with `st'.d = st.d + 1` and `st.U0 ≤ st'.U0`. -/
theorem caseB_dimension_boost (st : BoostState u D L I) (hI : I.Nonempty)
    (hcaseB : ∀ α ∈ st.U_I, (∀ a ∈ I, 0 ≤ α a) → α = 0) :
    ∃ st' : BoostState u D L I, st'.d = st.d + 1 ∧ st.U0 ≤ st'.U0 := by
  classical
  -- Step 4a: Apply `gordan_separation_on_finset` directly to `st.U0`!
  have hcaseB_U0 : ∀ α ∈ st.U0, (∀ a ∈ I, 0 ≤ α a) → (∀ a, a ∉ I → α a = 0) → α = 0 :=
    fun α hα0 hnn hoff => hcaseB α ⟨hα0, hoff⟩ hnn
  obtain ⟨u_vec, hu_ortho, hu_pos⟩ := gordan_separation_on_finset hI st.U0 hcaseB_U0
  -- Step 4b: Lift `u_vec` to `z_new ∈ ker (evalLinMap u) ∩ orthoComp st.U0Full`.
  let z_new : Fin M → ℝ :=
    ∑ a : Fin D.s, (u_vec a / innerProd (D.p a) (D.p a)) • D.p a
  have hz_new_dot : ∀ a : Fin D.s, innerProd (D.p a) z_new = u_vec a := by
    intro a
    rw [innerProd_comm, D.innerProd_comb_p]
    field_simp [ne_of_gt (D.innerProd_p_pos a)]
  have hz_new_ortho_e0 : ∀ r : Fin st.d, innerProd z_new (st.e0 r) = 0 := by
    intro r
    obtain ⟨α, hα⟩ := (D.ker_iff (st.e0 r)).mp (st.he0_ker r)
    have hα_U0 : α ∈ st.U0 := by
      change ∑ a : Fin D.s, α a • D.p a ∈ st.U0Full
      rw [← hα]
      exact ⟨fun t => if t = r then 1 else 0, by simp⟩
    have hdot : innerProd z_new (st.e0 r) = innerProd u_vec α := by
      rw [hα, innerProd_sum_right]
      change ∑ a : Fin D.s, innerProd z_new (α a • D.p a) = ∑ a : Fin D.s, u_vec a * α a
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [innerProd_smul_right, innerProd_comm, hz_new_dot a, mul_comm]
    rw [hdot, hu_ortho α hα_U0]
  -- Project `z_new` onto `orthoComp (ker (projOp (st.c j) (st.v j)))` via `z_new - projFrame (st.e j) z_new`.
  let z_seq : ℕ → (Fin M → ℝ) := fun j => z_new - projFrame (st.e j) z_new
  have hz_seq_lim : ∀ i : Fin M, Tendsto (fun j => z_seq j i) atTop (nhds (z_new i)) := by
    intro i
    have hproj_lim : Tendsto (fun j => projFrame (st.e j) z_new i) atTop (nhds 0) := by
      have heq : ∀ j, projFrame (st.e j) z_new i =
          ∑ r : Fin st.d, innerProd z_new (st.e j r) * st.e j r i := fun j => by
        simp only [projFrame, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [heq]
      have h0 : (0 : ℝ) = ∑ r : Fin st.d, 0 * st.e0 r i := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun r _ => ?_
      have hdot : Tendsto (fun j => innerProd z_new (st.e j r)) atTop (nhds 0) := by
        rw [← hz_new_ortho_e0 r]
        exact tendsto_innerProd (fun _ => tendsto_const_nhds) (st.he_lim r)
      exact hdot.mul (st.he_lim r i)
    simpa only [z_seq, Pi.sub_apply, sub_zero] using tendsto_const_nhds.sub hproj_lim
  have hz_seq_ortho : ∀ j, z_seq j ∈ orthoComp (LinearMap.ker (projOp (st.c j) (st.v j))) := by
    intro j w hw
    obtain ⟨γ, rfl⟩ := (st.he_span j w).mp hw
    rw [innerProd_sum_right]
    exact Finset.sum_eq_zero fun r _ => by
      rw [innerProd_smul_right, projFrame_ortho (st.he_ortho j) z_new r, mul_zero]
  -- Since `z_new ≠ 0`, `z_seq j ≠ 0` for all `j ≥ J0`.
  obtain ⟨a0, ha0I⟩ := hI
  have hdot_a0_pos : 0 < innerProd (D.p a0) z_new := by
    rw [hz_new_dot a0]; exact hu_pos a0 ha0I
  have hz_seq_a0_lim : Tendsto (fun j => innerProd (D.p a0) (z_seq j)) atTop
      (nhds (innerProd (D.p a0) z_new)) :=
    tendsto_innerProd (fun _ => tendsto_const_nhds) hz_seq_lim
  have hz_seq_ev_nz : ∀ᶠ j in atTop, z_seq j ≠ 0 := by
    filter_upwards [hz_seq_a0_lim.eventually (Ioi_mem_nhds hdot_a0_pos)] with j hj h0
    rw [h0, innerProd_zero_right] at hj
    linarith
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp hz_seq_ev_nz
  -- Shift all sequences by `j ↦ j + J0` so `z_seq (j + J0) ≠ 0` holds for every `j : ℕ`.
  have hpre : ∀ j : ℕ, ∃ y ∈ LinearMap.range (projOp (st.c (j + J0)) (st.v (j + J0))),
      projOpAdj (st.c (j + J0)) (st.v (j + J0)) y = z_seq (j + J0) := fun j =>
    exists_range_preimage_projOpAdj (st.c (j + J0)) (st.v (j + J0)) (hz_seq_ortho (j + J0))
  choose y hy_range hy_adj using hpre
  have hy_ne : ∀ j : ℕ, y j ≠ 0 := fun j h0 => by
    have h1 := hy_adj j
    rw [h0, map_zero] at h1
    exact hJ0 (j + J0) (Nat.le_add_left J0 j) h1.symm
  have hy_norm_pos : ∀ j : ℕ, 0 < innerProd (y j) (y j) := fun j =>
    lt_of_le_of_ne (innerProd_self_nonneg _) (Ne.symm (mt innerProd_self_eq_zero.mp (hy_ne j)))
  let σ_new : ℕ → ℝ := fun j => Real.sqrt (innerProd (y j) (y j))
  have hσ_new_pos : ∀ j, 0 < σ_new j := fun j => Real.sqrt_pos.mpr (hy_norm_pos j)
  let v_new : ℕ → (Fin n → ℝ) := fun j => (σ_new j)⁻¹ • y j
  have hv_new_unit : ∀ j, innerProd (v_new j) (v_new j) = 1 := fun j => by
    simp only [v_new, innerProd_smul_left, innerProd_smul_right]
    have hsq : σ_new j * σ_new j = innerProd (y j) (y j) :=
      Real.mul_self_sqrt (le_of_lt (hy_norm_pos j))
    field_simp [ne_of_gt (hσ_new_pos j)]
    linarith
  have hv_new_range : ∀ j, v_new j ∈ LinearMap.range (projOp (st.c (j + J0)) (st.v (j + J0))) :=
    fun j => (LinearMap.range _).smul_mem _ (hy_range j)
  have hv_new_fix : ∀ j, projPerp (st.v (j + J0)) (y j) = y j := fun j => by
    obtain ⟨w, hw⟩ := hy_range j
    rw [← hw]
    exact projPerp_idem (st.hv_ortho (j + J0)) (evalLinMap (st.c (j + J0)) w)
  have hv_new_adj : ∀ j i,
      σ_new j * innerProd (st.c (j + J0) i) (v_new j) = z_seq (j + J0) i := fun j i => by
    simp only [v_new, innerProd_smul_right]
    have hcancel : σ_new j * ((σ_new j)⁻¹ * innerProd (st.c (j + J0) i) (y j)) =
        innerProd (st.c (j + J0) i) (y j) := by
      field_simp [ne_of_gt (hσ_new_pos j)]
    rw [hcancel, ← hv_new_fix j]
    exact congrFun (hy_adj j) i
  -- Extended frames `v' j = Fin.cons (v_new j) (st.v (j + J0))`, scales `σ'`, limits `z'`.
  let v' : ℕ → Fin (st.m + 1) → (Fin n → ℝ) := fun j => Fin.cons (v_new j) (st.v (j + J0))
  let σ' : ℕ → Fin (st.m + 1) → ℝ := fun j => Fin.cons (σ_new j) (st.σ (j + J0))
  let z' : Fin (st.m + 1) → (Fin M → ℝ) := Fin.cons z_new st.z
  have hcons_props := fun j =>
    finrank_ker_projOp_cons (st.c (j + J0)) (st.hv_ortho (j + J0)) (hv_new_range j) (hv_new_unit j)
  have hker_dim_j : ∀ j, Module.finrank ℝ (LinearMap.ker (projOp (st.c (j + J0)) (v' j))) = st.d + 1 := by
    intro j
    rw [(hcons_props j).2.2]
    -- Show `finrank (ker (projOp (st.c (j + J0)) (st.v (j + J0)))) = st.d`.
    let ψ : (Fin st.d → ℝ) →ₗ[ℝ] LinearMap.ker (projOp (st.c (j + J0)) (st.v (j + J0))) :=
      { toFun := fun γ => ⟨∑ r : Fin st.d, γ r • st.e (j + J0) r,
          (st.he_span (j + J0) _).mpr ⟨γ, rfl⟩⟩
        map_add' := fun γ₁ γ₂ => by
          apply Subtype.ext
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
        map_smul' := fun a γ => by
          apply Subtype.ext
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
            SetLike.val_smul, RingHom.id_apply] }
    have hbij : Function.Bijective ψ := by
      refine ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro γ hγ
        funext r
        have h0 : innerProd (∑ t : Fin st.d, γ t • st.e (j + J0) t) (st.e (j + J0) r) = 0 := by
          have hval : ∑ t : Fin st.d, γ t • st.e (j + J0) t = 0 := congrArg Subtype.val hγ
          rw [hval, innerProd_zero_left]
        rw [innerProd_sum_left, Finset.sum_eq_single r] at h0
        · rw [innerProd_smul_left, st.he_ortho (j + J0) r r, ite_eq_left rfl, mul_one] at h0; exact h0
        · intro t _ htr; rw [innerProd_smul_left, st.he_ortho (j + J0) t r, ite_eq_right htr, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      · rintro ⟨w, hw⟩
        obtain ⟨γ, rfl⟩ := (st.he_span (j + J0) w).mp hw
        exact ⟨γ, rfl⟩
    rw [← (LinearEquiv.ofBijective ψ hbij).finrank_eq, Module.finrank_fin_fun]
  -- Extract orthonormal frames `e' j : Fin (st.d + 1) → (Fin M → ℝ)` for every `j`.
  have hex_e' : ∀ j : ℕ, ∃ e'j : Fin (st.d + 1) → (Fin M → ℝ),
      (∀ r₁ r₂, innerProd (e'j r₁) (e'j r₂) = if r₁ = r₂ then 1 else 0) ∧
      (∀ w, w ∈ LinearMap.ker (projOp (st.c (j + J0)) (v' j)) ↔
        ∃ γ : Fin (st.d + 1) → ℝ, w = ∑ r, γ r • e'j r) := by
    intro j
    obtain ⟨f, hf_ortho, hf_span⟩ := exists_orthonormal_frame
      (LinearMap.ker (projOp (st.c (j + J0)) (v' j)))
    let eqv : Fin (st.d + 1) ≃ Fin (Module.finrank ℝ (LinearMap.ker (projOp (st.c (j + J0)) (v' j)))) :=
      finCongr (hker_dim_j j).symm
    refine ⟨fun r => f (eqv r), fun r₁ r₂ => ?_, fun w => ?_⟩
    · rw [hf_ortho]
      by_cases h : r₁ = r₂
      · subst h; simp
      · have hne : eqv r₁ ≠ eqv r₂ := fun he => h (eqv.injective he)
        rw [ite_eq_right h, ite_eq_right hne]
    · rw [hf_span w]
      constructor
      · rintro ⟨γ, rfl⟩
        refine ⟨fun r => γ (eqv r), ?_⟩
        exact (Equiv.sum_comp eqv (fun t => γ t • f t)).symm
      · rintro ⟨γ, rfl⟩
        refine ⟨fun t => γ (eqv.symm t), ?_⟩
        rw [← Equiv.sum_comp eqv (fun t => γ (eqv.symm t) • f t)]
        exact Finset.sum_congr rfl fun r _ => by simp
  choose e' he'_ortho he'_span using hex_e'
  -- Extract a convergent subsequence `φ` on the unit box `[-1, 1]^{(st.d + 1) × M}` for `e'`.
  have he'_box : ∀ j : ℕ, ∀ p : Fin (st.d + 1) × Fin M, e' j p.1 p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j ⟨r, i⟩
    have hunit : innerProd (e' j r) (e' j r) = 1 := by rw [he'_ortho j r r, ite_eq_left rfl]
    exact abs_le.mp (abs_coord_le_one_of_unit hunit i)
  obtain ⟨e0'_pair, φ, _, hφ_mono, hφ_lim⟩ :=
    exists_subseq_box (fun _ : Fin (st.d + 1) × Fin M => (-1 : ℝ)) (fun _ => (1 : ℝ))
      (fun j p => e' j p.1 p.2) he'_box
  let e0' : Fin (st.d + 1) → (Fin M → ℝ) := fun r i => e0'_pair (r, i)
  let idx : ℕ → ℕ := fun j => φ j + J0
  have hidx_top : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat J0).comp hφ_mono.tendsto_atTop
  have hσ'_pos : ∀ j l, 0 < σ' (φ j) l := fun j l =>
    Fin.cases (hσ_new_pos (φ j)) (fun l' => st.hσ_pos (idx j) l') l
  have hz'_lim : ∀ l i,
      Tendsto (fun j => σ' (φ j) l * innerProd (st.c (idx j) i) (v' (φ j) l)) atTop (nhds (z' l i)) := by
    intro l i
    refine Fin.cases ?_ (fun l' => ?_) l
    · simp only [σ', v', z', Fin.cons_zero]
      have hrew : (fun j => σ_new (φ j) * innerProd (st.c (idx j) i) (v_new (φ j))) =
          fun j => z_seq (idx j) i := funext fun j => hv_new_adj (φ j) i
      rw [hrew]
      exact (hz_seq_lim i).comp hidx_top
    · simp only [σ', v', z', Fin.cons_succ]
      exact (st.hz_lim l' i).comp hidx_top
  have hz'_pos : ∀ l, ∀ a ∈ I, 0 < innerProd (D.p a) (z' l) := fun l a ha =>
    Fin.cases (by simp only [z', Fin.cons_zero]; rw [hz_new_dot a]; exact hu_pos a ha)
      (fun l' => st.hz_pos l' a ha) l
  -- Step 4c: Direct norm proof that `evalLinMap u (e0' r) = 0` via `(σ' (φ j) l)⁻¹ → 0`!
  have hσ'_inv_zero : ∀ l : Fin (st.m + 1),
      Tendsto (fun j => (σ' (φ j) l)⁻¹) atTop (nhds 0) := by
    intro l
    have hnum_lim : Tendsto (fun j => innerProd (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l))
        atTop (nhds 0) := by
      -- Bound `|⟨C_j p_{a0}, v'_l⟩| ≤ √⟨C_j p_{a0}, C_j p_{a0}⟩ → 0` via Cauchy–Schwarz.
      have hsq_lim : Tendsto
          (fun j => innerProd (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l) ^ 2)
          atTop (nhds 0) := by
        have hnorm_lim : Tendsto
            (fun j => innerProd (evalLinMap (st.c (idx j)) (D.p a0))
              (evalLinMap (st.c (idx j)) (D.p a0)))
            atTop (nhds 0) := by
          have heval_lim : ∀ a : Fin n,
              Tendsto (fun j => evalLinMap (st.c (idx j)) (D.p a0) a) atTop (nhds 0) := by
            intro a
            have h0 : evalLinMap u (D.p a0) a = 0 := by
              change (∑ i : Fin M, D.p a0 i • u i) a = 0
              rw [D.in_ker a0]; rfl
            rw [← h0]
            exact tendsto_evalLinMap (c := fun j => st.c (idx j)) (w := fun _ => D.p a0)
              (fun i b => (st.hc_lim i b).comp hidx_top)
              (fun _ => tendsto_const_nhds) a
          have h := tendsto_innerProd (x0 := (0 : Fin n → ℝ)) (y0 := (0 : Fin n → ℝ))
            heval_lim heval_lim
          rwa [innerProd_zero_left] at h
        refine squeeze_zero (fun j => sq_nonneg _) (fun j => ?_) hnorm_lim
        have hcs := innerProd_sq_le (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l)
        have hv1 : innerProd (v' (φ j) l) (v' (φ j) l) = 1 := by
          rw [(hcons_props (φ j)).1 l l, ite_eq_left rfl]
        rwa [hv1, mul_one] at hcs
      rw [Metric.tendsto_atTop] at hsq_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun j hj => ?_⟩
      have h1 := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.dist_eq, sub_zero]
      have h2 : |innerProd (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l)| ^ 2 < ε ^ 2 := by
        simpa only [sq_abs] using h1
      nlinarith [abs_nonneg (innerProd (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l))]
    have hden_lim : Tendsto
        (fun j => σ' (φ j) l * innerProd (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l))
        atTop (nhds (innerProd (D.p a0) (z' l))) := by
      have heq : ∀ j,
          σ' (φ j) l * innerProd (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l) =
          ∑ i : Fin M, D.p a0 i * (σ' (φ j) l * innerProd (st.c (idx j) i) (v' (φ j) l)) := fun j => by
        change σ' (φ j) l * innerProd (∑ i : Fin M, D.p a0 i • st.c (idx j) i) (v' (φ j) l) = _
        rw [innerProd_sum_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [innerProd_smul_left]; ring
      simp_rw [heq]
      exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hz'_lim l i)
    have hden_pos : 0 < innerProd (D.p a0) (z' l) := hz'_pos l a0 ha0I
    have hdiv : Tendsto
        (fun j => innerProd (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l) /
          (σ' (φ j) l * innerProd (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l)))
        atTop (nhds (0 / innerProd (D.p a0) (z' l))) :=
      hnum_lim.div hden_lim (ne_of_gt hden_pos)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hden_lim.eventually (Ioi_mem_nhds hden_pos)] with j hj
    have hdot_ne : innerProd (evalLinMap (st.c (idx j)) (D.p a0)) (v' (φ j) l) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hj; linarith
    field_simp [ne_of_gt (hσ'_pos j l), hdot_ne]
  have he0'_ker : ∀ r : Fin (st.d + 1), evalLinMap u (e0' r) = 0 := by
    intro r
    -- `‖C_j e'_r‖² = ∑_l ((σ'_l)⁻¹ * ⟨e'_r, z'_{j,l}⟩)² → 0`, while `C_j e'_r → C_0 e0'_r`.
    have hlim_vec : ∀ a : Fin n,
        Tendsto (fun j => evalLinMap (st.c (idx j)) (e' (φ j) r) a) atTop
          (nhds (evalLinMap u (e0' r) a)) :=
      tendsto_evalLinMap (fun i a => (st.hc_lim i a).comp hidx_top)
        (fun i => hφ_lim (r, i))
    have hnorm_lim1 : Tendsto
        (fun j => innerProd (evalLinMap (st.c (idx j)) (e' (φ j) r))
          (evalLinMap (st.c (idx j)) (e' (φ j) r)))
        atTop (nhds (innerProd (evalLinMap u (e0' r)) (evalLinMap u (e0' r)))) :=
      tendsto_innerProd hlim_vec hlim_vec
    have hnorm_eq : ∀ j,
        innerProd (evalLinMap (st.c (idx j)) (e' (φ j) r))
          (evalLinMap (st.c (idx j)) (e' (φ j) r)) =
        ∑ l : Fin (st.m + 1),
          ((σ' (φ j) l)⁻¹ *
            ∑ i : Fin M, e' (φ j) r i * (σ' (φ j) l * innerProd (st.c (idx j) i) (v' (φ j) l))) ^ 2 := by
      intro j
      rw [innerProd_eq_projFrame_add_perp ((hcons_props (φ j)).1)]
      have hker_r : e' (φ j) r ∈ LinearMap.ker (projOp (st.c (idx j)) (v' (φ j))) :=
        (he'_span (φ j) (e' (φ j) r)).mpr ⟨fun t => if t = r then 1 else 0, by simp⟩
      have hperp0 : evalLinMap (st.c (idx j)) (e' (φ j) r) -
          projFrame (v' (φ j)) (evalLinMap (st.c (idx j)) (e' (φ j) r)) = 0 := hker_r
      rw [hperp0, innerProd_zero_left, add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hdot : innerProd (evalLinMap (st.c (idx j)) (e' (φ j) r)) (v' (φ j) l) =
          (σ' (φ j) l)⁻¹ *
            ∑ i : Fin M, e' (φ j) r i * (σ' (φ j) l * innerProd (st.c (idx j) i) (v' (φ j) l)) := by
        change innerProd (∑ i : Fin M, e' (φ j) r i • st.c (idx j) i) (v' (φ j) l) = _
        rw [innerProd_sum_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [innerProd_smul_left]
        field_simp [ne_of_gt (hσ'_pos j l)]
      rw [hdot, sq]
    have hnorm_lim2 : Tendsto
        (fun j => innerProd (evalLinMap (st.c (idx j)) (e' (φ j) r))
          (evalLinMap (st.c (idx j)) (e' (φ j) r)))
        atTop (nhds 0) := by
      simp_rw [hnorm_eq]
      have h0 : (0 : ℝ) = ∑ l : Fin (st.m + 1), (0 * innerProd (e0' r) (z' l)) ^ 2 := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun l _ => ?_
      have hinner : Tendsto
          (fun j => ∑ i : Fin M, e' (φ j) r i * (σ' (φ j) l * innerProd (st.c (idx j) i) (v' (φ j) l)))
          atTop (nhds (innerProd (e0' r) (z' l))) :=
        tendsto_finsetSum _ fun i _ => (hφ_lim (r, i)).mul (hz'_lim l i)
      exact ((hσ'_inv_zero l).mul hinner).pow 2
    exact innerProd_self_eq_zero.mp (tendsto_nhds_unique hnorm_lim1 hnorm_lim2)
  -- Assemble the boosted `BoostState`.
  let st' : BoostState u D L I :=
    { t := fun j => st.t (idx j)
      ht_pos := fun j => st.ht_pos (idx j)
      c := fun j => st.c (idx j)
      hc_unit := fun j => st.hc_unit (idx j)
      hc_lim := fun i a => (st.hc_lim i a).comp hidx_top
      hX_lim := fun i h hih => (st.hX_lim i h hih).comp hidx_top
      m := st.m + 1
      v := fun j => v' (φ j)
      hv_ortho := fun j => (hcons_props (φ j)).1
      σ := fun j => σ' (φ j)
      hσ_pos := hσ'_pos
      z := z'
      hz_lim := hz'_lim
      hz_pos := hz'_pos
      d := st.d + 1
      e := fun j => e' (φ j)
      e0 := e0'
      he_ortho := fun j => he'_ortho (φ j)
      he_span := fun j => he'_span (φ j)
      he_lim := fun r i => hφ_lim (r, i)
      he0_ker := he0'_ker }
  -- Step 4d: Verify `st.U0 ≤ st'.U0` by passing `w_j = projFrame (e' (φ j)) w_j` to the limit.
  have hU0_le : st.U0 ≤ st'.U0 := by
    intro α hα
    obtain ⟨γ, hγ⟩ := hα
    let w0 := coordMap D α
    let wj : ℕ → (Fin M → ℝ) := fun j => ∑ r : Fin st.d, γ r • st.e (idx j) r
    have hwj_lim : ∀ i, Tendsto (fun j => wj j i) atTop (nhds (w0 i)) := by
      intro i
      have h1 : ∀ j, wj j i = ∑ r : Fin st.d, γ r * st.e (idx j) r i := fun j => by
        simp only [wj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : w0 i = ∑ r : Fin st.d, γ r * st.e0 r i := by
        change (coordMap D α) i = _
        rw [hγ]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [h1, h0]
      exact tendsto_finsetSum _ fun r _ => tendsto_const_nhds.mul ((st.he_lim r i).comp hidx_top)
    have hwj_proj : ∀ j, wj j = projFrame (e' (φ j)) (wj j) := fun j => by
      have hwj_ker : wj j ∈ LinearMap.ker (projOp (st.c (idx j)) (st.v (idx j))) :=
        (st.he_span (idx j) (wj j)).mpr ⟨γ, rfl⟩
      have hwj_ker' : wj j ∈ LinearMap.ker (projOp (st.c (idx j)) (v' (φ j))) :=
        (hcons_props (φ j)).2.1 hwj_ker
      obtain ⟨β, hβ⟩ := (he'_span (φ j) (wj j)).mp hwj_ker'
      rw [hβ, projFrame_eq_self_of_span (he'_ortho (φ j))]
    have hw0_eq : w0 = projFrame e0' w0 := by
      funext i
      have hlim_proj : Tendsto (fun j => projFrame (e' (φ j)) (wj j) i) atTop
          (nhds (projFrame e0' w0 i)) := by
        have heq_j : ∀ j, projFrame (e' (φ j)) (wj j) i =
            ∑ r : Fin (st.d + 1), innerProd (wj j) (e' (φ j) r) * e' (φ j) r i := fun j => by
          simp only [projFrame, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have heq_0 : projFrame e0' w0 i =
            ∑ r : Fin (st.d + 1), innerProd w0 (e0' r) * e0' r i := by
          simp only [projFrame, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [heq_j, heq_0]
        exact tendsto_finsetSum _ fun r _ =>
          (tendsto_innerProd hwj_lim (fun k => hφ_lim (r, k))).mul (hφ_lim (r, i))
      have hlim_lhs : Tendsto (fun j => projFrame (e' (φ j)) (wj j) i) atTop (nhds (w0 i)) := by
        simp_rw [← hwj_proj]
        exact hwj_lim i
      exact tendsto_nhds_unique hlim_lhs hlim_proj
    exact ⟨fun r => innerProd w0 (e0' r), hw0_eq⟩
  exact ⟨st', rfl, hU0_le⟩

/-! ## Section 6: Inner boost loop, outer vertex peeling induction, and main converse -/

/-- Inner termination loop on `D.s - st.d`: repeatedly boost Case B until `st'.U_I` enters Case A,
while keeping `finrank U_I` non-decreasing. -/
theorem boost_to_caseA :
    ∀ gap : ℕ, ∀ (st : BoostState u D L I),
      D.s - st.d ≤ gap → 2 ≤ Module.finrank ℝ st.U_I →
      ∃ st' : BoostState u D L I,
        Module.finrank ℝ st.U_I ≤ Module.finrank ℝ st'.U_I ∧
        (∃ lam ∈ st'.U_I, (∀ a ∈ I, 0 ≤ lam a) ∧ (∃ a ∈ I, 0 < lam a)) := by
  intro gap
  induction gap with
  | zero =>
    intro st hgap hdim
    -- Here `st.d = D.s`, so `st.U0 = ⊤`; any coordinate vector `std a0` (`a0 ∈ I`) witnesses Case A.
    have hd_eq : st.d = D.s := by have := st.d_le_s; omega
    have hU0_top : st.U0 = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [st.finrank_U0, hd_eq, Module.finrank_fin_fun])
    have hI_ne : I.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hbot : st.U_I = ⊥ := by
        rw [eq_bot_iff]
        intro α hα
        rw [Submodule.mem_bot]
        funext a
        exact hα.2 a (by simp [h])
      have := Submodule.finrank_eq_zero.mpr hbot
      omega
    obtain ⟨a0, ha0⟩ := hI_ne
    let std0 : Fin D.s → ℝ := fun a => if a = a0 then 1 else 0
    have hmem : std0 ∈ st.U_I := ⟨by rw [hU0_top]; trivial, fun a ha => by
      have hne : a ≠ a0 := fun heq => ha (heq ▸ ha0)
      simp [std0, hne]⟩
    exact ⟨st, le_refl _, std0, hmem, fun a _ => by by_cases h : a = a0 <;> simp [std0, h],
      a0, ha0, by simp [std0]⟩
  | succ gap ih =>
    intro st hgap hdim
    by_cases hcaseA : ∃ lam ∈ st.U_I, (∀ a ∈ I, 0 ≤ lam a) ∧ (∃ a ∈ I, 0 < lam a)
    · exact ⟨st, le_refl _, hcaseA⟩
    · have hcaseB : ∀ α ∈ st.U_I, (∀ a ∈ I, 0 ≤ α a) → α = 0 := by
        intro α hα hnn
        funext a
        by_cases haI : a ∈ I
        · by_contra hnz
          have hpos : 0 < α a := lt_of_le_of_ne (hnn a haI) (Ne.symm hnz)
          exact hcaseA ⟨α, hα, hnn, a, haI, hpos⟩
        · exact hα.2 a haI
      have hI_ne : I.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hbot : st.U_I = ⊥ := by
          rw [eq_bot_iff]
          intro α hα
          rw [Submodule.mem_bot]
          funext a
          exact hα.2 a (by simp [h])
        have := Submodule.finrank_eq_zero.mpr hbot
        omega
      obtain ⟨st1, hd1, hU0_le⟩ := st.caseB_dimension_boost hI_ne hcaseB
      have hUI_le : st.U_I ≤ st1.U_I := fun α ⟨h0, hoff⟩ => ⟨hU0_le h0, hoff⟩
      have hdim_le : Module.finrank ℝ st.U_I ≤ Module.finrank ℝ st1.U_I :=
        Submodule.finrank_mono hUI_le
      have hgap1 : D.s - st1.d ≤ gap := by have := st1.d_le_s; omega
      obtain ⟨st', hdim', hA'⟩ := ih st1 hgap1 (le_trans hdim hdim_le)
      exact ⟨st', le_trans hdim_le hdim', hA'⟩

/-- Outer vertex-peeling induction on `r_rem ≥ 1`:
any `BoostState` with `r_rem ≤ finrank U_I` forces
`r_rem * (r_rem - 1) ≤ ∑ a ∈ I, ∑ b ∈ I.erase a, exp (H_δ a b)`. -/
theorem peeling_energy_bound
    (hL_nn : ∀ i h, i ≠ h → 0 ≤ L i h)
    (hL_symm : ∀ i h, i ≠ h → L i h = L h i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ r_rem : ℕ, ∀ (I : Finset (Fin D.s)) (st : BoostState u D L I),
      1 ≤ r_rem → r_rem ≤ Module.finrank ℝ st.U_I →
      (r_rem : ℝ) * ((r_rem : ℝ) - 1) ≤
        ∑ a ∈ I, ∑ b ∈ I.erase a, Real.exp (perturbedLogMatrix D L δ a b) := by
  intro r_rem
  induction r_rem with
  | zero => intro _ _ h1; omega
  | succ r_prev ih =>
    intro I st _ hdim
    by_cases hr0 : r_prev = 0
    · subst hr0
      have hzero : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) = 0 := by norm_num
      rw [hzero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
    · have hr1 : 1 ≤ r_prev := by omega
      have hdim2 : 2 ≤ Module.finrank ℝ st.U_I := by omega
      -- Step A: Boost to Case A.
      obtain ⟨st1, hdim1_le, hcaseA⟩ := boost_to_caseA (D.s - st.d) st (le_refl _) hdim2
      have hdim1 : r_prev + 1 ≤ Module.finrank ℝ st1.U_I := le_trans hdim hdim1_le
      -- Step B: Apply `caseA_vertex_peeling` with `hstar` from Step 3.
      have hstar : ∀ α ∈ st1.U_I, (∃ a ∈ I, 0 < α a) → (∃ b ∈ I, α b < 0) →
          0 ≤ ∑ a ∈ I, ∑ b ∈ I,
            max 0 (α a) * max 0 (-α b) * perturbedLogMatrix D L δ a b :=
        fun α hα hpos hneg => st1.sign_consistent_implies_star hL_nn hδ hα hpos hneg
      obtain ⟨a_star, ha_star_I, ⟨lam_act, hlam_act_mem, hlam_act_nz⟩, hrow_ge⟩ :=
        caseA_vertex_peeling st1.U_I (fun _ hα => hα.2) (by omega)
          (perturbedLogMatrix D L δ) hstar hcaseA
      -- Step C: Restrict to `I' = I.erase a_star` and compute `finrank U_{I'} = finrank U_I - 1`.
      let I' : Finset (Fin D.s) := I.erase a_star
      let st' : BoostState u D L I' := st1.restrictSubset (Finset.erase_subset a_star I)
      let ev : st1.U_I →ₗ[ℝ] ℝ :=
        { toFun := fun α => α.1 a_star
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hev_surj : Function.Surjective ev := by
        intro c
        refine ⟨⟨(c / lam_act a_star) • lam_act, st1.U_I.smul_mem _ hlam_act_mem⟩, ?_⟩
        change (c / lam_act a_star) * lam_act a_star = c
        field_simp [hlam_act_nz]
      have hrange_ev : Module.finrank ℝ (LinearMap.range ev) = 1 := by
        rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_self]
      let equivKer : LinearMap.ker ev ≃ₗ[ℝ] st'.U_I :=
        { toFun := fun ⟨⟨α, hα⟩, hα0⟩ => ⟨α, hα.1, fun a ha => by
            by_cases ha_eq : a = a_star
            · subst ha_eq; exact hα0
            · exact hα.2 a fun haI => ha (Finset.mem_erase.mpr ⟨ha_eq, haI⟩)⟩
          invFun := fun ⟨α, hα0, hαoff⟩ => ⟨⟨α, hα0, fun a haI =>
            hαoff a fun hmem => haI (Finset.mem_of_mem_erase hmem)⟩,
            hαoff a_star (Finset.notMem_erase a_star I)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hdim_I' : r_prev ≤ Module.finrank ℝ st'.U_I := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ev
        rw [hrange_ev, equivKer.finrank_eq] at hrn
        omega
      -- Step D: Apply IH on `I'` and split the symmetric off-diagonal sum on `I`.
      have hih := ih I' st' hr1 hdim_I'
      have hsymm : ∀ a b : Fin D.s, a ≠ b →
          Real.exp (perturbedLogMatrix D L δ a b) = Real.exp (perturbedLogMatrix D L δ b a) := by
        intro a b hab
        have hM_eq : compEnergy D L a b = compEnergy D L b a := by
          unfold compEnergy
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ h := fun heq =>
            Finset.disjoint_left.mp (D.disjoint a b hab) hi (heq ▸ hh)
          exact hL_symm i h hne
        simp only [perturbedLogMatrix, hM_eq]
      have hsplit :
          ∑ a ∈ I, ∑ b ∈ I.erase a, Real.exp (perturbedLogMatrix D L δ a b) =
          2 * (∑ b ∈ I.erase a_star, Real.exp (perturbedLogMatrix D L δ a_star b)) +
          ∑ a ∈ I', ∑ b ∈ I'.erase a, Real.exp (perturbedLogMatrix D L δ a b) := by
        rw [← Finset.add_sum_erase I _ ha_star_I]
        have h2 : ∑ a ∈ I', ∑ b ∈ I.erase a, Real.exp (perturbedLogMatrix D L δ a b) =
            (∑ a ∈ I', Real.exp (perturbedLogMatrix D L δ a a_star)) +
            ∑ a ∈ I', ∑ b ∈ I'.erase a, Real.exp (perturbedLogMatrix D L δ a b) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hmem_a : a_star ∈ I.erase a :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1.symm, ha_star_I⟩
          rw [← Finset.add_sum_erase (I.erase a) _ hmem_a]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext b
          simp only [I', Finset.mem_erase]
          tauto
        have h3 : ∑ a ∈ I', Real.exp (perturbedLogMatrix D L δ a a_star) =
            ∑ b ∈ I.erase a_star, Real.exp (perturbedLogMatrix D L δ a_star b) := by
          refine Finset.sum_congr rfl fun a ha => hsymm a a_star (Finset.mem_erase.mp ha).1
        linarith
      have hrow_r : (r_prev : ℝ) ≤
          ∑ b ∈ I.erase a_star, Real.exp (perturbedLogMatrix D L δ a_star b) := by
        have hcast : ((r_prev + 1 : ℕ) : ℝ) ≤ (Module.finrank ℝ st1.U_I : ℝ) := by
          exact_mod_cast hdim1
        push_cast at hcast
        linarith
      have halg : ((r_prev + 1 : ℕ) : ℝ) * (((r_prev + 1 : ℕ) : ℝ) - 1) =
          2 * (r_prev : ℝ) + (r_prev : ℝ) * ((r_prev : ℝ) - 1) := by
        push_cast; ring
      rw [hsplit, halg]
      linarith

end BoostState

/-! ## Section 7: Initialization and Asymptotic Converse Theorem -/

/-- Given a convergent sequence of codebooks `(t_j, c_j)` with `t_j → +∞`, `c_j → u`, and
`exp (t_j ⟨c_j i, c_j h⟩) → L i h` (`i ≠ h`), the limiting off-diagonal energy is at least
`4 * k * (k - 1)` whenever `M = n + k` and `2 ≤ k ≤ n`. -/
theorem limiting_energy_ge {n k : ℕ} (hk2 : 2 ≤ k)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    {c : ℕ → Fin (n + k) → (Fin n → ℝ)}
    (hc_unit : ∀ j i, innerProd (c j i) (c j i) = 1)
    {u : Fin (n + k) → (Fin n → ℝ)}
    (hc_lim : ∀ i a, Tendsto (fun j => c j i a) atTop (nhds (u i a)))
    {L : Fin (n + k) → Fin (n + k) → ℝ}
    (hX_lim : ∀ i h, i ≠ h →
      Tendsto (fun j => Real.exp (t j * innerProd (c j i) (c j h))) atTop (nhds (L i h))) :
    4 * (k : ℝ) * ((k : ℝ) - 1) ≤
      ∑ i : Fin (n + k), ∑ h ∈ Finset.univ.erase i, L i h := by
  classical
  -- Step 1: Verify `u` is a unit family with nonpositive off-diagonal inner products, and `L ≥ 0` is symmetric.
  have hu_unit : ∀ i, innerProd (u i) (u i) = 1 := fun i => by
    have h1 := tendsto_innerProd (hc_lim i) (hc_lim i)
    have h2 : Tendsto (fun j => innerProd (c j i) (c j i)) atTop (nhds 1) := by
      simp_rw [hc_unit]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hL_nn : ∀ i h, i ≠ h → 0 ≤ L i h := fun i h hih =>
    ge_of_tendsto (hX_lim i h hih) (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
  have hL_symm : ∀ i h, i ≠ h → L i h = L h i := fun i h hih => by
    have h1 := hX_lim i h hih
    have h2 : Tendsto (fun j => Real.exp (t j * innerProd (c j i) (c j h))) atTop (nhds (L h i)) := by
      simpa only [innerProd_comm (c _ i) (c _ h)] using hX_lim h i hih.symm
    exact tendsto_nhds_unique h1 h2
  have hu_le : ∀ i h, i ≠ h → innerProd (u i) (u h) ≤ 0 := by
    intro i h hih
    by_contra hgt
    push Not at hgt
    have hdot_lim := tendsto_innerProd (hc_lim i) (hc_lim h)
    have hprod_top : Tendsto (fun j => t j * innerProd (c j i) (c j h)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      have hhalf : ∀ᶠ j in atTop, innerProd (u i) (u h) / 2 < innerProd (c j i) (c j h) :=
        hdot_lim.eventually (Ioi_mem_nhds (by linarith))
      have ht_big : ∀ᶠ j in atTop, max 0 (2 * b / innerProd (u i) (u h)) ≤ t j :=
        ht_top.eventually (Filter.eventually_ge_atTop _)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hhalf.and ht_big)
      refine ⟨N, fun j hj => ?_⟩
      obtain ⟨hd, ht⟩ := hN j hj
      have ht0 : 0 ≤ t j := le_trans (le_max_left _ _) ht
      have ht1 : 2 * b / innerProd (u i) (u h) ≤ t j := le_trans (le_max_right _ _) ht
      have hmul : 2 * b ≤ t j * innerProd (u i) (u h) := (div_le_iff₀ hgt).mp ht1
      nlinarith
    have hexp_top : Tendsto (fun j => Real.exp (t j * innerProd (c j i) (c j h))) atTop atTop :=
      Real.tendsto_exp_atTop.comp hprod_top
    have hlt_ev : ∀ᶠ j in atTop,
        Real.exp (t j * innerProd (c j i) (c j h)) < L i h + 1 :=
      (hX_lim i h hih).eventually (Iio_mem_nhds (by linarith))
    have hge_ev : ∀ᶠ j in atTop,
        L i h + 1 ≤ Real.exp (t j * innerProd (c j i) (c j h)) :=
      hexp_top.eventually (Filter.eventually_ge_atTop _)
    obtain ⟨j, hj1, hj2⟩ := (hlt_ev.and hge_ev).exists
    linarith
  -- Step 2: Construct the balanced-component decomposition `D` (`D.s ≥ k`).
  let D : BalancedDecomposition u := buildBalancedDecomposition hu_unit hu_le
  -- Shift `t` so `0 < t (j + J0)` for all `j`.
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp (ht_top.eventually (Filter.eventually_gt_atTop (0 : ℝ)))
  let t1 : ℕ → ℝ := fun j => t (j + J0)
  let c1 : ℕ → Fin (n + k) → (Fin n → ℝ) := fun j => c (j + J0)
  have hshift_top : Tendsto (fun j => j + J0) atTop atTop := tendsto_add_atTop_nat J0
  -- Extract a constant-kernel-dimension subsequence via pigeonhole on `Fin (n + k + 1)`.
  let dimFn : ℕ → Fin (n + k + 1) := fun j =>
    ⟨Module.finrank ℝ (LinearMap.ker (projOp (c1 j) (Fin.elim0 : Fin 0 → (Fin n → ℝ)))), by
      have h := Submodule.finrank_le (LinearMap.ker (projOp (c1 j) (Fin.elim0 : Fin 0 → (Fin n → ℝ))))
      rw [Module.finrank_fin_fun] at h; omega⟩
  obtain ⟨d_fin, φ1, hφ1_mono, hφ1_eq⟩ := exists_subseq_const_fin dimFn
  let d0 : ℕ := d_fin.1
  have hk_le_d0 : k ≤ d0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (projOp (c1 (φ1 0)) (Fin.elim0 : Fin 0 → (Fin n → ℝ)))
    rw [Module.finrank_fin_fun] at hrn
    have hrg : Module.finrank ℝ (LinearMap.range
        (projOp (c1 (φ1 0)) (Fin.elim0 : Fin 0 → (Fin n → ℝ)))) ≤ n := by
      simpa only [Module.finrank_fin_fun] using
        Submodule.finrank_le (LinearMap.range (projOp (c1 (φ1 0)) (Fin.elim0 : Fin 0 → (Fin n → ℝ))))
    have hdim0 : Module.finrank ℝ (LinearMap.ker
        (projOp (c1 (φ1 0)) (Fin.elim0 : Fin 0 → (Fin n → ℝ)))) = d0 :=
      congrArg Fin.val (hφ1_eq 0)
    omega
  -- Extract orthonormal frames `e_init j : Fin d0 → (Fin (n + k) → ℝ)` of `ker (projOp (c1 (φ1 j)) Fin.elim0)`.
  have hex_e : ∀ j : ℕ, ∃ ej : Fin d0 → (Fin (n + k) → ℝ),
      (∀ r₁ r₂, innerProd (ej r₁) (ej r₂) = if r₁ = r₂ then 1 else 0) ∧
      (∀ w, w ∈ LinearMap.ker (projOp (c1 (φ1 j)) (Fin.elim0 : Fin 0 → (Fin n → ℝ))) ↔
        ∃ γ : Fin d0 → ℝ, w = ∑ r, γ r • ej r) := by
    intro j
    obtain ⟨f, hf_ortho, hf_span⟩ := exists_orthonormal_frame
      (LinearMap.ker (projOp (c1 (φ1 j)) (Fin.elim0 : Fin 0 → (Fin n → ℝ))))
    have hdimj : Module.finrank ℝ
        (LinearMap.ker (projOp (c1 (φ1 j)) (Fin.elim0 : Fin 0 → (Fin n → ℝ)))) = d0 :=
      congrArg Fin.val (hφ1_eq j)
    let eqv : Fin d0 ≃ Fin (Module.finrank ℝ
        (LinearMap.ker (projOp (c1 (φ1 j)) (Fin.elim0 : Fin 0 → (Fin n → ℝ))))) :=
      finCongr hdimj.symm
    refine ⟨fun r => f (eqv r), fun r₁ r₂ => ?_, fun w => ?_⟩
    · rw [hf_ortho]
      by_cases h : r₁ = r₂
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (fun he => h (eqv.injective he))]
    · rw [hf_span w]
      constructor
      · rintro ⟨γ, rfl⟩
        exact ⟨fun r => γ (eqv r), (Equiv.sum_comp eqv (fun t => γ t • f t)).symm⟩
      · rintro ⟨γ, rfl⟩
        refine ⟨fun t => γ (eqv.symm t), ?_⟩
        rw [← Equiv.sum_comp eqv (fun t => γ (eqv.symm t) • f t)]
        exact Finset.sum_congr rfl fun r _ => by simp
  choose e_init he_init_ortho he_init_span using hex_e
  -- Pass to a convergent subsequence `φ2` for `e_init` on the unit box `[-1, 1]^{d0 × (n + k)}`.
  have he_init_box : ∀ j : ℕ, ∀ p : Fin d0 × Fin (n + k),
      e_init j p.1 p.2 ∈ Set.Icc (-1 : ℝ) 1 := fun j ⟨r, i⟩ =>
    abs_le.mp (abs_coord_le_one_of_unit (by rw [he_init_ortho j r r, ite_eq_left rfl]) i)
  obtain ⟨e0_pair, φ2, _, hφ2_mono, hφ2_lim⟩ :=
    exists_subseq_box (fun _ : Fin d0 × Fin (n + k) => (-1 : ℝ)) (fun _ => (1 : ℝ))
      (fun j p => e_init j p.1 p.2) he_init_box
  let e0_init : Fin d0 → (Fin (n + k) → ℝ) := fun r i => e0_pair (r, i)
  let idx : ℕ → ℕ := fun j => φ1 (φ2 j) + J0
  have hidx_top : Tendsto idx atTop atTop :=
    hshift_top.comp (hφ1_mono.tendsto_atTop.comp hφ2_mono.tendsto_atTop)
  -- Verify `evalLinMap u (e0_init r) = 0`.
  have he0_init_ker : ∀ r : Fin d0, evalLinMap u (e0_init r) = 0 := by
    intro r
    funext a
    have hlim1 : Tendsto (fun j => evalLinMap (c (idx j)) (e_init (φ2 j) r) a) atTop
        (nhds (evalLinMap u (e0_init r) a)) :=
      tendsto_evalLinMap (fun i b => (hc_lim i b).comp hidx_top) (fun i => hφ2_lim (r, i)) a
    have hzero : ∀ j, evalLinMap (c (idx j)) (e_init (φ2 j) r) a = 0 := fun j => by
      have hker : e_init (φ2 j) r ∈
          LinearMap.ker (projOp (c (idx j)) (Fin.elim0 : Fin 0 → (Fin n → ℝ))) :=
        (he_init_span (φ2 j) _).mpr ⟨fun t => if t = r then 1 else 0, by simp⟩
      have hproj0 : projPerp (Fin.elim0 : Fin 0 → (Fin n → ℝ))
          (evalLinMap (c (idx j)) (e_init (φ2 j) r)) = 0 := hker
      have heq0 : evalLinMap (c (idx j)) (e_init (φ2 j) r) = 0 := by
        simpa only [projPerp, projFrame, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using hproj0
      rw [heq0]; rfl
    have hlim2 : Tendsto (fun j => evalLinMap (c (idx j)) (e_init (φ2 j) r) a) atTop (nhds 0) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  -- Build the initial `BoostState` on `I = Finset.univ`.
  let st0 : BoostState u D L Finset.univ :=
    { t := fun j => t (idx j)
      ht_pos := fun j => hJ0 (idx j) (Nat.le_add_left J0 _)
      c := fun j => c (idx j)
      hc_unit := fun j => hc_unit (idx j)
      hc_lim := fun i a => (hc_lim i a).comp hidx_top
      hX_lim := fun i h hih => (hX_lim i h hih).comp hidx_top
      m := 0
      v := fun _ => Fin.elim0
      hv_ortho := fun _ l => l.elim0
      σ := fun _ => Fin.elim0
      hσ_pos := fun _ l => l.elim0
      z := Fin.elim0
      hz_lim := fun l => l.elim0
      hz_pos := fun l => l.elim0
      d := d0
      e := fun j => e_init (φ2 j)
      e0 := e0_init
      he_ortho := fun j => he_init_ortho (φ2 j)
      he_span := fun j => he_init_span (φ2 j)
      he_lim := fun r i => hφ2_lim (r, i)
      he0_ker := he0_init_ker }
  have hU_univ_eq : st0.U_I = st0.U0 := by
    ext α
    simp [BoostState.U_I]
  have hdim_init : k ≤ Module.finrank ℝ st0.U_I := by
    rw [hU_univ_eq, st0.finrank_U0]
    exact hk_le_d0
  -- For every `δ > 0`, `peeling_energy_bound` yields `4 k (k - 1) ≤ ∑_{a ≠ b} M_{ab} + δ * s^2`.
  have hM_bound : ∀ δ : ℝ, 0 < δ →
      4 * (k : ℝ) * ((k : ℝ) - 1) ≤
        (∑ a : Fin D.s, ∑ b ∈ Finset.univ.erase a, BoostState.compEnergy D L a b) +
        δ * ((D.s : ℝ) * (D.s : ℝ)) := by
    intro δ hδ
    have hpeel := BoostState.peeling_energy_bound hL_nn hL_symm hδ k Finset.univ st0
      (by omega) hdim_init
    have hexp_eq : ∀ a : Fin D.s, ∀ b ∈ Finset.univ.erase a,
        Real.exp (BoostState.perturbedLogMatrix D L δ a b) =
        (BoostState.compEnergy D L a b + δ) / 4 := by
      intro a b hb
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hM_nn : 0 ≤ BoostState.compEnergy D L a b :=
        Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun h hh =>
          hL_nn i h fun heq => Finset.disjoint_left.mp (D.disjoint a b hab) hi (heq ▸ hh)
      exact Real.exp_log (by linarith)
    have hsum_eq :
        ∑ a : Fin D.s, ∑ b ∈ Finset.univ.erase a,
          Real.exp (BoostState.perturbedLogMatrix D L δ a b) =
        ((∑ a : Fin D.s, ∑ b ∈ Finset.univ.erase a, BoostState.compEnergy D L a b) +
          ∑ a : Fin D.s, ∑ _b ∈ Finset.univ.erase a, δ) / 4 := by
      have h1 : ∀ a : Fin D.s,
          ∑ b ∈ Finset.univ.erase a, Real.exp (BoostState.perturbedLogMatrix D L δ a b) =
          ((∑ b ∈ Finset.univ.erase a, BoostState.compEnergy D L a b) +
            ∑ _b ∈ Finset.univ.erase a, δ) / 4 := by
        intro a
        rw [Finset.sum_congr rfl (hexp_eq a)]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun a _ => h1 a]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    rw [hsum_eq] at hpeel
    have hδ_sum : ∑ a : Fin D.s, ∑ _b ∈ Finset.univ.erase a, δ ≤ δ * ((D.s : ℝ) * (D.s : ℝ)) := by
      have hinner : ∀ a : Fin D.s, ∑ _b ∈ Finset.univ.erase a, δ ≤ (D.s : ℝ) * δ := fun a => by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.erase a).card ≤ D.s := by
          calc (Finset.univ.erase a).card ≤ (Finset.univ : Finset (Fin D.s)).card :=
                Finset.card_le_card (Finset.erase_subset _ _)
            _ = D.s := Fintype.card_fin D.s
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hδ)
      calc ∑ a : Fin D.s, ∑ _b ∈ Finset.univ.erase a, δ
          ≤ ∑ _a : Fin D.s, (D.s : ℝ) * δ := Finset.sum_le_sum fun a _ => hinner a
        _ = (D.s : ℝ) * ((D.s : ℝ) * δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = δ * ((D.s : ℝ) * (D.s : ℝ)) := by ring
    linarith
  -- Remove `δ` by letting `δ → 0+` (contradiction with explicit `δ`).
  have hM_ge : 4 * (k : ℝ) * ((k : ℝ) - 1) ≤
      ∑ a : Fin D.s, ∑ b ∈ Finset.univ.erase a, BoostState.compEnergy D L a b := by
    by_contra hlt
    push Not at hlt
    let S := ∑ a : Fin D.s, ∑ b ∈ Finset.univ.erase a, BoostState.compEnergy D L a b
    let denom : ℝ := (D.s : ℝ) * (D.s : ℝ) + 1
    have hdenom_pos : 0 < denom := by positivity
    let δ : ℝ := (4 * (k : ℝ) * ((k : ℝ) - 1) - S) / (2 * denom)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
    have hb := hM_bound δ hδ_pos
    have hmul : δ * ((D.s : ℝ) * (D.s : ℝ)) < 4 * (k : ℝ) * ((k : ℝ) - 1) - S := by
      have h1 : δ * denom = (4 * (k : ℝ) * ((k : ℝ) - 1) - S) / 2 := by
        simp only [δ]; field_simp [ne_of_gt hdenom_pos]
      have h2 : δ * ((D.s : ℝ) * (D.s : ℝ)) < δ * denom :=
        mul_lt_mul_of_pos_left (by simp only [denom]; linarith) hδ_pos
      linarith
    linarith
  -- Compare `∑_{a ≠ b} M_{ab} ≤ ∑_{i ≠ h} L_{ih}` using pairwise disjointness of `D.V a`.
  have hM_le_L :
      ∑ a : Fin D.s, ∑ b ∈ Finset.univ.erase a, BoostState.compEnergy D L a b ≤
      ∑ i : Fin (n + k), ∑ h ∈ Finset.univ.erase i, L i h := by
    have hdisj : ((Finset.univ : Finset (Fin D.s)) : Set (Fin D.s)).PairwiseDisjoint D.V :=
      fun a _ b _ hab => D.disjoint a b hab
    have hbiU_sub : (Finset.univ.biUnion D.V) ⊆ Finset.univ := Finset.subset_univ _
    calc ∑ a : Fin D.s, ∑ b ∈ Finset.univ.erase a, ∑ i ∈ D.V a, ∑ h ∈ D.V b, L i h
        = ∑ a : Fin D.s, ∑ i ∈ D.V a, ∑ b ∈ Finset.univ.erase a, ∑ h ∈ D.V b, L i h :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ ≤ ∑ a : Fin D.s, ∑ i ∈ D.V a, ∑ h ∈ Finset.univ.erase i, L i h := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i hi => ?_
            have hdisj_a : ((Finset.univ.erase a : Finset (Fin D.s)) : Set (Fin D.s)).PairwiseDisjoint D.V :=
              fun b₁ _ b₂ _ hb => D.disjoint b₁ b₂ hb
            rw [← Finset.sum_biUnion hdisj_a]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun h hh _ => hL_nn i h (Finset.mem_erase.mp hh).1.symm)
            intro h hh
            obtain ⟨b, hb_er, hh_Vb⟩ := Finset.mem_biUnion.mp hh
            have hab : a ≠ b := (Finset.mem_erase.mp hb_er).1.symm
            exact Finset.mem_erase.mpr
              ⟨fun heq => Finset.disjoint_left.mp (D.disjoint a b hab) hi (heq ▸ hh_Vb), Finset.mem_univ h⟩
      _ = ∑ i ∈ Finset.univ.biUnion D.V, ∑ h ∈ Finset.univ.erase i, L i h :=
            (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ i : Fin (n + k), ∑ h ∈ Finset.univ.erase i, L i h :=
            Finset.sum_le_sum_of_subset_of_nonneg hbiU_sub
              (fun i _ _ => Finset.sum_nonneg fun h hh => hL_nn i h (Finset.mem_erase.mp hh).1.symm)
  exact le_trans hM_ge hM_le_L

/-- **Main Asymptotic Converse for the Orthoplex-Bound Range (`2 ≤ k ≤ n`)**:
For every `ε > 0`, eventually as `t → +∞`,
`4 * k * (k - 1) - ε ≤ minSoftPackingEnergy (n + k) n t`. -/
theorem eventually_le_minSoftPackingEnergy {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      4 * (k : ℝ) * ((k : ℝ) - 1) - ε ≤ minSoftPackingEnergy (n + k) n t := by
  classical
  intro ε hε
  by_contra hnot
  -- Negating `∀ᶠ t in atTop, P t` yields arbitrarily large `t_j ≥ j + 1` violating the bound.
  rw [Filter.eventually_atTop] at hnot
  push Not at hnot
  have hex : ∀ j : ℕ, ∃ t_j : ℝ, (j : ℝ) + 1 ≤ t_j ∧
      ∃ C_j : SphericalCode (n + k) n,
        softPackingEnergy t_j C_j < 4 * (k : ℝ) * ((k : ℝ) - 1) - ε / 2 := by
    intro j
    obtain ⟨t_j, ht_j, hlt⟩ := hnot ((j : ℝ) + 1)
    have hne : (Set.range (softPackingEnergy (M := n + k) (n := n) t_j)).Nonempty := by
      obtain ⟨C0⟩ := nonempty_sphericalCode (M := n + k) (n := n) (by omega)
      exact ⟨softPackingEnergy t_j C0, C0, rfl⟩
    have hinf_lt : minSoftPackingEnergy (n + k) n t_j < 4 * (k : ℝ) * ((k : ℝ) - 1) - ε / 2 := by
      linarith
    obtain ⟨_, ⟨C_j, rfl⟩, hCj_lt⟩ := exists_lt_of_csInf_lt hne hinf_lt
    exact ⟨t_j, ht_j, C_j, hCj_lt⟩
  choose t_seq ht_ge C_seq hC_lt using hex
  let B : ℝ := 4 * (k : ℝ) * ((k : ℝ) - 1) + 1
  have hB_pos : 0 < B := by
    have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  -- Pack `(c_j, X_j)` into one finite box `[-1, 1]^{(n+k) × n} × [0, B]^{(n+k) × (n+k)}`.
  let ι := (Fin (n + k) × Fin n) ⊕ (Fin (n + k) × Fin (n + k))
  let lo : ι → ℝ := Sum.elim (fun _ => -1) (fun _ => 0)
  let hi : ι → ℝ := Sum.elim (fun _ => 1) (fun _ => B)
  let x_seq : ℕ → (ι → ℝ) := fun j =>
    Sum.elim
      (fun p => (C_seq j).1 p.1 p.2)
      (fun p => if p.1 = p.2 then 0 else Real.exp (t_seq j * innerProd ((C_seq j).1 p.1) ((C_seq j).1 p.2)))
  have hx_box : ∀ j p, x_seq j p ∈ Set.Icc (lo p) (hi p) := by
    intro j p
    cases p with
    | inl q =>
      exact abs_le.mp (abs_coord_le_one_of_unit ((C_seq j).2 q.1) q.2)
    | inr q =>
      simp only [x_seq, lo, hi, Sum.elim_inr]
      by_cases hq : q.1 = q.2
      · rw [ite_eq_left hq]; exact ⟨le_refl 0, le_of_lt hB_pos⟩
      · rw [ite_eq_right hq]
        refine ⟨le_of_lt (Real.exp_pos _), ?_⟩
        have hterm_le :
            Real.exp (t_seq j * innerProd ((C_seq j).1 q.1) ((C_seq j).1 q.2)) ≤
            softPackingEnergy (t_seq j) (C_seq j) := by
          unfold softPackingEnergy
          have hq2 : q.2 ∈ Finset.univ.erase q.1 :=
            Finset.mem_erase.mpr ⟨Ne.symm hq, Finset.mem_univ _⟩
          have h1 := Finset.single_le_sum
            (f := fun h => Real.exp (t_seq j * innerProd ((C_seq j).1 q.1) ((C_seq j).1 h)))
            (fun _ _ => le_of_lt (Real.exp_pos _)) hq2
          have h2 := Finset.single_le_sum
            (f := fun i => ∑ h ∈ Finset.univ.erase i,
              Real.exp (t_seq j * innerProd ((C_seq j).1 i) ((C_seq j).1 h)))
            (fun _ _ => Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
            (Finset.mem_univ q.1)
          exact le_trans h1 h2
        linarith [hC_lt j]
  obtain ⟨y, φ, _, hφ_mono, hφ_lim⟩ := exists_subseq_box lo hi x_seq hx_box
  let u : Fin (n + k) → (Fin n → ℝ) := fun i a => y (Sum.inl (i, a))
  let L : Fin (n + k) → Fin (n + k) → ℝ := fun i h => y (Sum.inr (i, h))
  have ht_top : Tendsto (fun j => t_seq (φ j)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨N, fun j hj => ?_⟩
    have hφj : (N : ℝ) ≤ (φ j : ℝ) := by
      have h1 : j ≤ φ j := hφ_mono.id_le j
      exact_mod_cast le_trans hj h1
    linarith [ht_ge (φ j)]
  have hc_lim : ∀ i a, Tendsto (fun j => (C_seq (φ j)).1 i a) atTop (nhds (u i a)) :=
    fun i a => hφ_lim (Sum.inl (i, a))
  have hX_lim : ∀ i h, i ≠ h →
      Tendsto (fun j => Real.exp (t_seq (φ j) * innerProd ((C_seq (φ j)).1 i) ((C_seq (φ j)).1 h)))
        atTop (nhds (L i h)) := by
    intro i h hih
    simpa only [x_seq, Sum.elim_inr, ite_eq_right hih] using hφ_lim (Sum.inr (i, h))
  have hge := limiting_energy_ge hk2 ht_top (fun j => (C_seq (φ j)).2) hc_lim hX_lim
  have hE_lim : Tendsto (fun j => softPackingEnergy (t_seq (φ j)) (C_seq (φ j))) atTop
      (nhds (∑ i : Fin (n + k), ∑ h ∈ Finset.univ.erase i, L i h)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun h hh =>
      hX_lim i h (Finset.mem_erase.mp hh).1.symm
  have hle : ∑ i : Fin (n + k), ∑ h ∈ Finset.univ.erase i, L i h ≤
      4 * (k : ℝ) * ((k : ℝ) - 1) - ε / 2 :=
    le_of_tendsto hE_lim (Eventually.of_forall fun j => le_of_lt (hC_lt (φ j)))
  linarith

end SphericalSoftPacking
