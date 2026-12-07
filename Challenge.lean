module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic

/-!
# Exact Asymptotic Spherical Soft-Packing Energy in the Orthoplex-Bound Range

For integers `M, n ≥ 1`, a spherical codebook `C = (c₁, …, c_M) ∈ (S^{n-1})^M`, and a scale
parameter `t : ℝ`, define the zero-centered Gaussian soft-packing energy over all `M (M - 1)`
ordered off-diagonal pairs:
`softPackingEnergy t C = ∑_{i ≠ j} exp (t * ⟨c_i, c_j⟩)` and
`minSoftPackingEnergy M n t = sInf (Set.range (softPackingEnergy t))`.

This challenge states three headline theorems:

1. `tendsto_minSoftPackingEnergy_orthoplex`: for every `2 ≤ k ≤ n`,
   `lim_{t → +∞} minSoftPackingEnergy (n + k) n t = 4 * k * (k - 1)`.
2. `convex_kernel_gram_energy_lower_bound`: for every `r + 1 ≤ s`, every `x : Fin s → (Fin r → ℝ)`,
   and every convex, monotone, nonnegative `f : ℝ → ℝ`,
   `f 0 * (s - r) * (s - r - 1) ≤ ∑_{a ≠ b} f (⟨x a, x b⟩)`.
3. `subspace_crosscut_log_energy_lower_bound`: for every subspace `U ≤ (Fin s → ℝ)` and every
   symmetric matrix `H : Fin s → Fin s → ℝ` satisfying the sign-changing cross-cut inequality
   `0 ≤ ∑ a, ∑ b, max 0 (α a) * max 0 (-α b) * H a b` for all sign-changing `α ∈ U`,
   `dim(U) * (dim(U) - 1) ≤ ∑_{a ≠ b} exp (H a b)`.

**Attribution and scope**: Nikola Zlatanov (*Beyond Minimum Distance: The Optimal Leading
Coefficient in the High-SNR Error-Probability Expansion for AWGN Spherical Codes*,
`arXiv:2608.25805v1`, August 2026) proved in Theorem 2 that in the orthoplex-bound range
`M = n + k` (`2 ≤ k ≤ n`, where Rankin's 1955 orthoplex bound gives optimal packing correlation
`ρ*_{n+k, n} = 0`), the high-SNR AWGN error-probability leading coefficient `K*_{n+k, n}` equals
the `t → +∞` limit of `minSoftPackingEnergy (n + k) n t` (with `t = n γ / 4`), established the
endpoints `k = 2` (`8`) and `k = n` (`4 n (n - 1)`) and the multiscale upper bound `≤ 4 k (k - 1)`
(Proposition 5), and conjectured `K*_{n+k, n} = 4 k (k - 1)` for `n ≥ 4`, `3 ≤ k ≤ n - 1`
(Conjecture 1, Eq. 92). Xiaojian Zeng (`ArtificialZeng/AI-Has-Taste`, `BW2-B40-P04`, September
2026) gave an unformalized LaTeX proof of the single smallest intermediate case `(n, k) = (4, 3)`
(`K*_{7, 4} = 24`) via affine kernel projections and weighted AM–GM. The Lean proofs in this
repository establish the exact soft-packing energy limit `4 k (k - 1)` across the full range
`2 ≤ k ≤ n` (including the rank-deficient regime `3 ≤ k ≤ n - 2` beginning at `(n, k) = (5, 3)`)
together with the two standalone lower-bound theorems above; Zlatanov's AWGN error-probability
reduction (Theorem 2) and Rankin's orthoplex bound `ρ*_{n+k, n} = 0` are external context from
the literature and are not re-proved in Lean.
-/

set_option autoImplicit false

@[expose] public section

namespace SphericalSoftPacking

/-- Standard Euclidean inner product `⟨x, y⟩ = ∑ i, x i * y i` on `Fin n → ℝ`. -/
def innerProd {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- A labeled `M`-point spherical codebook on `S^{n-1} ⊂ ℝ^n`. -/
def SphericalCode (M n : ℕ) : Type :=
  { c : Fin M → (Fin n → ℝ) // ∀ i : Fin M, innerProd (c i) (c i) = 1 }

/-- Zero-centered Gaussian soft-packing energy at scale `t`, counting all `M (M - 1)` ordered
off-diagonal pairs: `G_t(C) = ∑_{i ≠ j} exp (t * ⟨c_i, c_j⟩)`. -/
noncomputable def softPackingEnergy {M n : ℕ} (t : ℝ) (c : SphericalCode M n) : ℝ :=
  ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, Real.exp (t * innerProd (c.1 i) (c.1 j))

/-- Minimum Gaussian soft-packing energy `inf_{C ∈ (S^{n-1})^M} G_t(C)`. -/
noncomputable def minSoftPackingEnergy (M n : ℕ) (t : ℝ) : ℝ :=
  sInf (Set.range (softPackingEnergy (M := M) (n := n) t))

section HeadlineTheorems

/-- **Exact Asymptotic Soft-Packing Energy in the Orthoplex-Bound Range**: for every `2 ≤ k ≤ n`,
the minimum Gaussian soft-packing energy of `n + k` unit vectors in `ℝ^n` converges to
`4 * k * (k - 1)` as `t → +∞`. Combined with Zlatanov's external AWGN reduction
(`arXiv:2608.25805v1`, Theorem 2) and Rankin's orthoplex bound `ρ*_{n+k, n} = 0`, this resolves
Zlatanov's Conjecture 1 (`n ≥ 4`, `3 ≤ k ≤ n - 1`) and uniformly recovers both endpoints
`k = 2` and `k = n`. -/
theorem tendsto_minSoftPackingEnergy_orthoplex {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Filter.Tendsto (fun t => minSoftPackingEnergy (n + k) n t) Filter.atTop
      (nhds (4 * (k : ℝ) * ((k : ℝ) - 1))) := by
  sorry

/-- **Convex-Kernel Gram Energy Lower Bound**: for every `r + 1 ≤ s`, every configuration
`x : Fin s → (Fin r → ℝ)`, and every convex, monotone, nonnegative kernel `f : ℝ → ℝ`,
`∑_{a ≠ b} f (⟨x a, x b⟩) ≥ f 0 * (s - r) * (s - r - 1)`. -/
theorem convex_kernel_gram_energy_lower_bound {r s : ℕ} (hs : r + 1 ≤ s)
    (x : Fin s → (Fin r → ℝ)) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_mono : Monotone f) (hf_nonneg : ∀ u, 0 ≤ f u) :
    f 0 * ((s : ℝ) - (r : ℝ)) * ((s : ℝ) - (r : ℝ) - 1) ≤
      ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b)) := by
  sorry

/-- **Unconditional Subspace Cross-Cut Log-Energy Lower Bound**: for every `s : ℕ`, every subspace
`U ≤ (Fin s → ℝ)`, and every symmetric matrix `H : Fin s → Fin s → ℝ` satisfying the cross-cut
inequality `0 ≤ ∑ a, ∑ b, max 0 (α a) * max 0 (-α b) * H a b` for every sign-changing `α ∈ U`,
`dim(U) * (dim(U) - 1) ≤ ∑_{a ≠ b} exp (H a b)`. -/
theorem subspace_crosscut_log_energy_lower_bound {s : ℕ}
    (U : Submodule ℝ (Fin s → ℝ)) (H : Fin s → Fin s → ℝ)
    (hH_symm : ∀ a b, H a b = H b a)
    (hstar : ∀ α ∈ U, (∃ a, 0 < α a) → (∃ b, α b < 0) →
      0 ≤ ∑ a : Fin s, ∑ b : Fin s, max 0 (α a) * max 0 (-α b) * H a b) :
    (Module.finrank ℝ U : ℝ) * ((Module.finrank ℝ U : ℝ) - 1) ≤
      ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, Real.exp (H a b) := by
  sorry

end HeadlineTheorems

end SphericalSoftPacking
