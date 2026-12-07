module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import SphericalSoftPacking.Defs
public import SphericalSoftPacking.UpperBound
public import SphericalSoftPacking.LowerBound

/-!
# Exact Asymptotic Soft-Packing Energy in the Orthoplex-Bound Range

Combines the constructive upper bound (`UpperBound.lean`) and the asymptotic converse
(`LowerBound.lean`) to prove the exact limit
```
  lim_{t → +∞} minSoftPackingEnergy (n + k) n t = 4 * k * (k - 1)   (2 ≤ k ≤ n).
```
Combined with Nikola Zlatanov's external AWGN error-probability reduction (`arXiv:2608.25805v1`,
Theorem 2) and Rankin's orthoplex bound `ρ*_{n+k, n} = 0`, this resolves Zlatanov's Conjecture 1
(`n ≥ 4`, `3 ≤ k ≤ n - 1`) and uniformly recovers both endpoints (`k = 2` and `k = n`).
-/

set_option autoImplicit false

@[expose] public section

namespace SphericalSoftPacking

open Filter Finset

/-- **Exact Asymptotic Soft-Packing Energy in the Orthoplex-Bound Range**: for every `2 ≤ k ≤ n`,
the minimum Gaussian soft-packing energy of `n + k` unit vectors in `ℝ^n` converges to
`4 * k * (k - 1)` as `t → +∞`. -/
theorem tendsto_minSoftPackingEnergy_orthoplex {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Filter.Tendsto (fun t => minSoftPackingEnergy (n + k) n t) Filter.atTop
      (nhds (4 * (k : ℝ) * ((k : ℝ) - 1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := eventually_minSoftPackingEnergy_le hk2 hkn (ε / 2) (half_pos hε)
  have hlo := eventually_le_minSoftPackingEnergy hk2 hkn (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hup.and hlo)
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hT t ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end SphericalSoftPacking
