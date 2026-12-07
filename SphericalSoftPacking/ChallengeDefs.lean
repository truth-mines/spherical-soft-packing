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
# Shared Core Definitions for Spherical Soft-Packing Energy

Minimal Mathlib-only definitions referenced by the three headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end SphericalSoftPacking
