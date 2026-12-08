# Exact Asymptotic Spherical Soft-Packing Energy in the Orthoplex-Bound Range (Lean 4)

Standalone Lean 4 (`v4.35.0`) formalization establishing the exact `t → +∞` limit of the minimum
zero-centered Gaussian soft-packing energy of `M = n + k` unit vectors in `ℝ^n` throughout the
orthoplex-bound range `2 ≤ k ≤ n`, together with two standalone lower-bound theorems in discrete
geometry and finite-dimensional linear algebra.

## Mathematical summary

For integers `M, n ≥ 1`, a spherical codebook `C = (c₁, …, c_M) ∈ (S^{n-1})^M` (unit vectors in
`ℝ^n`), and a scale parameter `t : ℝ`, define the zero-centered Gaussian soft-packing energy over
all `M (M - 1)` ordered off-diagonal pairs:

```text
softPackingEnergy t C      = ∑_{i ≠ j} exp (t * ⟨c_i, c_j⟩),
minSoftPackingEnergy M n t = inf_{C ∈ (S^{n-1})^M} softPackingEnergy t C.
```

The repository formally proves three headline theorems in [`Challenge.lean`](Challenge.lean)
(implemented across [`SphericalSoftPacking/`](SphericalSoftPacking/) and exported by
[`Solution.lean`](Solution.lean)):

1. **Exact asymptotic orthoplex-bound limit (`SphericalSoftPacking.tendsto_minSoftPackingEnergy_orthoplex`)**:
   for every `2 ≤ k ≤ n`,
   ```text
   lim_{t → +∞} minSoftPackingEnergy (n + k) n t = 4 * k * (k - 1).
   ```
2. **Convex-kernel Gram energy lower bound (`SphericalSoftPacking.convex_kernel_gram_energy_lower_bound`)**:
   for every `r + 1 ≤ s`, every configuration `x : Fin s → (Fin r → ℝ)`, and every convex,
   monotone, nonnegative `f : ℝ → ℝ`,
   ```text
   ∑_{a ≠ b} f (⟨x_a, x_b⟩) ≥ f(0) * (s - r) * (s - r - 1),
   ```
   with sharp ReLU (`relu_gram_energy_lower_bound`) and exponential (`exp_gram_energy_lower_bound`)
   specializations in `SphericalSoftPacking/GramEnergy.lean`.
3. **Unconditional subspace cross-cut log-energy lower bound (`SphericalSoftPacking.subspace_crosscut_log_energy_lower_bound`)**:
   for every `s : ℕ`, every linear subspace `U ≤ (Fin s → ℝ)`, and every symmetric matrix
   `H : Fin s → Fin s → ℝ` such that every sign-changing vector `α ∈ U` satisfies
   `0 ≤ ∑ a, ∑ b, max 0 (α a) * max 0 (-α b) * H a b`,
   ```text
   dim(U) * (dim(U) - 1) ≤ ∑_{a ≠ b} exp (H a b),
   ```
   proved unconditionally by pure finite-dimensional linear algebra and convexity without spherical
   geometry, compactness, or Gordan separation (with the sharp Case B bound
   `d * (d + 1) ≤ ∑_{a ≠ b ∈ I} exp (H a b)` in `SphericalSoftPacking/SubspaceCrossCut.lean`).

## Attribution, prior art, and explicit scope disclosure

- **Zlatanov (`arXiv:2608.25805v1`)**: Nikola Zlatanov, *Beyond Minimum Distance: The Optimal
  Leading Coefficient in the High-SNR Error-Probability Expansion for AWGN Spherical Codes*
  ([arXiv:2608.25805v1](https://arxiv.org/abs/2608.25805v1), August 2026), proved in Theorem 2
  that throughout the orthoplex-bound range `M = n + k` (`2 ≤ k ≤ n`, where Rankin's 1955 orthoplex
  bound gives optimal packing correlation `ρ*_{n+k, n} = 0`), the high-SNR AWGN error-probability
  leading coefficient `K*_{n+k, n}` equals the `t → +∞` limit of `minSoftPackingEnergy (n + k) n t`
  under `t = n γ / 4`. Zlatanov proved both endpoints (`k = 2` giving `8`, `k = n` giving
  `4 n (n - 1)`) and constructed a multiscale family giving the upper bound `≤ 4 k (k - 1)` for
  `2 ≤ k < n` (Proposition 5), leaving the matching lower bound in the intermediate range `n ≥ 4`,
  `3 ≤ k ≤ n - 1` as **Conjecture 1 (`K*_{n+k, n} = 4 k (k - 1)`, Eq. 92)**.
- **Explicit scope disclosure**: Lean's kernel verifies the exact soft-packing energy limit
  `lim_{t → +∞} minSoftPackingEnergy (n + k) n t = 4 k (k - 1)` for all `2 ≤ k ≤ n` together with
  the two standalone lower-bound theorems above. **Zlatanov's AWGN high-SNR error-probability
  reduction (Theorem 2) and Rankin's orthoplex bound `ρ*_{n+k, n} = 0` are external mathematical
  context from the literature and are not re-proved in Lean.** Likewise, the non-asymptotic
  (finite-`t`) lower bound `4 k (k - 1) ≤ minSoftPackingEnergy (n + k) n t` for `2 ≤ k < n` remains
  open and is not proved here.
- **Partial prior art credited (`(n, k) = (4, 3)`)**: Xiaojian Zeng's repository
  [`ArtificialZeng/AI-Has-Taste`](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-B40-P04/source/manuscript/main.tex)
  (`BW2-B40-P04`, September 2026) gives an unformalized 5-page LaTeX proof of the single smallest
  intermediate case `(n, k) = (4, 3)` (`K*_{7, 4} = 24`) via affine kernel projections and weighted
  AM–GM. While that full-rank mechanism extends along the line `k = n - 1` (where `M = 2 k + 1`
  forces `s = k` balanced components and full limiting rank `n`), it breaks down whenever the
  limiting packing drops rank (`3 ≤ k ≤ n - 2`, first occurring at `(n, k) = (5, 3)` via the four
  antipodal pairs `{±e₁, …, ±e₄}` spanning only `4` dimensions with `s = 4 > 3 = k`).
- **Dated prior-art audit**: Automated checks on `2026-11-30` across arXiv, OpenAlex, Crossref,
  InspireHEP, GitHub code/issues/PRs, Palomar Registry, `lefttosolve2/open-math-agents`, aiXiv, and
  MathOverflow (with a live Palomar Registry recheck on `2026-12-07`) found Zeng's `(4, 3)` note
  and no public general proof or Lean 4 formalization covering the full intermediate range
  `n ≥ 4`, `3 ≤ k ≤ n - 1` (especially the rank-deficient regime `3 ≤ k ≤ n - 2`) or the two
  standalone theorems. Paywalled or unindexed literature, MathSciNet, zbMATH, and Google Scholar
  were not exhaustively searched, so mathematical priority outside the searched public venues is
  unknown. Literature searches and statement-fidelity checks are separate external checks and are
  not verified by Lean's kernel.

## Proof architecture

The central obstacle in the intermediate range `3 ≤ k ≤ n - 1` — particularly in the rank-deficient
regime `3 ≤ k ≤ n - 2` beginning at `(n, k) = (5, 3)` — is that a convergent sequence of
bounded-energy spherical codebooks `C_j → u` can have strictly more than `k` balanced components
(`s > k`) and a limiting kernel subspace `U₀ ≤ ℝ^s` of dimension `d < s` containing no nonzero
nonnegative vector on the active index set `I` (**Case B**).

1. **Elementary Z-matrix balanced-component decomposition (`NegativeGram.lean`)**: Along any
   sequence `(t_j, C_j)` with `t_j → +∞` and bounded energy, compactness yields a subsequence with
   `C_j → u` (`⟨u_i, u_h⟩ ≤ 0` for `i ≠ h`) and `exp (t_j ⟨c_i^{(j)}, c_h^{(j)}⟩) → L_{ih} ≥ 0`.
   Without invoking general Perron–Frobenius theory, connected components of the strict-negativity
   graph `⟨u_i, u_h⟩ < 0` span mutually orthogonal subspaces, and the dependent components carry
   unique strictly positive probability vectors `p_a` (`p_a(i) ≤ 1 / 2`) forming a disjoint-support
   orthogonal basis of `ker (w ↦ ∑ i, w_i • u_i)` with `s ≥ k`.
2. **Sign-consistent `BoostState` and finite-real `δ`-perturbed blockwise-log cross-cut inequality
   (`LowerBound.lean`)**: Along any boosted subsequence, `BoostState` tracks the orthonormal
   projected-away frame `v_j = (v_{j,1}, …, v_{j,m})` together with positive scales `σ_{j,l} > 0`
   whose rescaled adjoint images `σ_{j,l} (C_j)^T v_{j,l} → z_l` satisfy `⟨p_a, z_l⟩ > 0` for
   every active block `a ∈ I` (`hz_lim`, `hz_pos`), while the kernels `ker (projOp c_j v_j)`
   converge to a limiting `d`-dimensional subspace `U₀Full ≤ ker (C₀)`. For any sign-changing
   `α ∈ U_I`, lifting `w_j = w_j^+ - w_j^- ∈ ker (projOp c_j v_j)` gives equal projected images
   `projPerp v_j (C_j w_j^+) = projPerp v_j (C_j w_j^-)`. Expanding the full inner product along
   `v_j` and its orthogonal complement (`innerProd_eq_projFrame_add_perp`) yields
   `⟨C_j w_j^+, C_j w_j^-⟩ = ∑_l ⟨C_j w_j^+, v_{j,l}⟩ ⟨C_j w_j^-, v_{j,l}⟩ + ‖projPerp v_j (C_j w_j^+)‖²`.
   Since `σ_{j,l} ⟨C_j w_j^+, v_{j,l}⟩ → ∑_{a ∈ I} α_a^+ ⟨p_a, z_l⟩ > 0` and
   `σ_{j,l} ⟨C_j w_j^-, v_{j,l}⟩ → ∑_{b ∈ I} α_b^- ⟨p_b, z_l⟩ > 0` with `σ_{j,l} > 0`, every frame
   product is eventually strictly positive while the squared perpendicular norm is nonnegative;
   hence `0 ≤ ⟨C_j w_j^+, C_j w_j^-⟩ = ∑_{i ≠ h} (w_j^+)_i (w_j^-)_h ⟨c_i^{(j)}, c_h^{(j)}⟩`
   eventually (`hdot_nonneg`). Because off-diagonal exponential limits `L_{ih} ≥ 0` can vanish,
   Lean does not take `log` of the raw limits directly; instead it multiplies `hdot_nonneg` by
   `t_j > 0`, rewrites `t_j ⟨c_i^{(j)}, c_h^{(j)}⟩ = log (exp (t_j ⟨c_i^{(j)}, c_h^{(j)}⟩))`,
   bounds each log term above via monotonicity by `log (exp (t_j ⟨c_i^{(j)}, c_h^{(j)}⟩) + δ / 4)`,
   and passes to the limit `j → ∞` with strictly positive arguments `L_{ih} + δ / 4 > 0` to obtain
   `0 ≤ ∑_{a, b ∈ I} max 0 (α a) * max 0 (-α b) * (∑_{i ∈ V_a, h ∈ V_b} p_a(i) p_b(h) log (L_{ih} + δ / 4))`.
   Applying Jensen's inequality (`Real.concaveOn_log`) within each block using the probability
   weights `p_a(i) p_b(h)` (summing to `1` with `p_a(i) p_b(h) ≤ 1 / 4`, so
   `∑_{i ∈ V_a, h ∈ V_b} p_a(i) p_b(h) L_{ih} + δ / 4 ≤ (M_{ab} + δ) / 4`, where
   `M_{ab} = ∑_{i ∈ V_a, h ∈ V_b} L_{ih}`) gives `H_δ(a, b) = log ((M_{ab} + δ) / 4)` and proves
   `sign_consistent_implies_star`:
   `0 ≤ ∑_{a, b ∈ I} max 0 (α a) * max 0 (-α b) * H_δ(a, b)`.
3. **Case B dimension boost (`LowerBound.lean` & `SubspacePeeling.lean`)**: Whenever `U_I` has no
   nonzero nonnegative vector, elementary Gordan separation via minimum-norm projection on the
   simplex (`gordan_separation_on_finset`, avoiding Hahn–Banach) is applied directly to the **full**
   limiting coordinate subspace `U₀ ≤ ℝ^s`, producing a separator `u_vec : Fin s → ℝ` orthogonal to
   all of `U₀` (`hu_ortho`) that is strictly positive on `I` (`hu_pos`) and may be nonzero on
   inactive coordinates `a ∉ I`. Lifting `u_vec` across **all** balanced components as
   `z_new = ∑_{a : Fin s} (u_vec a / ‖p_a‖²) • p_a` preserves `⟨p_a, z_new⟩ = u_vec a` for every
   `a` (so `⟨p_a, z_new⟩ > 0` on `I`) and makes `z_new` orthogonal to every limiting kernel basis
   vector `e0 r ∈ U₀Full` (`hz_new_ortho_e0`, since each `e0 r = ∑_a α_a p_a` with `α ∈ U₀`
   satisfies `⟨z_new, e0 r⟩ = ⟨u_vec, α⟩ = 0`). Projecting `z_new` onto
   `orthoComp (ker (projOp c_j v_j))` via `z_seq j = z_new - projFrame (e_j) z_new` therefore has
   `projFrame (e_j) z_new = ∑_r ⟨z_new, e_j r⟩ • e_j r → 0` (since `e_j r → e0 r` and
   `⟨z_new, e0 r⟩ = 0`), yielding a nonzero target `z_seq j ∈ orthoComp (ker (projOp c_j v_j))`
   converging to `z_new` with `⟨p_a, z_new⟩ > 0` for every `a ∈ I`. The restricted adjoint
   `ψ : range (projOp c_j v_j) →ₗ[ℝ] orthoComp (ker (projOp c_j v_j))` (not the ambient adjoint
   `ℝ^n → ℝ^{n+k}`) is injective between equidimensional subspaces and therefore surjective
   (`exists_range_preimage_projOpAdj`), giving a nonzero preimage `y_j ∈ range (projOp c_j v_j)`.
   Setting `σ_new j = ‖y_j‖ > 0` and `v_new j = (σ_new j)⁻¹ • y_j` preserves the exact rescaled
   adjoint identity `σ_new j * (C_j)^T v_new j = (projOpAdj c_j v_j) y_j = z_seq j → z_new` (so
   the new direction automatically satisfies the positivity invariant `hz_pos`), while projecting
   away `v_new j` (`Fin.cons (v_new j) v_j`) raises `dim (ker (projOp))` by exactly `+1`
   (`finrank_ker_projOp_cons`). Finally, for every frame index `l` and any active block `a₀ ∈ I`,
   `C_j p_{a₀} → C₀ p_{a₀} = 0` while `σ'_{j,l} ⟨C_j p_{a₀}, v'_{j,l}⟩ → ⟨p_{a₀}, z'_l⟩ > 0`,
   forcing the inverse scale `(σ'_{j,l})⁻¹ → 0` (`hσ'_inv_zero`). Consequently, for every
   converging kernel basis vector `e'_j r ∈ ker (projOp c_j v'_j)` (`e'_j r → e0' r`), its
   perpendicular image `projPerp v'_j (C_j e'_j r)` vanishes identically and
   `‖C_j e'_j r‖² = ∑_l ((σ'_{j,l})⁻¹ ⟨e'_j r, σ'_{j,l} (C_j)^T v'_{j,l}⟩)² → 0`, proving
   `C₀ e0' r = 0` (`he0'_ker`) so the enlarged `(d + 1)`-dimensional limiting subspace stays inside
   `ker (C₀)`.
4. **Peeling induction (`SubspacePeeling.lean` & `LowerBound.lean`)**: Because `dim U₀ = d`
   increases by `+1` on every Case B boost and reaches Case A automatically at `d = s`, the inner
   loop terminates on `s - d`. In Case A, `caseA_vertex_peeling` selects a minimal-support
   nonnegative vector `λ ∈ U_I`, applies the cross-cut inequality to `R λ + α` (`R → ∞`) and Jensen
   for `exp`, and peels an active vertex contributing at least `dim(U_I) - 1`. Inducting on the
   remaining rank and letting `δ → 0+` gives `∑_{i ≠ h} L_{ih} ≥ 4 k (k - 1)`.
5. **Constructive upper bound (`UpperBound.lean`)**: The fixed cross-polytope `crossPolytope n` at
   `k = n`, and Zlatanov's multiscale family `multiscaleCode` with `q(t) = (√t · √(√t))⁻¹ = t^(-3/4)`
   for `2 ≤ k < n`, achieve `lim sup ≤ 4 k (k - 1)`.
6. **Unconditional standalone engines (`GramEnergy.lean` & `SubspaceCrossCut.lean`)**:
   `convex_kernel_gram_energy_lower_bound` is proved via minimum-norm optimality on the compact
   convex hull, Carathéodory's theorem, Jensen's inequality, and vertex peeling.
   `subspace_crosscut_log_energy_lower_bound` removes spherical geometry entirely by inducting on
   `d = dim(U_I)` across two branches (`subspace_crosscut_log_energy_lower_bound_on_finset`):
   - **Case A** (`U_I` contains a nonzero vector nonnegative on `I`): `caseA_vertex_peeling`
     selects a minimal-support nonnegative vector `λ ∈ U_I` and peels an active vertex `v ∈ I`
     with single-row sum at least `d - 1` (contributing `2 (d - 1)` to the symmetric off-diagonal
     sum via `sum_offdiag_erase_split`), then restricts to the codimension-1 subspace
     `coordZeroSub U_I v` vanishing at `v` (`finrank_coord_zero_sub`) and inducts on `d - 1`,
     giving `2 (d - 1) + (d - 1) (d - 2) = d (d - 1)`.
   - **Case B** (`U_I` contains no nonzero nonnegative vector on `I`):
     `caseB_exists_saturated_vector` constructs a vector in `U_I` bounded above by `1` on `I` with
     at least `d` coordinates equal to `1`; combining this with Jensen's inequality
     (`exp_bilinear_crosscut_of_log`) gives the bilinear single-row peeling bound
     `d ≤ ∑_{a ∈ I.erase v} exp (H v a)` (`caseB_vertex_peeling_bilinear` / `caseB_vertex_peeling`).
     Splitting the symmetric double sum by `sum_offdiag_erase_split` (`2 * row_sum + remaining`)
     and inducting on `d` over `coordZeroSub U_I v` (which preserves Case B on `I.erase v`) yields
     the total Case B bound `2 (1 + 2 + … + d) = d (d + 1)`
     (`subspace_crosscut_log_energy_lower_bound_caseB`), strictly exceeding `d (d - 1)`.

## Module layout

- `Challenge.lean` — self-contained Mathlib-only challenge statements (`sorry`-stubbed for Palomar
  Comparator; 0 `private` declarations).
- `SphericalSoftPacking/ChallengeDefs.lean` — shared core definitions (`innerProd`,
  `SphericalCode`, `softPackingEnergy`, `minSoftPackingEnergy`), byte-identical with
  `Challenge.lean`.
- `SphericalSoftPacking/Defs.lean` — `normSq` and elementary inner-product, Cauchy–Schwarz, and
  infimum lemmas.
- `SphericalSoftPacking/GramEnergy.lean` — standalone convex-kernel Gram energy lower bound
  (`convex_kernel_gram_energy_lower_bound`) and ReLU / exponential specializations.
- `SphericalSoftPacking/NegativeGram.lean` — elementary Z-matrix nullity and balanced-component
  decomposition (`buildBalancedDecomposition`).
- `SphericalSoftPacking/UpperBound.lean` — constructive upper bound (`eventually_minSoftPackingEnergy_le`)
  for all `2 ≤ k ≤ n`.
- `SphericalSoftPacking/SubspacePeeling.lean` — orthonormal frames, elementary Gordan separation,
  and Case A vertex peeling (`caseA_vertex_peeling`).
- `SphericalSoftPacking/LowerBound.lean` — full asymptotic converse (`eventually_le_minSoftPackingEnergy`)
  for all `2 ≤ k ≤ n`.
- `SphericalSoftPacking/SubspaceCrossCut.lean` — standalone unconditional subspace cross-cut
  log-energy lower bound (`subspace_crosscut_log_energy_lower_bound`).
- `SphericalSoftPacking/OrthoplexLimit.lean` — main limit theorem
  (`tendsto_minSoftPackingEnergy_orthoplex`).
- `SphericalSoftPacking.lean` / `Solution.lean` — umbrella library and Palomar solution module.

## Building and verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

Lean's kernel (`v4.35.0`) and Palomar Comparator verify the formal Lean proofs in `Solution.lean`
and `SphericalSoftPacking/` against the three theorem types in `Challenge.lean`. All formal proofs
use only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry` outside `Challenge.lean`, zero `native_decide`, and zero `decide`. Separate automated
literature and statement-fidelity checks are external checks and are not verified by Lean's kernel.

## References

- N. Zlatanov, *Beyond Minimum Distance: The Optimal Leading Coefficient in the High-SNR
  Error-Probability Expansion for AWGN Spherical Codes*, August 2026,
  [arXiv:2608.25805v1](https://arxiv.org/abs/2608.25805v1)
  ([DOI:10.48550/arXiv.2608.25805](https://doi.org/10.48550/arXiv.2608.25805)).
- R. A. Rankin, *The Closest Packing of Spherical Caps in `n` Dimensions*, Proceedings of the
  Glasgow Mathematical Association 2(3) (1955), 139–144,
  [DOI:10.1017/S2040618500033219](https://doi.org/10.1017/S2040618500033219).
- X. Zeng, *BW2-B40-P04* (`(n, k) = (4, 3)` case `K*_{7, 4} = 24`), September 2026,
  [`ArtificialZeng/AI-Has-Taste`](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-B40-P04/source/manuscript/main.tex).
- J. Alcala, R. Andreeva, V. A. Kobzar, D. G. Mixon, S. Na, S. Sule, and Y. Xie, *Neural collapse
  in the orthoplex regime*, March 2026,
  [arXiv:2603.20587v1](https://arxiv.org/abs/2603.20587v1)
  ([DOI:10.48550/arXiv.2603.20587](https://doi.org/10.48550/arXiv.2603.20587)).

## License

MIT License (see `LICENSE`).
