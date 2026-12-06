# Fidelity of the Tau Ceti inputs

The proof uses theorems from [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (tag
`main-2026-12-03`, commit `d550c8faf2c31ba057803c8f6ea9b6864684faa4`). The Lean kernel guarantees
those theorems follow from Tau Ceti's *definitions*.

## Soundness note for the final theorem

`Challenge.lean` imports **only Mathlib** — `Sl2F23Galois.sl2_f23_isRealizable` mentions zero Tau
Ceti definitions. Therefore, once [Comparator](https://github.com/leanprover/comparator) verifies a
sorry-free `Solution.lean` against `Challenge.lean` with axioms ⊆ `[propext, Classical.choice,
Quot.sound]`, **the soundness of the final theorem does not depend on any Tau Ceti definition**.

Checking Tau Ceti's intermediate definitions remains important **during development**: if an
intermediate definition disagreed with the textbook notion, our local targets (`T2a`, `T2b`, `T2c`)
might accidentally become unprovable or mismatched with our paper arguments. This file tracks how
far those intermediate definitions have been checked.

Statuses:
- **machine-checked**: a theorem in `Sl2F23Galois/Fidelity/` proves agreement with a
  human-written definition;
- **read**: a person or agent has read the definition and it matches the textbook (say who);
- **open**: not checked.

## Reference libraries

- **Mathlib** (human-written and human-reviewed), at the commit Tau Ceti pins.
- **HassePrinciple** (https://github.com/mariainesdff/HassePrinciple, commit
  `0f4b4633b5bd6d785108986a77e8c032c606ac4e`, Apache 2.0). Women in Numbers 7 formalization of
  Hasse–Minkowski (Nirvana Coppola, María Inés de Frutos-Fernández, et al.). Only its definitions
  are quoted verbatim (with attribution) into `Sl2F23Galois/Fidelity/` for comparison.

## Definitions used by the intermediate reduction (`EmbeddingReduction.lean` / `TauCetiInputs.lean`)

| Concept | Tau Ceti | Reference | Status |
|---|---|---|---|
| Hilbert symbol `(a,b)` over a field with `2 ≠ 0` | `TauCeti.hilbertSymbol` (norm equation `b = x² − a y²`) | HassePrinciple `hilbertSym` (nontrivial zero of `z² − a x² − b y²`; Serre, *Course in Arithmetic* III.1) | **machine-checked**: `Sl2F23Galois.Fidelity.hpHilbertSym_eq_hilbertSymbol`, for all `a, b ∈ Kˣ` |
| Rabin irreducibility criterion | `Polynomial.rabin_iff_irreducible` | Mathlib `Irreducible` (statement mentions only Mathlib `Polynomial` and `Irreducible`) | **machine-checked by type** (conclusion is Mathlib's `Irreducible`) |
| Open normal subgroups of `G_ℚ` ↔ finite Galois subextensions | `TauCeti.exists_galoisOpenNormalSubgroup_eq`, `quotientGaloisSubgroupEquiv` | Mathlib `IsGalois`, `IntermediateField`, `AlgEquiv` | **machine-checked by type** (produces Mathlib `GaloisRealization ℚ G` directly in `EmbeddingReduction.lean`) |
| Brauer group `Br F` | `TauCeti.ClassFieldTheory.Br F := H²_cont(G_F, (Fˢ)ˣ)` | Mathlib `BrauerGroup F` (central simple algebras) | **partly**: Tau Ceti proves `brauerGroupEquivBr : Additive (BrauerGroup F) ≃+ Br F`. An abstract group isomorphism alone does not pin down base change; see the next row |
| Base change `Br K → Br L` | `TauCeti.brBaseChange` | tensoring algebras, `BrauerGroup.baseChange` | **partly**: `brauerCohomologyEquiv_baseChange` makes the two agree for **finite** separable `L/K`. Completions `K_v` are infinite over `K`, so this lemma does not cover `brLocalization`. **open** |
| Localization `Br K → ⨁_v Br K_v` & sum formula | `TauCeti.ClassFieldTheory.brLocalization`, `sumLocalInv_brLocalization_eq_zero` | textbook (Milne, *Class Field Theory* VIII) | **read** (Claude Code, 2026-12-04; Antigravity, 2026-12-05): `brLocalization` applies `brBaseChange` to every `v.adicCompletion K` and `w.Completion`; `sumLocalInv` sums `finiteInvAt` + `infiniteInvAt` in `ℚ/ℤ` |
| Places of `ℚ` | `HeightOneSpectrum (𝓞 ℚ)`, `InfinitePlace ℚ` | Mathlib `HeightOneSpectrum`, `InfinitePlace` vs HassePrinciple `ℚ_[p]` / `ℝ` | **machine-checked** (`Sl2F23Galois/Fidelity/PlacesOfRat.lean`): `heightOneSpectrum_valuation_eq_padicValuation` (`v.valuation ℚ = Rat.padicValuation p`), homeomorphic `adicCompletionRatEquivPadic : v.adicCompletion ℚ ≃+* ℚ_[p]` preserving `Valued.v` identically (`mulValuation_adicCompletionRatEquivPadic`) and `hpHilbertSym` (`hpHilbertSym_adicCompletionRat_eq_padic`), and isometric `infinitePlaceCompletionRatEquivReal : w.Completion ≃+* ℝ` |
| Local Hasse invariant of a quadratic form | `TauCeti.RegularFormClass.localHasse` | HassePrinciple `hasseMinkowskiInvAux` (`∏_{i<j} (aᵢ,aⱼ)`) | **open** (needed only if quadratic forms are used; not required by `EmbeddingReduction.lean`) |
| Unit filtration `U(L, i) = {u : 𝒪[L]ˣ ∣ u − 1 ∈ 𝓂^i}` (used by `T2b`) | `TauCeti.unitFiltration`, `mem_unitFiltration_iff_exists` | textbook (Serre, *Local Fields* IV §1; Neukirch, *Algebraic Number Theory* II.5) | **read** (DeepSeek, 2026-12-06): `i = 0` gives `u − 1 ∈ 𝓂⁰ = ⊤`, so `U(L,0) = 𝒪[L]ˣ` and `±1 ∈ U(L,0)` unconditionally (also in residue characteristic `2`, which is the case that matters at `v ∣ 2`) |
| Vanishing of `H-hat^n(Gal(L/K), 𝒪[L]ˣ)` for finite unramified `L/K` | `TauCeti.TateCohomology.isZero_tateCohomology_unitFiltration_zero_of_isUnramified` | textbook: the unit group of an unramified extension has trivial Herbrand quotient, since `𝒪[L]ˣ = μ_{q^f−1} × (1 + 𝓂)` with `μ` of order prime to `p` (Serre, *Local Fields* IV §4, V §2) | **read** (DeepSeek, 2026-12-06): stated for every `n : ℤ`, and Tau Ceti's `H2π_eq_zero_of_forall_mem_unitFiltration_zero` converts a `Gal(L/K)`-cocycle with values in `U(L,0)` into a coboundary, which is the step `T2b` uses |
| Maximal unramified extension and `IsUnramified ↔ ≤ maximalUnramifiedExtension` | `TauCeti.maximalUnramifiedExtension`, `IntermediateField.le_maximalUnramifiedExtension_iff`, `HeightOneSpectrum.isUnramified_adicCompletion_iff` | textbook (Neukirch, *Algebraic Number Theory* II.7): the compositum of all unramified subextensions, and `L/K` unramified iff `L ≤ K^{ur}` | **read** (DeepSeek, 2026-12-06): `maximalUnramifiedExtension K Ω = ⨆ f, unramifiedExtension K Ω f`, and `mem_maximalUnramifiedExtension_iff` is `∃ f ≠ 0, x ∈ unramifiedExtension K Ω f`; `le_maximalUnramifiedExtension_iff` is the `IntermediateField` form used to close under the compositum of the stem fields |
| Embedding-problem obstruction | `TauCeti.FiniteEmbeddingProblem.obstruction`, `exists_isSolution_iff_obstruction_eq_zero` | textbook (Serre, *Topics in Galois Theory* §9; Neukirch–Schmidt–Wingberg III.5) | **machine-checked** (local direction + explicit `C₄ → C₂` test cases): `Sl2F23Galois/LocalBrauerBridge.lean` proves that any local continuous lift `G_F →* SL₂(𝔽₂₃)` kills `brBaseChange ℚ F (sl2_23_brauerClass r)`; `Sl2F23Galois/Fidelity/EmbeddingObstruction.lean` evaluates `FiniteEmbeddingProblem.obstruction` on `C₄ → C₂` and proves `≠ 0` for `ℂ/ℝ` and `ℚ(√(-1))/ℚ` (including `Br ℚ` class `≠ 0`) vs `= 0` for `ℚ(√5)/ℚ` via `ℚ(ζ₅)/ℚ` (including `Br ℚ` class `= 0`) |
| Kummer injection `H²(G_ℚ, μ₂) ↪ Br(ℚ)` | `TauCeti.explicitCoeff2_kummerShortExact_incl_injective`, `TauCeti.h2MuToUnits_injective` | Kummer theory + Hilbert 90 | **machine-checked for local restriction**: `brBaseChange_sl2_23_brauerClass_eq_zero_of_exists_local_lift` commutes the Kummer inclusion with `brBaseChange ℚ F` on explicit `2`-cocycles |

## Other trust assumptions

- **Downloaded build outputs.** The local build and CI restore Tau Ceti's compiled `.olean` files
  from its trusted cache. These are outputs of clean nightly builds of the pinned tag, but your own
  kernel has not re-checked them. To remove this assumption before final publication, build Tau
  Ceti from source or run `lean4checker` on the final environment.
- **Comparator.** The final check is Comparator on `Challenge.lean` against `Solution.lean`. It
  verifies that the statement and all definitions in its type match `Challenge.lean` verbatim and
  that only `[propext, Classical.choice, Quot.sound]` are used.

## Next fidelity checks (in order of importance for `T2a`–`T2c`)

1. ~~Compatibility of `sl2_23_brauerClass` (via `explicitCoeff2` and `brBaseChange`) with local restriction along `G_{ℚ_v} → G_ℚ` and `G_ℝ → G_ℚ`~~ — **done** in `Sl2F23Galois/LocalBrauerBridge.lean` (`brBaseChange_sl2_23_brauerClass_eq_zero_of_exists_local_lift`, `infiniteInvAt_sl2_23_eq_zero_of_isTotallyReal`, `finiteInvAt_sl2_23_eq_zero_of_odd_local_image`).
2. Base change to completions agrees with tensoring algebras (`BrauerGroup.baseChange`).
3. ~~Embedding-problem obstruction on a small explicit test case (`C₄ → C₂` over `ℚ` and `ℝ`)~~ — **done** in `Sl2F23Galois/Fidelity/EmbeddingObstruction.lean` (`c4ToC2Real_obstruction_ne_zero`, `c4ToC2Quad_neg_one_obstruction_ne_zero`, `c4ToC2Quad_neg_one_brauerClass_ne_zero`, `c4ToC2Quad_five_obstruction_eq_zero`, `c4ToC2Quad_five_brauerClass_eq_zero`).
4. ~~Places of `ℚ` (`v.adicCompletion ℚ ≃ ℚ_[p]`) against HassePrinciple~~ — **done** in `Sl2F23Galois/Fidelity/PlacesOfRat.lean` (`adicCompletionRatEquivPadic`, `mulValuation_adicCompletionRatEquivPadic`, `hpHilbertSym_adicCompletionRat_eq_padic`, `infinitePlaceCompletionRatEquivReal`).
