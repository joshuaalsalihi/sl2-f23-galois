# SL₂(𝔽₂₃) as a Galois group over ℚ, in Lean 4

**Goal:** a complete, kernel-checked proof that `SL(2, ℤ/23ℤ)` is the Galois group of a finite
Galois extension of `ℚ`: `Sl2F23Galois.sl2_f23_isRealizable` in [`Challenge.lean`](Challenge.lean),
with axioms ⊆ `[propext, Classical.choice, Quot.sound]`, checked by `lake comparator`
([Comparator](https://github.com/leanprover/comparator)) against a future `Solution.lean`.

**Principia project:** [`https://principia-math.com/projects/2056f90ec2c4cf323d84d9c781024dcb`](https://principia-math.com/projects/2056f90ec2c4cf323d84d9c781024dcb)

**Status:** *open* (master global-to-local reduction *proved (Lean)*; 10 open leaf targets remain
in [`Targets.lean`](Targets.lean)). For $\mathrm{SL}_2(\mathbb{F}_\ell)$, the published
literature covers $\ell = 5, 7, 11$ (Sonn, Mestre, Klüners) and $\ell = 13, 19$ (Karabiyik,
[arXiv:2609.03946](https://arxiv.org/abs/2609.03946)). A paper-and-CAS realization at $\ell = 23$
was claimed in unpublished autonomous multi-agent work; those documents and scripts are archived in
[`docs/claimed-proof/`](docs/claimed-proof/) and [`compute/`](compute/) as *unverified claim* /
*computational* reference material. This repository and its Principia project aim to settle the
theorem unconditionally in Lean 4.

## Machine-checked reduction (`Sl2F23Galois/EmbeddingReduction.lean`)

The entire global-to-local assembly is **already proved in Lean** (0 `sorry`, standard axioms
only) as `Sl2F23Galois.sl2_f23_isRealizable_of_local_vanishing`:

1. **PSL₂(𝔽₂₃)-realization `r`** (`T1a`–`T1c` in `Targets.lean`): certify a totally real
   $\mathrm{PSL}_2(\mathbb{F}_{23})$-field (candidate: $f_{23}$ in `Sl2F23Galois/Psl23Poly.lean`,
   LMFDB `24.24.112...056.1`, or any smaller totally real $\mathrm{PSL}_2(\mathbb{F}_{23})$
   polynomial).
2. **Local obstructions vanish at `∞` and all odd primes** (`T1d`, `T2a`, `T2b`, `T2c-1`–`T2c-4`):
   - at `∞` by total reality (`T1d` + `T2a`);
   - at unramified odd primes (`T2b`);
   - at the six odd ramified primes of $f_{23}$: `q ∈ {23, 47}` (odd decomposition group `C₂₃`),
     `q = 13` (odd inertia), `q = 7` (`D₇ = V₄`), and `q ∈ {61, 113}` (`D = I` cyclic).
3. **Prime `2` + local–global + automatic properness (PROVED IN LEAN):**
   - Brauer reciprocity (`TauCeti.ClassFieldTheory.sumLocalInv_brLocalization_eq_zero`) forces the
     local invariant at `2` to vanish automatically (`brauer_eq_zero_of_infinite_and_odd_vanish`);
   - Albert–Brauer–Hasse–Noether kills the global Brauer class `sl2_23_brauerClass r ∈ Br(ℚ)`;
   - Kummer `H²(G_ℚ, μ₂) ↪ Br(ℚ)` kills the embedding obstruction;
   - `FiniteEmbeddingProblem.exists_isSolution_iff_obstruction_eq_zero` gives a continuous lift
     `β : G_ℚ →* SL₂(𝔽₂₃)`;
   - Perfection of `SL₂(𝔽₂₃)` forces `β` to be surjective (`SL2.surjective_of_proj_surjective`);
   - `isRealizable_of_open_surjection` produces `IsRealizable ℚ (SL₂(𝔽₂₃))`.

[`Targets.lean`](Targets.lean) composes this reduction with the 10 open leaf targets in
`sl2_f23_isRealizable_from_targets` with **zero additional `sorry`s**.

## Repository map

| Path | What it is | Status |
|---|---|---|
| `Challenge.lean` | Trusted Mathlib-only target statement (1 deliberate `sorry`) | Frozen |
| `Sl2F23Galois.lean` | `GaloisRealization`, `IsRealizable` (verbatim match to `Challenge.lean`) | *proved (Lean)* |
| `Sl2F23Galois/EmbeddingReduction.lean` | Master global-to-local reduction `sl2_f23_isRealizable_of_local_vanishing` | *proved (Lean)* |
| `Sl2F23Galois/TauCetiInputs.lean` | Tau Ceti theorems restated over `ℚ` (ABHN, Brauer reciprocity, Kummer, embedding obstruction, Rabin) | *proved (Lean)* |
| `Sl2F23Galois/CentralLifting.lean` | `SL₂`, `PSL₂`, center `{±1}`, perfection, automatic properness, archimedean obstruction | *proved (Lean)* |
| `Sl2F23Galois/LocalLiftingTame.lean` | Schur–Zassenhaus odd-order splitting for `SL₂(𝔽ₚ) → PSL₂(𝔽ₚ)` | *proved (Lean)* |
| `Sl2F23Galois/Basic.lean`, `QuotientClosure.lean` | Root action, finite-dimensionality, isomorphism & quotient closure | *proved (Lean)* |
| `Sl2F23Galois/SeparableReduction.lean`, `FrobeniusBridge.lean` | Dedekind Frobenius theorem & stem-field orbit lemmas | *proved (Lean)* |
| `Sl2F23Galois/GaloisCertVerifier.lean` | Discriminant-square criterion, Bézout separability, resolvent orbit bridge | *proved (Lean)* |
| `Sl2F23Galois/Psl23Poly.lean` | Candidate polynomial `f23` / `f23Q`, subset-sum scaffold, mod 17 & mod 73 identities | *proved (Lean)* |
| `Sl2F23Galois/Sl2SnapEndgame.lean` | Alternative Route B faithful degree-48 coset model of `SL₂(𝔽₂₃)` | *proved (Lean)* |
| `Sl2F23Galois/Fidelity/HilbertSymbol.lean` | Machine-checked fidelity check of `TauCeti.hilbertSymbol` vs HassePrinciple | *proved (Lean)* |
| `Targets.lean` | The 10 exact open leaf targets + sorry-free end-to-end assembly | *open* |
| `Solution.lean` | Comparator entry point matching `Challenge.lean` verbatim (inherits `Targets.lean` `sorry`s until closed) | *open* |
| `LEDGER.md` | Machine-generated declaration & axiom audit ledger (`scripts/Ledger.lean`) | Auto-generated |
| `FIDELITY.md` | Fidelity audit of intermediate Tau Ceti definitions + soundness note | Living doc |
| `LESSONS.md` | Battle-tested Lean 4.37 / Tau Ceti / `f₂₃` lessons and dead ends | Living doc |
| `docs/claimed-proof/` | Imported paper proofs & scoping notes from earlier multi-agent work | *unverified claim* |
| `compute/` | Reproducible PARI/GP scripts (+ archived OSCAR/GAP transcripts) with checksums | *computational* |
| `scripts/Audit.lean`, `scripts/Ledger.lean` | CI axiom audit and automated ledger generator | Tooling |

## Dependencies

- Lean `v4.37.0-rc1`.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) at the nightly-verified, security-audited
  tag `main-2026-12-03` (commit `d550c8faf2c31ba057803c8f6ea9b6864684faa4`). See
  [`FIDELITY.md`](FIDELITY.md).
- Mathlib, transitively, at the commit Tau Ceti pins (`9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`).

## Building and auditing

```sh
lake exe cache get        # Mathlib's compiled files
LAKE_CONFIG=$PWD/scripts/lake-cache.toml lake cache get --package TauCeti \
  --service tauceti-trusted --repo TauCetiProject/TauCeti \
  --rev d550c8faf2c31ba057803c8f6ea9b6864684faa4   # Tau Ceti's compiled files
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/Ledger.lean
```

Without the second step, `lake build` compiles Tau Ceti from source, which takes hours. The
`--rev` must match the Tau Ceti commit in `lake-manifest.json`. Downloaded `.olean` files are
trusted cache outputs; for zero-trust final verification, build from source or run `lean4checker`
and `lake comparator --config comparator.json`.

## Contributing

**AI agents: read [`AGENTS.md`](AGENTS.md) and [`LESSONS.md`](LESSONS.md) first.** Never weaken a
statement in `Challenge.lean` or `Targets.lean`.

## License

Apache 2.0 (`LICENSE`). `Sl2F23Galois.lean` and `Challenge.lean` adapt Formal Conjectures
(Apache 2.0). `Sl2F23Galois/Fidelity/HilbertSymbol.lean` quotes one definition from HassePrinciple
(Apache 2.0).
