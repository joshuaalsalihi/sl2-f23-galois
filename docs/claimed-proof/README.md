# Claimed paper proof of `SL₂(𝔽₂₃)` over `ℚ` (imported reference material)

> **Status: *unverified claim* / *argued* / *computational*.**
> The LaTeX writeups in this folder are imported from the project owner's earlier autonomous
> multi-agent Inverse Galois effort so that this Principia project and repository are completely
> self-contained. **None of the paper proofs here has been checked by a human mathematician or by
> an independent cross-model-family reviewer, and the main theorem is not yet proved in Lean.**
> Treat these documents as a mathematical roadmap and candidate proof to be independently audited
> and formalized — never cite them as *proved*.

## Files in this folder

| File | Role | Claimed content | Status |
|---|---|---|---|
| `sl2-flagship-paper.tex`, `sl2-flagship-paper.bib` | Main Route A paper | Realizability of $\mathrm{SL}_2(\mathbb{F}_{23})$ over $\mathbb{Q}$ via a totally real $\mathrm{PSL}_2(\mathbb{F}_{23})$-field $K = \mathbb{Q}[y]/(f_{23})$, local obstruction vanishing at $\infty$ and at all odd ramified primes $\{7, 13, 23, 47, 61, 113\}$, and Brauer reciprocity killing the prime $2$. | *unverified claim* / *argued* |
| `psl23-unconditional-cert.tex`, `psl23-unconditional-cert.bib` | Unconditional $\mathrm{PSL}_2(\mathbb{F}_{23})$ certificate | Proves (via PARI/GP + OSCAR/GAP) that $f_{23}$ is irreducible, totally real, has square field discriminant $\mathrm{disc}(K) = 2^{22}\cdot 7^{12}\cdot 13^{16}\cdot 23^{34}\cdot 47^{22}\cdot 61^{12}\cdot 113^{18}$, has $\mathrm{Gal}(f_{23}/\mathbb{Q}) \in \{\mathrm{PSL}_2(\mathbb{F}_{23}), M_{24}, A_{24}\}$ from 7 Frobenius cycle types, and is separated from $M_{24}, A_{24}$ by a degree-1518 factor of the degree-10626 4-sum resolvent. | *unverified claim* / *computational* |
| `psl23-separator-scoping.tex` | Negative / scoping analysis | Exhaustive analysis showing that no $k \le 3$ subset invariant and no 253-point action separates $\mathrm{PSL}_2(\mathbb{F}_{23})$ from $M_{24}$ and $A_{24}$; the degree-1518 factor of the 4-sum resolvent is minimal on $f_{23}$. | *unverified claim* / *computational* |
| `flagship-roadb-restatement.tex` | Alternative Route B writeup | Explicit degree-48 Kummer lift route (`SL₂(𝔽₂₃)` directly as a faithful degree-48 permutation group on cosets of a subgroup of order 253) — stalled computationally because `bnfinit(K)` timed out after 8h single-threaded / 4h 6-thread parallel. | *argued* / *open* (stalled computationally) |
| `igwriteup.sty` | Shared preamble | Packages and macros the four `.tex` files use: `\F`, `\Q`, `\Z`, `\SL`, `\PSL`, `\Br`, `\Gal`, `\disc`, `\computed`, `\proved`, `\lean`, `\cited`, `\sketch`, the theorem environments, and the biblatex/cleveref setup. Reconstructed, not the original. | build support |
| `refs.bib` | Consolidated bibliography | Union of the two imported `.bib` files plus entries for the internal checkpoints that two writeups cite. All four documents `\addbibresource{refs.bib}`. | build support |
| `Makefile` | Build driver | `make` builds all four PDFs; `make check` additionally fails on undefined citations/references. | build support |

## Building the PDFs

The four documents share `igwriteup.sty` and `refs.bib`, so they must be built from this
directory. Each needs three LaTeX passes around one `biber` pass:

```sh
cd docs/claimed-proof
make            # build all four PDFs
make check      # build, then fail on any undefined citation or reference
make clean      # remove intermediates, keep PDFs
```

`make check` is what CI runs. A missing bib entry does not stop LaTeX: the key silently
becomes `[?]` in the PDF, so `check` promotes those warnings to errors.

Requirements: a TeX distribution with `pdflatex`, `biber`, `biblatex`, `cleveref`,
`booktabs`, `enumitem`, `mathtools`, and `microtype`. `.github/workflows/writeups.yml`
installs the needed TeX Live packages and runs the build on every change under this folder.

## Candidate polynomial $f_{23}$

The candidate polynomial (LMFDB field `24.24.112512124088966110749451341353877125075876519162632651056627413464462540232743755253993122150528868116497835159656450811435311428939945814574907834966213868448535754081415725056.1`) is defined in Lean in `Sl2F23Galois/Psl23Poly.lean` (`f23 : ℤ[X]`, `f23Q : ℚ[X]`) and verified by PARI/GP in `compute/psl23-field-and-local/`.

## Map from the claimed proof to Lean

| Claimed proof step | Lean status | Module / Target |
|---|---|---|
| Global-to-local reduction (`Br(ℚ)` reciprocity at $2$ + ABHN + Kummer $H^2(\mu_2) \hookrightarrow \mathrm{Br}(\mathbb{Q})$ + embedding obstruction + automatic surjectivity of lift by perfection of $\mathrm{SL}_2(\mathbb{F}_{23})$) | *proved (Lean)* | `Sl2F23Galois/EmbeddingReduction.lean` (`sl2_f23_isRealizable_of_local_vanishing`), `Sl2F23Galois/TauCetiInputs.lean`, `Sl2F23Galois/CentralLifting.lean` |
| Odd-order local splitting (Schur–Zassenhaus for odd local groups, e.g. $D_{47} = C_{23}$) | *proved (Lean)* (abstract group level) | `Sl2F23Galois/LocalLiftingTame.lean` (`exists_lift_SL2_of_odd_card`) |
| Mod-17 (`1·23`) and mod-73 (`12·12`) product & Bézout identities for $f_{23}$ + two-prime subset-sum lemma | *proved (Lean)* | `Sl2F23Galois/Psl23Poly.lean` |
| Dedekind Frobenius bridge, discriminant-square criterion, Bézout separability, resolvent orbit bridge | *proved (Lean)* | `Sl2F23Galois/FrobeniusBridge.lean`, `Sl2F23Galois/SeparableReduction.lean`, `Sl2F23Galois/GaloisCertVerifier.lean` |
| Route B faithful degree-48 permutation model of $\mathrm{SL}_2(\mathbb{F}_{23})$ and order-pinning arithmetic | *proved (Lean)* | `Sl2F23Galois/Sl2SnapEndgame.lean` |
| `Irreducible f23Q` (closing the 3 Rabin irreducibility checks at $p = 17, 73$ using Tau Ceti's `Polynomial.rabin_iff_irreducible`) | *open* (immediate!) | `Targets.lean` (`T1a`) |
| `IsSquare (Polynomial.discr f23Q)` | *open* | `Targets.lean` (`T1b`) |
| `GaloisRealization ℚ (PSL2 23)` via `f23Q.SplittingField` (lower bound + degree-1518 4-sum resolvent upper bound, or smaller polynomial) | *open* | `Targets.lean` (`T1c`, implies `T1`) |
| Total reality `NumberField.IsTotallyReal f23Q.SplittingField` | *open* | `Targets.lean` (`T1d`) |
| Archimedean local invariant vanishes for totally real realizations | *open* | `Targets.lean` (`T2a`) |
| Unramified odd prime local invariant vanishes | *open* | `Targets.lean` (`T2b`) |
| Local invariants at the odd ramified primes $\{7, 13, 23, 47, 61, 113\}$ vanish | *open* | `Targets.lean` (`T2c`) |

## Ruled-out dead ends (do not repeat)

1. **Single-prime mod-$p$ irreducibility certificate for $f_{23}$:** impossible, because $\mathrm{disc}(f_{23})$ is a square, forcing $\mathrm{Gal}(f_{23}/\mathbb{Q}) \le A_{24}$, which contains no 24-cycle. Use the two-prime subset-sum route ($p = 17$ and $p = 73$).
2. **Low-degree subset invariants ($k \le 3$) or the 253-point action on $f_{23}$:** `psl23-separator-scoping.tex` reports that $\mathrm{PSL}_2(\mathbb{F}_{23})$, $M_{24}$, and $A_{24}$ are all transitive on 1-, 2-, and 3-subsets (in fact 3-transitive on 24 points), so no $k \le 3$ resolvent separates them. The minimal subset separator is $k = 4$ (degree 10626, splitting with factors of degree 1518).
3. **Natural degree-24 trace form:** for $\ell \equiv 7 \pmod{8}$ (here $\ell = 23$), the trace form of the degree-24 stem field does not detect the $\mathrm{SL}_2(\mathbb{F}_{23})$ obstruction; the $S_4$-coset trace form has degree 253.
4. **Route B via `bnfinit(K)` on $f_{23}$:** `bnfinit` timed out after 8 hours single-threaded and 4 hours 6-thread parallel in PARI/GP. Route A (local–global Brauer obstruction via Tau Ceti) avoids `bnfinit` completely.
5. **Searching for a smaller totally real $\mathrm{PSL}_2(\mathbb{F}_{23})$ polynomial remains viable:** if a totally real $\mathrm{PSL}_2(\mathbb{F}_{23})$ field with much smaller coefficients/discriminant is found, both `T1` and `T2c` become substantially easier in Lean!
