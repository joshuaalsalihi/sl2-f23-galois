# Local Hensel splitting certificate for `f₂₃` at `q = 7` (target `T2c-3`)

## Claim and status

- **Status:** *computational* for this script. The certificate it emits (< 1 KB) is re-checked by
  the Lean kernel in `Sl2F23Galois/Psl23Local7.lean` (`decide +kernel`, zero `native_decide`),
  which proves `Sl2F23Galois.finiteInvAt_f23_at_7_of_iso` and discharges
  `Targets.finiteInvAt_f23_at_7`. Cross-family review **holds** (Anthropic Claude, 2026-12-09,
  Research Notes §6) and CI is green, so the target is *proved (Lean)*.
- **What the script computes:**
  - Factors `f₂₃` over `ℚ₇` into 6 irreducible quartics (`factorpadic`), solves each quartic via
    its Ferrari cubic resolvent over `ℚ₇`, and extracts all 24 approximate roots
    `a_1, …, a_24 ∈ (ℤ / 7⁶ ℤ)[i, π] / (i² + 1, π² - 7)` (`7⁶ = 117649`) together with exact
    derivative valuations `e_j = v_π(f₂₃'(r_j)) ∈ {1, 3, 5}`.
  - Asserts via exact `divPi` iteration (`π · eval(divPi x) = eval(x)`) that for every root `j`:
    `2 e_j + 1 ≤ 12`, `π^(2 e_j + 1) ∣ f₂₃(a_j)`, and `f₂₃'(a_j) = π^(e_j) · (unit)` (where
    `(u₀ + u₁ i) + (v₀ + v₁ i) π` is a unit whenever `7 ∤ (u₀² + u₁²)`).
  - Asserts for every pair `j < k` (`276` pairs) that `a_j - a_k = π^(d_jk) · (unit)` with
    `d_jk ≤ min(e_j, e_k)`.
  - Asserts for root 1 (`e_1 = 1`) that `7 ∤ a₁` and `7 ∤ (b₀² + b₁²)`, ensuring that the lifted
    root `r_1 ∈ M = ℚ₇(i, √7)` is not fixed by any non-identity element of `Gal(M/ℚ₇) ≅ V₄`.
- **What it does NOT establish on its own:** the PARI run is not a proof. The proof is
  `Sl2F23Galois/Psl23Local7.lean`, which re-verifies every root and pairwise separation via
  `decide +kernel`, lifts the 24 roots to distinct exact roots in `M = ℚ₇(i, √7)` via
  `Polynomial.exists_isRoot_sub_mem` on the rescaled Taylor polynomial, proves `Gal(M/ℚ₇) ≅ V₄`
  injects into `PSL₂(𝔽₂₃)`, constructs the explicit Eisenstein `Q₈`-extension
  `N = M(√(7 - 14i - 6√7 - 3i√7)) / ℚ₇` with Witt automorphisms using Hensel `√(-5) ∈ ℚ₇`,
  lifts `Gal(M/ℚ₇) ↪ PSL₂(𝔽₂₃)` along `Gal(N/ℚ₇) ≅ Q₈ → V₄` to `SL₂(𝔽₂₃)`, and closes
  `finiteInvAt = 0` via `LocalBrauerBridge.finiteInvAt_sl2_23_eq_zero_of_exists_local_lift`.

## Sources

- `f₂₃`: LMFDB field `24.24.112…056.1`, identical coefficients to `Sl2F23Galois/Psl23Poly.lean`.

## Software and versions

- `GP/PARI CALCULATOR Version 2.19.1 (released)` (`arm64` darwin, `aarch64/GMP-6.3.0` kernel, 64-bit).

## How to run

```sh
gp -q compute/psl23-local-7/01-local-7.gp.txt < /dev/null > compute/psl23-local-7/01-local-7.out.txt
```

Exits `0` iff every assertion passes, ending with `-- ALL LOCAL 7 HENSEL IDENTITIES ASSERTED`.
Exits `1` with `-- FAILED: …` otherwise. The `roots7` definition is pasted verbatim into
`Sl2F23Galois/Psl23Local7.lean`.

## SHA-256 checksums

```
9a12c92e38b24b1038ab6e7d6dd1bef0ac5b556dda7abf83339a445a6c6b129a  01-local-7.gp.txt
62aec3db8d388ccaa73cd6d8913e1a46a016bc8c1ae965fdbfef1309bddfcbe0  01-local-7.out.txt
```
