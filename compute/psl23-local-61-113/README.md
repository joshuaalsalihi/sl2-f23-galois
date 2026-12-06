# Local Hensel splitting certificates for `f₂₃` at `q = 61` and `q = 113` (target `T2c-4`)

## Claim and status

- **Status:** *computational* for this script. The certificate it emits (~1.3 KB) is re-checked by
  the Lean kernel in `Sl2F23Galois/Psl23Local61_113.lean` (`decide +kernel`, zero `native_decide`),
  which proves `Sl2F23Galois.finiteInvAt_f23_at_61_113_of_iso` and discharges
  `Targets.finiteInvAt_f23_at_61_113` (pending cross-family review and green CI).
- **What the script computes:**
  - At `q = 61`: 24 approximate roots `a_1, …, a_24 ∈ (ℤ/61⁴ℤ)[π]/(π² - 61)` and exponents
    `e_i ∈ {1, 3}` (48 integers of ≤ 8 digits).
  - At `q = 113`: 24 approximate roots `a_1, …, a_24 ∈ (ℤ/113²ℤ)[π]/(π⁴ - 3·113)` and exponents
    `e_i = 3` (96 integers of ≤ 5 digits).
  - Asserts via exact `shiftDivQ` iteration that for every root `i`,
    `π^(2 e_i + 1) ∣ f₂₃(a_i)`, `f₂₃'(a_i) = π^(e_i) · (unit)`, and for every `i < j`,
    `a_i - a_j = π^(d_ij) · (unit)` with `d_ij ≤ min(e_i, e_j)`, with `m · B = 8 ≥ 2 · max(e_i) + 1`.
- **What it does NOT establish on its own:** the PARI run is not a proof. The proof is
  `Sl2F23Galois/Psl23Local61_113.lean`, which re-verifies every root and pairwise separation via
  `decide +kernel`, lifts the 24 roots to distinct exact roots in `ℚ_61(√61)` and
  `ℚ_113((3·113)^(1/4))` via `Polynomial.exists_isRoot_sub_mem` on the rescaled Taylor polynomial,
  lifts the cyclic local Galois images along the Kummer extensions `ℚ_61(61^(1/4))` (`C₄ → C₂`)
  and `ℚ_113((3·113)^(1/8))` (`C₈ → C₄`), and closes `finiteInvAt = 0` via
  `LocalBrauerBridge.finiteInvAt_sl2_23_eq_zero_of_exists_local_lift`.

## Sources

- `f₂₃`: LMFDB field `24.24.112…056.1`, identical coefficients to `Sl2F23Galois/Psl23Poly.lean`.

## Software and versions

- `GP/PARI CALCULATOR Version 2.19.1` (arm64, darwin, GMP kernel).

## How to run

```sh
gp -q -s 4G compute/psl23-local-61-113/01-local-61-113.gp.txt < /dev/null > compute/psl23-local-61-113/01-local-61-113.out.txt
```

Exits `0` iff every assertion passes, ending with
`-- ALL LOCAL 61 AND 113 HENSEL IDENTITIES ASSERTED`. Exits `1` with `-- FAILED: …` otherwise.

## SHA-256 checksums

```
ad92bcd718fa9c340ce25062257b7fa11d1ff7c5be8e67e0cce6294198aa8c4d  01-local-61-113.gp.txt
5889386faf176745954524f43fa5ac0dce036ff0426fdc6811f1ca81a9a2f0ae  01-local-61-113.out.txt
```
