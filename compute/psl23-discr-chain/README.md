# Euclidean resultant chain: `disc(f₂₃)` is a square (target `T1b`)

## Claim and status

- **Status:** *computational* for this script. The certificate it emits is re-checked by the Lean
  kernel in `Sl2F23Galois/Psl23Discr.lean` (`decide +kernel`, no `native_decide`), which makes
  `Targets.f23_discr_isSquare` *proved (Lean)* once CI is green and the cross-family review is done.
- **What the script computes:** a chain of 23 integer pseudo-divisions starting from
  `(F, G) = (f₂₃, f₂₃')` with formal sizes `(m, n) = (24, 23)`. Each step records `(a, c, d, Q, R)`
  with `a·F = G·Q + c·R` (exact over ℤ), `a = lc(G)^(m-n+1)`, `c = content` of the pseudo-remainder,
  `R` primitive of degree `d`. The script asserts that the product of the step scalars,
  `∏ (c/a)^n · (-1)^(n(m-d)+dn) · g_n^(m-d)`, times the final constant to the power `m`, equals
  `poldisc(f₂₃)` (1729 digits), and that `poldisc(f₂₃) = s²` with `s = sqrtint(poldisc(f₂₃))`
  (865 digits).
- **What it does NOT establish on its own:** the PARI run is not a proof. The proof is the Lean
  module: its checker `ResCert.chain` re-verifies every identity and degree side condition, and
  `ResCert.chain_sound` derives `Res_{24,23}(f, f') = s·s` from Mathlib's resultant lemmas. Mathlib's
  `resultant_deriv` then gives `disc f₂₃ = Res_{24,23}(f, f')` (sign `(-1)^276 = 1`, `f₂₃` monic).

## Sources

- `f₂₃`: LMFDB field `24.24.112…056.1`, the same coefficients as `Sl2F23Galois/Psl23Poly.lean`
  (checked equal to LMFDB's `/download/gp` polynomial on 2026-12-06).

## Software and versions

- `GP/PARI CALCULATOR Version 2.19.1` (arm64, darwin, GMP kernel).

## How to run

```sh
gp -q -s 4G compute/psl23-discr-chain/01-discr-chain.gp.txt < /dev/null > compute/psl23-discr-chain/01-discr-chain.out.txt
```

The script exits `0` iff every assertion passes, and the last line is then
`-- ALL DISCR CHAIN IDENTITIES ASSERTED`. If any assertion fails it prints `-- FAILED: …` and exits `1`.
The output is valid Lean. It is pasted verbatim into the `DiscrData` section of
`Sl2F23Galois/Psl23Discr.lean` and defines `f23List`, `f23dList`, `discrSqrt` and `discrSteps`.
A run takes about 0.1 s.

## SHA-256 checksums

```
387cfbf222420009039f05bc7b83637a2d2110bcac714b2e0a713dcd2e5ee152  01-discr-chain.gp.txt
d544b9103db9fa841a725b30cc8f97cabe2656617ea2b5196ec912bc9b8623e8  01-discr-chain.out.txt
```

(`Sl2F23Galois/Psl23Discr.lean` at the time of writing: `93758c3b88efb1bcfed2a92487b259db1319aa6073ba7035297c21ce83d8e3c4`.)
