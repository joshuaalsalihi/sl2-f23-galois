# Frobenius cycle types of `f₂₃`: mod-`p` factorizations and Rabin certificates (`T1c`, lower part)

## Claim and status

- **Status:** *computational* for this script. The certificate it emits is re-checked by the Lean
  kernel in `Sl2F23Galois/Psl23Frobenius.lean` (`decide +kernel`, no `native_decide`). That module
  proves the seven cycle types and `6072 ∣ |Gal(f₂₃/ℚ)|` (*proved (Lean)* once CI is green and a
  cross-family review is done).
- **What the script computes:** for each `p ∈ {17, 131, 11, 29, 59, 41, 73}`, the factorization of
  `f₂₃ mod p` into monic irreducibles. The degree types are `1·23`, `2^12`, `3^8`, `4^6`,
  `6^4`, `1^2·11^2` and `12^2`. For every factor `g` of degree `d ≥ 2` it also computes a Rabin certificate:
  the power table of `X` up to `X^p mod g`, the power table of `X^p`, the Frobenius chain
  `X^(p^k) mod g` for `k ≤ d` (ending at `X`), and Bézout pairs showing `gcd(g, X^(p^(d/s)) − X) = 1`
  for each prime `s ∣ d`. It asserts every identity it prints.
- **What it does NOT establish on its own:** the PARI run is not a proof. The Lean checker
  `FrobCert.primeOK` re-verifies the product identity, every Rabin certificate and the pairwise
  distinctness of the factors. Dedekind's theorem (`FrobeniusBridge.lean`) then supplies the Frobenius
  elements. No group classification is involved.

## Sources

- `f₂₃`: LMFDB field `24.24.112…056.1`, the same coefficients as `Sl2F23Galois/Psl23Poly.lean`.
- Primes: the record `compute/psl23-modp-and-rabin/01-modp-certificate-data.out.txt`, section B.

## Software and versions

- `GP/PARI CALCULATOR Version 2.19.1` (arm64, darwin, GMP kernel).

## How to run

```sh
gp -q -s 1G compute/psl23-frobenius-rabin/01-frobenius-rabin.gp.txt < /dev/null > compute/psl23-frobenius-rabin/01-frobenius-rabin.out.txt
```

The script exits `0` iff every assertion passes, and the last line is then
`-- ALL FROBENIUS RABIN CERTIFICATES ASSERTED`. If any assertion fails it prints `-- FAILED: …` and exits
`1` (negative test done). The output is valid Lean. It is pasted verbatim into the `FrobData` section of
`Sl2F23Galois/Psl23Frobenius.lean`. A run takes about 0.1 s.

## SHA-256 checksums

```
60f4f59094c6b683c2cc98ac2c0a3f89455ba6bcd28b7a964e7529672cd1cd0c  01-frobenius-rabin.gp.txt
f3b7d77d077041b09eb2e9d9a5e81a2d9217fb8f4e41f1895ab95fdbdbbe8784  01-frobenius-rabin.out.txt
```
