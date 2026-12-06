# Exact degree-11 factorization certificate for `f₂₃` over `𝒪_K ⊗ 𝒪_K` (target `T1c`)

## Claim and status

- **Status:** *computational* for this script. The certificate it emits (`Sl2F23Galois/Psl23Factor11Data.lean`)
  is independently re-checked inside Lean's kernel in `Sl2F23Galois/Psl23Factor11Cert.lean` (`decide +kernel`,
  zero `native_decide`) and proved algebraically sound over `ℤ` and `f23Q.SplittingField` in
  `Sl2F23Galois/Psl23Factor11.lean`. Together with `Sl2F23Galois/BurnsidePrimeDegree.lean`,
  `Sl2F23Galois/Psl23Identification.lean`, `Sl2F23Galois/Psl23GaloisGroup.lean`, and the existing
  lower-bound / alternating modules (`T1a`, `T1b`, `Psl23Frobenius`), this makes
  `Sl2F23Galois.f23_splittingField_galoisGroup_proved` (and `Targets.f23_splittingField_galoisGroup`)
  *proved (Lean)* (pending cross-family review and green CI).
- **What the script computes:** starting solely from the degree-24 polynomial `f₂₃` and five primes
  splitting completely in `K = ℚ[y]/(f₂₃)`:
  1. Computes an LLL-reduced `ℤ`-basis `ω₀ = 1, ω₁ = y, ω₂, …, ω₂₃` of `𝒪_K` and its `24` integer
     multiplication matrices `B₀, …, B₂₃` (`|entry| ≤ 5,247,151`, `B₀ = I`, exact Horner check
     `f₂₃(B₁) e₀ = 0`).
  2. Recovers the exact integral degree-11 numerator polynomial
     `N₁₁(X) = d₂ X¹¹ + ∑_{k=0}^{10} C_k X^k ∈ (𝒪_K ⊗_ℤ 𝒪_K)[X]` (represented as `24 × 24` integer
     matrices `C₀, …, C₁₀` with common denominator `d₂ = 31191279938`) for the degree-11 factor of
     `f₂₃(X) / ((X - y₁)(X - y₂))` over the two-root field `ℚ(y₁, y₂)` (corresponding to the two
     non-trivial orbits of size 11 of a point-pair stabilizer in `PSL₂(𝔽₂₃)` acting on `ℙ¹(𝔽₂₃)`).
  3. Computes exact `ℓ¹`-norm bounds (`maxBound` has 120 decimal digits) on every coefficient matrix of
     `E(X) = (y₁ - y₂) · ((X - y₁)(X - y₂) N₁₁(X) N₁₁ᵀ(X) - d₂² f₂₃(X)) ∈ (𝒪_K ⊗_ℤ 𝒪_K)[X]`.
  4. Uses five primes splitting completely in `K` (`33203` and four 31-digit primes) whose composite
     product `M` has 125 decimal digits (`M > 2 · maxBound` and `M > 48 · maxB²`) to build CRT-lifted
     `rList` (24 roots mod `M`), `Vmat` (`V[i,a] = ω_a(r_i) mod M`), and `Wmat = Vmat⁻¹ mod M`.
  5. Asserts every ring identity (`W V ≡ I`, `V W ≡ I`, `V[:,0] = 1`, `V[:,1] = r`, `f₂₃(r_i) ≡ 0`,
     `V B_a ≡ diag(V[:,a]) V`) and all `276` off-diagonal polynomial factorizations
     `(X - r_i)(X - r_j) N₁₁(r_i, r_j; X) N₁₁(r_j, r_i; X) ≡ d₂² f₂₃(X) (mod M)`.
  6. Writes `/tmp/Psl23Factor11Data.repro.lean`, which matches `Sl2F23Galois/Psl23Factor11Data.lean`
     byte-for-byte.
- **What it does NOT establish on its own:** the PARI run is not a proof. The proof is entirely in Lean:
  `Sl2F23Galois/Psl23Factor11Cert.lean` re-checks all matrix/CRT/bound/factorization identities in the
  Lean kernel (`decide +kernel`), and `Sl2F23Galois/Psl23Factor11.lean` lifts the mod-`M` identities to
  exact identities over `ℤ` via `ℓ¹ < M` and proves `Sl2F23Galois.f23_gal_stabilizer_not_two_transitive`
  (showing the Galois point stabilizer of a root of `f₂₃` cannot act 2-transitively on the remaining 23 roots).

## Sources

- `f₂₃`: LMFDB field `24.24.112…056.1`, identical coefficients to `Sl2F23Galois/Psl23Poly.lean`.

## Software and versions

- `GP/PARI CALCULATOR Version 2.19.1 (released)` (`arm64` darwin, `aarch64/GMP-6.3.0` kernel, 64-bit).

## How to run

```sh
gp -q compute/psl23-factor11/01-psl23-factor11-cert.gp.txt < /dev/null > compute/psl23-factor11/01-psl23-factor11-cert.out.txt
diff -u Sl2F23Galois/Psl23Factor11Data.lean /tmp/Psl23Factor11Data.repro.lean
```

Runtime is ~45 seconds. The script exits `0` iff every assertion passes, ending with
`-- ALL FACTOR11 CERTIFICATE IDENTITIES ASSERTED`, and the `diff` exits `0` with empty output.
If any assertion fails, the script prints `-- FAILED: …` and exits `1`.

## Expected output

Transcript stored in `compute/psl23-factor11/01-psl23-factor11-cert.out.txt`:

```text
maxB = 5247151
C_R  = 5280977
C_y  = 2661981
d2   = 31191279938
Recovered all 11 exact integral matrices C_0..C_10.
maxBound digits = 120
M digits        = 125
ALL 276 OFF-DIAGONAL CRT FACTORIZATIONS AND RING IDENTITIES ASSERTED MOD M.
-- ALL FACTOR11 CERTIFICATE IDENTITIES ASSERTED
```

## SHA-256 checksums

```
0ad3bef8ed01ebf01e4c14942bcfc50b7ccfd6f84a3a8882acebaffe61244f70  01-psl23-factor11-cert.gp.txt
386cf01004b1b47e3cd8bd31b818416c0b16ef484df8ea7b6123895776da0c69  01-psl23-factor11-cert.out.txt
e20f10f6cdf851fe2ebe1089deec0999284ef1f94bcadbc00eb8f33373f745d9  ../../Sl2F23Galois/Psl23Factor11Data.lean
```
