# Maximal-order matrix-commutant certificate for `f₂₃` (target `T2b`)

## Claim and status

- **Status:** *computational* for this script. The certificate it emits is re-checked by the Lean
  kernel in `Sl2F23Galois/Psl23Unramified.lean` (`decide +kernel`, zero `native_decide`), which
  together with `Sl2F23Galois/LocalBrauerUnramified.lean` makes
  `Sl2F23Galois.finiteInvAt_f23_unramified_odd_of_iso` *proved (Lean)* (and closes
  `Targets.finiteInvAt_f23_unramified_odd`, pending cross-family review and green CI).
- **What the script computes:** using `K = nfinit([f₂₃, [2, 7, 13, 23, 47, 61, 113]])`, the
  script extracts the `24×24` integer multiplication matrices in `K.zk` (`K.zk[1] = 1`):
  - `Xmat` (`|entry| ≤ 2,645,456`): multiplication by `x` in `K.zk`;
  - `B_0, …, B_23` (`|entry| ≤ 5,247,151`): multiplication by `K.zk[i]` in `K.zk`;
  - `trVec[i] = Tr(B_i)` (`|entry| ≤ 24`);
  - `T_{i,j} = Tr(B_i B_j) = ∑_k trVec[k] · (B_i)_{k,j}` (`|entry| ≤ 125,885,536`,
    `det(T) = K.disc = 2²² · 7¹² · 13¹⁶ · 23³⁴ · 47²² · 61¹² · 113¹⁸`);
  - `d = S[1] = 31191279938 = 2 · 7 · 13 · 23² · 47 · 61 · 113` (largest Smith invariant factor
    of `T`) and `A = d · T⁻¹` (`|entry| ≤ 1,299,642,222`, integral).
  Before printing Lean `List` definitions, the script asserts every exact integer identity
  (`B_i X = X B_i`, `col_0(B_i) = e_i`, `f₂₃(X) e_0 = 0`, `T_{i,j} = ∑_k trVec[k] (B_i)_{k,j}`,
  `T A = d I`, `d = 2 · 7 · 13 · 23² · 47 · 61 · 113`) and the entry bounds needed for
  Kronecker packing with base `W = 2⁶⁸`.
- **What it does NOT establish on its own:** the PARI run is not a proof. The proof is
  `Sl2F23Galois/Psl23Unramified.lean`: `OrderCert.checkCert` re-verifies every identity and
  bound inside Lean's kernel via `decide +kernel`, and `OrderCert.discr_dvd_pow_of_cert`
  proves `NumberField.discr (AdjoinRoot f23Q) ∣ 31191279938^24` via Cayley–Hamilton and
  change-of-basis to `NumberField.RingOfIntegers.basis`.

## Sources

- `f₂₃`: LMFDB field `24.24.112…056.1`, identical coefficients to `Sl2F23Galois/Psl23Poly.lean`.

## Software and versions

- `GP/PARI CALCULATOR Version 2.19.1` (arm64, darwin, GMP kernel).

## How to run

```sh
gp -q -s 4G compute/psl23-maximal-order/01-maximal-order.gp.txt < /dev/null > compute/psl23-maximal-order/01-maximal-order.out.txt
```

The script exits `0` iff every assertion passes, ending with
`-- ALL MAXIMAL ORDER IDENTITIES ASSERTED`. If any assertion fails it prints `-- FAILED: …`
and exits `1`. The output is pasted verbatim into `Sl2F23Galois.MaximalOrderData` in
`Sl2F23Galois/Psl23Unramified.lean`.

## SHA-256 checksums

```
fabc07480e00fd0c0e67b3a467cc0ae30082b3ac768782303735307c5c0bb09f  01-maximal-order.gp.txt
d475db519446a4f9232f6cb58aacd4dc3a4c0da018224e0f465238e97e045cf6  01-maximal-order.out.txt
```
