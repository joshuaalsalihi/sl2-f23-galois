# Mod-$p$ factorizations, integer lifts, and Rabin chains for $f_{23}$

## Claim and status

- **Status:** *computational* (re-run and verified from scratch in PARI/GP 2.19.1, exit code `0`).
- **What these scripts compute:**
  1. `01-modp-certificate-data.gp.txt`: computes the exact factorization of $f_{23} \bmod q$ and Bézout separability certificates over $\mathbb{Z}$ for the two subset-sum primes ($q = 17$: degrees `{1, 23}`, $q = 73$: degrees `{12, 12}`) and for seven good primes realizing all seven Frobenius cycle types (`1.23`, `2^12`, `3^8`, `4^6`, `6^4`, `1^2.11^2`, `12^2`), checks exact Sturm real-root count = 24 inside `(-4000, 4000]`, and tabulates the factorization distribution over all 420 good primes $p \le 3000$.
  2. `02-f23-integer-lifts.gp.txt`: emits and asserts exact integer-lift correction identities (`f23p17 = X * h17Z + 17 * w17Z`, `f23p73 = h73aZ * h73bZ + 73 * w73Z`, and scaled Bézout identities) already transcribed and kernel-checked in `Sl2F23Galois/Psl23Poly.lean`.
  3. `03-rabin-chain.gp.txt`: emits and asserts the full Rabin remainder chain $r_k = X^{q^k} \bmod g$ ($r_0 = X, r_d = X$) and coprimality Bézout pairs for the irreducible factors at `(q, d) = (17, 23)`, `(73, 12)`, and `(41, 11)`. This is the exact input needed to close `T1a` (`Irreducible f23Q`) in Lean via `Sl2F23Galois.rabin_irreducible_iff` (`TauCetiInputs.lean`).
- **What this does NOT establish:**
  - The PARI/GP outputs alone are *computational*, not Lean-verified proofs. Only the subset transcribed into `Sl2F23Galois/Psl23Poly.lean` (the mod-17 and mod-73 product and Bézout identities) is *proved (Lean)*; transcribing the Rabin chains into Lean is open target `T1a`.

## Sources

- Candidate polynomial $f_{23}$: LMFDB field `24.24.112512124088966110749451341353877125075876519162632651056627413464462540232743755253993122150528868116497835159656450811435311428939945814574907834966213868448535754081415725056.1` (defined in Lean in `Sl2F23Galois/Psl23Poly.lean`).

## Software and versions

- `GP/PARI CALCULATOR Version 2.19.1 (released)` (`arm64 running darwin`, GMP-6.3.0 kernel).
- Scripts are named `*.gp.txt` for Principia upload compatibility.

## How to run

```sh
gp -q compute/psl23-modp-and-rabin/01-modp-certificate-data.gp.txt < /dev/null > compute/psl23-modp-and-rabin/01-modp-certificate-data.out.txt
gp -q compute/psl23-modp-and-rabin/02-f23-integer-lifts.gp.txt < /dev/null > compute/psl23-modp-and-rabin/02-f23-integer-lifts.out.txt
gp -q compute/psl23-modp-and-rabin/03-rabin-chain.gp.txt < /dev/null > compute/psl23-modp-and-rabin/03-rabin-chain.out.txt
```

Each script exits `0` iff all assertions pass, ending with:
- `ALL MOD-P CERTIFICATE COMPUTATIONS DONE`
- `ALL INTEGER LIFTS ASSERTED`
- `CHAIN 41 11 OK` / `DONE`

## SHA-256 checksums

```
9f3e206a5b4e82e9f0c1eb244e4316d560aa9115814c6be913fecd742ca4271d  01-modp-certificate-data.gp.txt
3dec3e2fba06b9226f1dbf9196db0387ae07a83498ecc9652bce4a366eae6597  01-modp-certificate-data.out.txt
ba25ee19a42f75b2139700a9f5c49828c3c3bce5cd815cbf09d5a90823d3a6c7  02-f23-integer-lifts.gp.txt
20ad6d01085fe0fee75e73f66ab76b7c6c9ed3dceadeb13b6a76fca808166fe0  02-f23-integer-lifts.out.txt
a4857427b9f5de8eea22be9a7678e63522d9723e995d4680166d888a625c6a27  03-rabin-chain.gp.txt
98540c31e8cc79d11086fa5016e7edd77150cf0f4ebb7c453eab9b0895bbc86f  03-rabin-chain.out.txt
```
