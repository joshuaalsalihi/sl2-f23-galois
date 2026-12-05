# Field discriminant, maximal order, total reality, and local ramification of $f_{23}$

## Claim and status

- **Status:** *computational* (re-run and verified from scratch in PARI/GP 2.19.1, exit code `0`).
- **What these scripts compute:**
  1. `01-psl23-disc.gp.txt`: computes the maximal order and field discriminant of $K = \mathbb{Q}[y]/(f_{23})$ unconditionally via PARI's round-4 algorithm (`nfdisc`, `nfinit`, `nfcertify`), verifying:
     - $f_{23}$ is irreducible over $\mathbb{Q}$ (`polisirreducible`);
     - $\mathrm{disc}(K) = 2^{22}\cdot 7^{12}\cdot 13^{16}\cdot 23^{34}\cdot 47^{22}\cdot 61^{12}\cdot 113^{18}$ (a perfect square, so $\mathrm{Gal}(f_{23}/\mathbb{Q}) \le A_{24}$);
     - `nfcertify(nfinit(f)) = []` (maximal order certified unconditionally), so the ramified primes of $K$ are **exactly** $\{2, 7, 13, 23, 47, 61, 113\}$;
     - `polredbest(f)` returns $f$ itself (max coefficient 70 digits, all 24 roots real with $|\alpha| \le 3363.73$).
  2. `02-psl23-local-crosscheck.gp.txt`: independently verifies:
     - the maximal-order discriminant agrees with script 01;
     - exact ramification/inertia types $(e, f)$ at all seven ramified primes:
       - $q = 2, 23, 47$: $(23, 1)(1, 1)$;
       - $q = 7$: $(2, 2)^6$;
       - $q = 13$: $(3, 2)^4$;
       - $q = 61$: $(2, 1)^{12}$;
       - $q = 113$: $(4, 1)^6$;
     - exact Sturm root count `polsturm(f) = 24` inside `(-4000, 4000]` (total reality);
     - $7$ splits completely in $K(\sqrt{7})$ (12 primes of type $(2, 2)$ in the degree-48 compositum), forcing $\sqrt{7} \in K_{\mathfrak{P}}$ for every $\mathfrak{P} \mid 7$ and hence local decomposition group $D_7 = V_4$ (not $C_4$).
- **What this does NOT establish:**
  - This is a PARI/GP computer-algebra verification, **not** a Lean-verified proof. Formalizing these facts in Lean corresponds to open targets `T1a`, `T1b`, `T1d`, `T2b`, and `T2c` in `Targets.lean`.
  - It does not determine the Galois group $\mathrm{Gal}(f_{23}/\mathbb{Q}) \cong \mathrm{PSL}_2(\mathbb{F}_{23})$ (see `compute/psl23-group-and-resolvent-record/` and target `T1c`).

## Sources

- Candidate polynomial $f_{23}$: LMFDB field `24.24.112512124088966110749451341353877125075876519162632651056627413464462540232743755253993122150528868116497835159656450811435311428939945814574907834966213868448535754081415725056.1` (defined in Lean in `Sl2F23Galois/Psl23Poly.lean`).

## Software and versions

- `GP/PARI CALCULATOR Version 2.19.1 (released)` (`arm64 running darwin`, GMP-6.3.0 kernel).
- Scripts are named `*.gp.txt` for Principia upload compatibility.

## How to run

```sh
gp -q compute/psl23-field-and-local/01-psl23-disc.gp.txt < /dev/null > compute/psl23-field-and-local/01-psl23-disc.out.txt
gp -q compute/psl23-field-and-local/02-psl23-local-crosscheck.gp.txt < /dev/null > compute/psl23-field-and-local/02-psl23-local-crosscheck.out.txt
```

Each script exits `0` iff all internal assertions pass, ending with:
- `ALL DISCRIMINANT COMPUTATIONS DONE (UNCONDITIONAL)`
- `ALL LOCAL FIELD CROSS-CHECKS DONE (UNCONDITIONAL)`

## SHA-256 checksums

```
1cc84627e66b2a4b2b5d492d0fa009c23d69f05dedf72c12e4ae82584c7fa52e  01-psl23-disc.gp.txt
217b04fbdcbb5c9fbbbeca474f5bfe3d21b5f42050775a09c5abfe1c7d8441a8  01-psl23-disc.out.txt
45bd69c5460847662d6526e622686065e4f682c0b990f16cc9c0db0fbb055807  02-psl23-local-crosscheck.gp.txt
da0d7ebc373032d5fbb569fba27010f81edb6ecff9042daaa31f53f29de4db28  02-psl23-local-crosscheck.out.txt
```
