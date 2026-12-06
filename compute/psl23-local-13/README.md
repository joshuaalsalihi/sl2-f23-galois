# Local Hensel Splitting Certificate for `f₂₃` at `q = 13` (Target `T2c-2`)

This folder contains the reproducible PARI/GP 2.19.1 script and output that generate the
local Hensel splitting certificate consumed by `Sl2F23Galois/Psl23Local13.lean` (`decide +kernel`).

## Mathematical summary

At `q = 13`, the polynomial `f₂₃` factors over `ℚ₁₃` into four degree-6 irreducibles (type `(3, 2)^4`).
All 24 roots of `f₂₃` lie in the degree-6 local extension

$$M = \mathbb{Q}_{13}(\sqrt{2}, (2 \cdot 13)^{1/3}) \cong \mathbb{Q}_{13}[\omega, \pi] / (\omega^2 - 2,\, \pi^3 - 26),$$

with exact valuations $e_i = v_\pi(f_{23}'(r_i)) \in \{2, 5\}$ (18 roots with $e_i = 2$ and 6 roots with $e_i = 5$),
$v_\pi(f_{23}(a_i)) \ge 2 e_i + 1 \in \{5, 11\}$, and $\max_{i < j} v_\pi(a_i - a_j) = 1 \le \min(e_i, e_j)$.
Thus precision $B = 4$ ($\bmod\; 13^4 = 28561$, so $m B = 12 \ge 11$) suffices to certify all 24 distinct roots
of `f₂₃` in $\mathcal{O}_M$ via `LocalHenselCertQuad.checkLocalRootsQ`.

Because $E = \mathbb{Q}_{13}((2 \cdot 13)^{1/3})$ has **odd** degree $3$ over $\mathbb{Q}_{13}$, $\zeta_4 \in \mathbb{Q}_{13}$
($5^2 + 1 \equiv 0 \pmod{13}$), and $2$ is a non-square in $\mathbb{F}_{13}$ (hence in $E$), the extension
$N = E(2^{1/4}) / E$ is cyclic Galois of degree $4$ containing $M = E(\sqrt{2})$. Any homomorphism
$\mathrm{Gal}(M/E) \to \mathrm{PSL}_2(\mathbb{F}_{23})$ lifts along $\mathrm{Gal}(N/E) \to \mathrm{Gal}(M/E)$ to
$\mathrm{SL}_2(\mathbb{F}_{23})$, and `LocalOddReduction.finiteInvAt_sl2_23_eq_zero_of_odd_degree_local_lift` kills
`finiteInvAt ℚ v (sl2_23_brauerClass r)`.

## Reproduction

```bash
gp -q < compute/psl23-local-13/01-local-13.gp.txt > compute/psl23-local-13/01-local-13.out.txt
```

Exits `0` only if all 24 approximate roots satisfy the exact `shift_div_q` divisibility, unit-head derivative,
and all $\binom{24}{2} = 276$ pairwise separation identities checked in Lean by `LocalHenselCertQuad.checkLocalRootsQ`.

## Checksums (SHA-256)

| File | SHA-256 |
|---|---|
| `01-local-13.gp.txt` | `71d6f5a65709315ec234b6352c9cd0045738e4c6c62b956ac247f8ef83980752` |
| `01-local-13.out.txt` | `1f872a14501be6a2f7ca23497dbbb0b0d57b41562d6cccfe666c13dc5b386ac6` |
