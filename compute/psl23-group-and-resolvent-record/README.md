# Group-theory, local-gap, and 4-sum resolvent record (archived OSCAR/GAP transcripts)

## Claim and status

- **Status:** *unverified claim* / *computational* (archived transcripts from the project owner's earlier autonomous multi-agent Inverse Galois effort; **not** re-run during this setup session because OSCAR is not installed in the setup environment, and **not** yet formalized in Lean).
- **What these scripts claim to compute:**
  1. `02-psl23-lower-bound.jl.txt`: checks irreducibility of $f_{23}$ over $\mathbb{Q}$, squareness of $\mathrm{disc}(f_{23})$ (1729 digits $\Rightarrow G \le A_{24}$), all 7 Frobenius cycle types ($1.23, 2^{12}, 3^8, 4^6, 6^4, 1^2.11^2, 12^2$) across 400 good primes, and GAP's primitive-group classification at degree 24, narrowing $\mathrm{Gal}(f_{23}/\mathbb{Q})$ to $\{\mathrm{PSL}_2(\mathbb{F}_{23}), M_{24}, A_{24}\}$.
  2. `06-psl23-local-gap.jl.txt`: verifies over $\mathrm{SL}_2(\mathbb{F}_{23}) \to \mathrm{PSL}_2(\mathbb{F}_{23})$ that every odd-order subgroup lifts, every $V_4$ configuration has $\zeta = +1$ (while the $C_4$ alternative at $q = 7$ has $\zeta = -1$), and the cyclic $D = I$ cases ($q = 61, 113$) have $\zeta = +1$.
  3. `07a-psl23-foursum-tvec.jl.txt`, `07b-psl23-foursum-newton.jl.txt`, `08-psl23-resolvent-factor.jl.txt`, `09-psl23-foursum-check.jl.txt`: constructs the degree-10626 4-sum resolvent $F \in \mathbb{Z}[X]$ of $f_{23}$ via exact Newton identities, cross-checks $F \bmod p$ directly at a split prime $p = 2147465473$, and factors $F$ over $\mathbb{Z}$ into degrees `{1518, 1518, 1518, 3036, 3036}` (3042.7 s), separating $\mathrm{PSL}_2(\mathbb{F}_{23})$ from $M_{24}$ and $A_{24}$.
- **What this does NOT establish:**
  - It is a computer-algebra calculation in Julia/OSCAR/GAP, **not** a Lean-verified proof.
  - Because the archived `.out.txt` files were produced in an earlier environment (Julia 1.13.4, Oscar 1.8.2, 2026-11-27 to 2026-11-30) and not re-executed here, independent reproduction with OSCAR/GAP (or Lean formalization of `T1c` and `T2c`) is still required before upgrading the status.

## Sources

- Candidate polynomial $f_{23}$: LMFDB field `24.24.112512124088966110749451341353877125075876519162632651056627413464462540232743755253993122150528868116497835159656450811435311428939945814574907834966213868448535754081415725056.1` (defined in Lean in `Sl2F23Galois/Psl23Poly.lean`).
- Referenced in `docs/claimed-proof/psl23-unconditional-cert.tex` and `docs/claimed-proof/sl2-flagship-paper.tex`.

## Software and versions (archived run)

- Julia `1.13.4` with `Oscar 1.8.2` (FLINT + GAP).
- Scripts are named `*.jl.txt` for Principia upload compatibility.

## How to reproduce

In a Julia environment with `Oscar` installed:

```sh
julia compute/psl23-group-and-resolvent-record/02-psl23-lower-bound.jl.txt
julia compute/psl23-group-and-resolvent-record/06-psl23-local-gap.jl.txt
# Full 4-sum resolvent pipeline (~50 min for 08-psl23-resolvent-factor):
julia compute/psl23-group-and-resolvent-record/07a-psl23-foursum-tvec.jl.txt
julia compute/psl23-group-and-resolvent-record/07b-psl23-foursum-newton.jl.txt
julia compute/psl23-group-and-resolvent-record/09-psl23-foursum-check.jl.txt
julia compute/psl23-group-and-resolvent-record/08-psl23-resolvent-factor.jl.txt
```

Each script exits `0` iff all internal assertions pass.

## SHA-256 checksums

```
89aa352424076ee86ee4adfeb5888a784a8a42b8d0c512bf964197bc2d8a54bc  02-psl23-lower-bound.jl.txt
c6ac832f28b9bcd85918a3d4dafbe0e38e10d979097b5f78142b870072ac4a83  02-psl23-lower-bound.out.txt
a1f7b23c8f26500e139e505c0b23093b69e34d981c73e219aec94ebf659c33fe  06-psl23-local-gap.jl.txt
5ed5b5cc513fc205b25749c9def83183495f0c1f52c1312a38692552fe2bf558  06-psl23-local-gap.out.txt
6205cb035325567dad213d129b6a70bf51bf84698feb3d3549b3bacf89a94a66  07a-psl23-foursum-tvec.jl.txt
c53da5704dae2fd0bf31071ac117994718658dd685a67c3a0c2106bf7dc63c01  07a-psl23-foursum-tvec.out.txt
1a6a81a7cbd07dbcac9b979c06dccafddd78a387ba65e58231530bfabfc2da1c  07b-psl23-foursum-newton.jl.txt
52f5fbbb23f0273233eddca637828fca3d5605d2fb246d8399d3cf865a99ed0a  07b-psl23-foursum-newton.out.txt
b7e06708ef2461e051fc6e8c5e5080fed97a6cf557e7c5d33465f366ffd85831  08-psl23-resolvent-factor.jl.txt
e409f531b65f84bbfbf9564162bd51fd67a467cdb0ee37e32664664af850bd7f  08-psl23-resolvent-factor.out.txt
b9fd53112faea119874cdf6f033f5f6f75d5aefca986fb356daa56b1899828e1  09-psl23-foursum-check.jl.txt
8054406d6494d94e21a25c329d8ccfd06a489cac7b2d48b23c66995f0f02fee4  09-psl23-foursum-check.out.txt
```
