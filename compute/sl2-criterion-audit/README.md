# Independent audit of `prop:criterion23` (local lifting criterion for `f₂₃`)

**Auditor model family: DeepSeek** (distinct from the Anthropic Claude and Google Gemini
families that produced the claim). Date: 2026-12-09. No CAS used (no GAP/OSCAR/Magma/
Sage/PARI): everything is exact integer arithmetic in `ℤ/23` in plain Python 3.

The DeepSeek session stopped before finishing. Anthropic Claude (Claude Code) finished it at the
owner's request on 2026-12-09. That session:
- corrected the missing-path finding and its reproduction block below, which were stale;
- added the `.out` checksum;
- recorded the result in Research Notes §6.

The script and output are unchanged from the DeepSeek version. Three fixes to the script (listed
under "Corrections") had been made earlier by the same Claude Code session, and the DeepSeek
version kept them.

**Status:** *computational*. Supplementary only: every leaf target in `Targets.lean` is already
*proved (Lean)* by other means (T2c-1 … T2c-4), and nothing in the Lean library depends on this
folder.

## What is being audited

`prop:criterion23` of `docs/claimed-proof/sl2-flagship-paper.tex`:

> all candidate local groups remaining after the q=7 resolution have criterion value
> ζ=+1: 36, 6, 5566, 506, 2 and 8 configurations for q=7,13,23,47,61,113 respectively.
> Consequently all odd local invariants vanish.

The cited script `compute/sl2-1mod8-7mod8-criterion/04-psl23-criterion.jl` **does not exist**
in this repository and has never existed in its git history (see below).

What the script computes: for a tame local group `D = <tau> ⋊ <sigma> ≤ PSL₂(𝔽₂₃)` with
`sigma tau sigma⁻¹ = tau^q`, let `g2` generate the 2-part of `<tau>`, take lifts `h2`, `hsig` to
`SL₂(𝔽₂₃)`, and put `zeta = hsig · h2 · hsig⁻¹ · h2^(−q)`.

What it does **not** establish:
- It does not compute any decomposition group from `f₂₃`. The local groups are taken from the
  paper. At `q = 7` the choice `V₄` over `C₄` is settled in `compute/psl23-local-7/` and
  `Psl23Local7.lean`.
- It does not prove that `zeta = +I` is equivalent to vanishing of the local invariant. That is
  `thm:local` of the paper, an *unverified claim* here.
- It models `D₂₃` as `C₂₃`. The true decomposition group is `C₂₃ ⋊ C₁₁`, of order 253 (Research
  Notes §6, 2026-12-06 claimed-proof audit). Both have odd order, so `g2 = 1` and `zeta = +I`
  either way.

## Files

| file | sha256 |
|---|---|
| `01-criterion-audit.py.txt` | `72a508df33ae7ede3efdce107bc718379169c7f44decfabdbd0c26ccdbfb0d27` |
| `01-criterion-audit.out.txt` | `08e4a09e352d278037e21bc94a3d89ab3179060923729cc644fc26fbd399057d` |

Replay:

```sh
python3 -I compute/sl2-criterion-audit/01-criterion-audit.py.txt > compute/sl2-criterion-audit/01-criterion-audit.out.txt
```

It takes under a second. It exits `0` if and only if every assertion passes, and the last line is
`AUDIT: prop:criterion23 CONFIRMED (independently, no CAS).` The output is byte-identical under
CPython 3.9.6 and 3.15.2.

## Verdict

**The mathematical content of `prop:criterion23` HOLDS.** Independently reproduced:

- `ζ = +1` at all six primes `q = 7, 13, 23, 47, 61, 113`, for every admissible
  `(g₂, g_σ)` configuration, independent of the four choices of lifts `h₂, h_σ ↦ ±h₂, ±h_σ`;
- the `q = 7` dichotomy `V₄ ↦ +1` vs `C₄ ↦ −1`, reproduced exactly;
- `ζ` is constant on the Frobenius coset `g_σ·I(D)` at the tame primes checked. This is the
  well-definedness input to `thm:local`.

**The configuration counts are not a defect of the claim** (corrected 2026-12-09): this script
counts one representative per conjugacy class, which is *not* the paper's convention. The parallel
Google Gemini / Antigravity audit reproduces `6, 5566, 506, 2, 8` exactly under the convention
"all `(g₂, g_σ)`, with `g₂` over the inertia and `g_σ` over the whole local group". The only real
count defect is `36` vs `12` at `q = 7`: `prop:criterion23` says 36, the following paragraph says
"all twelve configurations", and 12 is the true count. Further defects:

1. **`q = 23` group.** This script models `D₂₃` as `C₂₃`; the true group is `C₂₃ ⋊ C₁₁` of order
   253. The `ζ = +1` conclusion is unaffected: 253 is odd, so `g₂ = 1` regardless.
2. **`q = 13` is `C₆`, not `D₃`.** Since `13 ≡ 1 (mod 3)`, Frobenius acts trivially on the `C₃`
   inertia, so the local group is `C₆` (not `D₃ = S₃`, as one might guess). Its preimage in
   `SL₂(𝔽₂₃)` is cyclic `C₁₂`, which does **not** split. So `q = 13` is solvable *not* by a
   subgroup lift but only by the vanishing of the class. The two are genuinely different here.
3. **`06-psl23-local-gap.jl` never computes `q = 13`.** The script is archived as
   `compute/psl23-group-and-resolvent-record/06-psl23-local-gap.jl.txt`. Its loop filters on
   `Int(o) % 2 == 1`, so the order-6 group is skipped, and the `q = 13` case appears only in a
   `println` string. Its assertion is true (verified here), but it is not what the script checks.
4. **Cited paths.** None of the 25 distinct `compute/…` file paths cited by the flagship paper
   exists at the cited path, in the working tree or anywhere in git history.
   - **5 exist under other names.** The paper's `psl23-unconditional-cert/` files `01`, `02`, `06`,
     `08` and `09` are archived as
     `psl23-field-and-local/01-psl23-disc.gp.txt` and
     `psl23-group-and-resolvent-record/{02,06,08,09}-….jl.txt`.
   - **20 exist nowhere.** These include `psl23-unconditional-cert/10-psl23-galois-group.jl`, the
     cited `04-psl23-criterion.jl`, and the entire `sl2-1mod8-7mod8-criterion/`,
     `sl2-lifting-structure/`, `sl2-regular-upgrade/` and `galois-cert-verifier/` directories.

## Corrections made to the first draft of the script (2026-12-09, before any commit)

1. The draft claimed the preimage of `D₁₃` is `C₂ × S₃` and contains a copy of `D₃`. This is false.
   `SL₂(𝔽₂₃)` has `−I` as its only involution, so it contains no `S₃`. The script now asserts
   that `D₁₃` is abelian of order 6 and that its preimage is cyclic `C₁₂`.
2. Subgroup counts divided by `ord − 1` instead of `φ(ord)`, which printed 168 `C₄` subgroups at
   `q = 113`. The count now printed is 253.
3. A vacuous `assert … or True` is now a real check that `(1 − q) ≡ 0 (mod 2·ord g2)`.

## Reproduction of the missing-path finding

```
$ git log --all --pretty=format: --name-only | grep -o '^compute/[^/]*/' | sort -u
compute/psl23-discr-chain/
compute/psl23-factor11/
compute/psl23-field-and-local/
compute/psl23-frobenius-rabin/
compute/psl23-group-and-resolvent-record/
compute/psl23-local-13/
compute/psl23-local-61-113/
compute/psl23-local-7/
compute/psl23-maximal-order/
compute/psl23-modp-and-rabin/
```

The list above is as of `83bef62`, without this folder. None of the paper's cited directories
(`psl23-unconditional-cert/`, `sl2-1mod8-7mod8-criterion/`, `sl2-lifting-structure/`,
`sl2-regular-upgrade/`, `galois-cert-verifier/`) appears in it. To list the cited paths:

```
$ grep -o 'compute/[A-Za-z0-9_./-]*' docs/claimed-proof/sl2-flagship-paper.tex | sort -u
```
