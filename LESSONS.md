# Operational Lessons Learned (`sl2-f23-galois`)

Hard-won Lean 4.37, Mathlib, Tau Ceti, PARI/GP, and mathematical lessons collected from prior
Inverse Galois work and this repository's build. Read before writing code or scripts so we never
pay the same debugging cost twice.

## Lean 4.37 / Mathlib / Tau Ceti gotchas

1. **Rational algebra diamond (`GaloisRealization.to_algebra` vs `DivisionRing.toRatAlgebra`):**
   `GaloisRealization ℚ G` stores an explicit `to_algebra : Algebra ℚ L`, while Mathlib lemmas on
   `NumberField.IsTotallyReal` or `CharZero` expect `DivisionRing.toRatAlgebra`. They are equal
   by `Subsingleton.elim` once `[CharZero L]` is in scope:
   ```lean
   have hAeq : hA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
   subst hAeq
   ```
   (See `Sl2F23Galois/CentralLifting.lean:534`.)

2. **Scoped `CommGroup` from `IsMulCommutative` (Tau Ceti embedding cohomology):**
   `TauCeti.FiniteEmbeddingProblem.isMulCommutative_ker` provides `IsMulCommutative P.α.ker`, NOT
   `CommGroup P.α.ker` directly. Add `open scoped IsMulCommutative` so typeclass synthesis finds
   `CommGroup P.α.ker` and `AddCommGroup (Additive P.α.ker)`.

3. **Keep `FiniteEmbeddingProblem` wrappers `abbrev` and avoid `let P := ...`:**
   If `sl2_23_embeddingProblem` is a `def` or bound via `let P := ...`, typeclass synthesis will
   not reduce `P.E` to `SL2 23` and will fail to find `TopologicalSpace P.E` / `Neg P.E`. Use
   `abbrev` and spell `(sl2_23_embeddingProblem r)` directly.

4. **Lean 4.37 `commutatorElement` notation:**
   `⁅x, y⁆` requires `open scoped commutatorElement`.

5. **Lean 4.37 `GaloisGroup` acting on `𝓞 L`:**
   `smul_sub` / `smul_add` on `Gal(L/ℚ)` acting on `𝓞 L` may fail to unify. Prove element
   equalities in `𝓞 L` via `apply Subtype.ext; change ...; simp [map_sub]` (see
   `Sl2F23Galois/FrobeniusBridge.lean`).

6. **Rabin irreducibility IS public in Tau Ceti:**
   Earlier work was blocked on `Irreducible f23Q` only because its Rabin lemma was `private`.
   Tau Ceti (`main-2026-12-03`) exports `Polynomial.rabin_iff_irreducible`, restated in
   `Sl2F23Galois/TauCetiInputs.lean` as `Sl2F23Galois.rabin_irreducible_iff`.

7. **Polynomial mod-$p$ identities — use integer correction form, NOT `ring_nf + reduce_mod_char`:**
   Running `ring_nf` followed by `reduce_mod_char` on degree-24 polynomials over `ZMod p` blows
   up heartbeats. Instead, prove an exact **integer** polynomial identity
   `f_red = g * h + p * W` (for the canonical `[0, p)` reduction `f_red`, NOT raw `f`!) using
   `ring` over `ℤ[X]`, then map to `(ZMod p)[X]` where `C (p : ZMod p) = 0`. See
   `Sl2F23Galois/Psl23Poly.lean` and `compute/psl23-modp-and-rabin/02-f23-integer-lifts.gp.txt`.

8. **Never import `Challenge.lean` alongside `Sl2F23Galois.lean`:**
   `Challenge.lean` intentionally duplicates `Sl2F23Galois.GaloisRealization` and
   `Sl2F23Galois.IsRealizable` verbatim so that it imports ONLY Mathlib (for Comparator). Importing
   both in one file causes duplicate-declaration errors. Use `Sl2F23Galois` everywhere in the
   library and `Targets.lean`; only Comparator reads `Challenge.lean` and `Solution.lean` side by
   side.

9. **No `native_decide`, no `sorry` in `Sl2F23Galois.*`, and no duplicate top-level names:**
   `scripts/Audit.lean` rejects `Lean.ofReduceBool` (`native_decide`) and `sorryAx`. Keep all
   verified lemmas in `Sl2F23Galois.*` sorry-free and avoid shadowing declaration names across
   sibling modules.

10. **Keep `lakefile.toml`, `scripts/Audit.lean`, and `scripts/Ledger.lean` in sync:**
    Whenever you add a new module under `Sl2F23Galois/`, add it to all three files and verify
    `lake build && lake env lean scripts/Audit.lean` passes before pushing.

11. **Zero-duplication kernel `rfl` certificates for `(ZMod p)[X]` Rabin irreducibility:**
    In Lean 4's call-by-name WHNF kernel reducer, nested `let`-bindings or recursive modular
    exponentiation (`base' := mulMod base base`, `remAsc` folding `stepMod`) duplicate intermediate
    terms exponentially and hit `maxRecDepth`. Instead, use explicit concrete `List ℕ` witnesses:
    verify `a * b ≡ G * q + r (mod p)` via `PolyZModCert.checkMulMod`, build a Frobenius power
    table `P[j] ≡ (X^p)^j (mod G)` via `checkPowTable`, and verify each Frobenius step
    `R[k+1] = ∑_j (R[k])_j · P[j]` via `checkFrobChain` using `(a(X))^p = a(X^p)` in `(ZMod p)[X]`.
    This checks degree-23 and degree-12 Rabin certificates in seconds by pure kernel `rfl` (zero
    `native_decide`). Also note that for composite degree `d = 12`, Rabin requires coprimality
    with BOTH `X^(p^6) - X` (`s = 2`) and `X^(p^4) - X` (`s = 3`), not just `X^p - X`, and
    subset-sum irreducibility at `p = 73` requires certifying BOTH degree-12 factors `h73a` and
    `h73b`.

## Mathematical & computational traps specific to `f₂₃`

12. **Single-prime mod-$p$ irreducibility is impossible for `f₂₃`:**
    Because `disc(f₂₃)` is a square, `Gal(f₂₃/ℚ) ≤ A₂₄`, which contains no 24-cycle. Every good
    prime splits `f₂₃` into even permutations! Use the two-prime subset-sum certificate (`p = 17`
    with `{1, 23}` and `p = 73` with `{12, 12}`) already scaffolded in `Sl2F23Galois/Psl23Poly.lean`
    and discharged in `Sl2F23Galois/Psl23Irreducible.lean`.

13. **No $k \le 3$ subset or 253-point resolvent separates $\mathrm{PSL}_2(\mathbb{F}_{23})$ from $M_{24}$ or $A_{24}$:**
    All three groups are 3-transitive on 24 points. On `f₂₃`, the minimal subset separator is the
    4-sum resolvent (degree 10626, splitting as `{1518, 1518, 1518, 3036, 3036}`). See
    `docs/claimed-proof/psl23-separator-scoping.tex`.

14. **Natural degree-24 trace form does NOT detect $\mathrm{SL}_2(\mathbb{F}_{23})$:**
    Because $23 \equiv 7 \pmod{8}$, the degree-24 trace form fails to detect the central extension
    obstruction (the $S_4$-coset trace form has degree 253). Use the cohomological Brauer class
    `sl2_23_brauerClass` in `Sl2F23Galois/EmbeddingReduction.lean` instead.

15. **Do NOT run `bnfinit(K)` on `f₂₃`:**
    Computing the class group of $K = \mathbb{Q}[y]/(f_{23})$ timed out after 8h single-threaded
    and 4h 6-thread parallel in PARI/GP. Route A (`EmbeddingReduction.lean` + local Brauer
    invariants) avoids `bnfinit` entirely.

16. **PARI/GP `for()` scoping trap:**
    In PARI/GP, local loop variables inside a function body do not mutate outer state cleanly
    across nested loops; keep certificate-generation loops top-level and assert every printed
    identity before exiting `0`.

17. **Smaller totally real $\mathrm{PSL}_2(\mathbb{F}_{23})$ polynomial is an open shortcut:**
    `f₂₃` has 1729-digit discriminant and a 4885-digit constant term on its degree-1518 resolvent
    factor. Finding a totally real $\mathrm{PSL}_2(\mathbb{F}_{23})$ polynomial with much smaller
    coefficients and ramified primes would dramatically simplify `T1b`, `T1c`, and `T2c` in Lean!
