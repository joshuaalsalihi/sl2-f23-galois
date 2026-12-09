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

6. **Rabin irreducibility is now Mathlib-only in `Sl2F23Galois/Rabin.lean`:**
   Earlier work was blocked on `Irreducible f23Q` only because its Rabin lemma was `private`.
   `Sl2F23Galois/Rabin.lean` now proves `Sl2F23Galois.rabinCriterion_iff_irreducible` directly
   from Mathlib (`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime`) with **zero**
   Tau Ceti imports, so the entire `T1` polynomial/Galois stack is 100% Mathlib-only.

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

17. **Smaller totally real $\mathrm{PSL}_2(\mathbb{F}_{23})$ polynomial — structural obstructions found (2026-12-05):**
    - **LMFDB:** `f23` (`24.24.112...056.1`, root discriminant $\approx 2.165 \times 10^7$) is the **only** totally real `24T7817` ($\mathrm{PSL}_2(\mathbb{F}_{23})$) field in the entire LMFDB (and LMFDB has 0 degree-48 fields).
    - **Shih's $X_0^+(7)$ twist ($\left(\frac{7}{23}\right)=-1$):** gives a rational $\mathrm{PSL}_2(\mathbb{F}_{23})$ family, but the antiholomorphic involution satisfies $M^2 = +7I$ with $7$ a non-square mod $23$, forcing $r_1 = 0, r_2 = 12$ (never totally real).
    - **Yang's Shimura curve $X_6^*(23) \to X_6^*(1)$:** has geometric monodromy $\mathrm{PSL}_2(\mathbb{F}_{23})$ directly (genus 2, branch vector $(2^{12}, 4^6, 6^4)$), but exhaustive check over $\mathrm{PGL}_2(\mathbb{F}_{23})$ shows its unique real structure lies outside $\mathrm{PSL}_2(\mathbb{F}_{23})$ with cycle type $1^2 2^{11}$ (only 2 real roots).
    - **4-point Hurwitz census for $\mathrm{PSL}_2(\mathbb{F}_{23})$:** `(2A,2A,2A,2A)` is empty; all three rational `(2A,2A,2A,C)` vectors (`C ∈ {3A,4A,6A}`) have $g(H^{\mathrm{abs}}) = 2$, $g(H^{\mathrm{in}}) = 3$ (Faltings: only finitely many rational points, unlike Karabiyik's genus-1/0 curves at $\ell=13,19$); `(2A,2A,3A,3A)` has $g(H^{\mathrm{abs}}) \in \{9,15\}$ (`H^in` genera 17, 29); genus-1 cases `(2A,2A,2A,11A)` and `(2A,2A,2A,12A)` have irrational classes ($\mathbb{Q}(\cos 2\pi/11)$, $\mathbb{Q}(\sqrt{3})$).
    - **Takeaway:** Route A on `f23` via `EmbeddingReduction.lean` remains the primary viable path; do not burn cycles re-searching LMFDB, Shih $X_0(7)$, or 4-point rational Hurwitz families.

18. **Fast `T1d` (`f23_splittingField_isTotallyReal`) shortcut — 25 small integers separate all 24 real roots:**
    PARI/GP `polrootsreal(f23)` shows the minimum gap between adjacent real roots of `f23` is **$> 40.08$** (roots near `[-3364, -2727, -1942, -1821, -1453, -1219, -871, -830, -511, -444, -192, 9, 109, 184, 245, 336, 407, 1058, 1544, 1604, 1733, 2216, 2699, 3231]`). Thus 25 small integers give 24 strict sign changes and close `T1d` via Mathlib's Intermediate Value Theorem with no Sturm sequences needed!

19. **Huge-integer certificates: `decide +kernel` on `List ℤ` checkers is fast (T1b, 2026-12-06):**
    `Sl2F23Galois/Psl23Discr.lean` checks a 23-step Euclidean resultant chain for `f₂₃`
    (coefficients up to 1341 digits, unreduced scalar accumulators of about 250k digits) in about 5 s,
    because kernel `Nat` arithmetic is GMP-accelerated. Recipe: (i) write a plain structural-recursive
    `Bool` checker over `List ℤ` using only core operations (`ladd`, `lmul`, own `ipow`; avoid Mathlib
    `Monoid.npow` and `Rat`); (ii) prove one generic soundness lemma by induction over the step list;
    (iii) close the instance with `decide +kernel`, which adds no axiom (unlike `native_decide`).
    Use each accumulator exactly once per step, so call-by-name evaluation never duplicates work.
    For resultants, Mathlib's `resultant_add_mul_left`, `resultant_C_mul_left`, `resultant_add_left_deg`,
    `resultant_comm` and `resultant_C_right` take explicit formal sizes `m n`. Pass them as named
    arguments (`(m := …) (n := …)`), because they are explicit and come *before* the hypotheses.

20. **Hensel root lifting on `v.adicCompletion ℚ` and the wild-ramification-free `T2c-1` shortcut (2026-12-06):**
    `TauCeti.NumberTheory.LocalField.Henselian` provides `HenselianLocalRing 𝒪[v.adicCompletion ℚ]`
    automatically, and `v.isUnit_natCast_integer_adicCompletion_iff q` puts `q ∈ maximalIdeal 𝒪[ℚ_v]`
    whenever `(q : 𝓞 ℚ) ∈ v.asIdeal`. Thus lifting a simple mod-`q` root `a₀ : ℤ` needs only
    `(q : ℤ) ∣ f.eval a₀` and a `ℤ` Bézout witness `IsCoprime (f.derivative.eval a₀) q` (checked by
    kernel `decide` via `RealRootCert.f23Coeffs` + `evalDerivListInt`), with no residue-field
    characteristic boilerplate. For `T2c-1`, a single root of `f₂₃` in `ℚ_q` (`a₀ = 3` at `q = 23`,
    `a₀ = -1` at `q = 47`) forces the entire local image in `Gal(r.L/ℚ) ≃* PSL₂(𝔽₂₃)` into a
    point stabilizer of odd order `6072 / 24 = 253`, discharging both wild `q = 23` and tame `q = 47`
    uniformly via `finiteInvAt_sl2_23_eq_zero_of_odd_local_image`. Also note: rewriting
    `absoluteGaloisGroupMap_commutes` can trip `DivisionRing.toRatAlgebra` vs `separableClosure.algebra'`
    at implicit transparency; chain it with `.trans` directly instead of `rw`.

21. **Two `Algebra ℚ (v.adicCompletion ℚ)` instances, and the odd-degree reduction (2026-12-06):**
    `finiteInvAt ℚ v` is stated with `HeightOneSpectrum.instAlgebraAdicCompletion`, but a
    `brBaseChange ℚ (v.adicCompletion ℚ) x` written in a theorem *statement* elaborates with
    `DivisionRing.toRatAlgebra`. They are not syntactically equal, so `rw`/`exact` fail, and a
    `show … from hE` across `let K := v.adicCompletion ℚ` even hits `maxRecDepth`. Fix: rewrite
    with a `Subsingleton.elim` congruence (`brBaseChange_ratAlgebra_congr` in
    `LocalOddReduction.lean`, `brBaseChange_algebra_congr` in `LocalBrauerBridge.lean`), passing the
    target instance explicitly. To give a finite `E / ℚ_v` local-field structure for `invMap_brRes`,
    use the `let`s `algebraicExtensionValuativeRel K E` and `algebraicExtensionNormedFieldTopology K E`
    plus `finiteExtension_isNonarchimedeanLocalField K E` and `algebraicExtension_valuativeExtension K E`
    (pattern from Tau Ceti's `brBaseChange_eq_zero_of_isPrimitiveRoot`). Tau Ceti's
    `nsmul_H2_eq_zero` gives `2 • sl2_23_brauerClass r = 0` in one line after `rw [← map_nsmul]`.

22. **Large `decide +kernel` matrix/CRT certificates and avoiding `f23Q` unfolding blowups (2026-12-06):**
    When certifying `24 × 24` matrix tensors (`Psl23Factor11{Data,Cert,}.lean`) with 125-digit GMP
    CRT moduli in the Lean kernel:
    - Split nested 3D list literals (`24 × 24 × 24`) into per-matrix definitions (`Bmat0..Bmat23`,
      `Cmat0..Cmat10`) and put `decide +kernel` proofs in a separate `Cert` module so `.olean`
      caching avoids re-running kernel evaluation during soundness proof edits.
    - Replace `rows.map List.tail` transposes (which nest `map` 24 deep in kernel WHNF) with a
      single-pass `rows.foldr prependCol (List.replicate n [])` transpose; this gave a ~2.3× kernel
      speedup (`~2m30s` total) and simpler induction proofs.
    - Never use `change` on a term containing `f23Q` (unfolding the degree-24 polynomial hits
      `maxRecDepth`); use a polymorphic `rfl` lemma (`eval₂_ofId_eq_aeval`) and `rw` instead.
    - Avoid `simp_rw [Finset.mul_sum, Finset.sum_mul]` or generic sum-reordering rules over
      identical index types (they loop); factor finite double-sum products into explicit helper lemmas.
    - For `Equiv.Perm` on a subtype (`f23Q.rootSet L`), use `ext x : 1` so `ext` does not descend
      into `Subtype.val`.

23. **Pattern-matching tuples in `decide +kernel`, `Ω[X]`, and local-ring `IsLocalRing.residue` traps (2026-12-06):**
    - Inside recursive accumulator steps evaluated by `decide +kernel` (such as Horner evaluation
      over `Z4 := ℤ × ℤ × ℤ × ℤ` in `Psl23Local7.lean`), **never** extract tuple components with
      projections (`x.1`, `x.2.1`, `x.2.2.1`, `x.2.2.2`) across multiple occurrences: each
      projection constructs a distinct `Prod.fst`/`Prod.snd` term, defeating the kernel's WHNF
      pointer cache and causing exponential (`16^n`) blowup. Pattern-matching
      `| (a0, a1, b0, b1) => ...` binds each component once and evaluates all 24 degree-24 roots +
      276 pairwise separations in ~13 s.
    - Never write `Ω[X]` for polynomials over a local variable named `Ω`: Mathlib parses `Ω[...]`
      as Kähler differentials (`expected '⁄'`). Write `Polynomial Ω` explicitly.
    - When applying `Polynomial.Splits.mul` to a 4-fold product `p1 * p2 * p3 * p4`, match the
      **left-associative** shape `(((h1.mul h2).mul h3).mul h4)` rather than balanced
      `((h1.mul h2).mul (h3.mul h4))`; mismatching associativity triggers an `isDefEq` timeout
      unfolding polynomial multiplication.
    - Over `𝒪[M]` with local `letI` valuative instances, `rw [map_add]` / `rw [map_sub]` on
      `IsLocalRing.residue 𝒪[M]` can hit a typeclass timeout searching for `AddHomClass`; use
      `RingHom.map_add` / `RingHom.map_sub` directly.

24. **The axiom audit did not cover `Targets` (2026-12-09):**
    - `scripts/Audit.lean` filtered on the module-name prefix `` `Sl2F23Galois ``, and `Targets` is a
      separate library (`lean_lib name = "Targets"`), so **none** of the 15 `Targets` declarations
      were audited. A `sorry` appended to `Targets.lean` left the old audit reporting
      `passed: 3400 declarations` (it even absorbed the probe into the count);
      the fixed audit reports `Targets audit FAILED: [... sorryAx]`.
    - `scripts/Audit.lean` now imports `Targets` and reports the library and the assembly
      separately (`axiom audit passed: 3399 …`, `Targets audit passed: 15 …`). Keep both counts
      visible so a regression in either is obvious.
    - `scripts/Ledger.lean` was already fine: it detects `sorryAx` in `Targets` transitively.
    - Lean gotcha: a `/-- … -/` doc comment cannot attach to `open X in #eval`, so the second audit
      block uses a `/- … -/` comment; with `/--` it fails with `unexpected token 'open'`.
    - Principia's project editor is hard-capped at **100 source files**. `compute/psl23-local-7/`
      is only half-present there (`01-local-7.gp.txt` is in, `README.md` is not), and the cap also
      blocks `01-local-7.out.txt`. The authoritative copies are on GitHub; do not report a
      Principia sync as complete for that folder.
