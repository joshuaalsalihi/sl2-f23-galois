/-
# Local Brauer-invariant vanishing at `q = 7` (Target `T2c-3`)

This module proves `Sl2F23Galois.finiteInvAt_f23_at_7_of_iso` (discharging
`Targets.finiteInvAt_f23_at_7`), with zero `sorry`, zero `native_decide`, and axioms
⊆ `[propext, Classical.choice, Quot.sound]`.

## Method: Hensel splitting in `M = ℚ₇(i, √7)` + explicit Witt `Q₈`-extension `N / ℚ₇`

1. **Elementary `SL₂(𝔽₂₃)` quaternion-lift lemma (`SL2.q8_relations_of_v4_lifts`):**
   In `SL₂(𝔽₂₃)` (`char ≠ 2`), Cayley–Hamilton forces `X² = 1 → X = 1 ∨ X = -1`. Consequently, any
   lifts `A, B ∈ SL₂(𝔽₂₃)` of two distinct commuting involutions in `PSL₂(𝔽₂₃)` automatically satisfy
   `A² = B² = (A B)² = -1`, hence `A B = -(B A)`.
2. **Executable `LocalHenselCert4` over `(ℤ / 7^B ℤ)[i, π] / (i² + 1, π² - 7)`:**
   Evaluates `f₂₃` and `f₂₃'` on 24 approximate roots in `(ℤ / 7⁶ ℤ)[i, π] / (i² + 1, π² - 7)`
   and verifies via exact `z4DivPi` iteration (`π · eval(z4DivPi x) = eval(x)`) that
   `π^(2 e_j + 1) ∣ f₂₃(a_j)`, `f₂₃'(a_j) = π^(e_j) · (unit)` (certified via norm
   `7 ∤ (u₀² + u₁²)`), and pairwise separation `d_{jk} ≤ min(e_j, e_k)`. Verified by `decide +kernel`
   in `< 1 s`, reusing `exists_isRoot_close_of_deriv_eq_pow_mul_unit` and
   `root_ne_of_sub_eq_pow_mul_unit` (`Sl2F23Galois/Psl23Local61_113.lean`).
3. **Local biquadratic field `M = ℚ₇(i, √7)` and Witt `Q₈`-extension `N = M(√g) / ℚ₇`:**
   - Over `K = v.adicCompletion ℚ` (`7 ∈ v.asIdeal`), Hensel lifting on `X² + 5` at `a₀ = 3` gives
     `c ∈ K` with `c² = -5`.
   - Residue checks (`-1` and `5` are non-squares mod `7`) and `Valued.v (7 : K) = exp (-1)` (odd)
     prove `[K(i) : K] = 2`, `[M : K(i)] = 2` (`M = K(i, s)` with `s² = 7`, `Gal(M/K) ≃ V₄`), and
     `[N : M] = 2` for `N = M(α)` where `α² = g := 7 - 14 i - 6 s - 3 i s` (norm `g · σ(g) = 560`).
   - Setting `u := 4 c i s / g` and `v := 4 (2 + i) i s / g` in `Mˣ`, elementary identities give
     `σ(g) = u² g`, `τ(g) = v² g`, `σ(u) u = -1`, `τ(v) v = -1`, and `σ(v) u = -τ(u) v`.
   - `N` is the splitting field over `K` of `(X² + 1)(X² - 7)(X⁸ - 28 X⁶ + 308 X⁴ - 15680 X² + 313600)`,
     hence Galois over `K`.
4. **Direct `Gal(N/K) →* SL₂(𝔽₂₃)` lift and `LocalBrauerBridge`:**
   - The 24 lifted roots of `f₂₃` in `M` embed `f₂₃.SplittingField` into `M`, and root `0` (`e₀ = 1`,
     `a₀ = (14749, 45284, 117541, 44944)`) is moved by `σ, τ, στ` (via `AlgEquiv.valuation_eq`),
     forcing `ρ_M : Gal(M/K) → PSL₂(𝔽₂₃)` to be injective.
   - Lifting `ρ_M(σ), ρ_M(τ)` to `A, B ∈ SL₂(𝔽₂₃)` gives a homomorphism `ψ : Gal(N/K) →* SL₂(𝔽₂₃)`
     via the 8-case `(γ i, γ s, γ α)` decomposition, yielding an open-kernel continuous lift
     `β : G_K →* SL₂(𝔽₂₃)` of the local Galois homomorphism, and
     `LocalBrauerBridge.finiteInvAt_sl2_23_eq_zero_of_exists_local_lift` kills `finiteInvAt`.
-/
import Sl2F23Galois.Psl23Local61_113

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois

open IsDedekindDomain NumberField Polynomial ValuativeRel TauCeti TauCeti.ClassFieldTheory
open scoped NumberField Polynomial

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ## Section 1: Elementary `SL₂(𝔽₂₃)` quaternion-lift relations -/

/-- In `SL₂(𝔽₂₃)` (`char ≠ 2`), the only solutions to `X² = 1` are `±1`. -/
lemma SL2.eq_one_or_neg_one_of_sq_eq_one (X : SL2 23) (hX : X * X = 1) :
    X = 1 ∨ X = -1 := by
  let a : ZMod 23 := X.1 0 0
  let b : ZMod 23 := X.1 0 1
  let c : ZMod 23 := X.1 1 0
  let d : ZMod 23 := X.1 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := X.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  have hmul : X.1 * X.1 = 1 := by
    have := congrArg Subtype.val hX
    simpa using this
  have h00 : a * a + b * c = 1 := by
    have := congrFun (congrFun hmul 0) 0
    simpa [a, b, c, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : a * b + b * d = 0 := by
    have := congrFun (congrFun hmul 0) 1
    simpa [a, b, d, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : c * a + d * c = 0 := by
    have := congrFun (congrFun hmul 1) 0
    simpa [a, c, d, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : c * b + d * d = 1 := by
    have := congrFun (congrFun hmul 1) 1
    simpa [b, c, d, Matrix.mul_apply, Fin.sum_univ_two] using this
  have had_a : a * (a + d) = 2 := by linear_combination h00 + hdet
  have had_d : d * (a + d) = 2 := by linear_combination h11 + hdet
  have had_ne : a + d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at had_a
    exact (by decide : (0 : ZMod 23) ≠ 2) had_a
  have hb : b = 0 := by
    have h1 : b * (a + d) = 0 := by linear_combination h01
    exact (mul_eq_zero.mp h1).resolve_right had_ne
  have hc : c = 0 := by
    have h1 : c * (a + d) = 0 := by linear_combination h10
    exact (mul_eq_zero.mp h1).resolve_right had_ne
  have had_eq : a = d := by
    have h1 : (a - d) * (a + d) = 0 := by linear_combination had_a - had_d
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right had_ne)
  have ha2 : (a - 1) * (a + 1) = 0 := by
    have : a * a = 1 := by linear_combination h00 - c * hb
    linear_combination this
  rcases mul_eq_zero.mp ha2 with ha1 | ha_neg1
  · left
    have ha : a = 1 := sub_eq_zero.mp ha1
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, ← had_eq, hb, hc]
  · right
    have ha : a = -1 := eq_neg_of_add_eq_zero_left ha_neg1
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, ← had_eq, hb, hc]

/-- Any lifts `A, B ∈ SL₂(𝔽₂₃)` of two distinct commuting involutions in `PSL₂(𝔽₂₃)` satisfy the
quaternion group `Q₈` relations `A² = -1`, `B² = -1`, and `A * B = -(B * A)`. -/
lemma SL2.q8_relations_of_v4_lifts {A B : SL2 23}
    (hA_ne : projSL2_23 A ≠ 1) (hB_ne : projSL2_23 B ≠ 1)
    (hAB_ne : projSL2_23 A ≠ projSL2_23 B)
    (hA2 : projSL2_23 A * projSL2_23 A = 1)
    (hB2 : projSL2_23 B * projSL2_23 B = 1)
    (hcomm : projSL2_23 A * projSL2_23 B = projSL2_23 B * projSL2_23 A) :
    A * A = -1 ∧ B * B = -1 ∧ A * B = -(B * A) := by
  have hsq_neg : ∀ X : SL2 23, projSL2_23 X ≠ 1 → projSL2_23 X * projSL2_23 X = 1 → X * X = -1 := by
    intro X hX_ne hX2
    have hker : X * X ∈ projSL2_23.ker := by
      rw [MonoidHom.mem_ker, map_mul, hX2]
    have hcenter : X * X ∈ Subgroup.center (SL2 23) := by
      simpa [projSL2_23, QuotientGroup.ker_mk'] using hker
    rcases (SL2.mem_center_iff (X * X)).mp hcenter with h1 | hneg
    · exfalso
      rcases SL2.eq_one_or_neg_one_of_sq_eq_one X h1 with rfl | rfl
      · exact hX_ne (map_one projSL2_23)
      · have hneg_ker : (-1 : SL2 23) ∈ projSL2_23.ker := by
          rw [projSL2_23, QuotientGroup.ker_mk']
          exact (SL2.mem_center_iff (-1 : SL2 23)).mpr (Or.inr rfl)
        exact hX_ne hneg_ker
    · exact hneg
  have hAA : A * A = -1 := hsq_neg A hA_ne hA2
  have hBB : B * B = -1 := hsq_neg B hB_ne hB2
  have hAB_proj_ne : projSL2_23 (A * B) ≠ 1 := by
    rw [map_mul]
    intro h1
    apply hAB_ne
    calc projSL2_23 A = projSL2_23 A * 1 := (mul_one _).symm
      _ = projSL2_23 A * (projSL2_23 B * projSL2_23 B) := by rw [hB2]
      _ = (projSL2_23 A * projSL2_23 B) * projSL2_23 B := by rw [mul_assoc]
      _ = 1 * projSL2_23 B := by rw [h1]
      _ = projSL2_23 B := one_mul _
  have hAB_proj_sq : projSL2_23 (A * B) * projSL2_23 (A * B) = 1 := by
    rw [map_mul]
    calc (projSL2_23 A * projSL2_23 B) * (projSL2_23 A * projSL2_23 B)
        = projSL2_23 A * (projSL2_23 B * projSL2_23 A) * projSL2_23 B := by group
      _ = projSL2_23 A * (projSL2_23 A * projSL2_23 B) * projSL2_23 B := by rw [← hcomm]
      _ = (projSL2_23 A * projSL2_23 A) * (projSL2_23 B * projSL2_23 B) := by group
      _ = 1 * 1 := by rw [hA2, hB2]
      _ = 1 := one_mul 1
  have hAB2 : (A * B) * (A * B) = -1 := hsq_neg (A * B) hAB_proj_ne hAB_proj_sq
  have hanti : A * B = -(B * A) := by
    have hstep : A * ((A * B) * (A * B)) * B = A * (-1 : SL2 23) * B := by
      rw [hAB2]
    have hlhs : A * ((A * B) * (A * B)) * B = B * A := by
      calc A * ((A * B) * (A * B)) * B
          = (A * A) * (B * A) * (B * B) := by group
        _ = (-1 : SL2 23) * (B * A) * (-1 : SL2 23) := by rw [hAA, hBB]
        _ = B * A := by
            apply Subtype.ext
            simp [Matrix.SpecialLinearGroup.coe_mul]
    have hrhs : A * (-1 : SL2 23) * B = -(A * B) := by
      apply Subtype.ext
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg]
    rw [hlhs, hrhs] at hstep
    have hneg := congrArg Neg.neg hstep
    simpa using hneg.symm
  exact ⟨hAA, hBB, hanti⟩

/-! ## Section 2: Executable `LocalHenselCert4` over `(ℤ / 7^B ℤ)[i, π] / (i² + 1, π² - 7)` -/

namespace LocalHenselCert4

abbrev Z4 := ℤ × ℤ × ℤ × ℤ

/-- Evaluate `(a0, a1, b0, b1)` as `(a0 + a1 * i) + (b0 + b1 * i) * π` in any commutative ring. -/
def evalZ4 {R : Type*} [CommRing R] (i π : R) (x : Z4) : R :=
  ((x.1 : R) + (x.2.1 : R) * i) + ((x.2.2.1 : R) + (x.2.2.2 : R) * i) * π

def z4Mod (M : ℤ) : Z4 → Z4
  | (a0, a1, b0, b1) => (a0 % M, a1 % M, b0 % M, b1 % M)

def z4Add (M : ℤ) : Z4 → Z4 → Z4
  | (a0, a1, b0, b1), (c0, c1, d0, d1) =>
      z4Mod M (a0 + c0, a1 + c1, b0 + d0, b1 + d1)

def z4Sub : Z4 → Z4 → Z4
  | (a0, a1, b0, b1), (c0, c1, d0, d1) =>
      (a0 - c0, a1 - c1, b0 - d0, b1 - d1)

def z4Mul (M : ℤ) : Z4 → Z4 → Z4
  | (a0, a1, b0, b1), (c0, c1, d0, d1) =>
      z4Mod M
        (a0 * c0 - a1 * c1 + 7 * (b0 * d0 - b1 * d1),
         a0 * c1 + a1 * c0 + 7 * (b0 * d1 + b1 * d0),
         a0 * d0 - a1 * d1 + b0 * c0 - b1 * c1,
         a0 * d1 + a1 * d0 + b0 * c1 + b1 * c0)

def z4Eval (M : ℤ) (coeffs : List ℤ) (x : Z4) : Z4 :=
  coeffs.foldr (fun c acc => z4Add M (c % M, 0, 0, 0) (z4Mul M acc x)) (0, 0, 0, 0)

def z4DivPi : Z4 → Option Z4
  | (a0, a1, b0, b1) =>
      if a0 % 7 == 0 && a1 % 7 == 0 then
        some (b0, b1, a0 / 7, a1 / 7)
      else none

def z4DivPiIter : ℕ → Z4 → Option Z4
  | 0, x => some x
  | k + 1, x =>
      match z4DivPi x with
      | none => none
      | some w => z4DivPiIter k w

def z4IsUnit : Z4 → Bool
  | (a0, a1, _, _) => (a0 * a0 + a1 * a1) % 7 != 0

def z4CheckSep (v : Z4) : ℕ → Bool
  | 0 => z4IsUnit v
  | k + 1 =>
      if z4IsUnit v then true
      else
        match z4DivPi v with
        | none => false
        | some w => z4CheckSep w k

def z4CheckEntry (B : ℕ) (fCoeffs dfCoeffs : List ℤ) (entry : Z4 × ℕ) : Bool :=
  let a := entry.1
  let e := entry.2
  let M : ℤ := (7 : ℤ) ^ B
  decide (2 * e + 1 ≤ 2 * B) &&
  (z4DivPiIter (2 * e + 1) (z4Eval M fCoeffs a)).isSome &&
  match z4DivPiIter e (z4Eval M dfCoeffs a) with
  | none => false
  | some w => z4IsUnit w

def z4CheckAllPairs : List (Z4 × ℕ) → Bool
  | [] => true
  | x :: xs =>
      xs.all (fun y => z4CheckSep (z4Sub x.1 y.1) (min x.2 y.2)) &&
      z4CheckAllPairs xs

def z4CheckLocalRoots (B deg : ℕ) (fCoeffs : List ℤ) (roots : List (Z4 × ℕ)) : Bool :=
  let dfCoeffs := LocalHenselCert.derivCoeffs fCoeffs
  (roots.length == deg) &&
  roots.all (z4CheckEntry B fCoeffs dfCoeffs) &&
  z4CheckAllPairs roots

/-! ### Soundness lemmas for `LocalHenselCert4` -/

private lemma evalZ4_mod {R : Type*} [CommRing R] (i π : R) (M : ℤ) (x : Z4) :
    ∃ t : R, evalZ4 i π (z4Mod M x) = evalZ4 i π x + (M : R) * t := by
  rcases x with ⟨a0, a1, b0, b1⟩
  have hmod : ∀ z : ℤ, ((z % M : ℤ) : R) = (z : R) + (M : R) * (-(z / M : ℤ) : R) := by
    intro z
    have h := Int.emod_add_mul_ediv z M
    have hcast : ((z % M + M * (z / M) : ℤ) : R) = (z : R) := congrArg Int.cast h
    push_cast at hcast ⊢
    linear_combination hcast
  refine ⟨((-(a0 / M : ℤ) : R) + (-(a1 / M : ℤ) : R) * i) +
      ((-(b0 / M : ℤ) : R) + (-(b1 / M : ℤ) : R) * i) * π, ?_⟩
  simp only [evalZ4, z4Mod]
  rw [hmod a0, hmod a1, hmod b0, hmod b1]
  ring

private lemma evalZ4_add {R : Type*} [CommRing R] (i π : R) (M : ℤ) (x y : Z4) :
    ∃ t : R, evalZ4 i π (z4Add M x y) = evalZ4 i π x + evalZ4 i π y + (M : R) * t := by
  rcases x with ⟨a0, a1, b0, b1⟩
  rcases y with ⟨c0, c1, d0, d1⟩
  obtain ⟨t, ht⟩ := evalZ4_mod i π M (a0 + c0, a1 + c1, b0 + d0, b1 + d1)
  refine ⟨t, ?_⟩
  rw [z4Add, ht]
  simp only [evalZ4, Int.cast_add]
  ring

private lemma evalZ4_sub {R : Type*} [CommRing R] (i π : R) (x y : Z4) :
    evalZ4 i π (z4Sub x y) = evalZ4 i π x - evalZ4 i π y := by
  rcases x with ⟨a0, a1, b0, b1⟩
  rcases y with ⟨c0, c1, d0, d1⟩
  simp only [evalZ4, z4Sub, Int.cast_sub]
  ring

private lemma evalZ4_mul {R : Type*} [CommRing R] {i π : R}
    (hi2 : i ^ 2 = -1) (hπ2 : π ^ 2 = 7) (M : ℤ) (x y : Z4) :
    ∃ t : R, evalZ4 i π (z4Mul M x y) = evalZ4 i π x * evalZ4 i π y + (M : R) * t := by
  rcases x with ⟨a0, a1, b0, b1⟩
  rcases y with ⟨c0, c1, d0, d1⟩
  obtain ⟨t, ht⟩ := evalZ4_mod i π M
    (a0 * c0 - a1 * c1 + 7 * (b0 * d0 - b1 * d1),
     a0 * c1 + a1 * c0 + 7 * (b0 * d1 + b1 * d0),
     a0 * d0 - a1 * d1 + b0 * c0 - b1 * c1,
     a0 * d1 + a1 * d0 + b0 * c1 + b1 * c0)
  refine ⟨t, ?_⟩
  rw [z4Mul, ht]
  simp only [evalZ4, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    -(((a1 : R) * (c1 : R) + 7 * (b1 : R) * (d1 : R) +
       ((a1 : R) * (d1 : R) + (b1 : R) * (c1 : R)) * π) * hi2) -
    (((b0 : R) * (d0 : R) + (b1 : R) * (d1 : R) * i ^ 2 +
      ((b0 : R) * (d1 : R) + (b1 : R) * (d0 : R)) * i) * hπ2)

private lemma evalZ4_eval {R : Type*} [CommRing R] {i π : R}
    (hi2 : i ^ 2 = -1) (hπ2 : π ^ 2 = 7) (M : ℤ) (cs : List ℤ) (a : Z4) :
    ∃ t : R, evalZ4 i π (z4Eval M cs a) =
      ((RealRootCert.polyOfListInt cs).map (Int.castRingHom R)).eval (evalZ4 i π a) + (M : R) * t := by
  unfold z4Eval
  induction cs with
  | nil => exact ⟨0, by simp [RealRootCert.polyOfListInt, evalZ4]⟩
  | cons c cs ih =>
      obtain ⟨t1, ht1⟩ := ih
      let acc := cs.foldr (fun c acc => z4Add M (c % M, 0, 0, 0) (z4Mul M acc a)) (0, 0, 0, 0)
      obtain ⟨t2, ht2⟩ := evalZ4_mul hi2 hπ2 M acc a
      obtain ⟨t3, ht3⟩ := evalZ4_add i π M (c % M, 0, 0, 0) (z4Mul M acc a)
      obtain ⟨t0, ht0⟩ := evalZ4_mod i π M (c, 0, 0, 0)
      have hc0 : evalZ4 i π (c % M, 0, 0, 0) = (c : R) + (M : R) * t0 := by
        have h1 : z4Mod M (c, 0, 0, 0) = (c % M, 0, 0, 0) := by
          simp [z4Mod]
        rw [← h1, ht0]
        simp [evalZ4]
      refine ⟨t0 + t1 * evalZ4 i π a + t2 + t3, ?_⟩
      simp only [List.foldr_cons, RealRootCert.polyOfListInt, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.map_X, eval_add, eval_C, eval_mul, eval_X, Int.coe_castRingHom]
      change evalZ4 i π (z4Add M (c % M, 0, 0, 0) (z4Mul M acc a)) = _
      rw [ht3, hc0, ht2, ht1]
      ring

private lemma polyOfListInt_derivCoeffsAux_local : ∀ (k : ℕ) (cs : List ℤ),
    RealRootCert.polyOfListInt (LocalHenselCert.derivCoeffsAux k cs) =
      (k : ℤ[X]) * RealRootCert.polyOfListInt cs + X * (RealRootCert.polyOfListInt cs).derivative
  | _, [] => by simp [LocalHenselCert.derivCoeffsAux, RealRootCert.polyOfListInt]
  | k, c :: cs => by
      simp only [LocalHenselCert.derivCoeffsAux, RealRootCert.polyOfListInt,
        Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        polyOfListInt_derivCoeffsAux_local (k + 1) cs, map_mul, map_natCast]
      push_cast
      ring

private lemma polyOfListInt_derivCoeffs_local : ∀ (cs : List ℤ),
    RealRootCert.polyOfListInt (LocalHenselCert.derivCoeffs cs) =
      (RealRootCert.polyOfListInt cs).derivative
  | [] => by simp [LocalHenselCert.derivCoeffs, RealRootCert.polyOfListInt]
  | c :: cs => by
      simp only [LocalHenselCert.derivCoeffs, RealRootCert.polyOfListInt,
        Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        polyOfListInt_derivCoeffsAux_local 1 cs]
      push_cast
      ring

private lemma evalZ4_divPi {R : Type*} [CommRing R] (i : R) {π : R} (hπ2 : π ^ 2 = 7)
    {x w : Z4} (h : z4DivPi x = some w) :
    π * evalZ4 i π w = evalZ4 i π x := by
  rcases x with ⟨a0, a1, b0, b1⟩
  simp only [z4DivPi] at h
  by_cases hmod : a0 % 7 = 0 ∧ a1 % 7 = 0
  · have hcond : (a0 % 7 == 0 && a1 % 7 == 0) = true := by
      simp [hmod.1, hmod.2]
    rw [hcond] at h
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    have hx1 : (7 : ℤ) * (a0 / 7) = a0 := by
      have := Int.emod_add_mul_ediv a0 7; omega
    have hx2 : (7 : ℤ) * (a1 / 7) = a1 := by
      have := Int.emod_add_mul_ediv a1 7; omega
    have hx1R : (7 : R) * ((a0 / 7 : ℤ) : R) = (a0 : R) := by
      have := congrArg (Int.cast (R := R)) hx1
      simpa using this
    have hx2R : (7 : R) * ((a1 / 7 : ℤ) : R) = (a1 : R) := by
      have := congrArg (Int.cast (R := R)) hx2
      simpa using this
    simp only [evalZ4]
    linear_combination ((a0 / 7 : ℤ) : R) * hπ2 + ((a1 / 7 : ℤ) : R) * i * hπ2 +
      hx1R + i * hx2R
  · have hcond : (a0 % 7 == 0 && a1 % 7 == 0) = false := by
      cases h1 : (a0 % 7 == 0) <;> cases h2 : (a1 % 7 == 0) <;> simp_all
    rw [hcond] at h
    simp at h

private lemma evalZ4_divPiIter {R : Type*} [CommRing R] (i : R) {π : R} (hπ2 : π ^ 2 = 7) :
    ∀ (k : ℕ) {x w : Z4}, z4DivPiIter k x = some w → π ^ k * evalZ4 i π w = evalZ4 i π x
  | 0, x, w, h => by
      simp only [z4DivPiIter, Option.some.injEq] at h
      subst h; simp
  | k + 1, x, w, h => by
      simp only [z4DivPiIter] at h
      cases h1 : z4DivPi x with
      | none => simp [h1] at h
      | some v =>
          rw [h1] at h
          have hv := evalZ4_divPi i hπ2 h1
          have hw := evalZ4_divPiIter i hπ2 k h
          calc π ^ (k + 1) * evalZ4 i π w
              = π * (π ^ k * evalZ4 i π w) := by rw [pow_succ', mul_assoc]
            _ = π * evalZ4 i π v := by rw [hw]
            _ = evalZ4 i π x := hv

private lemma isUnit_evalZ4_of_z4IsUnit {R : Type*} [CommRing R] [IsLocalRing R]
    (h7_mem : (7 : R) ∈ IsLocalRing.maximalIdeal R)
    {i π : R} (hi2 : i ^ 2 = -1) (hπ_mem : π ∈ IsLocalRing.maximalIdeal R)
    {x : Z4} (hx : z4IsUnit x = true) : IsUnit (evalZ4 i π x) := by
  rcases x with ⟨a0, a1, b0, b1⟩
  simp only [z4IsUnit, bne_iff_ne, ne_eq] at hx
  have hnorm_unit : IsUnit ((a0 * a0 + a1 * a1 : ℤ) : R) :=
    LocalHenselCert.isUnit_intCast_of_not_dvd (by decide : Nat.Prime 7) h7_mem hx
  have hfac : ((a0 : R) + (a1 : R) * i) * ((a0 : R) - (a1 : R) * i) =
      ((a0 * a0 + a1 * a1 : ℤ) : R) := by
    push_cast
    linear_combination -((a1 : R) ^ 2 * hi2)
  have hhead_unit : IsUnit ((a0 : R) + (a1 : R) * i) :=
    isUnit_of_mul_isUnit_left (hfac.symm ▸ hnorm_unit)
  have htail : ((b0 : R) + (b1 : R) * i) * π ∈ IsLocalRing.maximalIdeal R :=
    Ideal.mul_mem_left _ _ hπ_mem
  apply isUnit_of_map_unit (IsLocalRing.residue R)
  rw [evalZ4, map_add, (IsLocalRing.residue_eq_zero_iff _).mpr htail, add_zero]
  exact hhead_unit.map _

private lemma z4CheckSep_sound {R : Type*} [CommRing R] [IsLocalRing R]
    (h7_mem : (7 : R) ∈ IsLocalRing.maximalIdeal R)
    {i π : R} (hi2 : i ^ 2 = -1) (hπ_mem : π ∈ IsLocalRing.maximalIdeal R) (hπ2 : π ^ 2 = 7) :
    ∀ (k : ℕ) {v : Z4}, z4CheckSep v k = true →
      ∃ d ≤ k, ∃ u : R, IsUnit u ∧ evalZ4 i π v = π ^ d * u
  | 0, v, h =>
      ⟨0, le_refl 0, evalZ4 i π v, isUnit_evalZ4_of_z4IsUnit h7_mem hi2 hπ_mem h, by simp⟩
  | k + 1, v, h => by
      simp only [z4CheckSep] at h
      split_ifs at h with hu
      · exact ⟨0, Nat.zero_le _, evalZ4 i π v,
          isUnit_evalZ4_of_z4IsUnit h7_mem hi2 hπ_mem hu, by simp⟩
      · cases h1 : z4DivPi v with
        | none => simp [h1] at h
        | some w =>
            rw [h1] at h
            have hw_eq := evalZ4_divPi i hπ2 h1
            obtain ⟨d, hdk, u, hu, hwu⟩ := z4CheckSep_sound h7_mem hi2 hπ_mem hπ2 k h
            refine ⟨d + 1, Nat.succ_le_succ hdk, u, hu, ?_⟩
            rw [← hw_eq, hwu, pow_succ', mul_assoc]

private lemma z4CheckAllPairs_getElem :
    ∀ (xs : List (Z4 × ℕ)), z4CheckAllPairs xs = true →
      ∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length), i < j →
        z4CheckSep (z4Sub xs[i].1 xs[j].1) (min xs[i].2 xs[j].2) = true
  | [], _, _, _, hi, _, _ => by simp at hi
  | x :: xs, h, i, j, hi, hj, hij => by
      simp only [z4CheckAllPairs, Bool.and_eq_true, List.all_eq_true] at h
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              have hj' : j' < xs.length := by simpa using hj
              exact h.1 xs[j'] (List.getElem_mem hj')
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              exact z4CheckAllPairs_getElem xs h.2 i' j' (by simpa using hi) (by simpa using hj)
                (Nat.lt_of_succ_lt_succ hij)

/-- **Master soundness theorem for `LocalHenselCert4`:**
Returns `deg` pairwise distinct exact roots `r : Fin deg → R` together with their Hensel offsets
`y : Fin deg → R` (`y i ∈ 𝔪_R` and `r i = evalZ4 iO πO a_i + πO ^ e_i * y i`). -/
theorem exists_distinct_roots_with_witness_of_z4Check
    {R : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    (h7_mem : (7 : R) ∈ IsLocalRing.maximalIdeal R)
    {iO πO : R} (hi2 : iO ^ 2 = -1)
    (hπ_mem : πO ∈ IsLocalRing.maximalIdeal R) (hπ_ne : πO ≠ 0) (hπ2 : πO ^ 2 = 7)
    {B deg : ℕ} {fCoeffs : List ℤ} {roots : List (Z4 × ℕ)}
    (hcert : z4CheckLocalRoots B deg fCoeffs roots = true) :
    ∃ (hlen : roots.length = deg) (y : Fin deg → R),
      (∀ k : Fin deg, y k ∈ IsLocalRing.maximalIdeal R) ∧
      (Function.Injective fun k : Fin deg =>
        evalZ4 iO πO (roots[k.val]'(hlen ▸ k.isLt)).1 +
          πO ^ (roots[k.val]'(hlen ▸ k.isLt)).2 * y k) ∧
      (∀ k : Fin deg,
        ((RealRootCert.polyOfListInt fCoeffs).map (Int.castRingHom R)).IsRoot
          (evalZ4 iO πO (roots[k.val]'(hlen ▸ k.isLt)).1 +
            πO ^ (roots[k.val]'(hlen ▸ k.isLt)).2 * y k)) := by
  unfold z4CheckLocalRoots at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨hlen, hentries⟩, hpairs⟩
  let fR : R[X] := (RealRootCert.polyOfListInt fCoeffs).map (Int.castRingHom R)
  have hM_eq : (((7 : ℤ) ^ B : ℤ) : R) = πO ^ (2 * B) := by
    rw [Int.cast_pow, Int.cast_ofNat, ← hπ2, ← pow_mul]
  have hlift_each : ∀ k : Fin deg,
      ∃ y : R, y ∈ IsLocalRing.maximalIdeal R ∧
        fR.IsRoot (evalZ4 iO πO (roots[k.val]'(hlen ▸ k.isLt)).1 +
          πO ^ (roots[k.val]'(hlen ▸ k.isLt)).2 * y) := by
    intro k
    have hk : k.val < roots.length := hlen ▸ k.isLt
    have hent := hentries roots[k.val] (List.getElem_mem hk)
    unfold z4CheckEntry at hent
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
    rcases hent with ⟨⟨h2e_le, hf_some⟩, hdf_check⟩
    let a := roots[k.val].1
    let e := roots[k.val].2
    let M : ℤ := (7 : ℤ) ^ B
    -- Lift `f(a) = π^(2e+1) * w`
    cases hwf : z4DivPiIter (2 * e + 1) (z4Eval M fCoeffs a) with
    | none => simp [a, e, M, hwf] at hf_some
    | some wf =>
        have hwf_eq := evalZ4_divPiIter iO hπ2 (2 * e + 1) hwf
        obtain ⟨tf, htf⟩ := evalZ4_eval hi2 hπ2 M fCoeffs a
        have hf_eq : fR.eval (evalZ4 iO πO a) =
            πO ^ (2 * e + 1) * (evalZ4 iO πO wf - πO ^ (2 * B - (2 * e + 1)) * tf) := by
          have hpow : πO ^ (2 * e + 1) * πO ^ (2 * B - (2 * e + 1)) = πO ^ (2 * B) := by
            rw [← pow_add, Nat.add_sub_of_le h2e_le]
          have h1 : fR.eval (evalZ4 iO πO a) = πO ^ (2 * e + 1) * evalZ4 iO πO wf - (M : R) * tf := by
            linear_combination -htf - hwf_eq
          rw [h1, hM_eq, ← hpow]
          ring
        -- Lift `f'(a) = π^e * u` with `IsUnit u`
        cases hwd : z4DivPiIter e (z4Eval M (LocalHenselCert.derivCoeffs fCoeffs) a) with
        | none => simp [a, e, M, hwd] at hdf_check
        | some wd =>
            dsimp only [a, e, M] at hwd
            rw [hwd] at hdf_check
            have hwd_eq := evalZ4_divPiIter iO hπ2 e hwd
            have hwd_unit : IsUnit (evalZ4 iO πO wd) :=
              isUnit_evalZ4_of_z4IsUnit h7_mem hi2 hπ_mem hdf_check
            obtain ⟨td, htd⟩ := evalZ4_eval hi2 hπ2 M (LocalHenselCert.derivCoeffs fCoeffs) a
            have hdf_poly : (RealRootCert.polyOfListInt (LocalHenselCert.derivCoeffs fCoeffs)).map
                (Int.castRingHom R) = fR.derivative := by
              rw [polyOfListInt_derivCoeffs_local, Polynomial.derivative_map]
            rw [hdf_poly] at htd
            have he_lt : e < 2 * B := by omega
            have hrem_pos : 0 < 2 * B - e := by omega
            have hpow_d : πO ^ e * πO ^ (2 * B - e) = πO ^ (2 * B) := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt he_lt)]
            let u : R := evalZ4 iO πO wd - πO ^ (2 * B - e) * td
            have hu_unit : IsUnit u := by
              have hmem : πO ^ (2 * B - e) * td ∈ IsLocalRing.maximalIdeal R := by
                have hpow_mem : πO ^ (2 * B - e) ∈ IsLocalRing.maximalIdeal R := by
                  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrem_pos)
                  rw [hd', pow_succ]
                  exact Ideal.mul_mem_left _ _ hπ_mem
                exact Ideal.mul_mem_right _ _ hpow_mem
              apply isUnit_of_map_unit (IsLocalRing.residue R)
              change IsUnit (IsLocalRing.residue R (evalZ4 iO πO wd - πO ^ (2 * B - e) * td))
              rw [map_sub, (IsLocalRing.residue_eq_zero_iff _).mpr hmem, sub_zero]
              exact hwd_unit.map _
            have hdf_eq : fR.derivative.eval (evalZ4 iO πO a) = πO ^ e * u := by
              have h1 : fR.derivative.eval (evalZ4 iO πO a) =
                  πO ^ e * evalZ4 iO πO wd - (M : R) * td := by
                linear_combination -htd - hwd_eq
              rw [h1, hM_eq, ← hpow_d]
              dsimp only [u]
              ring
            exact exists_isRoot_close_of_deriv_eq_pow_mul_unit fR (evalZ4 iO πO a) πO hπ_mem e u _
              hu_unit hf_eq hdf_eq
  choose y hy_mem hy_root using hlift_each
  have hr_ne_of_lt : ∀ j k : Fin deg, j.val < k.val →
      evalZ4 iO πO (roots[j.val]'(hlen ▸ j.isLt)).1 +
        πO ^ (roots[j.val]'(hlen ▸ j.isLt)).2 * y j ≠
      evalZ4 iO πO (roots[k.val]'(hlen ▸ k.isLt)).1 +
        πO ^ (roots[k.val]'(hlen ▸ k.isLt)).2 * y k := by
    intro j k hjk
    have hsep := z4CheckAllPairs_getElem roots hpairs j.val k.val
      (hlen ▸ j.isLt) (hlen ▸ k.isLt) hjk
    obtain ⟨d, hd_le, u, hu, hsub_eq⟩ := z4CheckSep_sound h7_mem hi2 hπ_mem hπ2 _ hsep
    rw [evalZ4_sub] at hsub_eq
    exact root_ne_of_sub_eq_pow_mul_unit hπ_ne (hy_mem j) (hy_mem k) hu
      (le_trans hd_le (min_le_left _ _)) (le_trans hd_le (min_le_right _ _)) hsub_eq
  have hr_inj : Function.Injective (fun k : Fin deg =>
      evalZ4 iO πO (roots[k.val]'(hlen ▸ k.isLt)).1 +
        πO ^ (roots[k.val]'(hlen ▸ k.isLt)).2 * y k) := by
    intro j k hjk
    rcases lt_trichotomy j.val k.val with hlt | heq | hgt
    · exact absurd hjk (hr_ne_of_lt j k hlt)
    · exact Fin.ext heq
    · exact absurd hjk.symm (hr_ne_of_lt k j hgt)
  exact ⟨hlen, y, hy_mem, hr_inj, hy_root⟩

end LocalHenselCert4

/-! ## Section 3: Local `ℚ₇` arithmetic, Witt `Q₈`-extension, and lifting theorem -/

private lemma valued_prime_eq_exp_neg_one
    (v : HeightOneSpectrum (𝓞 ℚ)) {q : ℕ} (hq_prime : q.Prime) (hq : (q : 𝓞 ℚ) ∈ v.asIdeal) :
    Valued.v (q : v.adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
  let K := v.adicCompletion ℚ
  have hq_irred : Irreducible (q : 𝓞 ℚ) := by
    have hqZ : Irreducible (q : ℤ) := (Nat.prime_iff_prime_int.mp hq_prime).irreducible
    let e := Rat.ringOfIntegersEquiv
    have heq : e (q : 𝓞 ℚ) = (q : ℤ) := by simp [e]
    refine ⟨fun hu => hqZ.not_isUnit (heq ▸ hu.map e.toRingHom), fun a b hab => ?_⟩
    have habZ : (q : ℤ) = e a * e b := by rw [← heq, hab, map_mul]
    rcases hqZ.isUnit_or_isUnit habZ with ha | hb
    · exact Or.inl (by simpa [e] using ha.map e.symm.toRingHom)
    · exact Or.inr (by simpa [e] using hb.map e.symm.toRingHom)
  have hmax : (Ideal.span {(q : 𝓞 ℚ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hq_irred
  have hv_span : v.asIdeal = Ideal.span {(q : 𝓞 ℚ)} :=
    (hmax.eq_of_le v.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq))).symm
  have h1 : (q : K) = algebraMap (𝓞 ℚ) K (q : 𝓞 ℚ) := by simp
  rw [h1]
  have h2 : Valued.v (algebraMap (𝓞 ℚ) K (q : 𝓞 ℚ)) = v.valuation ℚ (q : 𝓞 ℚ) := by
    simpa using v.valuedAdicCompletion_eq_valuation (K := ℚ) (q : 𝓞 ℚ)
  rw [h2, HeightOneSpectrum.valuation_of_algebraMap]
  have hq0 : (q : 𝓞 ℚ) ≠ 0 := by
    intro h0
    have : ((q : 𝓞 ℚ) : ℚ) = 0 := congrArg Subtype.val h0
    simp [hq_prime.ne_zero] at this
  rw [v.intValuation_if_neg hq0, ← hv_span,
    Associates.count_self (Associates.irreducible_mk.mpr v.irreducible)]
  simp

private lemma valued_seven_eq_exp_neg_one
    (v : HeightOneSpectrum (𝓞 ℚ)) (h7 : (7 : 𝓞 ℚ) ∈ v.asIdeal) :
    Valued.v (7 : v.adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
  simpa using valued_prime_eq_exp_neg_one v (q := 7) (by decide) (by exact_mod_cast h7)

/-- In `v.adicCompletion ℚ` (`7 ∈ v.asIdeal`), no element satisfies `x² = (d : K)` when `d : ℤ` is a
non-square modulo `7`. -/
private lemma not_sq_eq_int_of_nonresidue_mod_7
    (v : HeightOneSpectrum (𝓞 ℚ)) (h7 : (7 : 𝓞 ℚ) ∈ v.asIdeal)
    {d : ℤ} (hnsq : ∀ k : Fin 7, ((k.val : ℤ) * (k.val : ℤ) - d) % 7 ≠ 0) :
    ¬ ∃ x : v.adicCompletion ℚ, x ^ 2 = (d : v.adicCompletion ℚ) := by
  let K := v.adicCompletion ℚ
  rintro ⟨x, hx⟩
  have hx_mem : x ∈ 𝒪[K] := by
    change ValuativeRel.valuation K x ≤ 1
    by_contra hgt
    push Not at hgt
    have hpow_gt : (1 : ValueGroupWithZero K) < ValuativeRel.valuation K (x ^ 2) := by
      rw [map_pow]; exact one_lt_pow₀ hgt (by decide)
    rw [hx] at hpow_gt
    have hd_le : ValuativeRel.valuation K (d : K) ≤ 1 := intCast_mem 𝒪[K] d
    exact not_lt.mpr hd_le hpow_gt
  let xO : 𝒪[K] := ⟨x, hx_mem⟩
  have hxO2 : xO ^ 2 = (d : 𝒪[K]) := Subtype.ext (by simpa [xO] using hx)
  let e := v.residueFieldEquivAdicCompletion (K := ℚ)
  obtain ⟨qbar, hqbar⟩ := e.surjective (IsLocalRing.residue 𝒪[K] xO)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective qbar
  let z : ℤ := Rat.ringOfIntegersEquiv a
  have ha_eq : a = (z : 𝓞 ℚ) := by
    apply Rat.ringOfIntegersEquiv.injective
    simp [z]
  have hres_eq : IsLocalRing.residue 𝒪[K] xO = (z : 𝓀[K]) := by
    rw [← hqbar, ha_eq, map_intCast, map_intCast]
  have hzero : ((z * z - d : ℤ) : 𝓀[K]) = 0 := by
    have h1 := congrArg (IsLocalRing.residue 𝒪[K]) hxO2
    rw [map_pow, map_intCast, hres_eq] at h1
    push_cast
    linear_combination h1
  have h7zero : ((7 : ℕ) : 𝓀[K]) = 0 :=
    (v.natCast_residueField_adicCompletion_eq_zero_iff (K := ℚ)).mpr h7
  let r : ℕ := (z % 7).toNat
  have hr_lt : r < 7 := by
    have h1 : 0 ≤ z % 7 := Int.emod_nonneg z (by decide)
    have h2 : z % 7 < 7 := Int.emod_lt_of_pos z (by decide)
    omega
  have hr_cast : (r : ℤ) = z % 7 := Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
  have hzr : (z : 𝓀[K]) = (r : 𝓀[K]) := by
    have hdiv := Int.emod_add_mul_ediv z 7
    have hcast : ((z % 7 + 7 * (z / 7) : ℤ) : 𝓀[K]) = (z : 𝓀[K]) := congrArg Int.cast hdiv
    rw [Int.cast_add, Int.cast_mul, ← hr_cast, Int.cast_natCast] at hcast
    have h7Z : ((7 : ℤ) : 𝓀[K]) = 0 := by exact_mod_cast h7zero
    rw [h7Z, zero_mul, add_zero] at hcast
    exact hcast.symm
  let m : ℕ := (((r : ℤ) * (r : ℤ) - d) % 7).toNat
  have hm_lt : m < 7 := by
    have h1 : 0 ≤ ((r : ℤ) * (r : ℤ) - d) % 7 := Int.emod_nonneg _ (by decide)
    have h2 : ((r : ℤ) * (r : ℤ) - d) % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
    omega
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have h1 : 0 ≤ ((r : ℤ) * (r : ℤ) - d) % 7 := Int.emod_nonneg _ (by decide)
    have h2 : ((r : ℤ) * (r : ℤ) - d) % 7 = 0 := by omega
    exact hnsq ⟨r, hr_lt⟩ h2
  have hm_zero : (m : 𝓀[K]) = 0 := by
    have hdiv := Int.emod_add_mul_ediv ((r : ℤ) * (r : ℤ) - d) 7
    have hcast : ((((r : ℤ) * (r : ℤ) - d) % 7 + 7 * (((r : ℤ) * (r : ℤ) - d) / 7) : ℤ) : 𝓀[K]) =
        (((r : ℤ) * (r : ℤ) - d : ℤ) : 𝓀[K]) := congrArg Int.cast hdiv
    have hm_cast : (m : ℤ) = ((r : ℤ) * (r : ℤ) - d) % 7 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    rw [Int.cast_add, Int.cast_mul, ← hm_cast, Int.cast_natCast] at hcast
    have h7Z : ((7 : ℤ) : 𝓀[K]) = 0 := by exact_mod_cast h7zero
    rw [h7Z, zero_mul, add_zero] at hcast
    rw [hcast]
    push_cast at hzero ⊢
    rw [← hzr]
    exact hzero
  have hm_mem : (m : 𝓞 ℚ) ∈ v.asIdeal :=
    (v.natCast_residueField_adicCompletion_eq_zero_iff (K := ℚ)).mp hm_zero
  have hcop : IsCoprime (m : ℤ) (7 : ℤ) := by
    have hcopN : Nat.Coprime m 7 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm_ne0) hm_lt)).symm
    exact Nat.isCoprime_iff_coprime.mpr hcopN
  obtain ⟨u, w, huw⟩ := hcop
  have h1_mem : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
    have hcast : ((u * (m : ℤ) + w * (7 : ℤ) : ℤ) : 𝓞 ℚ) = 1 := by rw [huw]; simp
    rw [← hcast, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm_mem) (Ideal.mul_mem_left _ _ h7)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)

/-- In `v.adicCompletion ℚ` (`7 ∈ v.asIdeal`), no element has `x² = (7 * u : K)` with `7 ∤ u`. -/
private lemma not_sq_eq_seven_mul_unit
    (v : HeightOneSpectrum (𝓞 ℚ)) (h7 : (7 : 𝓞 ℚ) ∈ v.asIdeal)
    {u : ℤ} (hu_ndvd : u % 7 ≠ 0) :
    ¬ ∃ x : v.adicCompletion ℚ, x ^ 2 = ((7 * u : ℤ) : v.adicCompletion ℚ) := by
  let K := v.adicCompletion ℚ
  rintro ⟨x, hx⟩
  have h7_mem : (7 : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
    (prime_mem_maximalIdeal_and_not_mem_sq v (by decide) h7).1
  have hu_unit : IsUnit (u : 𝒪[K]) :=
    LocalHenselCert.isUnit_intCast_of_not_dvd (by decide) h7_mem hu_ndvd
  have hvu : Valued.v (u : K) = 1 := by
    have hle : Valued.v (u : K) ≤ 1 := by
      have hmem : (u : K) ∈ (v.adicCompletionIntegers ℚ).toSubring := by
        rw [← v.integer_eq_adicCompletionIntegers]; exact intCast_mem 𝒪[K] u
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mp hmem
    obtain ⟨uu, huu⟩ := hu_unit
    have hinv_le : Valued.v ((uu⁻¹ : 𝒪[K]ˣ) : 𝒪[K]).1 ≤ 1 := by
      have hmem : (((uu⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) ∈ (v.adicCompletionIntegers ℚ).toSubring := by
        rw [← v.integer_eq_adicCompletionIntegers]; exact ((uu⁻¹ : 𝒪[K]ˣ) : 𝒪[K]).2
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mp hmem
    have hprod : Valued.v (u : K) * Valued.v (((uu⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) = 1 := by
      rw [← map_mul]
      have h1 : (u : 𝒪[K]) * ((uu⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = 1 := by rw [← huu]; exact uu.mul_inv
      have h2 := congrArg (fun z : 𝒪[K] => (z : K)) h1
      simpa using congrArg Valued.v h2
    have hge : 1 ≤ Valued.v (u : K) := by
      calc (1 : WithZero (Multiplicative ℤ))
          = Valued.v (u : K) * Valued.v (((uu⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) := hprod.symm
        _ ≤ Valued.v (u : K) * 1 := mul_le_mul' (le_refl _) hinv_le
        _ = Valued.v (u : K) := mul_one _
    exact le_antisymm hle hge
  have hv_rhs : Valued.v ((7 * u : ℤ) : K) = WithZero.exp (-1 : ℤ) := by
    rw [Int.cast_mul, Int.cast_ofNat, map_mul, valued_seven_eq_exp_neg_one v h7, hvu, mul_one]
  have hv_eq : Valued.v x ^ 2 = WithZero.exp (-1 : ℤ) := by
    rw [← map_pow, hx, hv_rhs]
  cases h : Valued.v x with
  | zero =>
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hv_eq
      exact WithZero.zero_ne_coe hv_eq
  | coe g =>
      rw [h] at hv_eq
      have h1 : g ^ 2 = Multiplicative.ofAdd (-1 : ℤ) := WithZero.coe_inj.mp hv_eq
      have h2 : 2 * Multiplicative.toAdd g = (-1 : ℤ) := by
        have := congrArg Multiplicative.toAdd h1
        simpa [toAdd_pow, two_mul] using this
      omega

/-- Helper: any finite-dimensional `IntermediateField` whose generators lie in a subalgebra `A` is
contained in `A` (since every algebraic element's inverse is a polynomial in itself). -/
private lemma subalgebra_inv_mem_of_isIntegral {K E : Type*} [Field K] [Field E] [Algebra K E]
    (A : Subalgebra K E) {x : E} (hx : x ∈ A) (hint : IsIntegral K x) : x⁻¹ ∈ A := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact zero_mem A
  · have hmin_ne : (minpoly K x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hx0
    have hev := minpoly.aeval K x
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at hev
    have hsum : (∑ k ∈ Finset.range (minpoly K x).natDegree,
        (minpoly K x).coeff (k + 1) • x ^ (k + 1)) +
        algebraMap K E ((minpoly K x).coeff 0) = 0 := by
      simpa [Algebra.smul_def] using hev
    have hfac : x * (∑ k ∈ Finset.range (minpoly K x).natDegree,
        (minpoly K x).coeff (k + 1) • x ^ k) =
        -algebraMap K E ((minpoly K x).coeff 0) := by
      rw [Finset.mul_sum]
      have h1 : ∀ k, x * ((minpoly K x).coeff (k + 1) • x ^ k) =
          (minpoly K x).coeff (k + 1) • x ^ (k + 1) := by
        intro k; rw [Algebra.smul_def, Algebra.smul_def, pow_succ']; ring
      simp_rw [h1]
      exact eq_neg_of_add_eq_zero_left hsum
    have hinv_eq : x⁻¹ = (-((minpoly K x).coeff 0)⁻¹) •
        (∑ k ∈ Finset.range (minpoly K x).natDegree, (minpoly K x).coeff (k + 1) • x ^ k) := by
      apply mul_left_cancel₀ hx0
      rw [mul_inv_cancel₀ hx0, mul_smul_comm, hfac, smul_neg, Algebra.smul_def,
        ← map_mul, neg_mul, inv_mul_cancel₀ hmin_ne, map_neg, map_one, neg_neg]
    rw [hinv_eq]
    exact A.smul_mem (sum_mem fun k _ => A.smul_mem (pow_mem hx k) _) _

/-- Bundled local biquadratic base `M = K(i, √7)` over `K = v.adicCompletion ℚ` (`7 ∈ v.asIdeal`),
together with `c ∈ K` (`c² = -5`) and the `V₄` automorphisms `σM, τM`. -/
private structure V4Base (K : Type*) [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω] where
  cK : K
  hcK2 : cK ^ 2 = -5
  iΩ : Ω
  hiΩ2 : iΩ ^ 2 = -1
  sΩ : Ω
  hsΩ2 : sΩ ^ 2 = 7
  M : IntermediateField K Ω
  hM_eq : M = IntermediateField.adjoin K ({iΩ, sΩ} : Set Ω)
  hiM : iΩ ∈ M
  hsM : sΩ ∈ M
  hfinM : FiniteDimensional K M
  hnormM : Normal K M
  σM : M ≃ₐ[K] M
  τM : M ≃ₐ[K] M
  hσM_i : σM ⟨iΩ, hiM⟩ = -⟨iΩ, hiM⟩
  hσM_s : σM ⟨sΩ, hsM⟩ = ⟨sΩ, hsM⟩
  hτM_i : τM ⟨iΩ, hiM⟩ = ⟨iΩ, hiM⟩
  hτM_s : τM ⟨sΩ, hsM⟩ = -⟨sΩ, hsM⟩
  hM_ext : ∀ γ₁ γ₂ : M ≃ₐ[K] M,
    γ₁ ⟨iΩ, hiM⟩ = γ₂ ⟨iΩ, hiM⟩ → γ₁ ⟨sΩ, hsM⟩ = γ₂ ⟨sΩ, hsM⟩ → γ₁ = γ₂

set_option maxHeartbeats 400000 in
/-- Build the local biquadratic base `M = ℚ₇(i, √7)` inside `SeparableClosure (v.adicCompletion ℚ)`. -/
private noncomputable def build_V4Base
    (v : HeightOneSpectrum (𝓞 ℚ)) (h7 : (7 : 𝓞 ℚ) ∈ v.asIdeal) :
    V4Base (v.adicCompletion ℚ) (SeparableClosure (v.adicCompletion ℚ)) := by
  classical
  let K := v.adicCompletion ℚ
  let Ω := SeparableClosure K
  -- Step 1: `cK ∈ K` with `cK² = -5`.
  have hc_exists : ∃ c : K, c ^ 2 = -5 := by
    let gZ : ℤ[X] := X ^ 2 + C 5
    have hgZ_monic : gZ.Monic := by
      simpa [gZ] using Polynomial.monic_X_pow_add_C (5 : ℤ) (by decide : (2 : ℕ) ≠ 0)
    have hroot : (7 : ℤ) ∣ gZ.eval 3 := by
      have : gZ.eval 3 = 14 := by simp [gZ]
      rw [this]; decide
    have hcop : IsCoprime (gZ.derivative.eval 3) (7 : ℤ) := by
      have hd : gZ.derivative.eval 3 = 6 := by simp [gZ]
      rw [hd]; exact ⟨-1, 1, by norm_num⟩
    obtain ⟨c, hc⟩ := exists_root_adicCompletion_of_simple_mod v h7 gZ hgZ_monic 3 hroot hcop
    refine ⟨c, ?_⟩
    have h0 : c ^ 2 + 5 = 0 := by
      simpa [gZ, map_ofNat] using hc
    exact eq_neg_of_add_eq_zero_left h0
  let cK := hc_exists.choose
  have hcK2 : cK ^ 2 = -5 := hc_exists.choose_spec
  -- Step 2: `iΩ ∈ Ω` with `iΩ² = -1` and `sΩ ∈ Ω` with `sΩ² = 7`.
  have hX2p1_deg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hX2p1_irr : Irreducible (X ^ 2 + 1 : K[X]) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hX2p1_deg]; decide) fun x hx => ?_
    have hx2 : x ^ 2 = ((-1 : ℤ) : K) := by
      have h0 : x ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot] using hx
      simpa using eq_neg_of_add_eq_zero_left h0
    exact not_sq_eq_int_of_nonresidue_mod_7 v h7 (d := -1) (by decide) ⟨x, hx2⟩
  have hX2p1_monic : (X ^ 2 + 1 : K[X]).Monic := by
    simpa using Polynomial.monic_X_pow_add_C (1 : K) (by decide : (2 : ℕ) ≠ 0)
  have hX2p1_split : ((X ^ 2 + 1 : K[X]).map (algebraMap K Ω)).Splits :=
    IsSepClosed.splits_of_separable _ hX2p1_irr.separable.map
  have hi_exists : ∃ z : Ω, z ^ 2 = -1 := by
    obtain ⟨z, hz⟩ := hX2p1_split.exists_eval_eq_zero (by
      rw [hX2p1_monic.degree_map, Polynomial.degree_eq_natDegree hX2p1_monic.ne_zero, hX2p1_deg]; decide)
    exact ⟨z, eq_neg_of_add_eq_zero_left (by simpa using hz)⟩
  let iΩ := hi_exists.choose
  have hiΩ2 : iΩ ^ 2 = -1 := hi_exists.choose_spec
  have hiΩ_ne0 : iΩ ≠ 0 := by intro h0; rw [h0] at hiΩ2; norm_num at hiΩ2
  have hX2m7_irr : Irreducible (X ^ 2 - C (7 : K)) := by
    simpa using irreducible_X_pow_sub_cq v (q := 7) (c := 1) (n := 2) (by decide) h7 (by decide) (by decide)
  have hX2m7_monic : (X ^ 2 - C (7 : K)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have hX2m7_split : ((X ^ 2 - C (7 : K)).map (algebraMap K Ω)).Splits :=
    IsSepClosed.splits_of_separable _ hX2m7_irr.separable.map
  have hs_exists : ∃ z : Ω, z ^ 2 = 7 := by
    obtain ⟨z, hz⟩ := hX2m7_split.exists_eval_eq_zero (by
      rw [hX2m7_monic.degree_map, Polynomial.degree_eq_natDegree hX2m7_monic.ne_zero,
        Polynomial.natDegree_X_pow_sub_C]; decide)
    exact ⟨z, sub_eq_zero.mp (by simpa [map_ofNat] using hz)⟩
  let sΩ := hs_exists.choose
  have hsΩ2 : sΩ ^ 2 = 7 := hs_exists.choose_spec
  have hsΩ_ne0 : sΩ ≠ 0 := by intro h0; rw [h0] at hsΩ2; norm_num at hsΩ2
  -- Step 3: `K1 = K(iΩ)` has degree 2, `sΩ ∉ K1`, and `M = K(iΩ, sΩ)` has degree 4.
  let K1 : IntermediateField K Ω := IntermediateField.adjoin K {iΩ}
  have hiΩ_int : IsIntegral K iΩ := ⟨X ^ 2 + 1, hX2p1_monic, by simp [hiΩ2]⟩
  have hmin_i : minpoly K iΩ = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic hX2p1_irr (by simp [hiΩ2]) hX2p1_monic).symm
  have hfin_K1 : Module.finrank K K1 = 2 := by
    rw [IntermediateField.adjoin.finrank hiΩ_int, hmin_i, hX2p1_deg]
  haveI : FiniteDimensional K K1 := Module.finite_of_finrank_pos (by rw [hfin_K1]; decide)
  have hi_not_K : ∀ a : K, algebraMap K Ω a ≠ iΩ := by
    intro a ha
    have ha2 : a ^ 2 = ((-1 : ℤ) : K) := by
      apply (algebraMap K Ω).injective
      rw [map_pow, ha, hiΩ2, map_intCast]; norm_num
    exact not_sq_eq_int_of_nonresidue_mod_7 v h7 (d := -1) (by decide) ⟨a, ha2⟩
  have hK1_basis : ∀ x : Ω, x ∈ K1 → ∃ a b : K, x = algebraMap K Ω a + algebraMap K Ω b * iΩ := by
    intro x hx
    let pb := IntermediateField.adjoin.powerBasis hiΩ_int
    have hpb_dim : pb.dim = 2 := by
      change (minpoly K iΩ).natDegree = 2
      rw [hmin_i, hX2p1_deg]
    have hpb_gen : K1.val pb.gen = iΩ :=
      congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hiΩ_int)
    let x1 : K1 := ⟨x, hx⟩
    let i0 : Fin pb.dim := (finCongr hpb_dim).symm 0
    let i1 : Fin pb.dim := (finCongr hpb_dim).symm 1
    let c0 : K := pb.basis.repr x1 i0
    let c1 : K := pb.basis.repr x1 i1
    have hsum := (pb.basis.sum_repr x1).symm
    have hval := congrArg K1.val hsum
    rw [map_sum, ← (finCongr hpb_dim).symm.sum_comp, Fin.sum_univ_two] at hval
    have hi0_val : i0.val = 0 := by simp [i0]
    have hi1_val : i1.val = 1 := by simp [i1]
    have h0 : K1.val (c0 • pb.basis i0) = algebraMap K Ω c0 := by
      rw [Algebra.smul_def, map_mul, pb.basis_eq_pow, hi0_val, pow_zero, map_one, mul_one]; rfl
    have h1 : K1.val (c1 • pb.basis i1) = algebraMap K Ω c1 * iΩ := by
      rw [Algebra.smul_def, map_mul, pb.basis_eq_pow, hi1_val, pow_one, hpb_gen]; rfl
    refine ⟨c0, c1, ?_⟩
    change K1.val x1 = algebraMap K Ω c0 + algebraMap K Ω c1 * iΩ
    rw [hval]
    exact congrArg₂ (· + ·) h0 h1
  have hs_not_K1 : sΩ ∉ K1 := by
    intro hs_mem
    obtain ⟨a, b, hab⟩ := hK1_basis sΩ hs_mem
    have hsq : (algebraMap K Ω (a ^ 2 - b ^ 2 - 7)) + algebraMap K Ω (2 * a * b) * iΩ = 0 := by
      have h1 : (algebraMap K Ω a + algebraMap K Ω b * iΩ) ^ 2 = 7 := by rw [← hab, hsΩ2]
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      linear_combination h1 - (algebraMap K Ω b) ^ 2 * hiΩ2
    have h2ab : 2 * a * b = 0 := by
      by_contra hne
      apply hi_not_K (-(a ^ 2 - b ^ 2 - 7) / (2 * a * b))
      have hneΩ : algebraMap K Ω (2 * a * b) ≠ 0 := by
        intro h0; exact hne ((algebraMap K Ω).injective (by simpa using h0))
      rw [map_div₀, map_neg]
      apply mul_right_cancel₀ hneΩ
      rw [div_mul_cancel₀ _ hneΩ]
      linear_combination -hsq
    have hab0 : a = 0 ∨ b = 0 := by
      rcases mul_eq_zero.mp h2ab with h2a | hb
      · exact Or.inl ((mul_eq_zero.mp h2a).resolve_left (by norm_num))
      · exact Or.inr hb
    rcases hab0 with rfl | rfl
    · have hb2 : b ^ 2 = ((7 * (-1) : ℤ) : K) := by
        apply (algebraMap K Ω).injective
        rw [map_pow, map_intCast]; norm_num
        simp only [zero_pow (by decide : 2 ≠ 0), zero_sub, mul_zero, zero_mul, map_zero,
          add_zero, map_sub, map_neg, map_pow, map_ofNat] at hsq
        linear_combination -hsq
      exact not_sq_eq_seven_mul_unit v h7 (u := -1) (by decide) ⟨b, hb2⟩
    · have ha2 : a ^ 2 = ((7 * 1 : ℤ) : K) := by
        apply (algebraMap K Ω).injective
        rw [map_pow, map_intCast]; norm_num
        simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, zero_mul, map_zero,
          add_zero, map_sub, map_pow, map_ofNat] at hsq
        linear_combination hsq
      exact not_sq_eq_seven_mul_unit v h7 (u := 1) (by decide) ⟨a, ha2⟩
  let M : IntermediateField K Ω := IntermediateField.adjoin K ({iΩ, sΩ} : Set Ω)
  have hiM : iΩ ∈ M := IntermediateField.subset_adjoin K _ (by simp)
  have hsM : sΩ ∈ M := IntermediateField.subset_adjoin K _ (by simp)
  have hsΩ_int : IsIntegral K sΩ := ⟨X ^ 2 - C (7 : K), hX2m7_monic, by simp [hsΩ2, map_ofNat]⟩
  haveI hfinM : FiniteDimensional K M := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rcases Set.mem_insert_iff.mp hx with hx1 | hx2
    · rw [hx1]; exact hiΩ_int
    · rw [Set.mem_singleton_iff.mp hx2]; exact hsΩ_int
  -- Step 4: `M / K` is normal (splitting field of `(X² + 1) * (X² - 7)`), hence Galois of order 4.
  let iM : M := ⟨iΩ, hiM⟩
  let sM : M := ⟨sΩ, hsM⟩
  have hiM2 : iM ^ 2 = -1 := Subtype.ext (by simpa [iM] using hiΩ2)
  have hsM2 : sM ^ 2 = 7 := Subtype.ext (by
    change M.val (sM ^ 2) = M.val 7; rw [map_pow, map_ofNat]; exact hsΩ2)
  have hfin_M_ge : 4 ≤ Module.finrank K M := by
    let b : Fin 4 → M := ![1, iM, sM, iM * sM]
    have hli : LinearIndependent K b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : (algebraMap K Ω (c 0) + algebraMap K Ω (c 1) * iΩ) +
          (algebraMap K Ω (c 2) + algebraMap K Ω (c 3) * iΩ) * sΩ = 0 := by
        have h := congrArg M.val hc
        rw [Fin.sum_univ_four] at h
        simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_add, map_mul, map_one, map_zero, Algebra.smul_def,
          AlgHom.commutes, IntermediateField.coe_val, iM, sM] at h
        linear_combination h
      have hlin_K1 : ∀ a d : K, algebraMap K Ω a + algebraMap K Ω d * iΩ = 0 → a = 0 ∧ d = 0 := by
        intro a d had
        have hd : d = 0 := by
          by_contra hd0
          apply hi_not_K (-a / d)
          have hdΩ : algebraMap K Ω d ≠ 0 := fun h0 =>
            hd0 ((algebraMap K Ω).injective (by simpa using h0))
          rw [map_div₀, map_neg]
          apply mul_right_cancel₀ hdΩ
          rw [div_mul_cancel₀ _ hdΩ]
          linear_combination -had
        subst hd
        simp only [map_zero, zero_mul, add_zero] at had
        exact ⟨(algebraMap K Ω).injective (by simpa using had), rfl⟩
      have h23 : algebraMap K Ω (c 2) + algebraMap K Ω (c 3) * iΩ = 0 := by
        by_contra hne
        have hu_mem : algebraMap K Ω (c 0) + algebraMap K Ω (c 1) * iΩ ∈ K1 :=
          K1.add_mem (K1.algebraMap_mem _)
            (K1.mul_mem (K1.algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self K iΩ))
        have hv_mem : algebraMap K Ω (c 2) + algebraMap K Ω (c 3) * iΩ ∈ K1 :=
          K1.add_mem (K1.algebraMap_mem _)
            (K1.mul_mem (K1.algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self K iΩ))
        have hs_eq : sΩ = -(algebraMap K Ω (c 0) + algebraMap K Ω (c 1) * iΩ) /
            (algebraMap K Ω (c 2) + algebraMap K Ω (c 3) * iΩ) := by
          apply mul_left_cancel₀ hne
          rw [mul_div_cancel₀ _ hne]
          linear_combination hval
        exact hs_not_K1 (hs_eq ▸ K1.div_mem (K1.neg_mem hu_mem) hv_mem)
      have h01 : algebraMap K Ω (c 0) + algebraMap K Ω (c 1) * iΩ = 0 := by
        rw [h23, zero_mul, add_zero] at hval; exact hval
      obtain ⟨hc0, hc1⟩ := hlin_K1 (c 0) (c 1) h01
      obtain ⟨hc2, hc3⟩ := hlin_K1 (c 2) (c 3) h23
      intro j; fin_cases j <;> assumption
    simpa using hli.fintype_card_le_finrank
  have hnormM : Normal K M := by
    let PM : K[X] := (X ^ 2 + 1) * (X ^ 2 - C (7 : K))
    have hsplitM : (PM.map (algebraMap K M)).Splits := by
      rw [Polynomial.map_mul]
      refine Polynomial.Splits.mul ?_ ?_
      · have h1 : (X ^ 2 + 1 : K[X]).map (algebraMap K M) = (X - C iM) * (X - C (-iM)) := by
          simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
          have hmul : (X - C iM) * (X - C (-iM)) = X ^ 2 - C (iM ^ 2) := by
            rw [map_neg, sub_neg_eq_add, map_pow]; ring
          rw [hmul, hiM2, map_neg, map_one, sub_neg_eq_add]
        rw [h1]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
      · have h2 : (X ^ 2 - C (7 : K)).map (algebraMap K M) = (X - C sM) * (X - C (-sM)) := by
          simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
          have hmul : (X - C sM) * (X - C (-sM)) = X ^ 2 - C (sM ^ 2) := by
            rw [map_neg, sub_neg_eq_add, map_pow]; ring
          rw [hmul, hsM2]; simp [map_ofNat]
        rw [h2]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    have hPM_ne : PM ≠ 0 := mul_ne_zero hX2p1_monic.ne_zero hX2m7_monic.ne_zero
    have hgenM : Algebra.adjoin K (PM.rootSet M) = ⊤ := by
      rw [eq_top_iff]
      intro ⟨x, hx⟩ _
      have hi_rt : iM ∈ PM.rootSet M := by
        rw [Polynomial.mem_rootSet]
        refine ⟨hPM_ne, ?_⟩
        apply M.val.injective
        change M.val (Polynomial.aeval iM PM) = M.val 0
        rw [← Polynomial.aeval_algHom_apply, map_zero]
        simp [PM, iM, hiΩ2]
      have hs_rt : sM ∈ PM.rootSet M := by
        rw [Polynomial.mem_rootSet]
        refine ⟨hPM_ne, ?_⟩
        apply M.val.injective
        change M.val (Polynomial.aeval sM PM) = M.val 0
        rw [← Polynomial.aeval_algHom_apply, map_zero]
        simp [PM, sM, hsΩ2, map_ofNat]
      let Sub : IntermediateField K Ω :=
        { carrier := {y : Ω | ∃ hy : y ∈ M, (⟨y, hy⟩ : M) ∈ Algebra.adjoin K (PM.rootSet M)}
          mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨M.mul_mem ha hb, mul_mem ha' hb'⟩
          add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨M.add_mem ha hb, add_mem ha' hb'⟩
          algebraMap_mem' := fun a => ⟨M.algebraMap_mem a, Subalgebra.algebraMap_mem _ a⟩
          inv_mem' := fun y ⟨hy, hy'⟩ =>
            ⟨M.inv_mem hy, subalgebra_inv_mem_of_isIntegral _ hy' (Algebra.IsIntegral.isIntegral _)⟩ }
      have hle : M ≤ Sub := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with hz1 | hz'
        · rw [hz1]; exact ⟨hiM, Algebra.subset_adjoin hi_rt⟩
        · rw [Set.mem_singleton_iff.mp hz']; exact ⟨hsM, Algebra.subset_adjoin hs_rt⟩
      exact (hle hx).2
    haveI : Polynomial.IsSplittingField K M PM := ⟨hsplitM, hgenM⟩
    exact Normal.of_isSplittingField PM
  haveI : IsGalois K M := ⟨⟩
  -- Step 5: Identify `Gal(M/K) ≃ Bool × Bool` to extract `σM` and `τM`.
  have hiM_ne_neg : iM ≠ -iM := by
    intro h; have h1 : (2 : M) * iM = 0 := by linear_combination h
    exact hiΩ_ne0 (congrArg M.val ((mul_eq_zero.mp h1).resolve_left (by norm_num)))
  have hsM_ne_neg : sM ≠ -sM := by
    intro h; have h1 : (2 : M) * sM = 0 := by linear_combination h
    exact hsΩ_ne0 (congrArg M.val ((mul_eq_zero.mp h1).resolve_left (by norm_num)))
  have hM_act_i : ∀ γ : M ≃ₐ[K] M, γ iM = iM ∨ γ iM = -iM := by
    intro γ
    have h2 : (γ iM) ^ 2 = -1 := by
      rw [← map_pow, hiM2, map_neg, map_one]
    have hfac : (γ iM - iM) * (γ iM + iM) = 0 := by
      linear_combination h2 - hiM2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hM_act_s : ∀ γ : M ≃ₐ[K] M, γ sM = sM ∨ γ sM = -sM := by
    intro γ
    have h2 : (γ sM) ^ 2 = 7 := by
      rw [← map_pow, hsM2, map_ofNat]
    have hfac : (γ sM - sM) * (γ sM + sM) = 0 := by
      linear_combination h2 - hsM2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hM_ext : ∀ γ₁ γ₂ : M ≃ₐ[K] M, γ₁ iM = γ₂ iM → γ₁ sM = γ₂ sM → γ₁ = γ₂ := by
    intro γ₁ γ₂ hi hs
    apply AlgEquiv.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    let EqM : IntermediateField K Ω :=
      { carrier := {y : Ω | ∃ hy : y ∈ M, (γ₁ ⟨y, hy⟩ : Ω) = (γ₂ ⟨y, hy⟩ : Ω)}
        mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
          ⟨M.mul_mem ha hb, by
            change (γ₁ (⟨_, ha⟩ * ⟨_, hb⟩) : Ω) = (γ₂ (⟨_, ha⟩ * ⟨_, hb⟩) : Ω)
            rw [map_mul, map_mul]; exact congrArg₂ (· * ·) ha' hb'⟩
        add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
          ⟨M.add_mem ha hb, by
            change (γ₁ (⟨_, ha⟩ + ⟨_, hb⟩) : Ω) = (γ₂ (⟨_, ha⟩ + ⟨_, hb⟩) : Ω)
            rw [map_add, map_add]; exact congrArg₂ (· + ·) ha' hb'⟩
        algebraMap_mem' := fun a =>
          ⟨M.algebraMap_mem a, by
            change (γ₁ (algebraMap K M a) : Ω) = (γ₂ (algebraMap K M a) : Ω)
            rw [γ₁.commutes, γ₂.commutes]⟩
        inv_mem' := fun _ ⟨ha, ha'⟩ =>
          ⟨M.inv_mem ha, by
            change (γ₁ (⟨_, ha⟩⁻¹) : Ω) = (γ₂ (⟨_, ha⟩⁻¹) : Ω)
            rw [map_inv₀, map_inv₀]; exact congrArg Inv.inv ha'⟩ }
    have hle : M ≤ EqM := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hz1 | hz'
      · rw [hz1]; exact ⟨hiM, congrArg M.val hi⟩
      · rw [Set.mem_singleton_iff.mp hz']; exact ⟨hsM, congrArg M.val hs⟩
    exact (hle hx).2
  let mSign : (M ≃ₐ[K] M) → Bool × Bool := fun γ => (decide (γ iM = -iM), decide (γ sM = -sM))
  have hmSign_inj : Function.Injective mSign := by
    intro γ₁ γ₂ h
    have h1 : decide (γ₁ iM = -iM) = decide (γ₂ iM = -iM) := congrArg Prod.fst h
    have h2 : decide (γ₁ sM = -sM) = decide (γ₂ sM = -sM) := congrArg Prod.snd h
    have hi : γ₁ iM = γ₂ iM := by
      rcases hM_act_i γ₁ with ha | ha <;> rcases hM_act_i γ₂ with hb | hb <;>
        simp [ha, hb, hiM_ne_neg] at h1 ⊢
    have hs : γ₁ sM = γ₂ sM := by
      rcases hM_act_s γ₁ with ha | ha <;> rcases hM_act_s γ₂ with hb | hb <;>
        simp [ha, hb, hsM_ne_neg] at h2 ⊢
    exact hM_ext γ₁ γ₂ hi hs
  have hmSign_bij : Function.Bijective mSign := by
    have hcard : Nat.card (Bool × Bool) ≤ Nat.card (M ≃ₐ[K] M) := by
      rw [IsGalois.card_aut_eq_finrank]
      simpa using hfin_M_ge
    exact hmSign_inj.bijective_of_nat_card_le hcard
  let σM := (hmSign_bij.2 (true, false)).choose
  have hσM_sign : mSign σM = (true, false) := (hmSign_bij.2 (true, false)).choose_spec
  let τM := (hmSign_bij.2 (false, true)).choose
  have hτM_sign : mSign τM = (false, true) := (hmSign_bij.2 (false, true)).choose_spec
  have hσM_i : σM iM = -iM := by
    have := congrArg Prod.fst hσM_sign; simpa [mSign] using this
  have hσM_s : σM sM = sM := by
    have := congrArg Prod.snd hσM_sign
    rcases hM_act_s σM with h | h
    · exact h
    · simp [mSign, h] at this
  have hτM_i : τM iM = iM := by
    have := congrArg Prod.fst hτM_sign
    rcases hM_act_i τM with h | h
    · exact h
    · simp [mSign, h] at this
  have hτM_s : τM sM = -sM := by
    have := congrArg Prod.snd hτM_sign; simpa [mSign] using this
  exact ⟨cK, hcK2, iΩ, hiΩ2, sΩ, hsΩ2, M, rfl, hiM, hsM, hfinM, hnormM, σM, τM,
    hσM_i, hσM_s, hτM_i, hτM_s, hM_ext⟩

/-- The `Q₈` cocycle sign for `(A^a1 B^b1)(A^a2 B^b2) = (-1)^(q8Sign) A^(a1^^a2) B^(b1^^b2)`. -/
private def q8Sign (a₁ b₁ a₂ b₂ : Bool) : Bool :=
  xor (xor (b₁ && a₂) (a₁ && a₂)) (b₁ && b₂)

set_option maxHeartbeats 600000 in
open scoped Classical in
/-- Construct the explicit Witt `Q₈`-extension `N = M(√(7 - 14i - 6√7 - 3i√7)) / K` above
`B.M = K(i, √7)` and the homomorphism `Gal(N/K) →* SL₂(𝔽₂₃)` lifting any `Q₈`-pair `A, B ∈ SL₂(𝔽₂₃)`. -/
private lemma build_Q8_lift
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    (VB : V4Base K Ω) :
    ∃ (N : IntermediateField K Ω) (_ : FiniteDimensional K N) (_ : Normal K N) (hMN : VB.M ≤ N),
      ∀ (A Bmat : SL2 23), A * A = -1 → Bmat * Bmat = -1 → A * Bmat = -(Bmat * A) →
        ∃ ψ : (N ≃ₐ[K] N) →* SL2 23,
          ∀ γ : N ≃ₐ[K] N,
            projSL2_23 (ψ γ) =
              (if (γ ⟨VB.iΩ, hMN VB.hiM⟩ : Ω) = -VB.iΩ then projSL2_23 A else 1) *
              (if (γ ⟨VB.sΩ, hMN VB.hsM⟩ : Ω) = -VB.sΩ then projSL2_23 Bmat else 1) := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let cK := VB.cK
  let iΩ := VB.iΩ
  let sΩ := VB.sΩ
  let M := VB.M
  have hcK2 : cK ^ 2 = -5 := VB.hcK2
  have hiΩ2 : iΩ ^ 2 = -1 := VB.hiΩ2
  have hsΩ2 : sΩ ^ 2 = 7 := VB.hsΩ2
  have hiM : iΩ ∈ M := VB.hiM
  have hsM : sΩ ∈ M := VB.hsM
  have hiΩ_ne0 : iΩ ≠ 0 := by intro h0; rw [h0] at hiΩ2; norm_num at hiΩ2
  have hsΩ_ne0 : sΩ ≠ 0 := by intro h0; rw [h0] at hsΩ2; norm_num at hsΩ2
  have hM_ofNat : ∀ (n : ℕ) [n.AtLeastTwo], (OfNat.ofNat n : Ω) ∈ M := fun n _ => by
    simp
  let cΩ : Ω := algebraMap K Ω cK
  have hcΩ2 : cΩ ^ 2 = -5 := by dsimp only [cΩ]; rw [← map_pow, hcK2, map_neg, map_ofNat]
  let g00 : Ω := 7 - 14 * iΩ - 6 * sΩ - 3 * iΩ * sΩ
  let g10 : Ω := 7 + 14 * iΩ - 6 * sΩ + 3 * iΩ * sΩ
  let g01 : Ω := 7 - 14 * iΩ + 6 * sΩ + 3 * iΩ * sΩ
  let g11 : Ω := 7 + 14 * iΩ + 6 * sΩ - 3 * iΩ * sΩ
  have hg_memM : g00 ∈ M :=
    M.sub_mem (M.sub_mem (M.sub_mem (hM_ofNat 7) (M.mul_mem (hM_ofNat 14) hiM))
      (M.mul_mem (hM_ofNat 6) hsM)) (M.mul_mem (M.mul_mem (hM_ofNat 3) hiM) hsM)
  have hg00_g10 : g00 * g10 = 560 := by
    dsimp only [g00, g10]
    linear_combination (-(196 + 84 * sΩ + 9 * sΩ ^ 2)) * hiΩ2 + 45 * hsΩ2
  have hg01_g11 : g01 * g11 = 560 := by
    dsimp only [g01, g11]
    linear_combination (-(196 - 84 * sΩ + 9 * sΩ ^ 2)) * hiΩ2 + 45 * hsΩ2
  have hg00_g01 : g00 * g01 = -336 - 448 * iΩ := by
    dsimp only [g00, g01]
    linear_combination (196 - 9 * sΩ ^ 2) * hiΩ2 - (27 + 36 * iΩ) * hsΩ2
  have hg10_g11 : g10 * g11 = -336 + 448 * iΩ := by
    dsimp only [g10, g11]
    linear_combination (196 - 9 * sΩ ^ 2) * hiΩ2 - (27 - 36 * iΩ) * hsΩ2
  have hg00_ne0 : g00 ≠ 0 := by intro h0; rw [h0, zero_mul] at hg00_g10; norm_num at hg00_g10
  have hg10_ne0 : g10 ≠ 0 := by intro h0; rw [h0, mul_zero] at hg00_g10; norm_num at hg00_g10
  have hg01_ne0 : g01 ≠ 0 := by intro h0; rw [h0, zero_mul] at hg01_g11; norm_num at hg01_g11
  have hg11_ne0 : g11 ≠ 0 := by intro h0; rw [h0, mul_zero] at hg01_g11; norm_num at hg01_g11
  let P8 : K[X] :=
    X ^ 8 - C (28 : K) * X ^ 6 + C (308 : K) * X ^ 4 - C (15680 : K) * X ^ 2 + C (313600 : K)
  have hP8_fac : P8.map (algebraMap K Ω) =
      (X ^ 2 - C g00) * (X ^ 2 - C g10) * (X ^ 2 - C g01) * (X ^ 2 - C g11) := by
    have h1 : (X ^ 2 - C g00) * (X ^ 2 - C g10) =
        X ^ 4 - C (14 - 12 * sΩ) * X ^ 2 + C (560 : Ω) := by
      have hsum : g00 + g10 = 14 - 12 * sΩ := by dsimp only [g00, g10]; ring
      calc (X ^ 2 - C g00) * (X ^ 2 - C g10)
          = X ^ 4 - C (g00 + g10) * X ^ 2 + C (g00 * g10) := by simp only [map_add, map_mul]; ring
        _ = X ^ 4 - C (14 - 12 * sΩ) * X ^ 2 + C (560 : Ω) := by rw [hsum, hg00_g10]
    have h2 : (X ^ 2 - C g01) * (X ^ 2 - C g11) =
        X ^ 4 - C (14 + 12 * sΩ) * X ^ 2 + C (560 : Ω) := by
      have hsum : g01 + g11 = 14 + 12 * sΩ := by dsimp only [g01, g11]; ring
      calc (X ^ 2 - C g01) * (X ^ 2 - C g11)
          = X ^ 4 - C (g01 + g11) * X ^ 2 + C (g01 * g11) := by simp only [map_add, map_mul]; ring
        _ = X ^ 4 - C (14 + 12 * sΩ) * X ^ 2 + C (560 : Ω) := by rw [hsum, hg01_g11]
    rw [mul_assoc, h1, ← mul_assoc, mul_assoc _ (X ^ 2 - C g01), h2]
    have hmul : (X ^ 4 - C (14 - 12 * sΩ) * X ^ 2 + C (560 : Ω)) *
        (X ^ 4 - C (14 + 12 * sΩ) * X ^ 2 + C (560 : Ω)) =
        X ^ 8 - C (28 : Ω) * X ^ 6 + C (1316 - 144 * sΩ ^ 2) * X ^ 4 -
          C (15680 : Ω) * X ^ 2 + C (313600 : Ω) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hmul, hsΩ2]
    have hcoeff : (1316 - 144 * (7 : Ω)) = 308 := by norm_num
    rw [hcoeff]
    simp only [P8, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    simp only [map_ofNat]
  -- Obtain `αΩ ∈ Ω` with `αΩ² = g00`.
  have hα_exists : ∃ αΩ : Ω, αΩ ^ 2 = g00 := by
    have hsep : (X ^ 2 - C g00 : Polynomial Ω).Separable := by
      rw [Polynomial.Separable]
      have hd : (X ^ 2 - C g00 : Polynomial Ω).derivative = C (2 : Ω) * X := by
        simp [map_ofNat]; ring
      rw [hd]
      refine ⟨C (-g00⁻¹), C (g00⁻¹ * (2 : Ω)⁻¹) * X, ?_⟩
      have h2ne : (2 : Ω) ≠ 0 := by norm_num
      have hring : C (-g00⁻¹) * (X ^ 2 - C g00) + C (g00⁻¹ * (2 : Ω)⁻¹) * X * (C 2 * X) =
          C (g00⁻¹ * g00) + C (g00⁻¹ * ((2 : Ω)⁻¹ * 2 - 1)) * X ^ 2 := by
        simp only [map_neg, map_mul, map_sub, map_one]; ring
      rw [hring, inv_mul_cancel₀ hg00_ne0, inv_mul_cancel₀ h2ne, sub_self, mul_zero, map_zero,
        zero_mul, add_zero, map_one]
    have hsplit : (X ^ 2 - C g00 : Polynomial Ω).Splits := IsSepClosed.splits_of_separable _ hsep
    obtain ⟨α, hα⟩ := hsplit.exists_eval_eq_zero (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero,
        Polynomial.natDegree_X_pow_sub_C]; decide)
    exact ⟨α, sub_eq_zero.mp (by simpa using hα)⟩
  obtain ⟨αΩ, hαΩ2⟩ := hα_exists
  have hαΩ_ne0 : αΩ ≠ 0 := by intro h0; rw [h0] at hαΩ2; exact hg00_ne0 (by simpa using hαΩ2.symm)
  -- Witt cocycle elements `uFun, vFun, cMat` in `M`.
  let iSgn (a : Bool) : Ω := if a then -iΩ else iΩ
  let sSgn (b : Bool) : Ω := if b then -sΩ else sΩ
  let gFun (a b : Bool) : Ω := 7 - 14 * iSgn a - 6 * sSgn b - 3 * iSgn a * sSgn b
  let uFun (a b : Bool) : Ω := 4 * cΩ * iSgn a * sSgn b / gFun a b
  let vFun (a b : Bool) : Ω := 4 * (2 + iSgn a) * iSgn a * sSgn b / gFun a b
  let cMat (a b : Bool) : Ω :=
    match a, b with
    | false, false => 1
    | true, false => uFun false false
    | false, true => vFun false false
    | true, true => vFun true false * uFun false false
  have hgFun_eq00 : gFun false false = g00 := by simp [gFun, iSgn, sSgn, g00]
  have hgFun_eq10 : gFun true false = g10 := by simp [gFun, iSgn, sSgn, g10]
  have hgFun_eq01 : gFun false true = g01 := by simp [gFun, iSgn, sSgn, g01]
  have hgFun_eq11 : gFun true true = g11 := by simp [gFun, iSgn, sSgn, g11]
  have hgFun_ne0 : ∀ a b : Bool, gFun a b ≠ 0 := by
    intro a b; cases a <;> cases b
    · rw [hgFun_eq00]; exact hg00_ne0
    · rw [hgFun_eq01]; exact hg01_ne0
    · rw [hgFun_eq10]; exact hg10_ne0
    · rw [hgFun_eq11]; exact hg11_ne0
  have hcMat_sq : ∀ a b : Bool, cMat a b ^ 2 * g00 = gFun a b := by
    have h560 : (4 * cΩ * iΩ * sΩ) ^ 2 = 560 := by
      linear_combination 16 * iΩ ^ 2 * sΩ ^ 2 * hcΩ2 - 80 * sΩ ^ 2 * hiΩ2 + 80 * hsΩ2
    have hv_sq : (4 * (2 + iΩ) * iΩ * sΩ) ^ 2 = -336 - 448 * iΩ := by
      linear_combination (16 * (4 + 4 * iΩ + iΩ ^ 2) * sΩ ^ 2) * hiΩ2 -
        (16 * (4 + 4 * iΩ + iΩ ^ 2)) * hsΩ2 - 112 * hiΩ2
    have hv10_sq : (4 * (2 - iΩ) * (-iΩ) * sΩ) ^ 2 = -336 + 448 * iΩ := by
      linear_combination (16 * (4 - 4 * iΩ + iΩ ^ 2) * sΩ ^ 2) * hiΩ2 -
        (16 * (4 - 4 * iΩ + iΩ ^ 2)) * hsΩ2 - 112 * hiΩ2
    intro a b; cases a <;> cases b
    · simp [cMat, hgFun_eq00]
    · rw [hgFun_eq01]; dsimp only [cMat, vFun]; rw [hgFun_eq00]
      simp only [iSgn, sSgn, Bool.false_eq_true, ↓reduceIte]
      field_simp [hg00_ne0]; linear_combination hv_sq - hg00_g01
    · rw [hgFun_eq10]; dsimp only [cMat, uFun]; rw [hgFun_eq00]
      simp only [iSgn, sSgn, Bool.false_eq_true, ↓reduceIte]
      field_simp [hg00_ne0]; linear_combination h560 - hg00_g10
    · rw [hgFun_eq11]; dsimp only [cMat, vFun, uFun]; rw [hgFun_eq00, hgFun_eq10]
      simp only [iSgn, sSgn, Bool.false_eq_true, ↓reduceIte]
      have hsub : (2 : Ω) + -iΩ = 2 - iΩ := by ring
      rw [hsub]; field_simp [hg00_ne0, hg10_ne0]
      calc 4 ^ 4 * iΩ ^ 4 * (2 - iΩ) ^ 2 * sΩ ^ 4 * cΩ ^ 2
          = (4 * (2 - iΩ) * (-iΩ) * sΩ) ^ 2 * (4 * cΩ * iΩ * sΩ) ^ 2 := by ring
        _ = (-336 + 448 * iΩ) * 560 := by rw [hv10_sq, h560]
        _ = (g10 * g11) * (g00 * g10) := by rw [hg10_g11, hg00_g10]
        _ = g10 ^ 2 * g00 * g11 := by ring
  have hcocycle : ∀ a₁ b₁ a₂ b₂ : Bool,
      (match a₂, b₂ with
       | false, false => (1 : Ω)
       | true, false => uFun a₁ b₁
       | false, true => vFun a₁ b₁
       | true, true => vFun (!a₁) b₁ * uFun a₁ b₁) * cMat a₁ b₁ =
      (if q8Sign a₁ b₁ a₂ b₂ then (-1 : Ω) else 1) * cMat (xor a₁ a₂) (xor b₁ b₂) := by
    have h_u10_u00 : uFun true false * uFun false false = -1 := by
      dsimp only [uFun]; rw [hgFun_eq10, hgFun_eq00]; simp only [iSgn, sSgn, Bool.false_eq_true, ↓reduceIte]
      field_simp [hg00_ne0, hg10_ne0]
      linear_combination hg00_g10 - 16 * iΩ ^ 2 * sΩ ^ 2 * hcΩ2 + 80 * sΩ ^ 2 * hiΩ2 - 80 * hsΩ2
    have h_u11_u01 : uFun true true * uFun false true = -1 := by
      dsimp only [uFun]; rw [hgFun_eq11, hgFun_eq01]; simp only [iSgn, sSgn, Bool.false_eq_true, ↓reduceIte]
      field_simp [hg01_ne0, hg11_ne0]
      linear_combination hg01_g11 - 16 * iΩ ^ 2 * sΩ ^ 2 * hcΩ2 + 80 * sΩ ^ 2 * hiΩ2 - 80 * hsΩ2
    have h_v01_v00 : vFun false true * vFun false false = -1 := by
      dsimp only [vFun]; rw [hgFun_eq01, hgFun_eq00]; simp only [iSgn, sSgn, Bool.false_eq_true, ↓reduceIte]
      field_simp [hg00_ne0, hg01_ne0]
      linear_combination hg00_g01 - (16 * (4 + 4 * iΩ + iΩ ^ 2) * sΩ ^ 2) * hiΩ2 +
        (16 * (4 + 4 * iΩ + iΩ ^ 2)) * hsΩ2 + 112 * hiΩ2
    have h_v11_v10 : vFun true true * vFun true false = -1 := by
      dsimp only [vFun]; rw [hgFun_eq11, hgFun_eq10]; simp only [iSgn, sSgn, Bool.false_eq_true, ↓reduceIte]
      field_simp [hg10_ne0, hg11_ne0]
      linear_combination hg10_g11 - (16 * (4 - 4 * iΩ + iΩ ^ 2) * sΩ ^ 2) * hiΩ2 +
        (16 * (4 - 4 * iΩ + iΩ ^ 2)) * hsΩ2 + 112 * hiΩ2
    have hlin1 : (2 - iΩ) * g01 + (2 + iΩ) * g10 = 0 := by
      dsimp only [g01, g10]; linear_combination (28 : Ω) * hiΩ2
    have h_anti_1 : vFun true false * uFun false false = -(uFun false true * vFun false false) := by
      dsimp only [uFun, vFun]; rw [hgFun_eq10, hgFun_eq00, hgFun_eq01]
      simp only [iSgn, sSgn, Bool.false_eq_true, ↓reduceIte]
      rw [div_mul_div_comm, div_mul_div_comm, ← neg_div,
        div_eq_div_iff (mul_ne_zero hg10_ne0 hg00_ne0) (mul_ne_zero hg01_ne0 hg00_ne0)]
      linear_combination (-16 * cΩ * iΩ ^ 2 * sΩ ^ 2 * g00) * hlin1
    intro a₁ b₁ a₂ b₂
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp only [q8Sign, cMat, Bool.not_false,
      Bool.not_true, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
    · exact h_v01_v00
    · rw [neg_one_mul]; exact (neg_eq_iff_eq_neg.mpr h_anti_1).symm
    · calc vFun true true * uFun false true * vFun false false
          = vFun true true * (uFun false true * vFun false false) := by ring
        _ = vFun true true * -(vFun true false * uFun false false) := by rw [← neg_eq_iff_eq_neg.mpr h_anti_1]
        _ = -(vFun true true * vFun true false) * uFun false false := by ring
        _ = -(-1) * uFun false false := by rw [h_v11_v10]
        _ = uFun false false := by ring
    · exact h_u10_u00
    · calc vFun false false * uFun true false * uFun false false
          = vFun false false * (uFun true false * uFun false false) := by ring
        _ = vFun false false * (-1) := by rw [h_u10_u00]
        _ = -1 * vFun false false := by ring
    · calc vFun true true * (vFun true false * uFun false false)
          = (vFun true true * vFun true false) * uFun false false := by ring
        _ = -1 * uFun false false := by rw [h_v11_v10]
    · calc uFun true true * (vFun true false * uFun false false)
          = uFun true true * -(uFun false true * vFun false false) := by rw [h_anti_1]
        _ = -(uFun true true * uFun false true) * vFun false false := by ring
        _ = -(-1) * vFun false false := by rw [h_u11_u01]
        _ = vFun false false := by ring
    · calc vFun false true * uFun true true * (vFun true false * uFun false false)
          = vFun false true * (uFun true true * (vFun true false * uFun false false)) := by ring
        _ = vFun false true * (uFun true true * -(uFun false true * vFun false false)) := by rw [h_anti_1]
        _ = -(uFun true true * uFun false true) * (vFun false true * vFun false false) := by ring
        _ = -(-1) * (-1) := by rw [h_u11_u01, h_v01_v00]
        _ = -1 := by ring
  -- Construct `N = K(iΩ, sΩ, αΩ)` and show `M ≤ N`, `FiniteDimensional K N`, `Normal K N`.
  let N : IntermediateField K Ω := IntermediateField.adjoin K ({iΩ, sΩ, αΩ} : Set Ω)
  have hiN : iΩ ∈ N := IntermediateField.subset_adjoin K _ (by simp)
  have hsN : sΩ ∈ N := IntermediateField.subset_adjoin K _ (by simp)
  have hαN : αΩ ∈ N := IntermediateField.subset_adjoin K _ (by simp)
  have hMN : M ≤ N := by
    rw [show M = IntermediateField.adjoin K ({iΩ, sΩ} : Set Ω) from VB.hM_eq,
      IntermediateField.adjoin_le_iff]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz1 | hz'
    · rw [hz1]; exact hiN
    · rw [Set.mem_singleton_iff.mp hz']; exact hsN
  have hgM : ∀ a b : Bool, gFun a b ∈ M := by
    intro a b
    have hiS : iSgn a ∈ M := by cases a <;> simp [iSgn, hiM, M.neg_mem]
    have hsS : sSgn b ∈ M := by cases b <;> simp [sSgn, hsM, M.neg_mem]
    exact M.sub_mem (M.sub_mem (M.sub_mem (hM_ofNat 7)
      (M.mul_mem (hM_ofNat 14) hiS)) (M.mul_mem (hM_ofNat 6) hsS))
      (M.mul_mem (M.mul_mem (hM_ofNat 3) hiS) hsS)
  have hcMat_memM : ∀ a b : Bool, cMat a b ∈ M := by
    have huM : ∀ a b : Bool, uFun a b ∈ M := by
      intro a b
      have hiS : iSgn a ∈ M := by cases a <;> simp [iSgn, hiM, M.neg_mem]
      have hsS : sSgn b ∈ M := by cases b <;> simp [sSgn, hsM, M.neg_mem]
      exact M.div_mem (M.mul_mem (M.mul_mem (M.mul_mem (hM_ofNat 4) (M.algebraMap_mem cK)) hiS) hsS) (hgM a b)
    have hvM : ∀ a b : Bool, vFun a b ∈ M := by
      intro a b
      have hiS : iSgn a ∈ M := by cases a <;> simp [iSgn, hiM, M.neg_mem]
      have hsS : sSgn b ∈ M := by cases b <;> simp [sSgn, hsM, M.neg_mem]
      exact M.div_mem (M.mul_mem (M.mul_mem (M.mul_mem (hM_ofNat 4) (M.add_mem (hM_ofNat 2) hiS)) hiS) hsS) (hgM a b)
    intro a b; cases a <;> cases b
    · exact M.one_mem
    · exact hvM false false
    · exact huM false false
    · exact M.mul_mem (hvM true false) (huM false false)
  have hX2p1_monic : (X ^ 2 + 1 : K[X]).Monic := by
    simpa using Polynomial.monic_X_pow_add_C (1 : K) (by decide : (2 : ℕ) ≠ 0)
  have hX2m7_monic : (X ^ 2 - C (7 : K)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have hα_int : IsIntegral K αΩ := by
    refine ⟨P8, ?_, ?_⟩
    · have hrest_deg : (-C (28 : K) * X ^ 6 + C (308 : K) * X ^ 4 - C (15680 : K) * X ^ 2 + C (313600 : K)).degree <
          (X ^ 8 : K[X]).degree := by
        rw [Polynomial.degree_X_pow]; compute_degree!
      have hP8_eq : P8 = X ^ 8 + (-C (28 : K) * X ^ 6 + C (308 : K) * X ^ 4 - C (15680 : K) * X ^ 2 + C (313600 : K)) := by
        dsimp only [P8]; ring
      rw [hP8_eq]
      exact (Polynomial.monic_X_pow 8).add_of_left hrest_deg
    · rw [← Polynomial.eval_map, hP8_fac]
      simp [hαΩ2, g00]
  haveI hfinN : FiniteDimensional K N := by
    have hall_int : ∀ x ∈ ({iΩ, sΩ, αΩ} : Set Ω), IsIntegral K x := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with hx0 | hx1
      · rw [hx0]; exact ⟨X ^ 2 + 1, hX2p1_monic, by simp [hiΩ2]⟩
      · rcases Set.mem_insert_iff.mp hx1 with hx1' | hx2
        · rw [hx1']; exact ⟨X ^ 2 - C (7 : K), hX2m7_monic, by simp [hsΩ2, map_ofNat]⟩
        · rw [Set.mem_singleton_iff.mp hx2]; exact hα_int
    exact IntermediateField.finiteDimensional_adjoin hall_int
  let iN : N := ⟨iΩ, hiN⟩
  let sN : N := ⟨sΩ, hsN⟩
  let αN : N := ⟨αΩ, hαN⟩
  have hnormN : Normal K N := by
    let QN : K[X] := (X ^ 2 + 1) * (X ^ 2 - C (7 : K)) * P8
    have hsplitN : (QN.map (algebraMap K N)).Splits := by
      rw [Polynomial.map_mul, Polynomial.map_mul]
      refine ((?_ : ((X ^ 2 + 1 : K[X]).map (algebraMap K N)).Splits).mul ?_).mul ?_
      · have h1 : (X ^ 2 + 1 : K[X]).map (algebraMap K N) = (X - C iN) * (X - C (-iN)) := by
          have hiN2 : iN ^ 2 = -1 := Subtype.ext (by simpa [iN] using hiΩ2)
          simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
          have hmul : (X - C iN) * (X - C (-iN)) = X ^ 2 - C (iN ^ 2) := by
            rw [map_neg, sub_neg_eq_add, map_pow]; ring
          rw [hmul, hiN2, map_neg, map_one, sub_neg_eq_add]
        rw [h1]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
      · have h2 : (X ^ 2 - C (7 : K)).map (algebraMap K N) = (X - C sN) * (X - C (-sN)) := by
          have hsN2 : sN ^ 2 = 7 := Subtype.ext (by
            change N.val (sN ^ 2) = N.val 7; rw [map_pow, map_ofNat]; exact hsΩ2)
          simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
          have hmul : (X - C sN) * (X - C (-sN)) = X ^ 2 - C (sN ^ 2) := by
            rw [map_neg, sub_neg_eq_add, map_pow]; ring
          rw [hmul, hsN2]; simp [map_ofNat]
        rw [h2]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
      · let rN (a b : Bool) : N := ⟨cMat a b, hMN (hcMat_memM a b)⟩ * αN
        have hP8_N : P8.map (algebraMap K N) =
            ((X - C (rN false false)) * (X - C (-(rN false false)))) *
            ((X - C (rN true false)) * (X - C (-(rN true false)))) *
            ((X - C (rN false true)) * (X - C (-(rN false true)))) *
            ((X - C (rN true true)) * (X - C (-(rN true true)))) := by
          apply Polynomial.map_injective N.val.toRingHom N.val.injective
          rw [Polynomial.map_map]
          have hcomp : N.val.toRingHom.comp (algebraMap K N) = algebraMap K Ω :=
            RingHom.ext fun x => N.val.commutes x
          rw [hcomp, hP8_fac]
          have hpair : ∀ a b : Bool,
              (((X - C (rN a b)) * (X - C (-(rN a b)))).map N.val.toRingHom) = X ^ 2 - C (gFun a b) := by
            intro a b
            have hr2 : (N.val (rN a b)) ^ 2 = gFun a b := by
              change (cMat a b * αΩ) ^ 2 = gFun a b
              rw [mul_pow, hαΩ2]; exact hcMat_sq a b
            simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
              Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            rw [map_neg, map_neg]
            have hmul : (X - C (N.val (rN a b))) * (X - -C (N.val (rN a b))) =
                X ^ 2 - C ((N.val (rN a b)) ^ 2) := by
              rw [sub_neg_eq_add, map_pow]; ring
            rw [hmul, hr2]
          simp only [Polynomial.map_mul, hpair, hgFun_eq00, hgFun_eq10, hgFun_eq01, hgFun_eq11]
        have hsp : ∀ a b : Bool, ((X - C (rN a b)) * (X - C (-(rN a b)))).Splits :=
          fun a b => (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
        rw [hP8_N]
        exact (((hsp false false).mul (hsp true false)).mul (hsp false true)).mul (hsp true true)
    have hP8_ne : P8 ≠ 0 := by
      intro h0; have := congrArg (fun p : K[X] => p.eval 0) h0; simp [P8] at this
    have hQN_ne : QN ≠ 0 := mul_ne_zero (mul_ne_zero hX2p1_monic.ne_zero hX2m7_monic.ne_zero) hP8_ne
    have hgenN : Algebra.adjoin K (QN.rootSet N) = ⊤ := by
      rw [eq_top_iff]
      intro ⟨x, hx⟩ _
      have hi_rt : iN ∈ QN.rootSet N := by
        rw [Polynomial.mem_rootSet]
        refine ⟨hQN_ne, ?_⟩
        apply N.val.injective
        change N.val (Polynomial.aeval iN QN) = N.val 0
        rw [← Polynomial.aeval_algHom_apply, map_zero]
        simp [QN, iN, hiΩ2]
      have hs_rt : sN ∈ QN.rootSet N := by
        rw [Polynomial.mem_rootSet]
        refine ⟨hQN_ne, ?_⟩
        apply N.val.injective
        change N.val (Polynomial.aeval sN QN) = N.val 0
        rw [← Polynomial.aeval_algHom_apply, map_zero]
        simp [QN, sN, hsΩ2, map_ofNat]
      have hα_rt : αN ∈ QN.rootSet N := by
        rw [Polynomial.mem_rootSet]
        refine ⟨hQN_ne, ?_⟩
        apply N.val.injective
        change N.val (Polynomial.aeval αN QN) = N.val 0
        rw [← Polynomial.aeval_algHom_apply, map_zero]
        have hP80 : Polynomial.aeval αΩ P8 = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map, hP8_fac]; simp [hαΩ2, g00]
        simp [QN, αN, hP80]
      let Sub : IntermediateField K Ω :=
        { carrier := {y : Ω | ∃ hy : y ∈ N, (⟨y, hy⟩ : N) ∈ Algebra.adjoin K (QN.rootSet N)}
          mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨N.mul_mem ha hb, mul_mem ha' hb'⟩
          add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨N.add_mem ha hb, add_mem ha' hb'⟩
          algebraMap_mem' := fun a => ⟨N.algebraMap_mem a, Subalgebra.algebraMap_mem _ a⟩
          inv_mem' := fun y ⟨hy, hy'⟩ =>
            ⟨N.inv_mem hy, subalgebra_inv_mem_of_isIntegral _ hy' (Algebra.IsIntegral.isIntegral _)⟩ }
      have hle : N ≤ Sub := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with hz0 | hz1
        · rw [hz0]; exact ⟨hiN, Algebra.subset_adjoin hi_rt⟩
        · rcases Set.mem_insert_iff.mp hz1 with hz1' | hz2
          · rw [hz1']; exact ⟨hsN, Algebra.subset_adjoin hs_rt⟩
          · rw [Set.mem_singleton_iff.mp hz2]; exact ⟨hαN, Algebra.subset_adjoin hα_rt⟩
      exact (hle hx).2
    haveI : Polynomial.IsSplittingField K N QN := ⟨hsplitN, hgenN⟩
    exact Normal.of_isSplittingField QN
  -- Now construct the `Q₈` cocycle coordinates `(aOf, bOf, eOf)` on `N ≃ₐ[K] N`!
  refine ⟨N, hfinN, hnormN, hMN, ?_⟩
  intro A Bmat hAA hBB hAB_anti
  have hiΩ_ne_neg : iΩ ≠ -iΩ := fun h => hiΩ_ne0 (by
    have : (2 : Ω) * iΩ = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (by norm_num))
  have hsΩ_ne_neg : sΩ ≠ -sΩ := fun h => hsΩ_ne0 (by
    have : (2 : Ω) * sΩ = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (by norm_num))
  have hN_act_i : ∀ γ : N ≃ₐ[K] N, (γ iN : Ω) = iΩ ∨ (γ iN : Ω) = -iΩ := by
    intro γ
    have h2 : (γ iN : Ω) ^ 2 = -1 := by
      have hN2 : γ (iN ^ 2) = -1 := by
        rw [show iN ^ 2 = -1 from Subtype.ext (by simpa [iN] using hiΩ2), map_neg, map_one]
      simpa using congrArg N.val hN2
    have hfac : ((γ iN : Ω) - iΩ) * ((γ iN : Ω) + iΩ) = 0 := by linear_combination h2 - hiΩ2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hN_act_s : ∀ γ : N ≃ₐ[K] N, (γ sN : Ω) = sΩ ∨ (γ sN : Ω) = -sΩ := by
    intro γ
    have h2 : (γ sN : Ω) ^ 2 = 7 := by
      have hN2 : γ (sN ^ 2) = 7 := by
        rw [show sN ^ 2 = 7 from Subtype.ext (by
          change N.val (sN ^ 2) = N.val 7; rw [map_pow, map_ofNat]; exact hsΩ2)]
        exact map_ofNat γ 7
      have hval := congrArg N.val hN2
      rw [map_pow, map_pow, map_ofNat] at hval
      exact hval
    have hfac : ((γ sN : Ω) - sΩ) * ((γ sN : Ω) + sΩ) = 0 := by linear_combination h2 - hsΩ2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  let aOf (γ : N ≃ₐ[K] N) : Bool := decide ((γ iN : Ω) = -iΩ)
  let bOf (γ : N ≃ₐ[K] N) : Bool := decide ((γ sN : Ω) = -sΩ)
  have hγ_i_eq : ∀ γ : N ≃ₐ[K] N, (γ iN : Ω) = iSgn (aOf γ) := fun γ => by
    rcases hN_act_i γ with h | h <;> simp [aOf, iSgn, h, hiΩ_ne_neg]
  have hγ_s_eq : ∀ γ : N ≃ₐ[K] N, (γ sN : Ω) = sSgn (bOf γ) := fun γ => by
    rcases hN_act_s γ with h | h <;> simp [bOf, sSgn, h, hsΩ_ne_neg]
  have hγ_c : ∀ γ : N ≃ₐ[K] N, (γ ⟨cΩ, N.algebraMap_mem cK⟩ : Ω) = cΩ := fun γ => by
    change (γ (algebraMap K N cK) : Ω) = algebraMap K Ω cK; rw [γ.commutes]; rfl
  have hγ_iSgn : ∀ (γ : N ≃ₐ[K] N) (a : Bool),
      (γ ⟨iSgn a, by cases a <;> simp [iSgn, hiN, N.neg_mem]⟩ : Ω) = iSgn (xor (aOf γ) a) := by
    intro γ a; cases a
    · simp only [iSgn, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]; exact hγ_i_eq γ
    · simp only [iSgn, ↓reduceIte, Bool.xor_true]
      have hneg : (⟨-iΩ, N.neg_mem hiN⟩ : N) = -iN := rfl
      rw [hneg, map_neg]; change -(γ iN : Ω) = _; rw [hγ_i_eq γ]; cases aOf γ <;> simp [iSgn]
  have hγ_sSgn : ∀ (γ : N ≃ₐ[K] N) (b : Bool),
      (γ ⟨sSgn b, by cases b <;> simp [sSgn, hsN, N.neg_mem]⟩ : Ω) = sSgn (xor (bOf γ) b) := by
    intro γ b; cases b
    · simp only [sSgn, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]; exact hγ_s_eq γ
    · simp only [sSgn, ↓reduceIte, Bool.xor_true]
      have hneg : (⟨-sΩ, N.neg_mem hsN⟩ : N) = -sN := rfl
      rw [hneg, map_neg]; change -(γ sN : Ω) = _; rw [hγ_s_eq γ]; cases bOf γ <;> simp [sSgn]
  have hγ_gFun : ∀ (γ : N ≃ₐ[K] N) (a b : Bool) (hmem : gFun a b ∈ N),
      (γ ⟨gFun a b, hmem⟩ : Ω) = gFun (xor (aOf γ) a) (xor (bOf γ) b) := by
    intro γ a b hmem
    let iE : N := ⟨iSgn a, by cases a <;> simp [iSgn, hiN, N.neg_mem]⟩
    let sE : N := ⟨sSgn b, by cases b <;> simp [sSgn, hsN, N.neg_mem]⟩
    have hsub : (⟨gFun a b, hmem⟩ : N) = 7 - 14 * iE - 6 * sE - 3 * iE * sE :=
      Subtype.ext (by
        change gFun a b = N.val (7 - 14 * iE - 6 * sE - 3 * iE * sE)
        simp only [map_sub, map_mul, map_ofNat]; rfl)
    rw [hsub]; simp only [map_sub, map_mul, map_ofNat]
    change 7 - 14 * (γ iE : Ω) - 6 * (γ sE : Ω) - 3 * (γ iE : Ω) * (γ sE : Ω) = _
    rw [hγ_iSgn γ a, hγ_sSgn γ b]
  have hγ_uFun : ∀ (γ : N ≃ₐ[K] N) (a b : Bool) (hmem : uFun a b ∈ N),
      (γ ⟨uFun a b, hmem⟩ : Ω) = uFun (xor (aOf γ) a) (xor (bOf γ) b) := by
    intro γ a b hmem
    let iE : N := ⟨iSgn a, by cases a <;> simp [iSgn, hiN, N.neg_mem]⟩
    let sE : N := ⟨sSgn b, by cases b <;> simp [sSgn, hsN, N.neg_mem]⟩
    let cE : N := ⟨cΩ, N.algebraMap_mem cK⟩
    have hgN : gFun a b ∈ N := hMN (hgM a b)
    let gE : N := ⟨gFun a b, hgN⟩
    have hsub : (⟨uFun a b, hmem⟩ : N) = 4 * cE * iE * sE / gE :=
      Subtype.ext (by
        change uFun a b = N.val (4 * cE * iE * sE / gE)
        simp only [map_div₀, map_mul, map_ofNat]; rfl)
    rw [hsub]; simp only [map_div₀, map_mul, map_ofNat]
    change 4 * (γ cE : Ω) * (γ iE : Ω) * (γ sE : Ω) / (γ gE : Ω) = _
    rw [hγ_c γ, hγ_iSgn γ a, hγ_sSgn γ b, hγ_gFun γ a b hgN]
  have hγ_vFun : ∀ (γ : N ≃ₐ[K] N) (a b : Bool) (hmem : vFun a b ∈ N),
      (γ ⟨vFun a b, hmem⟩ : Ω) = vFun (xor (aOf γ) a) (xor (bOf γ) b) := by
    intro γ a b hmem
    let iE : N := ⟨iSgn a, by cases a <;> simp [iSgn, hiN, N.neg_mem]⟩
    let sE : N := ⟨sSgn b, by cases b <;> simp [sSgn, hsN, N.neg_mem]⟩
    have hgN : gFun a b ∈ N := hMN (hgM a b)
    let gE : N := ⟨gFun a b, hgN⟩
    have hsub : (⟨vFun a b, hmem⟩ : N) = 4 * (2 + iE) * iE * sE / gE :=
      Subtype.ext (by
        change vFun a b = N.val (4 * (2 + iE) * iE * sE / gE)
        simp only [map_div₀, map_mul, map_add, map_ofNat]; rfl)
    rw [hsub]; simp only [map_div₀, map_mul, map_add, map_ofNat]
    change 4 * (2 + (γ iE : Ω)) * (γ iE : Ω) * (γ sE : Ω) / (γ gE : Ω) = _
    rw [hγ_iSgn γ a, hγ_sSgn γ b, hγ_gFun γ a b hgN]
  have hγ_cMat : ∀ (γ : N ≃ₐ[K] N) (a b : Bool),
      (γ ⟨cMat a b, hMN (hcMat_memM a b)⟩ : Ω) =
        match a, b with
        | false, false => 1
        | true, false => uFun (aOf γ) (bOf γ)
        | false, true => vFun (aOf γ) (bOf γ)
        | true, true => vFun (!(aOf γ)) (bOf γ) * uFun (aOf γ) (bOf γ) := by
    intro γ a b; cases a <;> cases b
    · change (γ 1 : Ω) = 1; simp
    · simpa [cMat] using hγ_vFun γ false false (hMN (hcMat_memM false true))
    · simpa [cMat] using hγ_uFun γ false false (hMN (hcMat_memM true false))
    · have hv10_mem : vFun true false ∈ N := by
        have hvM : vFun true false ∈ M := by
          have hu_ne : uFun false false ≠ 0 := by
            intro h0; have := hcMat_sq true false; simp [cMat, h0] at this
            exact hgFun_ne0 true false this.symm
          have : vFun true false = cMat true true / cMat true false := by
            simp [cMat, mul_div_cancel_right₀ _ hu_ne]
          rw [this]; exact M.div_mem (hcMat_memM true true) (hcMat_memM true false)
        exact hMN hvM
      have hu00_mem : uFun false false ∈ N := hMN (hcMat_memM true false)
      have hsub : (⟨cMat true true, hMN (hcMat_memM true true)⟩ : N) =
          ⟨vFun true false, hv10_mem⟩ * ⟨uFun false false, hu00_mem⟩ := rfl
      rw [hsub, map_mul]
      change (γ ⟨vFun true false, hv10_mem⟩ : Ω) * (γ ⟨uFun false false, hu00_mem⟩ : Ω) = _
      rw [hγ_vFun γ true false hv10_mem, hγ_uFun γ false false hu00_mem]; simp
  have hN_act_α : ∀ γ : N ≃ₐ[K] N,
      (γ αN : Ω) = cMat (aOf γ) (bOf γ) * αΩ ∨ (γ αN : Ω) = -(cMat (aOf γ) (bOf γ) * αΩ) := by
    intro γ
    have hsq : (γ αN : Ω) ^ 2 = (cMat (aOf γ) (bOf γ) * αΩ) ^ 2 := by
      have hN2 : γ (αN ^ 2) = γ ⟨gFun false false, hMN (by rw [hgFun_eq00]; exact hg_memM)⟩ := by
        congr 1; exact Subtype.ext (by simp [αN, hgFun_eq00, hαΩ2])
      have h1 : (γ αN : Ω) ^ 2 = gFun (aOf γ) (bOf γ) := by
        have := congrArg N.val hN2
        rw [map_pow, map_pow] at this
        have h2 := hγ_gFun γ false false (hMN (by rw [hgFun_eq00]; exact hg_memM))
        simp only [Bool.xor_false] at h2
        exact this.trans h2
      rw [h1, mul_pow, hαΩ2]; exact (hcMat_sq (aOf γ) (bOf γ)).symm
    have hfac : ((γ αN : Ω) - cMat (aOf γ) (bOf γ) * αΩ) *
        ((γ αN : Ω) + cMat (aOf γ) (bOf γ) * αΩ) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hcMat_ne0 : ∀ a b : Bool, cMat a b ≠ 0 := by
    intro a b h0
    have := hcMat_sq a b; rw [h0, zero_pow (by decide : 2 ≠ 0), zero_mul] at this
    exact hgFun_ne0 a b this.symm
  let eOf (γ : N ≃ₐ[K] N) : Bool := decide ((γ αN : Ω) = -(cMat (aOf γ) (bOf γ) * αΩ))
  have hγ_α_eq : ∀ γ : N ≃ₐ[K] N,
      (γ αN : Ω) = (if eOf γ then (-1 : Ω) else 1) * cMat (aOf γ) (bOf γ) * αΩ := by
    intro γ
    have hne : cMat (aOf γ) (bOf γ) * αΩ ≠ -(cMat (aOf γ) (bOf γ) * αΩ) := by
      intro h
      have h1 : (2 : Ω) * (cMat (aOf γ) (bOf γ) * αΩ) = 0 := by linear_combination h
      exact mul_ne_zero (hcMat_ne0 _ _) hαΩ_ne0 ((mul_eq_zero.mp h1).resolve_left (by norm_num))
    rcases hN_act_α γ with h | h <;> simp [eOf, h, hne]
  have haOf_mul : ∀ γ₁ γ₂ : N ≃ₐ[K] N, aOf (γ₁ * γ₂) = xor (aOf γ₁) (aOf γ₂) := by
    intro γ₁ γ₂
    have hact : ((γ₁ * γ₂) iN : Ω) = iSgn (xor (aOf γ₁) (aOf γ₂)) := by
      change (γ₁ (γ₂ iN) : Ω) = _
      have h2 : γ₂ iN = ⟨iSgn (aOf γ₂), by cases aOf γ₂ <;> simp [iSgn, hiN, N.neg_mem]⟩ :=
        Subtype.ext (hγ_i_eq γ₂)
      rw [h2]; exact hγ_iSgn γ₁ (aOf γ₂)
    have h1 := hγ_i_eq (γ₁ * γ₂); rw [hact] at h1
    cases hL : aOf (γ₁ * γ₂) <;> cases hR : xor (aOf γ₁) (aOf γ₂) <;>
      simp [hL, hR, iSgn, hiΩ_ne_neg, hiΩ_ne_neg.symm] at h1 ⊢
  have hbOf_mul : ∀ γ₁ γ₂ : N ≃ₐ[K] N, bOf (γ₁ * γ₂) = xor (bOf γ₁) (bOf γ₂) := by
    intro γ₁ γ₂
    have hact : ((γ₁ * γ₂) sN : Ω) = sSgn (xor (bOf γ₁) (bOf γ₂)) := by
      change (γ₁ (γ₂ sN) : Ω) = _
      have h2 : γ₂ sN = ⟨sSgn (bOf γ₂), by cases bOf γ₂ <;> simp [sSgn, hsN, N.neg_mem]⟩ :=
        Subtype.ext (hγ_s_eq γ₂)
      rw [h2]; exact hγ_sSgn γ₁ (bOf γ₂)
    have h1 := hγ_s_eq (γ₁ * γ₂); rw [hact] at h1
    cases hL : bOf (γ₁ * γ₂) <;> cases hR : xor (bOf γ₁) (bOf γ₂) <;>
      simp [hL, hR, sSgn, hsΩ_ne_neg, hsΩ_ne_neg.symm] at h1 ⊢
  have heOf_mul : ∀ γ₁ γ₂ : N ≃ₐ[K] N,
      eOf (γ₁ * γ₂) = xor (xor (eOf γ₁) (eOf γ₂)) (q8Sign (aOf γ₁) (bOf γ₁) (aOf γ₂) (bOf γ₂)) := by
    intro γ₁ γ₂
    have hact : ((γ₁ * γ₂) αN : Ω) =
        (if xor (xor (eOf γ₁) (eOf γ₂)) (q8Sign (aOf γ₁) (bOf γ₁) (aOf γ₂) (bOf γ₂)) then (-1 : Ω) else 1) *
          cMat (xor (aOf γ₁) (aOf γ₂)) (xor (bOf γ₁) (bOf γ₂)) * αΩ := by
      change (γ₁ (γ₂ αN) : Ω) = _
      let s2 : N := if eOf γ₂ then -1 else 1
      have h2 : γ₂ αN = s2 * ⟨cMat (aOf γ₂) (bOf γ₂), hMN (hcMat_memM _ _)⟩ * αN := by
        apply Subtype.ext; have hval := hγ_α_eq γ₂
        cases he2 : eOf γ₂ <;> simpa [s2, he2] using hval
      rw [h2, map_mul, map_mul]
      have hs2_fix : (γ₁ s2 : Ω) = if eOf γ₂ then (-1 : Ω) else 1 := by
        cases he2 : eOf γ₂ <;> simp [s2, he2]
      change (γ₁ s2 : Ω) * (γ₁ ⟨cMat (aOf γ₂) (bOf γ₂), hMN (hcMat_memM _ _)⟩ : Ω) * (γ₁ αN : Ω) = _
      rw [hs2_fix, hγ_cMat γ₁ (aOf γ₂) (bOf γ₂), hγ_α_eq γ₁]
      have hcoc := hcocycle (aOf γ₁) (bOf γ₁) (aOf γ₂) (bOf γ₂)
      have hrearr : (if eOf γ₂ then (-1 : Ω) else 1) *
          (match aOf γ₂, bOf γ₂ with
           | false, false => (1 : Ω)
           | true, false => uFun (aOf γ₁) (bOf γ₁)
           | false, true => vFun (aOf γ₁) (bOf γ₁)
           | true, true => vFun (!(aOf γ₁)) (bOf γ₁) * uFun (aOf γ₁) (bOf γ₁)) *
          ((if eOf γ₁ then (-1 : Ω) else 1) * cMat (aOf γ₁) (bOf γ₁) * αΩ) =
          (if eOf γ₁ then (-1 : Ω) else 1) * (if eOf γ₂ then (-1 : Ω) else 1) *
          ((match aOf γ₂, bOf γ₂ with
            | false, false => (1 : Ω)
            | true, false => uFun (aOf γ₁) (bOf γ₁)
            | false, true => vFun (aOf γ₁) (bOf γ₁)
            | true, true => vFun (!(aOf γ₁)) (bOf γ₁) * uFun (aOf γ₁) (bOf γ₁)) * cMat (aOf γ₁) (bOf γ₁)) * αΩ := by
        ring
      rw [hrearr, hcoc]
      cases eOf γ₁ <;> cases eOf γ₂ <;> cases q8Sign (aOf γ₁) (bOf γ₁) (aOf γ₂) (bOf γ₂) <;>
        (simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.xor_false, Bool.xor_true]; ring)
    have h1 := hγ_α_eq (γ₁ * γ₂); rw [haOf_mul, hbOf_mul, hact] at h1
    have hne : cMat (xor (aOf γ₁) (aOf γ₂)) (xor (bOf γ₁) (bOf γ₂)) * αΩ ≠ 0 :=
      mul_ne_zero (hcMat_ne0 _ _) hαΩ_ne0
    have hsign_eq : (if eOf (γ₁ * γ₂) then (-1 : Ω) else 1) =
        (if xor (xor (eOf γ₁) (eOf γ₂)) (q8Sign (aOf γ₁) (bOf γ₁) (aOf γ₂) (bOf γ₂)) then (-1 : Ω) else 1) := by
      apply mul_right_cancel₀ hne; linear_combination -h1
    cases hL : eOf (γ₁ * γ₂) <;>
      cases hR : xor (xor (eOf γ₁) (eOf γ₂)) (q8Sign (aOf γ₁) (bOf γ₁) (aOf γ₂) (bOf γ₂)) <;>
      simp [hL, hR] at hsign_eq ⊢
    · exact absurd hsign_eq (by norm_num)
    · exact absurd hsign_eq (by norm_num)
  let sl2Elem (a b e : Bool) : SL2 23 :=
    (if e then (-1 : SL2 23) else 1) * (if a then A else 1) * (if b then Bmat else 1)
  have hsl2Elem_mul : ∀ a₁ b₁ e₁ a₂ b₂ e₂ : Bool,
      sl2Elem a₁ b₁ e₁ * sl2Elem a₂ b₂ e₂ =
        sl2Elem (xor a₁ a₂) (xor b₁ b₂) (xor (xor e₁ e₂) (q8Sign a₁ b₁ a₂ b₂)) := by
    have hneg_comm : ∀ X : SL2 23, X * (-1 : SL2 23) = (-1 : SL2 23) * X := fun X => by
      apply Subtype.ext; simp
    have hneg_mul_neg : (-1 : SL2 23) * (-1 : SL2 23) = 1 := by
      apply Subtype.ext; simp
    have hBA : Bmat * A = (-1 : SL2 23) * (A * Bmat) := by
      have h1 : (-1 : SL2 23) * (A * Bmat) = -(A * Bmat) := by
        apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
      rw [h1, hAB_anti, neg_neg]
    have hcore : ∀ a₁ b₁ a₂ b₂ : Bool,
        ((if a₁ then A else 1) * (if b₁ then Bmat else 1)) *
          ((if a₂ then A else 1) * (if b₂ then Bmat else 1)) =
        (if q8Sign a₁ b₁ a₂ b₂ then (-1 : SL2 23) else 1) *
          (if xor a₁ a₂ then A else 1) * (if xor b₁ b₂ then Bmat else 1) := by
      intro a₁ b₁ a₂ b₂
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp only [q8Sign, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.xor_false, Bool.xor_true, Bool.and_false, Bool.and_true, one_mul, mul_one]
      · exact hBB
      · rw [mul_assoc]; exact hBA
      · calc Bmat * (A * Bmat) = (Bmat * A) * Bmat := (mul_assoc _ _ _).symm
          _ = ((-1 : SL2 23) * (A * Bmat)) * Bmat := by rw [hBA]
          _ = (-1 : SL2 23) * (A * (Bmat * Bmat)) := by group
          _ = (-1 : SL2 23) * (A * (-1 : SL2 23)) := by rw [hBB]
          _ = (-1 : SL2 23) * ((-1 : SL2 23) * A) := by rw [hneg_comm A]
          _ = ((-1 : SL2 23) * (-1 : SL2 23)) * A := (mul_assoc _ _ _).symm
          _ = A := by rw [hneg_mul_neg, one_mul]
      · exact hAA
      · calc A * (A * Bmat) = (A * A) * Bmat := (mul_assoc _ _ _).symm
          _ = (-1 : SL2 23) * Bmat := by rw [hAA]
      · calc A * Bmat * Bmat = A * (Bmat * Bmat) := mul_assoc _ _ _
          _ = A * (-1 : SL2 23) := by rw [hBB]
          _ = (-1 : SL2 23) * A := hneg_comm A
      · calc A * Bmat * A = A * (Bmat * A) := mul_assoc _ _ _
          _ = A * ((-1 : SL2 23) * (A * Bmat)) := by rw [hBA]
          _ = (A * (-1 : SL2 23)) * (A * Bmat) := (mul_assoc _ _ _).symm
          _ = ((-1 : SL2 23) * A) * (A * Bmat) := by rw [hneg_comm A]
          _ = (-1 : SL2 23) * ((A * A) * Bmat) := by group
          _ = (-1 : SL2 23) * ((-1 : SL2 23) * Bmat) := by rw [hAA]
          _ = ((-1 : SL2 23) * (-1 : SL2 23)) * Bmat := (mul_assoc _ _ _).symm
          _ = Bmat := by rw [hneg_mul_neg, one_mul]
      · calc A * Bmat * (A * Bmat) = A * (Bmat * A) * Bmat := by group
          _ = A * ((-1 : SL2 23) * (A * Bmat)) * Bmat := by rw [hBA]
          _ = (-1 : SL2 23) * (A * A) * (Bmat * Bmat) := by
              rw [← mul_assoc A (-1 : SL2 23), hneg_comm A]; group
          _ = (-1 : SL2 23) * (-1 : SL2 23) * (-1 : SL2 23) := by rw [hAA, hBB]
          _ = -1 := by rw [hneg_mul_neg, one_mul]
    intro a₁ b₁ e₁ a₂ b₂ e₂
    let s1 : SL2 23 := if e₁ then (-1 : SL2 23) else 1
    let s2 : SL2 23 := if e₂ then (-1 : SL2 23) else 1
    have hs2_comm : ∀ X : SL2 23, X * s2 = s2 * X := fun X => by
      dsimp only [s2]; cases e₂ <;> simp [hneg_comm]
    change (s1 * (if a₁ then A else 1) * (if b₁ then Bmat else 1)) *
        (s2 * (if a₂ then A else 1) * (if b₂ then Bmat else 1)) = _
    have hpull : (s1 * (if a₁ then A else 1) * (if b₁ then Bmat else 1)) *
        (s2 * (if a₂ then A else 1) * (if b₂ then Bmat else 1)) =
        (s1 * s2) * (((if a₁ then A else 1) * (if b₁ then Bmat else 1)) *
          ((if a₂ then A else 1) * (if b₂ then Bmat else 1))) := by
      have h1 : ((if a₁ then A else 1) * (if b₁ then Bmat else 1)) * s2 =
          s2 * ((if a₁ then A else 1) * (if b₁ then Bmat else 1)) := hs2_comm _
      calc (s1 * (if a₁ then A else 1) * (if b₁ then Bmat else 1)) *
              (s2 * (if a₂ then A else 1) * (if b₂ then Bmat else 1))
          = s1 * (((if a₁ then A else 1) * (if b₁ then Bmat else 1)) * s2) *
              ((if a₂ then A else 1) * (if b₂ then Bmat else 1)) := by group
        _ = s1 * (s2 * ((if a₁ then A else 1) * (if b₁ then Bmat else 1))) *
              ((if a₂ then A else 1) * (if b₂ then Bmat else 1)) := by rw [h1]
        _ = (s1 * s2) * (((if a₁ then A else 1) * (if b₁ then Bmat else 1)) *
              ((if a₂ then A else 1) * (if b₂ then Bmat else 1))) := by group
    rw [hpull, hcore a₁ b₁ a₂ b₂]
    dsimp only [sl2Elem, s1, s2]
    cases e₁ <;> cases e₂ <;> cases q8Sign a₁ b₁ a₂ b₂ <;> simp [hneg_mul_neg]
  let ψ : (N ≃ₐ[K] N) →* SL2 23 :=
    { toFun := fun γ => sl2Elem (aOf γ) (bOf γ) (eOf γ)
      map_one' := by
        have ha1 : aOf 1 = false := by simp [aOf, iN, hiΩ_ne_neg]
        have hb1 : bOf 1 = false := by simp [bOf, sN, hsΩ_ne_neg]
        have he1 : eOf 1 = false := by
          have hne : αΩ ≠ -αΩ := fun h => hαΩ_ne0 (by
            have : (2 : Ω) * αΩ = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).resolve_left (by norm_num))
          simp [eOf, ha1, hb1, cMat, αN, hne]
        simp [sl2Elem, ha1, hb1, he1]
      map_mul' := fun γ₁ γ₂ => by rw [haOf_mul, hbOf_mul, heOf_mul, ← hsl2Elem_mul] }
  refine ⟨ψ, fun γ => ?_⟩
  have hneg_proj : projSL2_23 (-1 : SL2 23) = 1 := by
    change (-1 : SL2 23) ∈ projSL2_23.ker
    rw [projSL2_23, QuotientGroup.ker_mk']
    exact (SL2.mem_center_iff (-1 : SL2 23)).mpr (Or.inr rfl)
  change projSL2_23 (sl2Elem (aOf γ) (bOf γ) (eOf γ)) = _
  dsimp only [sl2Elem]
  rw [map_mul, map_mul]
  have he : projSL2_23 (if eOf γ then (-1 : SL2 23) else 1) = 1 := by
    cases eOf γ <;> simp [hneg_proj]
  rw [he, one_mul]
  congr 1
  · by_cases h : (γ iN : Ω) = -iΩ <;> simp [aOf, iN, iΩ, h]
  · by_cases h : (γ sN : Ω) = -sΩ <;> simp [bOf, sN, sΩ, h]

set_option maxHeartbeats 600000 in
/-- **Unified `Q₈`-splitting theorem (`T2c-3` core):**
When `f : ℤ[X]` splits completely into `f.natDegree` distinct roots in `M = ℚ₇(i, √7)` certified by
`LocalHenselCert4.z4CheckLocalRoots`, and entry `0` has `e₀ = 1`, `7 ∤ a₁`, `7 ∤ (b₀² + b₁²)` (forcing
root `0` to have trivial stabilizer in `Gal(M/ℚ₇) ≃ V₄`), the local Brauer invariant of
`sl2_23_brauerClass` vanishes at any place `v` over `7`. -/
theorem finiteInvAt_sl2_23_eq_zero_of_v4_q8_splitting
    {f : ℤ[X]} {fQ : ℚ[X]} (hfQ : fQ = f.map (Int.castRingHom ℚ))
    (hf_monic : f.Monic) (hfQ_irr : Irreducible fQ)
    (iso : PSL2 23 ≃* (fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField))
    (v : HeightOneSpectrum (𝓞 ℚ)) (h7 : (7 : 𝓞 ℚ) ∈ v.asIdeal)
    {B : ℕ} {fCoeffs : List ℤ} (hfCoeffs : RealRootCert.polyOfListInt fCoeffs = f)
    {roots : List (LocalHenselCert4.Z4 × ℕ)}
    (hcert : LocalHenselCert4.z4CheckLocalRoots B f.natDegree fCoeffs roots = true)
    (hdeg_pos : 0 < f.natDegree)
    (he0 : (roots.headD ((0, 0, 0, 0), 0)).2 = 1)
    (ha0_i : (roots.headD ((0, 0, 0, 0), 0)).1.2.1 % 7 ≠ 0)
    (ha0_pi :
      ((roots.headD ((0, 0, 0, 0), 0)).1.2.2.1 * (roots.headD ((0, 0, 0, 0), 0)).1.2.2.1 +
        (roots.headD ((0, 0, 0, 0), 0)).1.2.2.2 * (roots.headD ((0, 0, 0, 0), 0)).1.2.2.2) % 7 ≠ 0) :
    finiteInvAt ℚ v (sl2_23_brauerClass
      { L := fQ.SplittingField
        to_field := inferInstance
        to_algebra := inferInstance
        to_isGalois := IsGalois.of_separable_splitting_field hfQ_irr.separable
        iso := iso }) = 0 := by
  classical
  let L := fQ.SplittingField
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hfQ_irr.separable
  let r : GaloisRealization ℚ (PSL2 23) :=
    { L := L, to_field := inferInstance, to_algebra := inferInstance,
      to_isGalois := inferInstance, iso := iso }
  let K := v.adicCompletion ℚ
  let Ω := SeparableClosure K
  let VB := build_V4Base v h7
  let M := VB.M
  haveI : FiniteDimensional K M := VB.hfinM
  haveI : Normal K M := VB.hnormM
  haveI : IsGalois K M := ⟨⟩
  let iM : M := ⟨VB.iΩ, VB.hiM⟩
  let sM : M := ⟨VB.sΩ, VB.hsM⟩
  obtain ⟨N, hfinN, hnormN, hMN, hQ8_lift⟩ := build_Q8_lift VB
  haveI : FiniteDimensional K N := hfinN
  haveI : Normal K N := hnormN
  -- Step 1: Certify `f.natDegree` distinct roots of `f` in `𝒪[M]` and show root `0` moves under `σM, τM, σM * τM`.
  letI := finiteIntermediateFieldValuativeRel K Ω M
  letI := finiteIntermediateFieldTopology K Ω M
  haveI := finiteIntermediateField_isNonarchimedeanLocalField K Ω M
  haveI := finiteIntermediateField_valuativeExtension K Ω M
  haveI : HenselianLocalRing 𝒪[M] := TauCeti.henselianLocalRing_integer M
  have h7M_lt : ValuativeRel.valuation M (7 : M) < 1 := by
    have h7K_mem := (prime_mem_maximalIdeal_and_not_mem_sq v (by decide) h7).1
    have h7K_lt : ValuativeRel.valuation K (7 : K) < 1 := by
      by_contra h; push Not at h
      have hinv : (7 : K)⁻¹ ∈ 𝒪[K] := by
        change ValuativeRel.valuation K (7 : K)⁻¹ ≤ 1
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
      exact (IsLocalRing.mem_maximalIdeal _).mp h7K_mem
        (isUnit_iff_exists_inv.mpr ⟨⟨(7 : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ (by norm_num))⟩)
    rw [← (ValuativeRel.valuation M).vlt_one_iff]
    have h1 : algebraMap K M (7 : K) <ᵥ algebraMap K M 1 :=
      (ValuativeExtension.vlt_iff_vlt (A := K) (B := M)).mpr
        ((ValuativeRel.valuation K).vlt_one_iff.mpr h7K_lt)
    rw [map_ofNat, map_one] at h1
    exact h1
  have h7M_mem : (7 : 𝒪[M]) ∈ IsLocalRing.maximalIdeal 𝒪[M] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    have hu_le : ValuativeRel.valuation M ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 ≤ 1 := ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).2
    have hmul : ValuativeRel.valuation M (7 : M) * ValuativeRel.valuation M ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 = 1 := by
      rw [← map_mul]
      have h1 : (7 : 𝒪[M]) * ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]) = 1 := by rw [← hu]; exact u.mul_inv
      have h1M : (7 : M) * ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 = 1 := by
        have h := congrArg 𝒪[M].subtype h1
        rw [map_mul, map_ofNat, map_one] at h
        exact h
      rw [h1M, map_one]
    have hle1 : ValuativeRel.valuation M (7 : M) * ValuativeRel.valuation M ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 ≤
        ValuativeRel.valuation M (7 : M) * 1 := mul_le_mul' (le_refl _) hu_le
    rw [hmul, mul_one] at hle1
    exact not_lt_of_ge hle1 h7M_lt
  have hiM_memO : iM ∈ 𝒪[M] := by
    change ValuativeRel.valuation M iM ≤ 1
    by_contra hgt; push Not at hgt
    have hpow : (1 : ValueGroupWithZero M) < ValuativeRel.valuation M (iM ^ 2) := by
      rw [map_pow]; exact one_lt_pow₀ hgt (by decide)
    rw [show iM ^ 2 = -1 from Subtype.ext (by simpa [iM] using VB.hiΩ2),
      Valuation.map_neg, map_one] at hpow
    exact lt_irrefl (1 : ValueGroupWithZero M) hpow
  have hsM2 : sM ^ 2 = 7 := Subtype.ext (by
    change M.val (sM ^ 2) = M.val 7; rw [map_pow, map_ofNat]; exact VB.hsΩ2)
  have hsM_memO : sM ∈ 𝒪[M] := by
    change ValuativeRel.valuation M sM ≤ 1
    by_contra hgt; push Not at hgt
    have hpow : (1 : ValueGroupWithZero M) < ValuativeRel.valuation M (sM ^ 2) := by
      rw [map_pow]; exact one_lt_pow₀ hgt (by decide)
    rw [hsM2] at hpow
    exact not_lt.mpr (le_of_lt h7M_lt) hpow
  let iO : 𝒪[M] := ⟨iM, hiM_memO⟩
  let sO : 𝒪[M] := ⟨sM, hsM_memO⟩
  have hiO2 : iO ^ 2 = -1 := Subtype.ext (Subtype.ext (by simpa [iO, iM] using VB.hiΩ2))
  have hsO2 : sO ^ 2 = 7 := Subtype.ext hsM2
  have hsO_mem : sO ∈ IsLocalRing.maximalIdeal 𝒪[M] :=
    (IsLocalRing.maximalIdeal.isMaximal 𝒪[M]).isPrime.mem_of_pow_mem 2 (hsO2 ▸ h7M_mem)
  have hsO_ne : sO ≠ 0 := by
    intro h0
    have h1 : VB.sΩ = 0 := congrArg (fun x : 𝒪[M] => x.1.1) h0
    have h2 := VB.hsΩ2; rw [h1] at h2; norm_num at h2
  obtain ⟨hroots_len, yO, hyO_mem, hrO_inj, hrO_root⟩ :=
    LocalHenselCert4.exists_distinct_roots_with_witness_of_z4Check (R := 𝒪[M])
      h7M_mem hiO2 hsO_mem hsO_ne hsO2 hcert
  let rO : Fin f.natDegree → 𝒪[M] := fun k =>
    LocalHenselCert4.evalZ4 iO sO (roots[k.val]'(by rw [hroots_len]; exact k.isLt)).1 +
      sO ^ (roots[k.val]'(by rw [hroots_len]; exact k.isLt)).2 * yO k
  have hγ_memO : ∀ (γ : M ≃ₐ[K] M) (x : 𝒪[M]), γ x.1 ∈ 𝒪[M] := fun γ x => by
    change ValuativeRel.valuation M (γ x.1) ≤ 1; rw [γ.valuation_eq]; exact x.2
  have hγ_memMax : ∀ (γ : M ≃ₐ[K] M) (x : 𝒪[M]),
      x ∈ IsLocalRing.maximalIdeal 𝒪[M] → (⟨γ x.1, hγ_memO γ x⟩ : 𝒪[M]) ∈ IsLocalRing.maximalIdeal 𝒪[M] := by
    intro γ x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    apply hx
    let uinv : 𝒪[M] := ⟨γ.symm ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1, hγ_memO γ.symm _⟩
    refine isUnit_iff_exists_inv.mpr ⟨uinv, Subtype.ext ?_⟩
    have h1 : γ x.1 * ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 = 1 := by
      have hO : (⟨γ x.1, hγ_memO γ x⟩ : 𝒪[M]) * ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]) = 1 := by
        rw [← hu]; exact u.mul_inv
      simpa using congrArg (fun z : 𝒪[M] => z.1) hO
    simpa [uinv] using congrArg γ.symm h1
  have hr0_not_fixed : ∀ γ : M ≃ₐ[K] M, γ = VB.σM ∨ γ = VB.τM ∨ γ = VB.σM * VB.τM →
      γ (rO ⟨0, hdeg_pos⟩).1 ≠ (rO ⟨0, hdeg_pos⟩).1 := by
    have h0_lt : 0 < roots.length := by rw [hroots_len]; exact hdeg_pos
    have hhead : roots[0]'h0_lt = roots.headD ((0, 0, 0, 0), 0) := by
      cases roots with
      | nil => simp at h0_lt
      | cons a t => rfl
    let a0 := (roots[0]'h0_lt).1
    have he0_eq : (roots[0]'h0_lt).2 = 1 := by rw [hhead]; exact he0
    have ha0_i' : a0.2.1 % 7 ≠ 0 := by dsimp only [a0]; rw [hhead]; exact ha0_i
    have ha0_pi' : (a0.2.2.1 * a0.2.2.1 + a0.2.2.2 * a0.2.2.2) % 7 ≠ 0 := by
      dsimp only [a0]; rw [hhead]; exact ha0_pi
    let y0 : 𝒪[M] := yO ⟨0, hdeg_pos⟩
    have hy0_mem : y0 ∈ IsLocalRing.maximalIdeal 𝒪[M] := hyO_mem ⟨0, hdeg_pos⟩
    have hr0_eq : rO ⟨0, hdeg_pos⟩ = LocalHenselCert4.evalZ4 iO sO a0 + sO * y0 := by
      change LocalHenselCert4.evalZ4 iO sO a0 + sO ^ (roots[0]'h0_lt).2 * y0 = _
      rw [he0_eq, pow_one]
    have hγ_i_neg : ∀ γ : M ≃ₐ[K] M, γ iM = -iM → γ (rO ⟨0, hdeg_pos⟩).1 ≠ (rO ⟨0, hdeg_pos⟩).1 := by
      intro γ hγi heq
      let γO : 𝒪[M] → 𝒪[M] := fun x => ⟨γ x.1, hγ_memO γ x⟩
      have hγO_add : ∀ x y, γO (x + y) = γO x + γO y := fun x y => Subtype.ext (map_add γ x.1 y.1)
      have hγO_mul : ∀ x y, γO (x * y) = γO x * γO y := fun x y => Subtype.ext (map_mul γ x.1 y.1)
      have hγO_int : ∀ z : ℤ, γO (z : 𝒪[M]) = (z : 𝒪[M]) := fun z => Subtype.ext (map_intCast γ z)
      have hγO_i : γO iO = -iO := Subtype.ext hγi
      have hγO_s_mem : γO sO ∈ IsLocalRing.maximalIdeal 𝒪[M] := hγ_memMax γ sO hsO_mem
      have hdiff0 : γO (rO ⟨0, hdeg_pos⟩) - rO ⟨0, hdeg_pos⟩ = 0 :=
        sub_eq_zero.mpr (Subtype.ext heq)
      have hdiff_eq : γO (rO ⟨0, hdeg_pos⟩) - rO ⟨0, hdeg_pos⟩ =
          (-(2 * a0.2.1 : ℤ) : 𝒪[M]) * iO +
            (γO ((a0.2.2.1 : 𝒪[M]) + (a0.2.2.2 : 𝒪[M]) * iO + y0) * γO sO -
             ((a0.2.2.1 : 𝒪[M]) + (a0.2.2.2 : 𝒪[M]) * iO + y0) * sO) := by
        rw [hr0_eq, LocalHenselCert4.evalZ4]
        simp only [hγO_add, hγO_mul, hγO_int, hγO_i, Int.cast_mul, Int.cast_ofNat]
        ring
      have htail_mem : (γO ((a0.2.2.1 : 𝒪[M]) + (a0.2.2.2 : 𝒪[M]) * iO + y0) * γO sO -
          ((a0.2.2.1 : 𝒪[M]) + (a0.2.2.2 : 𝒪[M]) * iO + y0) * sO) ∈ IsLocalRing.maximalIdeal 𝒪[M] :=
        Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hγO_s_mem) (Ideal.mul_mem_left _ _ hsO_mem)
      have hhead_unit : IsUnit ((-(2 * a0.2.1 : ℤ) : 𝒪[M]) * iO) := by
        have hndvd : (-(2 * a0.2.1 : ℤ)) % 7 ≠ 0 := by omega
        have hu1 := LocalHenselCert.isUnit_intCast_of_not_dvd (R := 𝒪[M]) (q := 7) (by decide)
          (by rw [Nat.cast_ofNat]; exact h7M_mem) hndvd
        rw [Int.cast_neg] at hu1
        have hui : IsUnit iO := isUnit_iff_exists_inv.mpr ⟨-iO, by linear_combination -hiO2⟩
        exact hu1.mul hui
      have hdiff_unit : IsUnit (γO (rO ⟨0, hdeg_pos⟩) - rO ⟨0, hdeg_pos⟩) := by
        rw [hdiff_eq]
        apply isUnit_of_map_unit (IsLocalRing.residue 𝒪[M])
        rw [RingHom.map_add, (IsLocalRing.residue_eq_zero_iff _).mpr htail_mem, add_zero]
        exact hhead_unit.map _
      rw [hdiff0] at hdiff_unit
      exact not_isUnit_zero hdiff_unit
    intro γ hγ
    rcases hγ with rfl | rfl | rfl
    · exact hγ_i_neg VB.σM VB.hσM_i
    · intro heq
      let τO : 𝒪[M] → 𝒪[M] := fun x => ⟨VB.τM x.1, hγ_memO VB.τM x⟩
      have hτO_add : ∀ x y, τO (x + y) = τO x + τO y := fun x y => Subtype.ext (map_add VB.τM x.1 y.1)
      have hτO_mul : ∀ x y, τO (x * y) = τO x * τO y := fun x y => Subtype.ext (map_mul VB.τM x.1 y.1)
      have hτO_int : ∀ z : ℤ, τO (z : 𝒪[M]) = (z : 𝒪[M]) := fun z => Subtype.ext (map_intCast VB.τM z)
      have hτO_i : τO iO = iO := Subtype.ext VB.hτM_i
      have hτO_s : τO sO = -sO := Subtype.ext VB.hτM_s
      have hdiff0 : τO (rO ⟨0, hdeg_pos⟩) - rO ⟨0, hdeg_pos⟩ = 0 :=
        sub_eq_zero.mpr (Subtype.ext heq)
      have hdiff_eq : τO (rO ⟨0, hdeg_pos⟩) - rO ⟨0, hdeg_pos⟩ =
          sO * ((-2 : 𝒪[M]) * ((a0.2.2.1 : 𝒪[M]) + (a0.2.2.2 : 𝒪[M]) * iO) - (τO y0 + y0)) := by
        rw [hr0_eq, LocalHenselCert4.evalZ4]
        simp only [hτO_add, hτO_mul, hτO_int, hτO_i, hτO_s]; ring
      rw [hdiff_eq] at hdiff0
      have hfac0 : (-2 : 𝒪[M]) * ((a0.2.2.1 : 𝒪[M]) + (a0.2.2.2 : 𝒪[M]) * iO) - (τO y0 + y0) = 0 :=
        (mul_eq_zero.mp hdiff0).resolve_left hsO_ne
      have hnorm_unit : IsUnit ((a0.2.2.1 * a0.2.2.1 + a0.2.2.2 * a0.2.2.2 : ℤ) : 𝒪[M]) :=
        LocalHenselCert.isUnit_intCast_of_not_dvd (q := 7) (by decide)
          (by rw [Nat.cast_ofNat]; exact h7M_mem) ha0_pi'
      have hbb_unit : IsUnit ((a0.2.2.1 : 𝒪[M]) + (a0.2.2.2 : 𝒪[M]) * iO) := by
        have hprod : ((a0.2.2.1 : 𝒪[M]) + (a0.2.2.2 : 𝒪[M]) * iO) *
            ((a0.2.2.1 : 𝒪[M]) - (a0.2.2.2 : 𝒪[M]) * iO) =
            ((a0.2.2.1 * a0.2.2.1 + a0.2.2.2 * a0.2.2.2 : ℤ) : 𝒪[M]) := by
          push_cast; linear_combination -((a0.2.2.2 : 𝒪[M]) ^ 2 * hiO2)
        exact isUnit_of_mul_isUnit_left (hprod.symm ▸ hnorm_unit)
      have hneg2_unit : IsUnit (-2 : 𝒪[M]) := by
        have h := LocalHenselCert.isUnit_intCast_of_not_dvd (R := 𝒪[M]) (q := 7) (by decide)
          (by rw [Nat.cast_ofNat]; exact h7M_mem) (z := -2) (by decide)
        rw [Int.cast_neg, Int.cast_ofNat] at h
        exact h
      have htail_mem : τO y0 + y0 ∈ IsLocalRing.maximalIdeal 𝒪[M] :=
        Ideal.add_mem _ (hγ_memMax VB.τM y0 hy0_mem) hy0_mem
      have hunit : IsUnit ((-2 : 𝒪[M]) * ((a0.2.2.1 : 𝒪[M]) + (a0.2.2.2 : 𝒪[M]) * iO) - (τO y0 + y0)) := by
        apply isUnit_of_map_unit (IsLocalRing.residue 𝒪[M])
        rw [RingHom.map_sub, (IsLocalRing.residue_eq_zero_iff _).mpr htail_mem, sub_zero]
        exact (hneg2_unit.mul hbb_unit).map _
      rw [hfac0] at hunit
      exact not_isUnit_zero hunit
    · apply hγ_i_neg (VB.σM * VB.τM)
      change VB.σM (VB.τM iM) = -iM
      rw [VB.hτM_i, VB.hσM_i]
  -- Step 2: Embed `L = fQ.SplittingField` into `M` and locate `α₀ ∈ L` mapping to `rO ⟨0, hdeg_pos⟩`.
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) := IsSepClosed.lift
  let σ : L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let ι : L →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) := τ.comp σ
  let fΩ : Polynomial Ω := fQ.map (algebraMap ℚ Ω)
  have hfΩ_ne : fΩ ≠ 0 := by dsimp only [fΩ]; rw [hfQ]; exact ((hf_monic.map _).map _).ne_zero
  have hfΩ_deg : fΩ.natDegree = f.natDegree := by
    dsimp only [fΩ]; rw [hfQ, (hf_monic.map (Int.castRingHom ℚ)).natDegree_map, hf_monic.natDegree_map]
  let rΩ : Fin f.natDegree → Ω := fun k => (rO k).1.1
  have hrΩ_inj : Function.Injective rΩ := fun j k hjk => hrO_inj (Subtype.ext (Subtype.ext hjk))
  have hS_eq : Finset.univ.image rΩ = fΩ.roots.toFinset := by
    have hS_card : (Finset.univ.image rΩ).card = f.natDegree := by
      rw [Finset.card_image_of_injective _ hrΩ_inj]; simp
    have hS_sub : Finset.univ.image rΩ ⊆ fΩ.roots.toFinset := by
      intro x hx; rw [Finset.mem_image] at hx; obtain ⟨k, _, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfΩ_ne]
      have hrootO := hrO_root k; rw [hfCoeffs] at hrootO
      have hmap : fΩ = (f.map (Int.castRingHom 𝒪[M])).map (M.val.toRingHom.comp 𝒪[M].subtype) := by
        dsimp only [fΩ]; rw [hfQ, Polynomial.map_map, Polynomial.map_map]
        congr 1; exact RingHom.ext_int _ _
      rw [Polynomial.IsRoot, hmap, Polynomial.eval_map]
      change Polynomial.eval₂ (M.val.toRingHom.comp 𝒪[M].subtype)
        ((M.val.toRingHom.comp 𝒪[M].subtype) (rO k)) (f.map (Int.castRingHom 𝒪[M])) = 0
      rw [Polynomial.eval₂_map, ← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ (Int.castRingHom 𝒪[M]) (rO k) f = 0 := by
        simpa [Polynomial.IsRoot, Polynomial.eval_map] using hrootO
      rw [h0, map_zero]
    exact Finset.eq_of_subset_of_card_le hS_sub (by
      rw [hS_card]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fΩ).trans (le_of_eq hfΩ_deg)))
  have hroots_in_M : ∀ α ∈ fQ.rootSet L, ι α ∈ M := by
    intro α hα
    have hια_mem : ι α ∈ fΩ.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfΩ_ne]
      have h1 : Polynomial.aeval (ι α) fQ = 0 := by
        rw [Polynomial.aeval_algHom_apply, (Polynomial.mem_rootSet.mp hα).2, map_zero]
      simpa [fΩ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using h1
    rw [← hS_eq, Finset.mem_image] at hια_mem
    obtain ⟨k, _, hk⟩ := hια_mem; rw [← hk]; exact (rO k).1.2
  have hL_in_M : ∀ x : L, ι x ∈ M := by
    intro x
    let E : Subalgebra ℚ L := Algebra.adjoin ℚ (fQ.rootSet L)
    have hE_top : E = ⊤ := Polynomial.SplittingField.adjoin_rootSet fQ
    let S : Subalgebra ℚ L :=
      { carrier := {y : L | ι y ∈ M}
        mul_mem' := fun {a b} ha hb => by change ι (a * b) ∈ M; rw [map_mul]; exact M.mul_mem ha hb
        add_mem' := fun {a b} ha hb => by change ι (a + b) ∈ M; rw [map_add]; exact M.add_mem ha hb
        algebraMap_mem' := fun q => by
          change ι (algebraMap ℚ L q) ∈ M
          rw [ι.commutes]; exact M.algebraMap_mem (algebraMap ℚ K q) }
    show x ∈ S
    exact (Algebra.adjoin_le_iff (S := S)).mpr (fun α hα => hroots_in_M α hα)
      (show x ∈ E by rw [hE_top]; trivial)
  have hα0_exists : ∃ α0 : L, ι α0 = rΩ ⟨0, hdeg_pos⟩ := by
    have hsplitsL : (fQ.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits fQ
    have hsepL : (fQ.map (algebraMap ℚ L)).Separable := hfQ_irr.separable.map
    have hL_card : (fQ.map (algebraMap ℚ L)).roots.toFinset.card = f.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsepL),
        ← Polynomial.Splits.natDegree_eq_card_roots hsplitsL, Polynomial.natDegree_map, hfQ,
        hf_monic.natDegree_map]
    let img : Finset Ω := (fQ.map (algebraMap ℚ L)).roots.toFinset.image ι
    have himg_card : img.card = f.natDegree := by
      rw [Finset.card_image_of_injective _ (show Function.Injective ι from ι.injective), hL_card]
    have himg_sub : img ⊆ fΩ.roots.toFinset := by
      intro x hx; rw [Finset.mem_image] at hx; obtain ⟨α, hα, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfΩ_ne]
      have h0 : Polynomial.aeval α fQ = 0 := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots] at hα
        · simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hα
        · exact Polynomial.map_ne_zero hfQ_irr.ne_zero
      have h1 : Polynomial.aeval (ι α) fQ = 0 := by rw [Polynomial.aeval_algHom_apply, h0, map_zero]
      simpa [fΩ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using h1
    have himg_eq : img = fΩ.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by
        rw [himg_card]
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fΩ).trans (le_of_eq hfΩ_deg)))
    have hr0_mem : rΩ ⟨0, hdeg_pos⟩ ∈ img := by
      rw [himg_eq, ← hS_eq]; exact Finset.mem_image_of_mem rΩ (Finset.mem_univ _)
    rw [Finset.mem_image] at hr0_mem; obtain ⟨α0, _, hα0⟩ := hr0_mem; exact ⟨α0, hα0⟩
  obtain ⟨α0, hα0⟩ := hα0_exists
  -- Step 3: Lift `φLoc` via `SL2.q8_relations_of_v4_lifts` + `build_Q8_lift` and finish with `LocalBrauerBridge`!
  let φLoc : AbsoluteGaloisGroup K →* PSL2 23 :=
    (sl2_23_embeddingProblem r).π.comp (absoluteGaloisGroupMap τ).toMonoidHom
  let resM : AbsoluteGaloisGroup K →* (M ≃ₐ[K] M) := M.val.restrictNormalHom
  let resN : AbsoluteGaloisGroup K →* (N ≃ₐ[K] N) := N.val.restrictNormalHom
  have hφ_of_fixM : ∀ g : AbsoluteGaloisGroup K, (∀ y ∈ M, g y = y) → φLoc g = 1 := by
    intro g hfix
    change r.iso.symm (σ.restrictNormalHom (absoluteGaloisGroupMap τ g)) = 1
    rw [MulEquiv.map_eq_one_iff]
    ext x; apply σ.injective; apply τ.injective
    have h1 := σ.restrictNormalHom_commutes (absoluteGaloisGroupMap τ g) x
    have h2 := absoluteGaloisGroupMap_commutes τ g (σ x)
    exact (congrArg τ h1).trans (h2.trans (hfix (ι x) (hL_in_M x)))
  have hφ_ne_of_move_r0 : ∀ g : AbsoluteGaloisGroup K, g (rΩ ⟨0, hdeg_pos⟩) ≠ rΩ ⟨0, hdeg_pos⟩ → φLoc g ≠ 1 := by
    intro g hmove h1
    apply hmove
    have hgal1 : σ.restrictNormalHom (absoluteGaloisGroupMap τ g) = 1 :=
      (MulEquiv.map_eq_one_iff r.iso.symm).mp h1
    have hα0_fix : σ.restrictNormalHom (absoluteGaloisGroupMap τ g) α0 = α0 := by rw [hgal1]; rfl
    have hcomm1 := σ.restrictNormalHom_commutes (absoluteGaloisGroupMap τ g) α0
    have hcomm2 := absoluteGaloisGroupMap_commutes τ g (σ α0)
    have heq : g (ι α0) = ι α0 :=
      hcomm2.symm.trans ((congrArg τ hcomm1).symm.trans (by rw [hα0_fix]; rfl))
    rwa [hα0] at heq
  obtain ⟨gσ, hgσ⟩ := AlgHom.restrictNormalHom_surjective M.val VB.σM
  obtain ⟨gτ, hgτ⟩ := AlgHom.restrictNormalHom_surjective M.val VB.τM
  have hgσ_act : ∀ x : M, gσ x.1 = (VB.σM x : Ω) := fun x => by
    have := M.val.restrictNormalHom_commutes gσ x; rw [hgσ] at this; exact this.symm
  have hgτ_act : ∀ x : M, gτ x.1 = (VB.τM x : Ω) := fun x => by
    have := M.val.restrictNormalHom_commutes gτ x; rw [hgτ] at this; exact this.symm
  have hφ_gσ_ne : φLoc gσ ≠ 1 := hφ_ne_of_move_r0 gσ (by
    rw [show rΩ ⟨0, hdeg_pos⟩ = (rO ⟨0, hdeg_pos⟩).1.1 from rfl, hgσ_act]
    exact fun h => hr0_not_fixed VB.σM (Or.inl rfl) (Subtype.ext h))
  have hφ_gτ_ne : φLoc gτ ≠ 1 := hφ_ne_of_move_r0 gτ (by
    rw [show rΩ ⟨0, hdeg_pos⟩ = (rO ⟨0, hdeg_pos⟩).1.1 from rfl, hgτ_act]
    exact fun h => hr0_not_fixed VB.τM (Or.inr (Or.inl rfl)) (Subtype.ext h))
  have hφ_gσ_sq : φLoc gσ * φLoc gσ = 1 := by
    rw [← map_mul]; apply hφ_of_fixM (gσ * gσ); intro y hy
    have hcomm := M.val.restrictNormalHom_commutes (gσ * gσ) ⟨y, hy⟩
    have hσ2 : VB.σM * VB.σM = 1 := VB.hM_ext _ _ (by simp [VB.hσM_i]) (by simp [VB.hσM_s])
    have hres : M.val.restrictNormalHom (gσ * gσ) = 1 := by rw [map_mul, hgσ, hσ2]
    rw [hres] at hcomm; exact hcomm.symm
  have hφ_gτ_sq : φLoc gτ * φLoc gτ = 1 := by
    rw [← map_mul]; apply hφ_of_fixM (gτ * gτ); intro y hy
    have hcomm := M.val.restrictNormalHom_commutes (gτ * gτ) ⟨y, hy⟩
    have hτ2 : VB.τM * VB.τM = 1 := VB.hM_ext _ _ (by simp [VB.hτM_i]) (by simp [VB.hτM_s])
    have hres : M.val.restrictNormalHom (gτ * gτ) = 1 := by rw [map_mul, hgτ, hτ2]
    rw [hres] at hcomm; exact hcomm.symm
  have hφ_comm : φLoc gσ * φLoc gτ = φLoc gτ * φLoc gσ := by
    have hker : φLoc ((gσ * gτ) * (gτ * gσ)⁻¹) = 1 := by
      apply hφ_of_fixM; intro y hy
      have hcomm := M.val.restrictNormalHom_commutes ((gσ * gτ) * (gτ * gσ)⁻¹) ⟨y, hy⟩
      have hστ : VB.σM * VB.τM = VB.τM * VB.σM :=
        VB.hM_ext _ _ (by simp [VB.hσM_i, VB.hτM_i]) (by simp [VB.hσM_s, VB.hτM_s])
      have hres : M.val.restrictNormalHom ((gσ * gτ) * (gτ * gσ)⁻¹) = 1 := by
        rw [map_mul, map_inv, map_mul, map_mul, hgσ, hgτ, hστ, mul_inv_cancel]
      rw [hres] at hcomm; exact hcomm.symm
    rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one] at hker; exact hker
  have hφ_gσ_ne_gτ : φLoc gσ ≠ φLoc gτ := by
    intro heq
    have hprod1 : φLoc (gσ * gτ) = 1 := by rw [map_mul, heq, hφ_gτ_sq]
    apply hφ_ne_of_move_r0 (gσ * gτ) _ hprod1
    change gσ (gτ (rO ⟨0, hdeg_pos⟩).1.1) ≠ (rO ⟨0, hdeg_pos⟩).1.1
    rw [hgτ_act, hgσ_act]
    exact fun h => hr0_not_fixed (VB.σM * VB.τM) (Or.inr (Or.inr rfl)) (Subtype.ext h)
  obtain ⟨A, hA⟩ := projSL2_23_surjective (φLoc gσ)
  obtain ⟨Bmat, hB⟩ := projSL2_23_surjective (φLoc gτ)
  obtain ⟨hAA, hBB, hAB_anti⟩ := SL2.q8_relations_of_v4_lifts
    (hA.symm ▸ hφ_gσ_ne) (hB.symm ▸ hφ_gτ_ne) (hA.symm ▸ hB.symm ▸ hφ_gσ_ne_gτ)
    (hA.symm ▸ hφ_gσ_sq) (hB.symm ▸ hφ_gτ_sq) (hA.symm ▸ hB.symm ▸ hφ_comm)
  obtain ⟨ψ, hψ_proj⟩ := hQ8_lift A Bmat hAA hBB hAB_anti
  let β : AbsoluteGaloisGroup K →* SL2 23 := ψ.comp resN
  have hcomp : projSL2_23.comp β = φLoc := by
    ext g
    let a : Bool := decide ((resN g ⟨VB.iΩ, hMN VB.hiM⟩ : Ω) = -VB.iΩ)
    let b : Bool := decide ((resN g ⟨VB.sΩ, hMN VB.hsM⟩ : Ω) = -VB.sΩ)
    let g' : AbsoluteGaloisGroup K := (if a then gσ else 1) * (if b then gτ else 1)
    have hproj_β : projSL2_23 (β g) = φLoc g' := by
      change projSL2_23 (ψ (resN g)) = φLoc ((if a then gσ else 1) * (if b then gτ else 1))
      rw [hψ_proj (resN g), map_mul]
      congr 1
      · by_cases h : (resN g ⟨VB.iΩ, hMN VB.hiM⟩ : Ω) = -VB.iΩ <;> simp [a, h, hA]
      · by_cases h : (resN g ⟨VB.sΩ, hMN VB.hsM⟩ : Ω) = -VB.sΩ <;> simp [b, h, hB]
    have hdiff_fix : ∀ y ∈ M, (g * g'⁻¹) y = y := by
      have hiΩ_ne_neg : VB.iΩ ≠ -VB.iΩ := by
        intro h; have h1 : (2 : Ω) * VB.iΩ = 0 := by linear_combination h
        have h2 : VB.iΩ = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
        have h3 := VB.hiΩ2; rw [h2] at h3; norm_num at h3
      have hsΩ_ne_neg : VB.sΩ ≠ -VB.sΩ := by
        intro h; have h1 : (2 : Ω) * VB.sΩ = 0 := by linear_combination h
        have h2 : VB.sΩ = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
        have h3 := VB.hsΩ2; rw [h2] at h3; norm_num at h3
      have hgi_or : (resN g ⟨VB.iΩ, hMN VB.hiM⟩ : Ω) = VB.iΩ ∨ (resN g ⟨VB.iΩ, hMN VB.hiM⟩ : Ω) = -VB.iΩ := by
        have h2 : (resN g ⟨VB.iΩ, hMN VB.hiM⟩ : Ω) ^ 2 = -1 := by
          have h1 : resN g ((⟨VB.iΩ, hMN VB.hiM⟩ : N) ^ 2) = -1 := by
            rw [show (⟨VB.iΩ, hMN VB.hiM⟩ : N) ^ 2 = -1 from Subtype.ext (by simpa using VB.hiΩ2),
              map_neg, map_one]
          have hval := congrArg N.val h1
          rw [map_pow, map_pow, map_neg, map_one] at hval
          exact hval
        have hfac : ((resN g ⟨VB.iΩ, hMN VB.hiM⟩ : Ω) - VB.iΩ) *
            ((resN g ⟨VB.iΩ, hMN VB.hiM⟩ : Ω) + VB.iΩ) = 0 := by linear_combination h2 - VB.hiΩ2
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      have hgs_or : (resN g ⟨VB.sΩ, hMN VB.hsM⟩ : Ω) = VB.sΩ ∨ (resN g ⟨VB.sΩ, hMN VB.hsM⟩ : Ω) = -VB.sΩ := by
        have h2 : (resN g ⟨VB.sΩ, hMN VB.hsM⟩ : Ω) ^ 2 = 7 := by
          have h1 : resN g ((⟨VB.sΩ, hMN VB.hsM⟩ : N) ^ 2) = 7 := by
            rw [show (⟨VB.sΩ, hMN VB.hsM⟩ : N) ^ 2 = 7 from Subtype.ext (by
              change N.val ((⟨VB.sΩ, hMN VB.hsM⟩ : N) ^ 2) = N.val 7
              rw [map_pow, map_ofNat]; exact VB.hsΩ2)]
            exact map_ofNat (resN g) 7
          have hval := congrArg N.val h1
          rw [map_pow, map_pow, map_ofNat] at hval
          exact hval
        have hfac : ((resN g ⟨VB.sΩ, hMN VB.hsM⟩ : Ω) - VB.sΩ) *
            ((resN g ⟨VB.sΩ, hMN VB.hsM⟩ : Ω) + VB.sΩ) = 0 := by linear_combination h2 - VB.hsΩ2
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      have hres_g' : resM g' = (if a then VB.σM else 1) * (if b then VB.τM else 1) := by
        dsimp only [g']; rw [map_mul]; congr 1
        · cases a
          · simp
          · exact hgσ
        · cases b
          · simp
          · exact hgτ
      have hg_i : (resM g iM : Ω) = (resM g' iM : Ω) := by
        have h1 : (resM g iM : Ω) = (resN g ⟨VB.iΩ, hMN VB.hiM⟩ : Ω) :=
          (M.val.restrictNormalHom_commutes g iM).trans (N.val.restrictNormalHom_commutes g ⟨VB.iΩ, hMN VB.hiM⟩).symm
        rw [h1, hres_g']
        rcases hgi_or with h | h <;> cases hb : b <;>
          simp [a, h, hiΩ_ne_neg, VB.hσM_i, VB.hτM_i, iM]
      have hg_s : (resM g sM : Ω) = (resM g' sM : Ω) := by
        have h1 : (resM g sM : Ω) = (resN g ⟨VB.sΩ, hMN VB.hsM⟩ : Ω) :=
          (M.val.restrictNormalHom_commutes g sM).trans (N.val.restrictNormalHom_commutes g ⟨VB.sΩ, hMN VB.hsM⟩).symm
        rw [h1, hres_g']
        rcases hgs_or with h | h <;> cases ha : a <;>
          simp [b, h, hsΩ_ne_neg, VB.hσM_s, VB.hτM_s, sM]
      have hres_eq : resM g = resM g' := VB.hM_ext _ _ (Subtype.ext hg_i) (Subtype.ext hg_s)
      intro y hy
      have hcomm := M.val.restrictNormalHom_commutes (g * g'⁻¹) ⟨y, hy⟩
      have hres1 : M.val.restrictNormalHom (g * g'⁻¹) = 1 := by
        rw [map_mul, map_inv]; change resM g * (resM g')⁻¹ = 1; rw [hres_eq, mul_inv_cancel]
      rw [hres1] at hcomm; exact hcomm.symm
    have hφ_eq : φLoc g = φLoc g' := by
      have h1 : φLoc (g * g'⁻¹) = 1 := hφ_of_fixM (g * g'⁻¹) hdiff_fix
      rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1
    change projSL2_23 (β g) = φLoc g
    rw [hproj_β, hφ_eq]
  have hopen_β : IsOpen (β.ker : Set (AbsoluteGaloisGroup K)) := by
    have hle_ker : resN.ker ≤ β.ker := by
      intro g hg; rw [MonoidHom.mem_ker] at hg ⊢; change ψ (resN g) = 1; rw [hg, map_one]
    have hopen_resN : IsOpen (resN.ker : Set (AbsoluteGaloisGroup K)) := by
      have hfix_le : N.fixingSubgroup ≤ resN.ker := by
        intro g hg; rw [MonoidHom.mem_ker]; apply AlgEquiv.ext; rintro ⟨y, hyN⟩; apply Subtype.ext
        exact (N.val.restrictNormalHom_commutes g ⟨y, hyN⟩).trans (hg ⟨y, hyN⟩)
      exact Subgroup.isOpen_mono hfix_le (IntermediateField.fixingSubgroup_isOpen N)
    exact Subgroup.isOpen_mono hle_ker hopen_resN
  exact finiteInvAt_sl2_23_eq_zero_of_exists_local_lift r v τ β hopen_β hcomp

/-! ## Section 4: Kernel-checked local splitting certificate for `f₂₃` at `q = 7` -/

namespace Local7Data

/-- Approximate roots `(a_j, e_j)` of `f₂₃` in `(ℤ / 7⁶ ℤ)[i, π] / (i² + 1, π² - 7)`,
generated by `compute/psl23-local-7/01-local-7.gp.txt`. -/
def roots7 : List ((ℤ × ℤ × ℤ × ℤ) × ℕ) := [
  ((14749, 45284, 117541, 44944), 1),
  ((14749, 72365, 117541, 72705), 1),
  ((14749, 72365, 108, 44944), 1),
  ((14749, 45284, 108, 72705), 1),
  ((102612, 99221, 27181, 56973), 5),
  ((102612, 18428, 27181, 60676), 5),
  ((102612, 18428, 90468, 56973), 5),
  ((102612, 99221, 90468, 60676), 5),
  ((99688, 81469, 52778, 112952), 1),
  ((99688, 36180, 64871, 112952), 1),
  ((99688, 36180, 52778, 4697), 1),
  ((99688, 81469, 64871, 4697), 1),
  ((30382, 37464, 49606, 73701), 3),
  ((30382, 37464, 68043, 43948), 3),
  ((30382, 80185, 49606, 43948), 3),
  ((30382, 80185, 68043, 73701), 3),
  ((93659, 95827, 58199, 53380), 3),
  ((93659, 21822, 58199, 64269), 3),
  ((93659, 21822, 59450, 53380), 3),
  ((93659, 95827, 59450, 64269), 3),
  ((41270, 68296, 62354, 90721), 1),
  ((41270, 49353, 62354, 26928), 1),
  ((41270, 49353, 55295, 90721), 1),
  ((41270, 68296, 55295, 26928), 1)
]

end Local7Data

/-- Kernel-checked local Hensel splitting certificate for `f₂₃` in `ℚ₇(i, √7)`. -/
theorem f23_local7_ok :
    LocalHenselCert4.z4CheckLocalRoots 6 24 RealRootCert.f23Coeffs Local7Data.roots7 = true := by
  decide +kernel

/-- **Target `T2c-3` (general form, strictly standard axioms):**
For any isomorphism `iso : PSL₂(𝔽₂₃) ≃* Gal(f₂₃.SplittingField / ℚ)` and any finite place `v` of
`ℚ` lying over `7`, the local Brauer invariant of `sl2_23_brauerClass` vanishes at `v`. -/
theorem finiteInvAt_f23_at_7_of_iso
    (iso : PSL2 23 ≃* (f23Q.SplittingField ≃ₐ[ℚ] f23Q.SplittingField))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (7 : 𝓞 ℚ) ∈ v.asIdeal) :
    finiteInvAt ℚ v (sl2_23_brauerClass
      { L := f23Q.SplittingField
        to_field := inferInstance
        to_algebra := inferInstance
        to_isGalois := IsGalois.of_separable_splitting_field f23Q_irreducible.separable
        iso := iso }) = 0 := by
  exact finiteInvAt_sl2_23_eq_zero_of_v4_q8_splitting
    (f := f23) (fQ := f23Q) rfl f23_monic f23Q_irreducible iso v hv
    (B := 6) RealRootCert.f23_eq_polyOfListInt.symm
    (by simpa [f23_natDegree] using f23_local7_ok)
    (by rw [f23_natDegree]; decide)
    rfl (by decide) (by decide)

end Sl2F23Galois

