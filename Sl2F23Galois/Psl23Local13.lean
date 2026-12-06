/-
# Local Brauer-invariant vanishing at `q = 13` (Target `T2c-2`)

This module proves `Sl2F23Galois.finiteInvAt_f23_at_13_of_iso` (discharging
`Targets.finiteInvAt_f23_at_13`), with zero `sorry`, zero `native_decide`, and axioms
⊆ `[propext, Classical.choice, Quot.sound]`.

## Method: Quadratic-Eisenstein Hensel splitting + odd-degree cyclic `C₄` Kummer lifting

1. **Executable `LocalHenselCertQuad` over `(ℤ / q^B ℤ)[ω, π] / (ω² - d, π^m - c·q)`:**
   Generalizes `LocalHenselCert` (`Psl23Local61_113.lean`) to quadratic-unramified-by-Eisenstein
   local rings `R` containing `ω` (`ω² = d`) and `π ∈ 𝔪_R \ {0}` (`π^m = c·q`). A head coefficient
   `u + v ω` is certified to be a unit via the norm `(u + v ω)(u - v ω) = u² - d v²` whenever
   `q ∤ (u² - d v²)`. Reuses `exists_isRoot_close_of_deriv_eq_pow_mul_unit` and
   `root_ne_of_sub_eq_pow_mul_unit` (`Psl23Local61_113.lean`). (Also reusable for `T2c-3` at `q = 7`.)
2. **Non-square transfer & `X⁴ - d` irreducibility:**
   - `not_isSquare_intCast_adicCompletion`: by density of `ℚ` in `v.adicCompletion ℚ`, if `d` is a
     non-square in `ZMod q`, then `d` is not a square in `v.adicCompletion ℚ`.
   - Over an odd-degree Eisenstein extension `E = K(π)` (`π^m = c·q`, `Odd m`), `d` remains a
     non-square (else `2 ∣ [E : K] = m`). Since `ζ₄ ∈ K ⊆ E` (`5² + 1 ≡ 0 mod 13`), `X⁴ - d` is
     irreducible over `E`, defining a cyclic `C₄`-extension `N = E(η) / E` whose index-2 subgroup
     fixes `M = E(η²) = E(√d)`.
3. **Instantiation at `q = 13` (`d = 2, c = 2, m = 3, B = 4`):**
   `f23_local13_ok` certifies via `decide +kernel` (using < 1 KB of data from
   `compute/psl23-local-13/01-local-13.out.txt`) that `f₂₃` has 24 distinct roots in
   `M = ℚ₁₃(√2, (2·13)^{1/3})`. Thus `f23Q.SplittingField` embeds into `M`, the local Galois map
   `G_E → PSL₂(𝔽₂₃)` factors through `Gal(N/E) ≃ C₄ → Gal(M/E) ≃ C₂`, lifts continuously to
   `SL₂(𝔽₂₃)`, and `LocalOddReduction.finiteInvAt_sl2_23_eq_zero_of_odd_degree_local_lift`
   concludes `finiteInvAt ℚ v (sl2_23_brauerClass r) = 0`.
-/
import Sl2F23Galois.LocalOddReduction
import Sl2F23Galois.Psl23Local61_113

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois

open IsDedekindDomain NumberField Polynomial ValuativeRel TauCeti TauCeti.ClassFieldTheory
open scoped NumberField Polynomial

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ## Section 1: Executable `LocalHenselCertQuad` over `(ℤ / q^B ℤ)[ω, π] / (ω² - d, π^m - c·q)` -/

namespace LocalHenselCertQuad

/-- Evaluate a quadratic pair `(u, v)` at `ω`: `u + v * ω`. -/
def evalPair {R : Type*} [CommRing R] (ω : R) (p : ℤ × ℤ) : R :=
  (p.1 : R) + (p.2 : R) * ω

/-- Evaluate an ascending coefficient list over `ℤ × ℤ` at `(ω, π)`. -/
def evalPi {R : Type*} [CommRing R] (ω π : R) : List (ℤ × ℤ) → R
  | [] => 0
  | p :: ps => evalPair ω p + π * evalPi ω π ps

def splitLast : List (ℤ × ℤ) → List (ℤ × ℤ) × (ℤ × ℤ)
  | [] => ([], (0, 0))
  | [x] => ([], x)
  | x :: xs =>
      let p := splitLast xs
      (x :: p.1, p.2)

def mulByPi (cq : ℤ) (v : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  let p := splitLast v
  (p.2.1 * cq, p.2.2 * cq) :: p.1

def scaleAddMod (d M : ℤ) (a : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | x :: xs, y :: ys =>
      (((a.1 * x.1 + d * a.2 * x.2 + y.1) % M),
       ((a.1 * x.2 + a.2 * x.1 + y.2) % M)) :: scaleAddMod d M a xs ys
  | _, _ => []

def polyMulMod (d cq M : ℤ) (a b : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  a.foldr (fun c acc => scaleAddMod d M c b (mulByPi cq acc)) (List.replicate b.length (0, 0))

def addConstMod (M k : ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => []
  | x :: xs => ((x.1 + k) % M, x.2) :: xs

def evalPolyMod (d cq M : ℤ) (coeffsAsc : List ℤ) (a : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  coeffsAsc.foldr (fun c acc => addConstMod M c (polyMulMod d cq M acc a))
    (List.replicate a.length (0, 0))

def subList : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | x :: xs, y :: ys => (x.1 - y.1, x.2 - y.2) :: subList xs ys
  | _, _ => []

def shiftDivQ (q c : ℤ) : List (ℤ × ℤ) → Option (List (ℤ × ℤ))
  | [] => none
  | z0 :: zs =>
      if z0.1 % q == 0 && z0.2 % q == 0 then
        some (zs.map (fun p => (c * p.1, c * p.2)) ++ [(z0.1 / q, z0.2 / q)])
      else none

def shiftDivQIter (q c : ℤ) : ℕ → List (ℤ × ℤ) → Option (List (ℤ × ℤ))
  | 0, v => some v
  | k + 1, v =>
      match shiftDivQ q c v with
      | none => none
      | some w => shiftDivQIter q c k w

def checkUnitHead (q d : ℤ) (v : List (ℤ × ℤ)) : Bool :=
  match v with
  | [] => false
  | z0 :: _ => (z0.1 * z0.1 - d * z0.2 * z0.2) % q != 0

def checkSepUpTo (q d c : ℤ) (v : List (ℤ × ℤ)) : ℕ → Bool
  | 0 => checkUnitHead q d v
  | k + 1 =>
      if checkUnitHead q d v then true
      else
        match shiftDivQ q c v with
        | none => false
        | some w => checkSepUpTo q d c w k

def checkRootEntry (q d c : ℤ) (m B : ℕ) (fCoeffs dfCoeffs : List ℤ)
    (entry : List (ℤ × ℤ) × ℕ) : Bool :=
  let a := entry.1
  let e := entry.2
  let M := q ^ B
  let cq := c * q
  (a.length == m) &&
  decide (2 * e + 1 ≤ m * B) &&
  (shiftDivQIter q c (2 * e + 1) (evalPolyMod d cq M fCoeffs a)).isSome &&
  match shiftDivQIter q c e (evalPolyMod d cq M dfCoeffs a) with
  | none => false
  | some w => checkUnitHead q d w

def checkAllPairs (q d c : ℤ) : List (List (ℤ × ℤ) × ℕ) → Bool
  | [] => true
  | x :: xs =>
      xs.all (fun y => checkSepUpTo q d c (subList x.1 y.1) (min x.2 y.2)) &&
      checkAllPairs q d c xs

def checkLocalRoots (q d c : ℤ) (m B deg : ℕ) (fCoeffs : List ℤ)
    (roots : List (List (ℤ × ℤ) × ℕ)) : Bool :=
  let dfCoeffs := LocalHenselCert.derivCoeffs fCoeffs
  decide (0 < m) &&
  (roots.length == deg) &&
  roots.all (checkRootEntry q d c m B fCoeffs dfCoeffs) &&
  checkAllPairs q d c roots

/-! ### Soundness lemmas for `LocalHenselCertQuad` -/

private lemma evalPi_replicate_zero {R : Type*} [CommRing R] (ω π : R) :
    ∀ k : ℕ, evalPi ω π (List.replicate k (0, 0)) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, evalPi, evalPair, evalPi_replicate_zero ω π k]

private lemma splitLast_length :
    ∀ (v : List (ℤ × ℤ)), 0 < v.length → (splitLast v).1.length + 1 = v.length
  | [], h => by simp at h
  | [_], _ => rfl
  | _ :: y :: ys, _ => by
      have ih := splitLast_length (y :: ys) (by simp)
      simp only [splitLast, List.length_cons] at ih ⊢
      omega

private lemma evalPi_splitLast {R : Type*} [CommRing R] (ω π : R) :
    ∀ (v : List (ℤ × ℤ)), 0 < v.length →
      evalPi ω π v = evalPi ω π (splitLast v).1 + evalPair ω (splitLast v).2 * π ^ (v.length - 1)
  | [], h => by simp at h
  | [x], _ => by simp [splitLast, evalPi]
  | x :: y :: ys, _ => by
      have ih := evalPi_splitLast ω π (y :: ys) (by simp)
      simp only [splitLast, evalPi, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih, mul_add]
      have hpow : π * (evalPair ω (splitLast (y :: ys)).2 * π ^ ys.length) =
          evalPair ω (splitLast (y :: ys)).2 * π ^ (ys.length + 1) := by
        rw [pow_succ]; ring
      rw [hpow, add_assoc]

private lemma mulByPi_length (cq : ℤ) {v : List (ℤ × ℤ)} (hv : 0 < v.length) :
    (mulByPi cq v).length = v.length := by
  unfold mulByPi
  simp only [List.length_cons]
  exact splitLast_length v hv

private lemma evalPi_mulByPi {R : Type*} [CommRing R] {ω π : R} {m : ℕ} {cq : ℤ}
    (hm : 0 < m) (hπm : π ^ m = (cq : R)) {v : List (ℤ × ℤ)} (hv : v.length = m) :
    evalPi ω π (mulByPi cq v) = π * evalPi ω π v := by
  have hvpos : 0 < v.length := by omega
  unfold mulByPi
  simp only [evalPi, evalPair, Int.cast_mul]
  rw [evalPi_splitLast ω π v hvpos, hv]
  have hpow : π * π ^ (m - 1) = π ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [mul_add, ← mul_assoc, mul_comm π (evalPair ω (splitLast v).2), mul_assoc, mul_assoc, hpow, hπm]
  dsimp only [evalPair]
  ring

private lemma scaleAddMod_length (d M : ℤ) (a : ℤ × ℤ) :
    ∀ (xs ys : List (ℤ × ℤ)), xs.length = ys.length → (scaleAddMod d M a xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [scaleAddMod, scaleAddMod_length d M a xs ys h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma evalPi_scaleAddMod {R : Type*} [CommRing R] {ω : R} (π : R) {d : ℤ} (M : ℤ)
    (hω : ω ^ 2 = (d : R)) (a : ℤ × ℤ) :
    ∀ (xs ys : List (ℤ × ℤ)), xs.length = ys.length →
      ∃ t : R, evalPi ω π (scaleAddMod d M a xs ys) =
        evalPair ω a * evalPi ω π xs + evalPi ω π ys + (M : R) * t
  | [], [], _ => ⟨0, by simp [scaleAddMod, evalPi]⟩
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      obtain ⟨t, ht⟩ := evalPi_scaleAddMod π M hω a xs ys h
      let q1 : ℤ := (a.1 * x.1 + d * a.2 * x.2 + y.1) / M
      let q2 : ℤ := (a.1 * x.2 + a.2 * x.1 + y.2) / M
      have hm1 : (a.1 * x.1 + d * a.2 * x.2 + y.1) % M =
          a.1 * x.1 + d * a.2 * x.2 + y.1 + M * (-q1) := by
        have := Int.emod_add_mul_ediv (a.1 * x.1 + d * a.2 * x.2 + y.1) M
        linarith
      have hm2 : (a.1 * x.2 + a.2 * x.1 + y.2) % M =
          a.1 * x.2 + a.2 * x.1 + y.2 + M * (-q2) := by
        have := Int.emod_add_mul_ediv (a.1 * x.2 + a.2 * x.1 + y.2) M
        linarith
      refine ⟨(-q1 : R) + (-q2 : R) * ω + π * t, ?_⟩
      simp only [scaleAddMod, evalPi, evalPair, hm1, hm2, Int.cast_add, Int.cast_mul, Int.cast_neg]
      rw [ht]
      dsimp only [evalPair]
      linear_combination -(a.2 : R) * (x.2 : R) * hω
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma polyMulMod_length {m : ℕ} (hm : 0 < m) (d cq M : ℤ) (a b : List (ℤ × ℤ))
    (hb : b.length = m) : (polyMulMod d cq M a b).length = m := by
  unfold polyMulMod
  induction a with
  | nil => simp [hb]
  | cons c cs ih =>
      simp only [List.foldr_cons]
      have hml : (mulByPi cq (cs.foldr (fun c acc => scaleAddMod d M c b (mulByPi cq acc))
          (List.replicate b.length (0, 0)))).length = m :=
        mulByPi_length cq (by rw [ih]; exact hm) |>.trans ih
      rw [scaleAddMod_length d M c b _ (hb.trans hml.symm), hb]

private lemma evalPi_polyMulMod {R : Type*} [CommRing R] {ω π : R} {m : ℕ} {d cq M : ℤ}
    (hm : 0 < m) (hω : ω ^ 2 = (d : R)) (hπm : π ^ m = (cq : R))
    (a b : List (ℤ × ℤ)) (hb : b.length = m) :
    ∃ t : R, evalPi ω π (polyMulMod d cq M a b) = evalPi ω π a * evalPi ω π b + (M : R) * t := by
  unfold polyMulMod
  induction a with
  | nil => exact ⟨0, by simp [evalPi, evalPi_replicate_zero]⟩
  | cons c cs ih =>
      obtain ⟨t1, ht1⟩ := ih
      let acc := cs.foldr (fun c acc => scaleAddMod d M c b (mulByPi cq acc))
        (List.replicate b.length (0, 0))
      have hlen_acc : acc.length = m := polyMulMod_length hm d cq M cs b hb
      have hlen_mul : (mulByPi cq acc).length = m :=
        (mulByPi_length cq (by rw [hlen_acc]; exact hm)).trans hlen_acc
      obtain ⟨t2, ht2⟩ := evalPi_scaleAddMod π M hω c b (mulByPi cq acc) (hb.trans hlen_mul.symm)
      refine ⟨π * t1 + t2, ?_⟩
      simp only [List.foldr_cons, evalPi]
      change evalPi ω π (scaleAddMod d M c b (mulByPi cq acc)) = _
      rw [ht2, evalPi_mulByPi hm hπm hlen_acc, ht1]
      ring

private lemma addConstMod_length (M k : ℤ) (v : List (ℤ × ℤ)) :
    (addConstMod M k v).length = v.length := by
  cases v <;> simp [addConstMod]

private lemma evalPi_addConstMod {R : Type*} [CommRing R] (ω π : R) (M k : ℤ)
    {v : List (ℤ × ℤ)} (hv : 0 < v.length) :
    ∃ t : R, evalPi ω π (addConstMod M k v) = evalPi ω π v + (k : R) + (M : R) * t := by
  cases v with
  | nil => simp at hv
  | cons x xs =>
      let q0 : ℤ := (x.1 + k) / M
      have hmod : (x.1 + k) % M = x.1 + k + M * (-q0) := by
        have := Int.emod_add_mul_ediv (x.1 + k) M
        linarith
      refine ⟨(-q0 : R), ?_⟩
      simp only [addConstMod, evalPi, evalPair, hmod, Int.cast_add, Int.cast_mul, Int.cast_neg]
      ring

private lemma evalPolyMod_length {m : ℕ} (hm : 0 < m) (d cq M : ℤ) (cs : List ℤ)
    (a : List (ℤ × ℤ)) (ha : a.length = m) :
    (evalPolyMod d cq M cs a).length = m := by
  unfold evalPolyMod
  induction cs with
  | nil => simp [ha]
  | cons c cs ih =>
      simp only [List.foldr_cons]
      rw [addConstMod_length, polyMulMod_length hm d cq M _ a ha]

private lemma evalPi_evalPolyMod {R : Type*} [CommRing R] {ω π : R} {m : ℕ} {d cq M : ℤ}
    (hm : 0 < m) (hω : ω ^ 2 = (d : R)) (hπm : π ^ m = (cq : R))
    (cs : List ℤ) (a : List (ℤ × ℤ)) (ha : a.length = m) :
    ∃ t : R, evalPi ω π (evalPolyMod d cq M cs a) =
      ((RealRootCert.polyOfListInt cs).map (Int.castRingHom R)).eval (evalPi ω π a) + (M : R) * t := by
  unfold evalPolyMod
  induction cs with
  | nil => exact ⟨0, by simp [RealRootCert.polyOfListInt, evalPi_replicate_zero]⟩
  | cons c cs ih =>
      obtain ⟨t1, ht1⟩ := ih
      let acc := cs.foldr (fun c acc => addConstMod M c (polyMulMod d cq M acc a))
        (List.replicate a.length (0, 0))
      have hlen_mul : (polyMulMod d cq M acc a).length = m := polyMulMod_length hm d cq M acc a ha
      obtain ⟨t2, ht2⟩ := evalPi_polyMulMod hm hω hπm acc a ha
      obtain ⟨t3, ht3⟩ := evalPi_addConstMod ω π M c (v := polyMulMod d cq M acc a)
        (by rw [hlen_mul]; exact hm)
      refine ⟨t1 * evalPi ω π a + t2 + t3, ?_⟩
      simp only [List.foldr_cons, RealRootCert.polyOfListInt, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.map_X, eval_add, eval_C, eval_mul, eval_X, Int.coe_castRingHom]
      change evalPi ω π (addConstMod M c (polyMulMod d cq M acc a)) = _
      rw [ht3, ht2, ht1]
      ring

private lemma polyOfListInt_derivCoeffsAux : ∀ (k : ℕ) (cs : List ℤ),
    RealRootCert.polyOfListInt (LocalHenselCert.derivCoeffsAux k cs) =
      (k : ℤ[X]) * RealRootCert.polyOfListInt cs + X * (RealRootCert.polyOfListInt cs).derivative
  | _, [] => by simp [LocalHenselCert.derivCoeffsAux, RealRootCert.polyOfListInt]
  | k, c :: cs => by
      simp only [LocalHenselCert.derivCoeffsAux, RealRootCert.polyOfListInt,
        Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, polyOfListInt_derivCoeffsAux (k + 1) cs,
        map_mul, map_natCast]
      push_cast
      ring

private lemma polyOfListInt_derivCoeffs : ∀ (cs : List ℤ),
    RealRootCert.polyOfListInt (LocalHenselCert.derivCoeffs cs) =
      (RealRootCert.polyOfListInt cs).derivative
  | [] => by simp [LocalHenselCert.derivCoeffs, RealRootCert.polyOfListInt]
  | c :: cs => by
      simp only [LocalHenselCert.derivCoeffs, RealRootCert.polyOfListInt,
        Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, polyOfListInt_derivCoeffsAux 1 cs]
      push_cast
      ring

private lemma evalPi_append {R : Type*} [CommRing R] (ω π : R) (zs : List (ℤ × ℤ)) (a : ℤ × ℤ) :
    evalPi ω π (zs ++ [a]) = evalPi ω π zs + evalPair ω a * π ^ zs.length := by
  induction zs with
  | nil => simp [evalPi]
  | cons z zs ih =>
      simp only [List.cons_append, evalPi, ih, List.length_cons, pow_succ]
      ring

private lemma evalPi_map_mul {R : Type*} [CommRing R] (ω π : R) (c : ℤ) (zs : List (ℤ × ℤ)) :
    evalPi ω π (zs.map (fun p => (c * p.1, c * p.2))) = (c : R) * evalPi ω π zs := by
  induction zs with
  | nil => simp [evalPi]
  | cons z zs ih =>
      simp only [List.map_cons, evalPi, evalPair, ih, Int.cast_mul]
      ring

private lemma evalPi_shiftDivQ {R : Type*} [CommRing R] {ω π : R} {m : ℕ} {q c : ℤ}
    (hπm : π ^ m = (c : R) * (q : R)) {v w : List (ℤ × ℤ)} (hv : v.length = m)
    (h : shiftDivQ q c v = some w) :
    w.length = m ∧ π * evalPi ω π w = (c : R) * evalPi ω π v := by
  cases v with
  | nil => simp [shiftDivQ] at h
  | cons z0 zs =>
      simp only [shiftDivQ, Bool.and_eq_true, beq_iff_eq] at h
      by_cases hmod : z0.1 % q = 0 ∧ z0.2 % q = 0
      · simp only [hmod, and_self, ↓reduceIte] at h
        cases h
        simp only [List.length_cons] at hv
        have hlen : (zs.map (fun p => (c * p.1, c * p.2)) ++ [(z0.1 / q, z0.2 / q)]).length = m := by
          simp; omega
        refine ⟨hlen, ?_⟩
        rw [evalPi_append, evalPi_map_mul, List.length_map, evalPi]
        have hpow : π * (evalPair ω (z0.1 / q, z0.2 / q) * π ^ zs.length) =
            evalPair ω (z0.1 / q, z0.2 / q) * π ^ m := by
          rw [← hv, pow_succ]; ring
        have hz1 : q * (z0.1 / q) = z0.1 := by have := Int.emod_add_mul_ediv z0.1 q; omega
        have hz2 : q * (z0.2 / q) = z0.2 := by have := Int.emod_add_mul_ediv z0.2 q; omega
        have hz1R : ((q * (z0.1 / q) : ℤ) : R) = (z0.1 : R) := congrArg Int.cast hz1
        have hz2R : ((q * (z0.2 / q) : ℤ) : R) = (z0.2 : R) := congrArg Int.cast hz2
        rw [Int.cast_mul] at hz1R hz2R
        rw [mul_add, hpow, hπm]
        dsimp only [evalPair]
        linear_combination (c : R) * hz1R + (c : R) * ω * hz2R
      · simp only [hmod, ↓reduceIte] at h
        simp at h

private lemma evalPi_shiftDivQIter {R : Type*} [CommRing R] {ω π : R} {m : ℕ} {q c : ℤ}
    (hπm : π ^ m = (c : R) * (q : R)) :
    ∀ (k : ℕ) {v w : List (ℤ × ℤ)}, v.length = m → shiftDivQIter q c k v = some w →
      w.length = m ∧ π ^ k * evalPi ω π w = (c : R) ^ k * evalPi ω π v
  | 0, v, w, hv, h => by
      simp only [shiftDivQIter, Option.some.injEq] at h
      subst h
      exact ⟨hv, by simp⟩
  | k + 1, v, w, hv, h => by
      simp only [shiftDivQIter] at h
      cases h1 : shiftDivQ q c v with
      | none => simp [h1] at h
      | some v1 =>
          rw [h1] at h
          obtain ⟨hv1_len, hv1_eq⟩ := evalPi_shiftDivQ (ω := ω) hπm hv h1
          obtain ⟨hw_len, hw_eq⟩ := evalPi_shiftDivQIter (ω := ω) hπm k hv1_len h
          refine ⟨hw_len, ?_⟩
          calc π ^ (k + 1) * evalPi ω π w
              = π * (π ^ k * evalPi ω π w) := by rw [pow_succ', mul_assoc]
            _ = π * ((c : R) ^ k * evalPi ω π v1) := by rw [hw_eq]
            _ = (c : R) ^ k * (π * evalPi ω π v1) := by ring
            _ = (c : R) ^ k * ((c : R) * evalPi ω π v) := by rw [hv1_eq]
            _ = (c : R) ^ (k + 1) * evalPi ω π v := by rw [pow_succ']; ring

private lemma evalPi_subList {R : Type*} [CommRing R] (ω π : R) :
    ∀ (xs ys : List (ℤ × ℤ)), xs.length = ys.length →
      evalPi ω π (subList xs ys) = evalPi ω π xs - evalPi ω π ys
  | [], [], _ => by simp [subList, evalPi]
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [subList, evalPi, evalPair, evalPi_subList ω π xs ys h, Int.cast_sub]
      ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma subList_length : ∀ (xs ys : List (ℤ × ℤ)), xs.length = ys.length →
    (subList xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [subList, subList_length xs ys h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma isUnit_evalPi_of_checkUnitHead {R : Type*} [CommRing R] [IsLocalRing R]
    {q : ℕ} {d : ℤ} (hq_prime : q.Prime) (hq_mem : (q : R) ∈ IsLocalRing.maximalIdeal R)
    {ω π : R} (hω : ω ^ 2 = (d : R)) (hπ_mem : π ∈ IsLocalRing.maximalIdeal R)
    {w : List (ℤ × ℤ)} (hw : checkUnitHead (q : ℤ) d w = true) : IsUnit (evalPi ω π w) := by
  cases w with
  | nil => simp [checkUnitHead] at hw
  | cons z0 zs =>
      simp only [checkUnitHead, bne_iff_ne, ne_eq] at hw
      have hnorm_unit : IsUnit ((z0.1 * z0.1 - d * z0.2 * z0.2 : ℤ) : R) :=
        LocalHenselCert.isUnit_intCast_of_not_dvd hq_prime hq_mem hw
      have hmul_eq : evalPair ω z0 * ((z0.1 : R) - (z0.2 : R) * ω) =
          ((z0.1 * z0.1 - d * z0.2 * z0.2 : ℤ) : R) := by
        dsimp only [evalPair]
        push_cast
        linear_combination -(z0.2 : R) * (z0.2 : R) * hω
      have hz0 : IsUnit (evalPair ω z0) :=
        isUnit_of_mul_isUnit_left (hmul_eq.symm ▸ hnorm_unit)
      have htail : π * evalPi ω π zs ∈ IsLocalRing.maximalIdeal R :=
        Ideal.mul_mem_right _ _ hπ_mem
      apply isUnit_of_map_unit (IsLocalRing.residue R)
      rw [evalPi, map_add, (IsLocalRing.residue_eq_zero_iff _).mpr htail, add_zero]
      exact hz0.map _

private lemma checkSepUpTo_sound {R : Type*} [CommRing R] [IsLocalRing R]
    {q c : ℕ} {d : ℤ} (hq_prime : q.Prime) (hq_mem : (q : R) ∈ IsLocalRing.maximalIdeal R)
    (hc_unit : IsUnit (c : R))
    {ω π : R} {m : ℕ} (hω : ω ^ 2 = (d : R)) (hπ_mem : π ∈ IsLocalRing.maximalIdeal R)
    (hπm : π ^ m = (c : R) * (q : R)) :
    ∀ (k : ℕ) {v : List (ℤ × ℤ)}, v.length = m → checkSepUpTo (q : ℤ) d (c : ℤ) v k = true →
      ∃ r ≤ k, ∃ u : R, IsUnit u ∧ evalPi ω π v = π ^ r * u
  | 0, v, _, h => by
      simp only [checkSepUpTo] at h
      exact ⟨0, le_refl 0, evalPi ω π v,
        isUnit_evalPi_of_checkUnitHead hq_prime hq_mem hω hπ_mem h, by simp⟩
  | k + 1, v, hv, h => by
      simp only [checkSepUpTo] at h
      split_ifs at h with hhead
      · exact ⟨0, Nat.zero_le _, evalPi ω π v,
          isUnit_evalPi_of_checkUnitHead hq_prime hq_mem hω hπ_mem hhead, by simp⟩
      · cases h1 : shiftDivQ (q : ℤ) (c : ℤ) v with
        | none => simp [h1] at h
        | some w =>
            rw [h1] at h
            obtain ⟨hw_len, hw_eq⟩ := evalPi_shiftDivQ (ω := ω) (q := (q : ℤ)) (c := (c : ℤ))
              (by simpa using hπm) hv h1
            simp only [Int.cast_natCast] at hw_eq
            obtain ⟨r, hrk, u, hu, hwu⟩ :=
              checkSepUpTo_sound hq_prime hq_mem hc_unit hω hπ_mem hπm k hw_len h
            obtain ⟨uc, huc⟩ := id hc_unit
            refine ⟨r + 1, Nat.succ_le_succ hrk, (uc⁻¹ : Rˣ) * u, (uc⁻¹).isUnit.mul hu, ?_⟩
            have hmul : (c : R) * evalPi ω π v = (c : R) * (π ^ (r + 1) * ((uc⁻¹ : Rˣ) * u)) := by
              rw [← hw_eq, hwu, pow_succ', mul_assoc]
              have hcc : (c : R) * (uc⁻¹ : Rˣ) = 1 := by rw [← huc]; exact uc.mul_inv
              calc π * (π ^ r * u)
                  = 1 * (π * (π ^ r * u)) := (one_mul _).symm
                _ = ((c : R) * (uc⁻¹ : Rˣ)) * (π * (π ^ r * u)) := by rw [hcc]
                _ = (c : R) * (π * (π ^ r * ((uc⁻¹ : Rˣ) * u))) := by ring
            have hci := congrArg (fun x => ((uc⁻¹ : Rˣ) : R) * x) hmul
            have hcc' : ((uc⁻¹ : Rˣ) : R) * (c : R) = 1 := by rw [← huc]; exact uc.inv_mul
            simpa [← mul_assoc, hcc'] using hci

/-- **Master soundness theorem for `LocalHenselCertQuad`:**
If `checkLocalRoots` accepts `roots` of length `deg`, then `(polyOfListInt fCoeffs)` has `deg`
pairwise distinct roots in any Henselian local domain `R` containing `ω` (`ω² = d`) and
`π ∈ 𝔪_R \ {0}` (`π^m = c·q`, `q` prime in `𝔪_R`, `c` a unit in `R`). -/
theorem exists_distinct_roots_of_checkLocalRoots
    {R : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    {q c : ℕ} {d : ℤ} (hq_prime : q.Prime) (hq_mem : (q : R) ∈ IsLocalRing.maximalIdeal R)
    (hc_unit : IsUnit (c : R))
    {ω π : R} {m B deg : ℕ} (hω : ω ^ 2 = (d : R))
    (hπ_mem : π ∈ IsLocalRing.maximalIdeal R) (hπ_ne : π ≠ 0)
    (hπm : π ^ m = (c : R) * (q : R))
    {fCoeffs : List ℤ} {roots : List (List (ℤ × ℤ) × ℕ)}
    (hcert : checkLocalRoots (q : ℤ) d (c : ℤ) m B deg fCoeffs roots = true) :
    ∃ r : Fin deg → R, Function.Injective r ∧
      ∀ i : Fin deg,
        ((RealRootCert.polyOfListInt fCoeffs).map (Int.castRingHom R)).IsRoot (r i) := by
  unfold checkLocalRoots at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨hm, hlen⟩, hentries⟩, hpairs⟩
  let fR : R[X] := (RealRootCert.polyOfListInt fCoeffs).map (Int.castRingHom R)
  obtain ⟨uc, huc⟩ := id hc_unit
  have hq_eq_pi : (q : R) = (uc⁻¹ : Rˣ) * π ^ m := by
    have h1 := congrArg (fun x => ((uc⁻¹ : Rˣ) : R) * x) hπm.symm
    have hcc : ((uc⁻¹ : Rˣ) : R) * (c : R) = 1 := by rw [← huc]; exact uc.inv_mul
    simpa [← mul_assoc, hcc] using h1
  have hlift_each : ∀ i : Fin deg,
      ∃ y : R, y ∈ IsLocalRing.maximalIdeal R ∧
        fR.IsRoot (evalPi ω π (roots[i.val]'(by omega)).1 + π ^ (roots[i.val]'(by omega)).2 * y) := by
    intro i
    have hi : i.val < roots.length := by omega
    have hent := hentries roots[i.val] (List.getElem_mem hi)
    unfold checkRootEntry at hent
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hent
    rcases hent with ⟨⟨⟨ha_len, hprec⟩, hf_some⟩, hdf_check⟩
    set a := roots[i.val].1
    set e := roots[i.val].2
    obtain ⟨wf, hwf⟩ := Option.isSome_iff_exists.mp hf_some
    have hfm_len : (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a).length = m :=
      evalPolyMod_length hm d _ _ fCoeffs a ha_len
    obtain ⟨_, hwf_eq⟩ := evalPi_shiftDivQIter (ω := ω) (q := (q : ℤ)) (c := (c : ℤ))
      (by simpa using hπm) (2 * e + 1) hfm_len hwf
    obtain ⟨tf, htf⟩ := evalPi_evalPolyMod (R := R) (ω := ω) hm hω
      (cq := (c : ℤ) * (q : ℤ)) (M := (q : ℤ) ^ B) (by simpa using hπm) fCoeffs a ha_len
    have hqB : (((q : ℤ) ^ B : ℤ) : R) = ((uc⁻¹ : Rˣ) ^ B : R) * π ^ (m * B) := by
      push_cast
      rw [hq_eq_pi, mul_pow, ← pow_mul]
    have hinv_c : ∀ k : ℕ, ((uc⁻¹ : Rˣ) ^ k : R) * ((c : R) ^ k) = 1 := fun k => by
      rw [← mul_pow, ← huc, Units.inv_mul, one_pow]
    have hf_div : ∃ w : R, fR.eval (evalPi ω π a) = π ^ (2 * e + 1) * w := by
      refine ⟨((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * evalPi ω π wf -
        ((uc⁻¹ : Rˣ) ^ B : R) * π ^ (m * B - (2 * e + 1)) * tf, ?_⟩
      have h1 : evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a) =
          π ^ (2 * e + 1) * (((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * evalPi ω π wf) := by
        simp only [Int.cast_natCast] at hwf_eq
        calc evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a)
            = 1 * evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a) :=
              (one_mul _).symm
          _ = (((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * (c : R) ^ (2 * e + 1)) *
                evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a) := by
              rw [hinv_c (2 * e + 1)]
          _ = ((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) *
                ((c : R) ^ (2 * e + 1) *
                  evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a)) := by
              ring
          _ = ((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * (π ^ (2 * e + 1) * evalPi ω π wf) := by
              rw [← hwf_eq]
          _ = π ^ (2 * e + 1) * (((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * evalPi ω π wf) := by ring
      have h2 : fR.eval (evalPi ω π a) =
          evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a) -
            (((q : ℤ) ^ B : ℤ) : R) * tf := by
        linear_combination -htf
      rw [h2, h1, hqB]
      have hexp : π ^ (m * B) = π ^ (2 * e + 1) * π ^ (m * B - (2 * e + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hprec]
      rw [hexp]
      ring
    cases hwd : shiftDivQIter (q : ℤ) (c : ℤ) e
        (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) (LocalHenselCert.derivCoeffs fCoeffs) a) with
    | none => simp [hwd] at hdf_check
    | some wd =>
        rw [hwd] at hdf_check
        have hdm_len : (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B)
            (LocalHenselCert.derivCoeffs fCoeffs) a).length = m :=
          evalPolyMod_length hm d _ _ _ a ha_len
        obtain ⟨_, hwd_eq⟩ := evalPi_shiftDivQIter (ω := ω) (q := (q : ℤ)) (c := (c : ℤ))
          (by simpa using hπm) e hdm_len hwd
        obtain ⟨td, htd⟩ := evalPi_evalPolyMod (R := R) (ω := ω) hm hω
          (cq := (c : ℤ) * (q : ℤ)) (M := (q : ℤ) ^ B) (by simpa using hπm)
          (LocalHenselCert.derivCoeffs fCoeffs) a ha_len
        have hdf_eq_fR :
            ((RealRootCert.polyOfListInt (LocalHenselCert.derivCoeffs fCoeffs)).map (Int.castRingHom R)) =
              fR.derivative := by
          rw [polyOfListInt_derivCoeffs, Polynomial.derivative_map]
        rw [hdf_eq_fR] at htd
        let u0 : R := ((uc⁻¹ : Rˣ) ^ e : R) * evalPi ω π wd
        have hu0 : IsUnit u0 :=
          ((uc⁻¹).isUnit.pow e).mul
            (isUnit_evalPi_of_checkUnitHead hq_prime hq_mem hω hπ_mem hdf_check)
        let rem : R := ((uc⁻¹ : Rˣ) ^ B : R) * π ^ (m * B - e) * td
        have hrem_mem : rem ∈ IsLocalRing.maximalIdeal R := by
          have hpos_exp : 0 < m * B - e := by omega
          have hpow_mem : π ^ (m * B - e) ∈ IsLocalRing.maximalIdeal R := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_exp)
            rw [hk, pow_succ]
            exact Ideal.mul_mem_left _ _ hπ_mem
          exact Ideal.mul_mem_right td _ (Ideal.mul_mem_left _ _ hpow_mem)
        have hu_unit : IsUnit (u0 - rem) := by
          apply isUnit_of_map_unit (IsLocalRing.residue R)
          rw [map_sub, (IsLocalRing.residue_eq_zero_iff _).mpr hrem_mem, sub_zero]
          exact hu0.map _
        have hdf_div : fR.derivative.eval (evalPi ω π a) = π ^ e * (u0 - rem) := by
          have h1 : evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B)
              (LocalHenselCert.derivCoeffs fCoeffs) a) = π ^ e * u0 := by
            simp only [Int.cast_natCast] at hwd_eq
            calc evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B)
                    (LocalHenselCert.derivCoeffs fCoeffs) a)
                = 1 * evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B)
                    (LocalHenselCert.derivCoeffs fCoeffs) a) := (one_mul _).symm
              _ = (((uc⁻¹ : Rˣ) ^ e : R) * (c : R) ^ e) *
                    evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B)
                      (LocalHenselCert.derivCoeffs fCoeffs) a) := by rw [hinv_c e]
              _ = ((uc⁻¹ : Rˣ) ^ e : R) *
                    ((c : R) ^ e * evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B)
                      (LocalHenselCert.derivCoeffs fCoeffs) a)) := by ring
              _ = ((uc⁻¹ : Rˣ) ^ e : R) * (π ^ e * evalPi ω π wd) := by rw [← hwd_eq]
              _ = π ^ e * u0 := by dsimp only [u0]; ring
          have h2 : fR.derivative.eval (evalPi ω π a) =
              evalPi ω π (evalPolyMod d ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B)
                (LocalHenselCert.derivCoeffs fCoeffs) a) - (((q : ℤ) ^ B : ℤ) : R) * td := by
            linear_combination -htd
          rw [h2, h1, hqB]
          have hexp : π ^ (m * B) = π ^ e * π ^ (m * B - e) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hexp]
          dsimp only [rem]
          ring
        obtain ⟨w, hw⟩ := hf_div
        exact exists_isRoot_close_of_deriv_eq_pow_mul_unit fR (evalPi ω π a) π hπ_mem e
          (u0 - rem) w hu_unit hw hdf_div
  choose y hy_mem hy_root using hlift_each
  let r : Fin deg → R := fun i =>
    evalPi ω π (roots[i.val]'(by omega)).1 + π ^ (roots[i.val]'(by omega)).2 * y i
  have hpairs_extract : ∀ (L : List (List (ℤ × ℤ) × ℕ)), checkAllPairs (q : ℤ) d (c : ℤ) L = true →
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        checkSepUpTo (q : ℤ) d (c : ℤ) (subList L[i].1 L[j].1) (min L[i].2 L[j].2) = true := by
    intro L
    induction L with
    | nil => intro _ i _ hi; simp at hi
    | cons x xs ih =>
        intro hc i j hi hj hij
        simp only [checkAllPairs, Bool.and_eq_true, List.all_eq_true] at hc
        cases i with
        | zero =>
            cases j with
            | zero => omega
            | succ j' =>
                have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
                exact hc.1 xs[j'] (List.getElem_mem hj')
        | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
                exact ih hc.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij)
  have hr_ne_of_lt : ∀ i j : Fin deg, i.val < j.val → r i ≠ r j := by
    intro i j hlt
    have hi : i.val < roots.length := by omega
    have hj : j.val < roots.length := by omega
    have hsep := hpairs_extract roots hpairs i.val j.val hi hj hlt
    have hai_len : roots[i.val].1.length = m := by
      have hent := hentries roots[i.val] (List.getElem_mem hi)
      unfold checkRootEntry at hent
      simp only [Bool.and_eq_true, beq_iff_eq] at hent
      exact hent.1.1.1
    have haj_len : roots[j.val].1.length = m := by
      have hent := hentries roots[j.val] (List.getElem_mem hj)
      unfold checkRootEntry at hent
      simp only [Bool.and_eq_true, beq_iff_eq] at hent
      exact hent.1.1.1
    obtain ⟨r0, hr_le, u, hu, hsub_eq⟩ := checkSepUpTo_sound hq_prime hq_mem hc_unit hω hπ_mem hπm
      (min roots[i.val].2 roots[j.val].2)
      (by rw [subList_length _ _ (by omega), hai_len]) hsep
    rw [evalPi_subList ω π _ _ (by omega)] at hsub_eq
    exact root_ne_of_sub_eq_pow_mul_unit hπ_ne (hy_mem i) (hy_mem j) hu
      (le_trans hr_le (min_le_left _ _)) (le_trans hr_le (min_le_right _ _)) hsub_eq
  have hr_inj : Function.Injective r := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd hij (hr_ne_of_lt i j hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (hr_ne_of_lt j i hgt)
  exact ⟨r, hr_inj, hy_root⟩

end LocalHenselCertQuad

/-! ## Section 2: Non-square criterion, `X⁴ - d` irreducibility, and odd-degree Kummer lifting -/

/-- If `d : ℤ` is not a square in `ZMod q` (for a prime `q` lying in `v.asIdeal`), then `d` is
not a square in `v.adicCompletion ℚ`. Reusable for both `T2c-2` (`q = 13, d = 2`) and `T2c-3`
(`q = 7, d = -1`). -/
theorem not_isSquare_intCast_adicCompletion
    (v : HeightOneSpectrum (𝓞 ℚ)) {q : ℕ} (hq_prime : q.Prime) (hq : (q : 𝓞 ℚ) ∈ v.asIdeal)
    (d : ℤ) (hd_nonsq : ∀ a : ZMod q, a ^ 2 ≠ (d : ZMod q)) :
    ¬ IsSquare (d : v.adicCompletion ℚ) := by
  let K := v.adicCompletion ℚ
  rintro ⟨u, hu⟩
  have hu2 : u ^ 2 = (d : K) := by rw [pow_two]; exact hu.symm
  have hd_le : Valued.v (d : K) ≤ 1 := by
    have h1 : (d : K) = algebraMap (𝓞 ℚ) K (d : 𝓞 ℚ) := by simp
    rw [h1]
    have h2 : Valued.v (algebraMap (𝓞 ℚ) K (d : 𝓞 ℚ)) = v.valuation ℚ (d : 𝓞 ℚ) := by
      simpa using v.valuedAdicCompletion_eq_valuation (K := ℚ) (d : 𝓞 ℚ)
    rw [h2, HeightOneSpectrum.valuation_of_algebraMap]
    exact v.intValuation_le_one (d : 𝓞 ℚ)
  have hu_le : Valued.v u ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hgt2 : (1 : WithZero (Multiplicative ℤ)) < Valued.v (u ^ 2) := by
      rw [map_pow]
      exact one_lt_pow₀ hgt (by decide)
    rw [hu2] at hgt2
    exact not_lt.mpr hd_le hgt2
  -- Approximate `u` by a rational `r : ℚ` with `Valued.v (r - u) < 1`.
  let ιQ : ℚ →+* K := @algebraMap ℚ (v.adicCompletion ℚ) _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)
  have hnhds : {x : K | Valued.v.restrict (x - u) < 1} ∈ nhds u :=
    Valued.mem_nhds.mpr ⟨1, Set.Subset.rfl⟩
  obtain ⟨r, hr_lt'⟩ := (v.denseRange_algebraMap (K := ℚ)).mem_nhds hnhds
  have hr_lt : Valued.v (ιQ r - u) < 1 :=
    Valued.v.restrict_lt_one_iff.mp (show Valued.v.restrict (ιQ r - u) < 1 from hr_lt')
  have hr_le : Valued.v (ιQ r) ≤ 1 := by
    have hadd : ιQ r = (ιQ r - u) + u := by ring
    rw [hadd]
    exact le_trans (Valued.v.map_add _ _) (max_le (le_of_lt hr_lt) hu_le)
  have hr_add_le : Valued.v (ιQ r + u) ≤ 1 :=
    le_trans (Valued.v.map_add _ _) (max_le hr_le hu_le)
  have hdiff_lt : Valued.v (ιQ (r ^ 2 - (d : ℚ))) < 1 := by
    have hfac : ιQ (r ^ 2 - (d : ℚ)) = (ιQ r - u) * (ιQ r + u) := by
      rw [map_sub, map_pow, map_intCast, ← hu2]; ring
    rw [hfac, map_mul]
    calc Valued.v (ιQ r - u) * Valued.v (ιQ r + u)
        ≤ Valued.v (ιQ r - u) * 1 := mul_le_mul' (le_refl _) hr_add_le
      _ < 1 := by simpa using hr_lt
  -- Transfer `v.valuation ℚ` to integer divisibility `(q : ℤ) ∣ r.num^2 - d * r.den^2`.
  have hv_int_lt_iff : ∀ z : ℤ, v.valuation ℚ (z : ℚ) < 1 ↔ (q : ℤ) ∣ z := by
    intro z
    have h1 : (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ) := by simp
    rw [h1, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    have hq_irred : Irreducible (q : 𝓞 ℚ) := by
      have hqZ : Irreducible (q : ℤ) := (Nat.prime_iff_prime_int.mp hq_prime).irreducible
      let e := Rat.ringOfIntegersEquiv
      have heq : e (q : 𝓞 ℚ) = (q : ℤ) := by simp [e]
      refine ⟨fun hu' => hqZ.not_isUnit (heq ▸ hu'.map e.toRingHom), fun a b hab => ?_⟩
      have habZ : (q : ℤ) = e a * e b := by rw [← heq, hab, map_mul]
      rcases hqZ.isUnit_or_isUnit habZ with ha | hb
      · exact Or.inl (by simpa [e] using ha.map e.symm.toRingHom)
      · exact Or.inr (by simpa [e] using hb.map e.symm.toRingHom)
    have hmax : (Ideal.span {(q : 𝓞 ℚ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hq_irred
    have hv_span : v.asIdeal = Ideal.span {(q : 𝓞 ℚ)} :=
      (hmax.eq_of_le v.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq))).symm
    rw [hv_span, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Rat.ringOfIntegersEquiv w, ?_⟩
      have := congrArg Rat.ringOfIntegersEquiv hw
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨(k : 𝓞 ℚ), ?_⟩
      apply Subtype.ext
      change (z : ℚ) = (q : ℚ) * (k : ℚ)
      exact_mod_cast hk
  have hval_r : v.valuation ℚ r ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' r]
    exact hr_le
  have hval_diff : v.valuation ℚ (r ^ 2 - (d : ℚ)) < 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' (r ^ 2 - (d : ℚ))]
    exact hdiff_lt
  have hden_ndvd : ¬ q ∣ r.den := by
    intro hdvd
    have hden_lt : v.valuation ℚ ((r.den : ℤ) : ℚ) < 1 :=
      (hv_int_lt_iff (r.den : ℤ)).mpr (Int.ofNat_dvd.mpr hdvd)
    have hnum_ndvd : ¬ (q : ℤ) ∣ r.num := by
      intro hnd
      have h1 : q ∣ r.num.natAbs := Int.ofNat_dvd_left.mp hnd
      have h2 : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 hdvd
      rw [r.reduced] at h2
      exact hq_prime.not_dvd_one h2
    have hnum_le : v.valuation ℚ (r.num : ℚ) ≤ 1 := by
      have h1 : (r.num : ℚ) = algebraMap (𝓞 ℚ) ℚ (r.num : 𝓞 ℚ) := by simp
      rw [h1, HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_le_one _
    have hnum_eq1 : v.valuation ℚ (r.num : ℚ) = 1 :=
      le_antisymm hnum_le (not_lt.mp (fun hlt => hnum_ndvd ((hv_int_lt_iff r.num).mp hlt)))
    have hr_eq : (r.num : ℚ) = r * ((r.den : ℤ) : ℚ) := by
      have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hdiv := r.num_div_den
      push_cast
      field_simp [hden0] at hdiv ⊢
      linarith
    have h1 : v.valuation ℚ (r.num : ℚ) = v.valuation ℚ r * v.valuation ℚ ((r.den : ℤ) : ℚ) := by
      rw [hr_eq, map_mul]
    rw [hnum_eq1] at h1
    have hlt1 : v.valuation ℚ r * v.valuation ℚ ((r.den : ℤ) : ℚ) < 1 := by
      calc v.valuation ℚ r * v.valuation ℚ ((r.den : ℤ) : ℚ)
          ≤ 1 * v.valuation ℚ ((r.den : ℤ) : ℚ) := mul_le_mul' hval_r (le_refl _)
        _ < 1 := by simpa using hden_lt
    exact (ne_of_lt hlt1) h1.symm
  have hden_le : v.valuation ℚ ((r.den : ℤ) : ℚ) ≤ 1 := by
    have h1 : ((r.den : ℤ) : ℚ) = algebraMap (𝓞 ℚ) ℚ (r.den : 𝓞 ℚ) := by simp
    rw [h1, HeightOneSpectrum.valuation_of_algebraMap]
    exact v.intValuation_le_one _
  have hcomb_lt : v.valuation ℚ (((r.num ^ 2 - d * (r.den : ℤ) ^ 2 : ℤ) : ℚ)) < 1 := by
    have hEq : (((r.num ^ 2 - d * (r.den : ℤ) ^ 2 : ℤ) : ℚ)) =
        (r ^ 2 - (d : ℚ)) * ((r.den : ℤ) : ℚ) ^ 2 := by
      have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hnum : (r.num : ℚ) = r * (r.den : ℚ) := by
        have := r.num_div_den
        field_simp [hden0] at this ⊢
        linarith
      push_cast
      rw [hnum]
      ring
    rw [hEq, map_mul, map_pow]
    calc v.valuation ℚ (r ^ 2 - (d : ℚ)) * v.valuation ℚ ((r.den : ℤ) : ℚ) ^ 2
        ≤ v.valuation ℚ (r ^ 2 - (d : ℚ)) * 1 ^ 2 :=
          mul_le_mul' (le_refl _) (pow_le_pow_left' hden_le 2)
      _ < 1 := by simpa using hval_diff
  have hq_dvd : (q : ℤ) ∣ r.num ^ 2 - d * (r.den : ℤ) ^ 2 := (hv_int_lt_iff _).mp hcomb_lt
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hmod0 : ((r.num ^ 2 - d * (r.den : ℤ) ^ 2 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd
  have hden_ne : (r.den : ZMod q) ≠ 0 := fun h0 =>
    hden_ndvd ((ZMod.natCast_eq_zero_iff r.den q).mp h0)
  have hsq : ((r.num : ZMod q) * (r.den : ZMod q)⁻¹) ^ 2 = (d : ZMod q) := by
    have hnum_sq : (r.num : ZMod q) ^ 2 = (d : ZMod q) * (r.den : ZMod q) ^ 2 := by
      push_cast at hmod0
      exact sub_eq_zero.mp hmod0
    rw [mul_pow, hnum_sq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hden_ne, one_pow, mul_one]
  exact hd_nonsq _ hsq

/-- Over any field `E` containing `ζ` with `ζ^2 = -1`, if `d` is not a square in `E`, then
`X^4 - C d` is irreducible in `E[X]`. -/
private lemma irreducible_X_pow_four_sub_of_not_isSquare
    {E : Type*} [Field E] {ζ d : E}
    (hζ2 : ζ ^ 2 = -1) (hd_nonsq : ¬ IsSquare d) :
    Irreducible (X ^ 4 - C d : E[X]) := by
  let P : E[X] := X ^ 4 - C d
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C d (by decide)
  have hP_deg : P.natDegree = 4 := Polynomial.natDegree_X_pow_sub_C d
  have hP_nu : ¬ IsUnit P := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hP_nu, fun A B hAB => ?_⟩
  by_contra h
  push Not at h
  rcases h with ⟨hAnu, hBnu⟩
  have hA0 : A ≠ 0 := fun h0 => hP_monic.ne_zero (by change X ^ 4 - C d = 0; rw [hAB, h0, zero_mul])
  have hB0 : B ≠ 0 := fun h0 => hP_monic.ne_zero (by change X ^ 4 - C d = 0; rw [hAB, h0, mul_zero])
  have hApos : 0 < A.natDegree :=
    Nat.pos_of_ne_zero fun h0 => hAnu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hA0, h0]; rfl))
  have hBpos : 0 < B.natDegree :=
    Nat.pos_of_ne_zero fun h0 => hBnu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hB0, h0]; rfl))
  have hdeg_sum : A.natDegree + B.natDegree = 4 := by
    have := congrArg Polynomial.natDegree hAB
    change P.natDegree = (A * B).natDegree at this
    rw [hP_deg, Polynomial.natDegree_mul hA0 hB0] at this
    exact this.symm
  -- Normalize to a monic factor `A'` of degree `1` or `2`.
  have hmonic_case : ∀ (A' B' : E[X]), A'.Monic → B'.Monic → A' * B' = P →
      A'.natDegree = 1 ∨ A'.natDegree = 2 → False := by
    intro A' B' hA'm hB'm hfac hdeg
    rcases hdeg with h1 | h2
    · -- Degree 1: `A' = X + C a`, so `(-a)^4 = d`, hence `((-a)^2)^2 = d`.
      have hlc : A'.coeff 1 = 1 := by rw [← h1]; exact hA'm.leadingCoeff
      have hA'eq : A' = X + C (A'.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp [hlc]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X]
      have hroot : P.eval (-(A'.coeff 0)) = 0 := by
        rw [← hfac, Polynomial.eval_mul, hA'eq]
        simp
      have hd_eq : (-(A'.coeff 0)) ^ 4 = d := by
        have hroot' : (-(A'.coeff 0)) ^ 4 - d = 0 := by simpa [P] using hroot
        exact sub_eq_zero.mp hroot'
      exact hd_nonsq ⟨(-(A'.coeff 0)) ^ 2, by rw [← pow_two, ← pow_mul]; exact hd_eq.symm⟩
    · -- Degree 2: `A' = X^2 + b X + c`, `B' = X^2 + b' X + c'`, compare coefficients of `P = X^4 - d`.
      have hB'2 : B'.natDegree = 2 := by
        have := congrArg Polynomial.natDegree hfac
        rw [Polynomial.natDegree_mul hA'm.ne_zero hB'm.ne_zero, h2, hP_deg] at this
        omega
      let b : E := A'.coeff 1
      let c : E := A'.coeff 0
      let b' : E := B'.coeff 1
      let c' : E := B'.coeff 0
      have hA'lc : A'.coeff 2 = 1 := by rw [← h2]; exact hA'm.leadingCoeff
      have hB'lc : B'.coeff 2 = 1 := by rw [← hB'2]; exact hB'm.leadingCoeff
      have hA'eq : A' = X ^ 2 + C b * X + C c := by
        ext k
        rcases k with _ | _ | _ | k
        · simp [c]
        · simp [b]
        · simp [hA'lc]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X_pow]
      have hB'eq : B' = X ^ 2 + C b' * X + C c' := by
        ext k
        rcases k with _ | _ | _ | k
        · simp [c']
        · simp [b']
        · simp [hB'lc]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X_pow]
      have hprod : (X ^ 2 + C b * X + C c) * (X ^ 2 + C b' * X + C c') = X ^ 4 - C d := by
        rw [← hA'eq, ← hB'eq, hfac]
      have hc3 : b + b' = 0 := by
        have := congrArg (fun q : E[X] => q.coeff 3) hprod
        simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_X_pow,
          Polynomial.coeff_X] at this
        linear_combination this
      have hc2 : c' + b * b' + c = 0 := by
        have := congrArg (fun q : E[X] => q.coeff 2) hprod
        simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_X_pow,
          Polynomial.coeff_X] at this
        linear_combination this
      have hc1 : b * c' + c * b' = 0 := by
        have := congrArg (fun q : E[X] => q.coeff 1) hprod
        simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_X_pow,
          Polynomial.coeff_X] at this
        linear_combination this
      have hc0 : c * c' = -d := by
        have := congrArg (fun q : E[X] => q.coeff 0) hprod
        simp [Polynomial.coeff_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
        linear_combination this
      have hbc : b * (c' - c) = 0 := by linear_combination hc1 - c * hc3
      rcases mul_eq_zero.mp hbc with hb0 | hcc'
      · rw [hb0, zero_mul, add_zero] at hc2
        have hcc0 : c' = -c := eq_neg_of_add_eq_zero_left hc2
        rw [hcc0] at hc0
        exact hd_nonsq ⟨c, by linear_combination hc0⟩
      · have hceq : c' = c := sub_eq_zero.mp hcc'
        have hcsq : c ^ 2 = -d := by rw [pow_two]; linear_combination hc0 - c * hceq
        exact hd_nonsq ⟨ζ * c, by
          calc d = -(-d) := (neg_neg d).symm
            _ = (-1) * (-d) := by ring
            _ = ζ ^ 2 * c ^ 2 := by rw [hζ2, hcsq]
            _ = (ζ * c) * (ζ * c) := by ring⟩
  let u := A.leadingCoeff
  have hu0 : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
  let A1 : E[X] := C u⁻¹ * A
  let B1 : E[X] := C u * B
  have hA1m : A1.Monic := by
    simp [A1, Polynomial.Monic, Polynomial.leadingCoeff_mul, hu0, u]
  have hfac1 : A1 * B1 = P := by
    calc A1 * B1 = (C u⁻¹ * C u) * (A * B) := by ring
      _ = C (u⁻¹ * u) * P := by rw [← map_mul, ← hAB]
      _ = P := by rw [inv_mul_cancel₀ hu0, map_one, one_mul]
  have hB1m : B1.Monic := hA1m.of_mul_monic_left (hfac1.symm ▸ hP_monic)
  have hA1deg : A1.natDegree = A.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hu0)]
  have hB1deg : B1.natDegree = B.natDegree := by
    rw [Polynomial.natDegree_C_mul hu0]
  have hcases : A.natDegree = 1 ∨ A.natDegree = 2 ∨ B.natDegree = 1 := by omega
  rcases hcases with h1 | h2 | h3
  · exact hmonic_case A1 B1 hA1m hB1m hfac1 (Or.inl (hA1deg.trans h1))
  · exact hmonic_case A1 B1 hA1m hB1m hfac1 (Or.inr (hA1deg.trans h2))
  · exact hmonic_case B1 A1 hB1m hA1m (by rw [mul_comm]; exact hfac1) (Or.inl (hB1deg.trans h3))

/-- A non-square in a field `K` stays a non-square in any odd-degree finite extension `E / K`. -/
private lemma not_isSquare_of_odd_finrank
    {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (hodd : Odd (Module.finrank K E)) {d : K} (hd_nonsq : ¬ IsSquare d) :
    ¬ IsSquare (algebraMap K E d) := by
  rintro ⟨w, hw⟩
  have hw2 : w ^ 2 = algebraMap K E d := by rw [pow_two]; exact hw.symm
  let Q2 : K[X] := X ^ 2 - C d
  have hQ2_monic : Q2.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hQ2_deg : Q2.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
  have hQ2_irr : Irreducible Q2 := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hQ2_deg]; decide) ?_
    intro a ha
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at ha
    exact hd_nonsq ⟨a, by rw [← pow_two]; exact ha.symm⟩
  have hw_root : Polynomial.aeval w Q2 = 0 := by simp [Q2, hw2]
  have hw_int : IsIntegral K w := ⟨Q2, hQ2_monic, hw_root⟩
  have hminw : minpoly K w = Q2 :=
    (minpoly.eq_of_irreducible_of_monic hQ2_irr hw_root hQ2_monic).symm
  let F2 : IntermediateField K E := IntermediateField.adjoin K {w}
  have hfinF2 : Module.finrank K F2 = 2 := by
    rw [IntermediateField.adjoin.finrank hw_int, hminw, hQ2_deg]
  have hmul := Module.finrank_mul_finrank K F2 E
  rw [hfinF2] at hmul
  have h2dvd : 2 ∣ Module.finrank K E := ⟨Module.finrank F2 E, hmul.symm⟩
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨t, ht⟩ := h2dvd
  omega

/-- Polymorphic lift `SeparableClosure F →ₐ[F] SeparableClosure E` using the canonical
`Field` algebra instances expected by `absoluteGaloisGroupMap`. -/
private noncomputable def sepClosureLift (F E : Type) [Field F] [Field E] [Algebra F E] :
    SeparableClosure F →ₐ[F] SeparableClosure E :=
  IsSepClosed.lift

set_option maxHeartbeats 600000 in
/-- Given an explicit odd-degree local extension `E / v.adicCompletion ℚ` containing `ζE`
(`ζE^2 = -1`), a non-square `d : ℤ`, and `πE ≠ 0` (`πE^m = c * q`), if `LocalHenselCertQuad`
certifies `f.natDegree` distinct roots of `f` in `M = E(√d)`, then `finiteInvAt ℚ v` vanishes. -/
private theorem finiteInvAt_sl2_23_eq_zero_of_odd_quad_kummer
    {f : ℤ[X]} {fQ : ℚ[X]} (hfQ : fQ = f.map (Int.castRingHom ℚ))
    (hf_monic : f.Monic)
    (hfQ_irr : Irreducible fQ)
    (iso : PSL2 23 ≃* (fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (E : Type) [Field E] [Algebra (v.adicCompletion ℚ) E]
    [FiniteDimensional (v.adicCompletion ℚ) E] [Algebra ℚ E]
    [IsScalarTower ℚ (v.adicCompletion ℚ) E]
    (hoddE : Odd (Module.finrank (v.adicCompletion ℚ) E))
    {q c m B : ℕ} {d : ℤ}
    (hq_prime : q.Prime) (hq : (q : 𝓞 ℚ) ∈ v.asIdeal)
    (hndvd : ¬ q ∣ c) (hm_pos : 0 < m) (hd0 : d ≠ 0)
    (ζE : E) (hζE2 : ζE ^ 2 = -1)
    (hd_nonsq_E : ¬ IsSquare (d : E))
    (πE : E) (hπE_ne0 : πE ≠ 0) (hπE_pow : πE ^ m = (c : E) * (q : E))
    {fCoeffs : List ℤ} (hfCoeffs : RealRootCert.polyOfListInt fCoeffs = f)
    {roots : List (List (ℤ × ℤ) × ℕ)}
    (hcert : LocalHenselCertQuad.checkLocalRoots (q : ℤ) d (c : ℤ) m B f.natDegree fCoeffs roots = true) :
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
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have hζE4 : ζE ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hζE2]; norm_num
  have hζE_ne0 : ζE ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hζE2; norm_num at hζE2
  have hζE_order : orderOf ζE = 4 := by
    have hdvd : orderOf ζE ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one hζE4
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases eq_or_lt_of_le hj_le with rfl | hlt
    · simpa using hj_eq
    · have hj1 : j ≤ 1 := Nat.lt_succ_iff.mp hlt
      have h1 : ζE ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hj_eq ▸ Nat.pow_dvd_pow 2 hj1)
      rw [hζE2] at h1
      have : (-1 : E) ≠ 1 := by
        intro h; have : (2 : E) = 0 := by linear_combination -h
        exact two_ne_zero this
      exact absurd h1 this
  -- Step 3: Over `E`, construct `N = E(η) ⊆ ΩE` (`η^4 = d`, cyclic `C₄`) and `M = E(η^2) ≤ N`.
  let ΩE := SeparableClosure E
  haveI : CharZero ΩE := charZero_of_injective_algebraMap (algebraMap E ΩE).injective
  let PN : E[X] := X ^ 4 - C (d : E)
  have hPN_irr : Irreducible PN :=
    irreducible_X_pow_four_sub_of_not_isSquare hζE2 hd_nonsq_E
  have hPN_monic : PN.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hPN_deg : PN.natDegree = 4 := Polynomial.natDegree_X_pow_sub_C _
  have hPN_split : (PN.map (algebraMap E ΩE)).Splits :=
    IsSepClosed.splits_of_separable _ (hPN_irr.separable.map)
  obtain ⟨η, hη_eval⟩ := hPN_split.exists_eval_eq_zero (by
    rw [hPN_monic.degree_map, Polynomial.degree_eq_natDegree hPN_monic.ne_zero, hPN_deg]
    decide)
  have hη_mem : Polynomial.eval₂ (algebraMap E ΩE) η PN = 0 := by rwa [← Polynomial.eval_map]
  have hη_pow : η ^ 4 = (d : ΩE) := by
    have h0 : η ^ 4 - (d : ΩE) = 0 := by
      have h1 := hη_mem
      dsimp only [PN] at h1
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_intCast] at h1
      exact h1
    exact sub_eq_zero.mp h0
  have hη_ne0 : η ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hη_pow
    exact absurd hη_pow.symm (Int.cast_ne_zero.mpr hd0)
  have hζE_pow_inj : ∀ a b : ℕ, a < 4 → b < 4 → ζE ^ a = ζE ^ b → a = b := by
    intro a b ha hb hab
    have haux : ∀ x y : ℕ, x < y → y < 4 → ζE ^ x ≠ ζE ^ y := by
      intro x y hxy hy hEq
      have h1 : ζE ^ x * 1 = ζE ^ x * ζE ^ (y - x) := by
        rw [mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hxy)]; exact hEq
      have hpow1 : ζE ^ (y - x) = 1 := (mul_left_cancel₀ (pow_ne_zero x hζE_ne0) h1).symm
      have hdvd : 4 ∣ y - x := hζE_order ▸ orderOf_dvd_of_pow_eq_one hpow1
      have hle : 4 ≤ y - x := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (haux a b hlt hb)
    · rfl
    · exact absurd hab.symm (haux b a hgt ha)
  have hζE_pow_mod : ∀ a : ℕ, ζE ^ a = ζE ^ (a % 4) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a 4, pow_add, pow_mul, hζE4, one_pow, one_mul]
  let N : IntermediateField E ΩE := IntermediateField.adjoin E {η}
  let ωΩ : ΩE := η ^ 2
  have hωΩ_memN : ωΩ ∈ N := pow_mem (IntermediateField.mem_adjoin_simple_self E η) 2
  let M : IntermediateField E ΩE := IntermediateField.adjoin E {ωΩ}
  have hMN : M ≤ N := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]; exact hωΩ_memN
  have hη_int : IsIntegral E η := ⟨PN, hPN_monic, by simpa [Polynomial.aeval_def] using hη_mem⟩
  have hminN : minpoly E η = PN :=
    (minpoly.eq_of_irreducible_of_monic hPN_irr (by simpa [Polynomial.aeval_def] using hη_mem) hPN_monic).symm
  have hfinN : Module.finrank E N = 4 := by
    rw [IntermediateField.adjoin.finrank hη_int, hminN, hPN_deg]
  haveI : FiniteDimensional E N := Module.finite_of_finrank_pos (by rw [hfinN]; decide)
  haveI : Module.Finite E M :=
    Module.Finite.of_injective (IntermediateField.inclusion hMN).toLinearMap
      (IntermediateField.inclusion hMN).injective
  have hN_normal : Normal E N := by
    have hsplitN : (PN.map (algebraMap E N)).Splits := by
      have hfac : PN.map (algebraMap E N) =
          ∏ j : Fin 4, (X - C ((algebraMap E N (ζE ^ j.val)) *
            ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩)) := by
        apply Polynomial.map_injective (N.val.toRingHom) N.val.injective
        rw [Polynomial.map_map, Polynomial.map_prod]
        have hcomp : N.val.toRingHom.comp (algebraMap E N) = algebraMap E ΩE :=
          RingHom.ext fun x => N.val.commutes x
        rw [hcomp]
        let P1 : Polynomial ΩE := PN.map (algebraMap E ΩE)
        let rts : Fin 4 → ΩE := fun j => (algebraMap E ΩE (ζE ^ j.val)) * η
        have hrts_inj : Function.Injective rts := fun i j hij =>
          Fin.ext (hζE_pow_inj i.val j.val i.isLt j.isLt
            ((algebraMap E ΩE).injective (mul_right_cancel₀ hη_ne0 hij)))
        have hrts_root : ∀ j : Fin 4, P1.IsRoot (rts j) := by
          intro j
          simp only [P1, PN, rts, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
            Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
          rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j.val 4, pow_mul, hζE4, one_pow,
            map_one, one_mul, hη_pow, map_intCast, sub_self]
        have hP1_monic : P1.Monic := hPN_monic.map _
        have hP1_deg : P1.natDegree = 4 := by rw [hPN_monic.natDegree_map, hPN_deg]
        let P2 : Polynomial ΩE := ∏ j : Fin 4, (X - C (rts j))
        have hP2_monic : P2.Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
        have hP2_deg : P2.natDegree = 4 := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]; simp
        have hdvd : P2 ∣ P1 := by
          refine Fintype.prod_dvd_of_coprime ?_ fun j => Polynomial.dvd_iff_isRoot.mpr (hrts_root j)
          intro i j hij
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hrts_inj h))))
        obtain ⟨Q, hQ⟩ := hdvd
        have hQ_monic : Q.Monic := hP2_monic.of_mul_monic_left (hQ ▸ hP1_monic)
        have hQ_deg : Q.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hQ
          rw [hP1_deg, Polynomial.natDegree_mul hP2_monic.ne_zero hQ_monic.ne_zero, hP2_deg] at this
          omega
        have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
        rw [hQ1, mul_one] at hQ
        convert hQ using 1
        apply Finset.prod_congr rfl
        intro j _; simp [rts]
      rw [hfac]
      exact Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C _
    have hgen : Algebra.adjoin E (PN.rootSet N) = ⊤ := by
      rw [eq_top_iff]
      intro ⟨x, hx⟩ _
      have hx_alg : x ∈ Algebra.adjoin E ({η} : Set ΩE) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hη_int.isAlgebraic]
        exact hx
      have hle : Algebra.adjoin E ({η} : Set ΩE) ≤ (Algebra.adjoin E (PN.rootSet N)).map N.val := by
        rw [Algebra.adjoin_le_iff]
        intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
        refine ⟨⟨η, IntermediateField.mem_adjoin_simple_self E η⟩, ?_, rfl⟩
        apply Algebra.subset_adjoin
        rw [Polynomial.mem_rootSet]
        refine ⟨hPN_monic.ne_zero, ?_⟩
        apply N.val.injective
        change N.val (Polynomial.aeval ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩ PN) = N.val 0
        rw [← Polynomial.aeval_algHom_apply, map_zero]
        simpa [Polynomial.aeval_def] using hη_mem
      obtain ⟨y, hy, hyx⟩ := hle hx_alg
      have : y = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← this]
    haveI : Polynomial.IsSplittingField E N PN := ⟨hsplitN, hgen⟩
    exact Normal.of_isSplittingField PN
  haveI : IsGalois E N := ⟨⟩
  -- Construct `χEquiv : (N ≃ₐ[E] N) ≃* Multiplicative (ZMod 4)`.
  have hgal_img : ∀ γ : N ≃ₐ[E] N,
      ∃ a : ZMod 4,
        (γ ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩ : ΩE) =
          algebraMap E ΩE (ζE ^ a.val) * η := by
    intro γ
    let ηN : N := ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩
    have hpow : (γ ηN : ΩE) ^ 4 = (d : ΩE) := by
      have h1 : γ (ηN ^ 4) = algebraMap E N (d : E) := by
        rw [show ηN ^ 4 = algebraMap E N (d : E) from Subtype.ext (by simpa using hη_pow), γ.commutes]
      have h2 := congrArg N.val h1
      simpa using h2
    let ratio : ΩE := (γ ηN : ΩE) * η⁻¹
    have hratio_pow : ratio ^ 4 = 1 := by
      dsimp only [ratio]
      rw [mul_pow, inv_pow, hpow, hη_pow,
        mul_inv_cancel₀ (by rw [← hη_pow]; exact pow_ne_zero 4 hη_ne0)]
    have hmem : ratio ∈ Finset.univ.image (fun j : Fin 4 => algebraMap E ΩE (ζE ^ j.val)) := by
      let P1 : Polynomial ΩE := X ^ 4 - 1
      have hP1_ne : P1 ≠ 0 := (Polynomial.monic_X_pow_sub_C (1 : ΩE) (by decide)).ne_zero
      let S : Finset ΩE := Finset.univ.image (fun j : Fin 4 => algebraMap E ΩE (ζE ^ j.val))
      have hS_card : S.card = 4 := by
        rw [Finset.card_image_of_injective _ fun i j hij =>
          Fin.ext (hζE_pow_inj i.val j.val i.isLt j.isLt ((algebraMap E ΩE).injective hij))]
        simp
      have hS_sub : S ⊆ P1.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨j, _, rfl⟩ := hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP1_ne]
        simp only [P1, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        rw [← map_pow, ← pow_mul, mul_comm j.val 4, pow_mul, hζE4, one_pow, map_one, sub_self]
      have hcard_le : P1.roots.toFinset.card ≤ 4 := by
        calc P1.roots.toFinset.card ≤ P1.roots.card := Multiset.toFinset_card_le _
          _ ≤ P1.natDegree := Polynomial.card_roots' _
          _ = 4 := Polynomial.natDegree_X_pow_sub_C _
      have hSeq : S = P1.roots.toFinset :=
        Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card]; exact hcard_le)
      change ratio ∈ S
      rw [hSeq, Multiset.mem_toFinset, Polynomial.mem_roots hP1_ne]
      simp [P1, hratio_pow]
    rw [Finset.mem_image] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    refine ⟨(j.val : ZMod 4), ?_⟩
    have hval : ((j.val : ZMod 4).val) = j.val := ZMod.val_natCast_of_lt j.isLt
    rw [hval, hj]
    dsimp only [ratio]
    rw [mul_assoc, inv_mul_cancel₀ hη_ne0, mul_one]
  choose χFun hχFun using hgal_img
  have hχ_uniq : ∀ (γ : N ≃ₐ[E] N) (a : ZMod 4),
      (γ ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩ : ΩE) =
        algebraMap E ΩE (ζE ^ a.val) * η → χFun γ = a := by
    intro γ a ha
    have heq := (hχFun γ).symm.trans ha
    have h1 : ζE ^ (χFun γ).val = ζE ^ a.val :=
      (algebraMap E ΩE).injective (mul_right_cancel₀ hη_ne0 heq)
    exact ZMod.val_injective 4 (hζE_pow_inj _ _ (ZMod.val_lt _) (ZMod.val_lt _) h1)
  let χHom : (N ≃ₐ[E] N) →* Multiplicative (ZMod 4) :=
    { toFun := fun γ => Multiplicative.ofAdd (χFun γ)
      map_one' := by
        change Multiplicative.ofAdd (χFun 1) = Multiplicative.ofAdd 0
        congr 1; apply hχ_uniq 1 0; simp
      map_mul' := fun γ₁ γ₂ => by
        change Multiplicative.ofAdd (χFun (γ₁ * γ₂)) = Multiplicative.ofAdd (χFun γ₁ + χFun γ₂)
        congr 1; apply hχ_uniq (γ₁ * γ₂) (χFun γ₁ + χFun γ₂)
        let ηN : N := ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩
        have h2 : γ₂ ηN = algebraMap E N (ζE ^ (χFun γ₂).val) * ηN := Subtype.ext (hχFun γ₂)
        have h12 : (γ₁ * γ₂) ηN = γ₁ (γ₂ ηN) := rfl
        rw [h12, h2, map_mul, γ₁.commutes]
        change algebraMap E ΩE (ζE ^ (χFun γ₂).val) * (γ₁ ηN : ΩE) = _
        rw [hχFun γ₁, ← mul_assoc, ← map_mul, ← pow_add]
        have hpow_eq : ζE ^ ((χFun γ₂).val + (χFun γ₁).val) = ζE ^ (χFun γ₁ + χFun γ₂).val := by
          rw [add_comm (χFun γ₂).val (χFun γ₁).val, hζE_pow_mod, ZMod.val_add]
        rw [hpow_eq] }
  have hχ_inj : Function.Injective χHom := by
    intro γ₁ γ₂ h
    have hadd : χFun γ₁ = χFun γ₂ := Multiplicative.ofAdd.injective h
    have hη_eq : γ₁ ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩ =
        γ₂ ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩ :=
      Subtype.ext ((hχFun γ₁).trans (by rw [hadd]; exact (hχFun γ₂).symm))
    apply AlgEquiv.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    let Eqγ : IntermediateField E ΩE :=
      { carrier := {y : ΩE | ∃ hy : y ∈ N, (γ₁ ⟨y, hy⟩ : ΩE) = (γ₂ ⟨y, hy⟩ : ΩE)}
        mul_mem' := fun ⟨haN, ha⟩ ⟨hbN, hb⟩ =>
          ⟨N.mul_mem haN hbN, by
            change (γ₁ (⟨_, haN⟩ * ⟨_, hbN⟩) : ΩE) = (γ₂ (⟨_, haN⟩ * ⟨_, hbN⟩) : ΩE)
            rw [map_mul, map_mul]; exact congrArg₂ (· * ·) ha hb⟩
        add_mem' := fun ⟨haN, ha⟩ ⟨hbN, hb⟩ =>
          ⟨N.add_mem haN hbN, by
            change (γ₁ (⟨_, haN⟩ + ⟨_, hbN⟩) : ΩE) = (γ₂ (⟨_, haN⟩ + ⟨_, hbN⟩) : ΩE)
            rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb⟩
        algebraMap_mem' := fun a =>
          ⟨N.algebraMap_mem a, by
            change (γ₁ (algebraMap E N a) : ΩE) = (γ₂ (algebraMap E N a) : ΩE)
            rw [γ₁.commutes, γ₂.commutes]⟩
        inv_mem' := fun _ ⟨haN, ha⟩ =>
          ⟨N.inv_mem haN, by
            change (γ₁ (⟨_, haN⟩⁻¹) : ΩE) = (γ₂ (⟨_, haN⟩⁻¹) : ΩE)
            rw [map_inv₀, map_inv₀]; exact congrArg Inv.inv ha⟩ }
    have hle : N ≤ Eqγ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
      exact ⟨IntermediateField.mem_adjoin_simple_self E η, congrArg N.val hη_eq⟩
    obtain ⟨_, hEq⟩ := hle hx
    exact hEq
  have hχ_bij : Function.Bijective χHom := by
    have hcard : Nat.card (N ≃ₐ[E] N) = Nat.card (Multiplicative (ZMod 4)) := by
      rw [IsGalois.card_aut_eq_finrank, hfinN, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card]
    exact hχ_inj.bijective_of_nat_card_le (le_of_eq hcard.symm)
  let χEquiv : (N ≃ₐ[E] N) ≃* Multiplicative (ZMod 4) := MulEquiv.ofBijective χHom hχ_bij
  have hfixM_of_mul2 : ∀ γ : N ≃ₐ[E] N, 2 * χFun γ = 0 →
      ∀ x : N, (x : ΩE) ∈ M → γ x = x := by
    intro γ h2γ x hxM
    have hω_fix : γ ⟨ωΩ, hωΩ_memN⟩ = ⟨ωΩ, hωΩ_memN⟩ := by
      apply Subtype.ext
      have h1 : (⟨ωΩ, hωΩ_memN⟩ : N) = ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩ ^ 2 := rfl
      rw [h1, map_pow]
      change (γ ⟨η, IntermediateField.mem_adjoin_simple_self E η⟩ : ΩE) ^ 2 = η ^ 2
      rw [hχFun γ, mul_pow, ← map_pow, ← pow_mul]
      have h4_dvd : 4 ∣ (χFun γ).val * 2 := by
        have h0 : ((2 * (χFun γ).val : ℕ) : ZMod 4) = 0 := by push_cast; simpa using h2γ
        have := (ZMod.natCast_eq_zero_iff _ _).mp h0
        simpa [mul_comm] using this
      obtain ⟨t, ht⟩ := h4_dvd
      rw [ht, pow_mul, hζE4, one_pow, map_one, one_mul]
    let Fixγ : IntermediateField E ΩE :=
      { carrier := {y : ΩE | ∃ hy : y ∈ N, (γ ⟨y, hy⟩ : ΩE) = y}
        mul_mem' := fun ⟨haN, ha⟩ ⟨hbN, hb⟩ =>
          ⟨N.mul_mem haN hbN, by
            change (γ (⟨_, haN⟩ * ⟨_, hbN⟩) : ΩE) = _
            rw [map_mul]; exact congrArg₂ (· * ·) ha hb⟩
        add_mem' := fun ⟨haN, ha⟩ ⟨hbN, hb⟩ =>
          ⟨N.add_mem haN hbN, by
            change (γ (⟨_, haN⟩ + ⟨_, hbN⟩) : ΩE) = _
            rw [map_add]; exact congrArg₂ (· + ·) ha hb⟩
        algebraMap_mem' := fun a =>
          ⟨N.algebraMap_mem a, by
            change (γ (algebraMap E N a) : ΩE) = algebraMap E ΩE a
            rw [γ.commutes]; rfl⟩
        inv_mem' := fun _ ⟨haN, ha⟩ =>
          ⟨N.inv_mem haN, by
            change (γ (⟨_, haN⟩⁻¹) : ΩE) = _
            rw [map_inv₀]; exact congrArg Inv.inv ha⟩ }
    have hle : M ≤ Fixγ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
      exact ⟨hωΩ_memN, congrArg N.val hω_fix⟩
    obtain ⟨_, hfix⟩ := hle hxM
    exact Subtype.ext hfix
  -- Step 4: Certify `f.natDegree` distinct roots of `f` in `𝒪[M]` via `LocalHenselCertQuad`.
  letI := algebraicExtensionValuativeRel K E
  letI := algebraicExtensionNormedFieldTopology K E
  haveI := finiteExtension_isNonarchimedeanLocalField K E
  haveI := algebraicExtension_valuativeExtension K E
  letI := finiteIntermediateFieldValuativeRel E ΩE M
  letI := finiteIntermediateFieldTopology E ΩE M
  haveI := finiteIntermediateField_isNonarchimedeanLocalField E ΩE M
  haveI := finiteIntermediateField_valuativeExtension E ΩE M
  haveI : HenselianLocalRing 𝒪[M] := TauCeti.henselianLocalRing_integer M
  have hqM_mem : (q : 𝒪[M]) ∈ IsLocalRing.maximalIdeal 𝒪[M] := by
    have hqK_mem := (prime_mem_maximalIdeal_and_not_mem_sq v hq_prime hq).1
    have hqK_lt : ValuativeRel.valuation K (q : K) < 1 := by
      by_contra h
      push Not at h
      have hne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
      have hinv : (q : K)⁻¹ ∈ 𝒪[K] := by
        change ValuativeRel.valuation K (q : K)⁻¹ ≤ 1
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
      exact (IsLocalRing.mem_maximalIdeal _).mp hqK_mem
        (isUnit_iff_exists_inv.mpr ⟨⟨(q : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩)
    have hqE_lt : ValuativeRel.valuation E (q : E) < 1 := by
      rw [← (ValuativeRel.valuation E).vlt_one_iff]
      have h1 : algebraMap K E (q : K) <ᵥ algebraMap K E 1 :=
        (ValuativeExtension.vlt_iff_vlt (A := K) (B := E)).mpr
          ((ValuativeRel.valuation K).vlt_one_iff.mpr hqK_lt)
      simpa using h1
    have hqM_lt : ValuativeRel.valuation M (q : M) < 1 := by
      rw [← (ValuativeRel.valuation M).vlt_one_iff]
      have h1 : algebraMap E M (q : E) <ᵥ algebraMap E M 1 :=
        (ValuativeExtension.vlt_iff_vlt (A := E) (B := M)).mpr
          ((ValuativeRel.valuation E).vlt_one_iff.mpr hqE_lt)
      simpa using h1
    rw [IsLocalRing.mem_maximalIdeal]
    intro ⟨u, hu⟩
    have hu_le : ValuativeRel.valuation M ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 ≤ 1 := ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).2
    have hmul : ValuativeRel.valuation M (q : M) *
        ValuativeRel.valuation M ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 = 1 := by
      rw [← map_mul]
      have h1 : (q : M) * ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 = 1 := by
        have hO : (q : 𝒪[M]) * ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]) = 1 := by rw [← hu]; exact u.mul_inv
        have := congrArg (fun x : 𝒪[M] => x.1) hO
        simpa using this
      rw [h1, map_one]
    have hle1 : ValuativeRel.valuation M (q : M) *
        ValuativeRel.valuation M ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 ≤ ValuativeRel.valuation M (q : M) * 1 :=
      mul_le_mul' (le_refl _) hu_le
    rw [hmul, mul_one] at hle1
    exact not_lt_of_ge hle1 hqM_lt
  have hcM_unit : IsUnit (c : 𝒪[M]) := by
    simpa only [Int.cast_natCast] using
      LocalHenselCert.isUnit_intCast_of_not_dvd hq_prime hqM_mem (z := (c : ℤ)) (fun hmod =>
        hndvd (Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hmod)))
  let ωM : M := ⟨ωΩ, IntermediateField.mem_adjoin_simple_self E ωΩ⟩
  have hωM_sq : ωM ^ 2 = (d : M) := by
    apply Subtype.ext
    change (η ^ 2) ^ 2 = (d : ΩE)
    rw [← pow_mul, hη_pow]
  have hωM_memO : ωM ∈ 𝒪[M] := by
    change ValuativeRel.valuation M ωM ≤ 1
    by_contra hgt; push Not at hgt
    have h2 : (1 : ValueGroupWithZero M) < ValuativeRel.valuation M (ωM ^ 2) := by
      rw [map_pow]; exact one_lt_pow₀ hgt (by decide)
    rw [hωM_sq] at h2
    have hd_le : ValuativeRel.valuation M (d : M) ≤ 1 := by
      change (d : M) ∈ 𝒪[M]; exact intCast_mem _ d
    exact not_lt.mpr hd_le h2
  let ωO : 𝒪[M] := ⟨ωM, hωM_memO⟩
  have hωO_sq : ωO ^ 2 = (d : 𝒪[M]) := Subtype.ext (by simpa using hωM_sq)
  let πM : M := algebraMap E M πE
  have hπM_pow : πM ^ m = (c : M) * (q : M) := by
    change algebraMap E M πE ^ m = (c : M) * (q : M)
    rw [← map_pow, hπE_pow, map_mul, map_natCast, map_natCast]
  have hπM_memO : πM ∈ 𝒪[M] := by
    change ValuativeRel.valuation M πM ≤ 1
    by_contra hgt; push Not at hgt
    have hm_gt : (1 : ValueGroupWithZero M) < ValuativeRel.valuation M (πM ^ m) := by
      rw [map_pow]; exact one_lt_pow₀ hgt (Nat.ne_of_gt hm_pos)
    rw [hπM_pow] at hm_gt
    have hcq_le : ValuativeRel.valuation M ((c : M) * (q : M)) ≤ 1 := by
      change ((c : M) * (q : M)) ∈ 𝒪[M]
      exact mul_mem (natCast_mem _ c) (natCast_mem _ q)
    exact not_lt.mpr hcq_le hm_gt
  let πO : 𝒪[M] := ⟨πM, hπM_memO⟩
  have hπO_pow : πO ^ m = (c : 𝒪[M]) * (q : 𝒪[M]) := Subtype.ext (by simpa using hπM_pow)
  have hπO_mem : πO ∈ IsLocalRing.maximalIdeal 𝒪[M] := by
    have hpow_mem : πO ^ m ∈ IsLocalRing.maximalIdeal 𝒪[M] := by
      rw [hπO_pow]
      exact Ideal.mul_mem_left (IsLocalRing.maximalIdeal 𝒪[M]) (c : 𝒪[M]) hqM_mem
    exact (IsLocalRing.maximalIdeal.isMaximal 𝒪[M]).isPrime.mem_of_pow_mem m hpow_mem
  have hπO_ne : πO ≠ 0 := by
    intro h0
    have h1 : πM = 0 := congrArg (fun x : 𝒪[M] => x.1) h0
    have h2 : πE = 0 := (algebraMap E M).injective (by simpa [πM] using h1)
    exact hπE_ne0 h2
  obtain ⟨rO, hrO_inj, hrO_root⟩ :=
    LocalHenselCertQuad.exists_distinct_roots_of_checkLocalRoots (R := 𝒪[M])
      hq_prime hqM_mem hcM_unit hωO_sq hπO_mem hπO_ne hπO_pow hcert
  -- Step 5: Every root of `fQ` in `ΩE` lies in `M`, so `τ (σ x) ∈ M` for all `x : L`.
  let τ := sepClosureLift ℚ E
  let σ : L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let ι : L →+* SeparableClosure E :=
    { toFun := fun x => τ (σ x)
      map_one' := by rw [map_one, map_one]
      map_mul' := fun a b => by rw [map_mul, map_mul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun a b => by rw [map_add, map_add] }
  have hroots_in_M : ∀ α ∈ fQ.rootSet L, ι α ∈ M := by
    intro α hα
    let rΩ : Fin f.natDegree → ΩE := fun i => (rO i).1.1
    have hrΩ_inj : Function.Injective rΩ :=
      fun i j hij => hrO_inj (Subtype.ext (Subtype.ext hij))
    let fΩ : Polynomial ΩE := fQ.map (algebraMap ℚ ΩE)
    have hfΩ_ne : fΩ ≠ 0 := by
      dsimp only [fΩ]; rw [hfQ]; exact ((hf_monic.map _).map _).ne_zero
    have hfΩ_deg : fΩ.natDegree = f.natDegree := by
      dsimp only [fΩ]
      rw [hfQ, (hf_monic.map (Int.castRingHom ℚ)).natDegree_map, hf_monic.natDegree_map]
    let S : Finset ΩE := Finset.univ.image rΩ
    have hS_card : S.card = f.natDegree := by
      rw [Finset.card_image_of_injective _ hrΩ_inj]; simp
    have hS_sub : S ⊆ fΩ.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfΩ_ne]
      have hrootO := hrO_root i
      rw [hfCoeffs] at hrootO
      have hmap : fΩ = (f.map (Int.castRingHom 𝒪[M])).map (M.val.toRingHom.comp 𝒪[M].subtype) := by
        dsimp only [fΩ]
        rw [hfQ, Polynomial.map_map, Polynomial.map_map]
        congr 1; exact RingHom.ext_int _ _
      rw [Polynomial.IsRoot, hmap, Polynomial.eval_map]
      change Polynomial.eval₂ (M.val.toRingHom.comp 𝒪[M].subtype)
        ((M.val.toRingHom.comp 𝒪[M].subtype) (rO i)) (f.map (Int.castRingHom 𝒪[M])) = 0
      rw [Polynomial.eval₂_map, ← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ (Int.castRingHom 𝒪[M]) (rO i) f = 0 := by
        simpa [Polynomial.IsRoot, Polynomial.eval_map] using hrootO
      rw [h0, map_zero]
    have hSeq : S = fΩ.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by
        rw [hS_card]
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fΩ).trans (le_of_eq hfΩ_deg)))
    have hια_mem : ι α ∈ fΩ.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfΩ_ne]
      have h0 : Polynomial.eval₂ (algebraMap ℚ L) α fQ = 0 := by
        simpa [Polynomial.aeval_def] using (Polynomial.mem_rootSet.mp hα).2
      have hcompQ : ι.comp (algebraMap ℚ L) = algebraMap ℚ ΩE := Subsingleton.elim _ _
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← hcompQ, ← Polynomial.hom_eval₂, h0, map_zero]
    rw [← hSeq, Finset.mem_image] at hια_mem
    obtain ⟨i, _, hi⟩ := hια_mem
    rw [← hi]
    exact (rO i).1.2
  have hL_in_M : ∀ x : L, ι x ∈ M := by
    intro x
    let E0 : Subalgebra ℚ L := Algebra.adjoin ℚ (fQ.rootSet L)
    have hE0_top : E0 = ⊤ := Polynomial.SplittingField.adjoin_rootSet fQ
    let S : Subalgebra ℚ L :=
      { carrier := {y : L | ι y ∈ M}
        mul_mem' := fun {a b} ha hb => by change ι (a * b) ∈ M; rw [map_mul]; exact M.mul_mem ha hb
        add_mem' := fun {a b} ha hb => by change ι (a + b) ∈ M; rw [map_add]; exact M.add_mem ha hb
        algebraMap_mem' := fun q => by
          change ι (algebraMap ℚ L q) ∈ M
          have htower : ι (algebraMap ℚ L q) = algebraMap E ΩE (algebraMap ℚ E q) :=
            RingHom.congr_fun
              (Subsingleton.elim (ι.comp (algebraMap ℚ L))
                ((algebraMap E ΩE).comp (algebraMap ℚ E))) q
          rw [htower]
          exact M.algebraMap_mem (algebraMap ℚ E q) }
    have hES : E0 ≤ S := by rw [Algebra.adjoin_le_iff]; exact hroots_in_M
    have hxE : x ∈ E0 := by rw [hE0_top]; trivial
    exact hES hxE
  -- Step 6: Lift `G_E → PSL₂(𝔽₂₃)` through `Gal(N/E) ≃ C₄ → Gal(M/E) ≃ C₂` to `SL₂(𝔽₂₃)`
  -- and conclude via `LocalOddReduction.finiteInvAt_sl2_23_eq_zero_of_odd_degree_local_lift`.
  let φLoc : AbsoluteGaloisGroup E →* PSL2 23 :=
    (sl2_23_embeddingProblem r).π.comp (absoluteGaloisGroupMap τ).toMonoidHom
  let resN : AbsoluteGaloisGroup E →* (N ≃ₐ[E] N) := N.val.restrictNormalHom
  have hφ_of_fixM : ∀ g : AbsoluteGaloisGroup E, (∀ y ∈ M, g y = y) → φLoc g = 1 := by
    intro g hfix
    change r.iso.symm (σ.restrictNormalHom (absoluteGaloisGroupMap τ g)) = 1
    rw [MulEquiv.map_eq_one_iff]
    ext x
    apply σ.injective
    apply τ.injective
    have h1 : σ (σ.restrictNormalHom (absoluteGaloisGroupMap τ g) x) =
        (absoluteGaloisGroupMap τ g) (σ x) :=
      σ.restrictNormalHom_commutes (absoluteGaloisGroupMap τ g) x
    have h2 : τ ((absoluteGaloisGroupMap τ g) (σ x)) = g (τ (σ x)) :=
      absoluteGaloisGroupMap_commutes τ g (σ x)
    exact (congrArg τ h1).trans (h2.trans (hfix (τ (σ x)) (hL_in_M x)))
  have hresN_surj : Function.Surjective resN := AlgHom.restrictNormalHom_surjective N.val
  have hker_le : resN.ker ≤ φLoc.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    apply hφ_of_fixM g
    intro y hyM
    have hyN : y ∈ N := hMN hyM
    have hcomm := N.val.restrictNormalHom_commutes g ⟨y, hyN⟩
    have h1 : (resN g ⟨y, hyN⟩ : ΩE) = g y := hcomm
    rw [hg] at h1
    exact h1.symm
  let g1 : AbsoluteGaloisGroup E :=
    (hresN_surj (χEquiv.symm (Multiplicative.ofAdd (1 : ZMod 4)))).choose
  have hg1 : χEquiv (resN g1) = Multiplicative.ofAdd (1 : ZMod 4) := by
    rw [(hresN_surj _).choose_spec, χEquiv.apply_symm_apply]
  obtain ⟨s, hs⟩ := projSL2_23_surjective (φLoc g1)
  have hs2_ker : s ^ 2 ∈ projSL2_23.ker := by
    rw [MonoidHom.mem_ker, map_pow, hs, ← map_pow]
    apply hφ_of_fixM (g1 ^ 2)
    intro y hyM
    have hyN : y ∈ N := hMN hyM
    have hcomm := N.val.restrictNormalHom_commutes (g1 ^ 2) ⟨y, hyN⟩
    have h2χ : 2 * χFun (resN (g1 ^ 2)) = 0 := by
      have hEq : χEquiv (resN (g1 ^ 2)) = Multiplicative.ofAdd (2 : ZMod 4) := by
        rw [map_pow, map_pow, hg1]
        change Multiplicative.ofAdd ((2 : ℕ) • (1 : ZMod 4)) = _
        decide
      have hFun : χFun (resN (g1 ^ 2)) = (2 : ZMod 4) := Multiplicative.ofAdd.injective hEq
      rw [hFun]; decide
    have hfix := hfixM_of_mul2 (resN (g1 ^ 2)) h2χ ⟨y, hyN⟩ hyM
    exact hcomm.symm.trans (congrArg N.val hfix)
  have hs4 : s ^ 4 = 1 := by
    have hneg : s ^ 2 = 1 ∨ s ^ 2 = -1 := by
      have hcenter : s ^ 2 ∈ Subgroup.center (SL2 23) := by
        simpa [projSL2_23, QuotientGroup.ker_mk'] using hs2_ker
      exact (SL2.mem_center_iff (s ^ 2)).mp hcenter
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    rcases hneg with h | h <;> simp [h]
  let β0 : Multiplicative (ZMod 4) →* SL2 23 :=
    { toFun := fun a => s ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        change s ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          s ^ (Multiplicative.toAdd a).val * s ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 4
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hs4, one_pow, one_mul] }
  let β : AbsoluteGaloisGroup E →* SL2 23 := β0.comp (χEquiv.toMonoidHom.comp resN)
  have hcomp : projSL2_23.comp β = φLoc := by
    ext g
    let a : ZMod 4 := Multiplicative.toAdd (χEquiv (resN g))
    have hga : χEquiv (resN (g * (g1 ^ a.val)⁻¹)) = 1 := by
      rw [map_mul, map_mul, map_inv, map_inv, map_pow, map_pow, hg1]
      change Multiplicative.ofAdd a * (Multiplicative.ofAdd (a.val • (1 : ZMod 4)))⁻¹ = 1
      simp
    have hker : g * (g1 ^ a.val)⁻¹ ∈ resN.ker := by
      rw [MonoidHom.mem_ker]; exact χEquiv.injective (by rwa [map_one])
    have hφ_eq : φLoc g = φLoc g1 ^ a.val := by
      have h1 : φLoc (g * (g1 ^ a.val)⁻¹) = 1 := hker_le hker
      rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at h1
      exact h1
    change projSL2_23 (s ^ a.val) = φLoc g
    rw [map_pow, hs, hφ_eq]
  have hopen_β : IsOpen (β.ker : Set (AbsoluteGaloisGroup E)) := by
    have hle_ker : resN.ker ≤ β.ker := by
      intro g hg; rw [MonoidHom.mem_ker] at hg ⊢
      change β0 (χEquiv (resN g)) = 1; rw [hg, map_one, map_one]
    have hopen_resN : IsOpen (resN.ker : Set (AbsoluteGaloisGroup E)) := by
      have hfix_le : N.fixingSubgroup ≤ resN.ker := by
        intro g hg; rw [MonoidHom.mem_ker]
        apply AlgEquiv.ext; rintro ⟨y, hyN⟩; apply Subtype.ext
        have hcomm : (resN g ⟨y, hyN⟩ : ΩE) = g y := N.val.restrictNormalHom_commutes g ⟨y, hyN⟩
        exact hcomm.trans (hg ⟨y, hyN⟩)
      exact Subgroup.isOpen_mono hfix_le (IntermediateField.fixingSubgroup_isOpen N)
    exact Subgroup.isOpen_mono hle_ker hopen_resN
  exact finiteInvAt_sl2_23_eq_zero_of_odd_degree_local_lift r v E hoddE τ β hopen_β hcomp

/-- **Odd-degree Eisenstein + cyclic `C₄` Kummer lifting theorem (`T2c-2` core):**
Let `v` be a finite place of `ℚ` over prime `q`, `m` be odd (`0 < m`), `q ∤ c`, `d : ℤ` be a
non-square mod `q`, `ζ₀` give a simple mod-`q` root of `X² + 1`, and `LocalHenselCertQuad` certify
`f.natDegree` distinct roots of `f` in `M = ℚ_q(√d, (c·q)^{1/m})`. Then `finiteInvAt ℚ v` vanishes
for any `PSL₂(𝔽₂₃)`-realization supported on `f.SplittingField`. -/
theorem finiteInvAt_sl2_23_eq_zero_of_odd_eisenstein_quad_splitting
    {f : ℤ[X]} {fQ : ℚ[X]} (hfQ : fQ = f.map (Int.castRingHom ℚ))
    (hf_monic : f.Monic)
    (hfQ_irr : Irreducible fQ)
    (iso : PSL2 23 ≃* (fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField))
    (v : HeightOneSpectrum (𝓞 ℚ))
    {q c m B : ℕ} {d : ℤ}
    (hq_prime : q.Prime) (hq : (q : 𝓞 ℚ) ∈ v.asIdeal)
    (hndvd : ¬ q ∣ c) (hm_pos : 0 < m) (hm_odd : Odd m)
    (hd0 : d ≠ 0)
    (hd_nonsq : ∀ a : ZMod q, a ^ 2 ≠ (d : ZMod q))
    (ζ₀ : ℤ)
    (hζ_root : (q : ℤ) ∣ ζ₀ ^ 2 + 1)
    (hζ_cop : IsCoprime (2 * ζ₀) (q : ℤ))
    {fCoeffs : List ℤ} (hfCoeffs : RealRootCert.polyOfListInt fCoeffs = f)
    {roots : List (List (ℤ × ℤ) × ℕ)}
    (hcert : LocalHenselCertQuad.checkLocalRoots (q : ℤ) d (c : ℤ) m B f.natDegree fCoeffs roots = true) :
    finiteInvAt ℚ v (sl2_23_brauerClass
      { L := fQ.SplittingField
        to_field := inferInstance
        to_algebra := inferInstance
        to_isGalois := IsGalois.of_separable_splitting_field hfQ_irr.separable
        iso := iso }) = 0 := by
  classical
  let K := v.adicCompletion ℚ
  let ΩK := SeparableClosure K
  -- Step 1: Construct odd-degree Eisenstein extension `E = K(πK) ⊆ ΩK` with `πK ^ m = c * q`.
  let PE : K[X] := X ^ m - C ((c * q : ℕ) : K)
  have hPE_irr : Irreducible PE := irreducible_X_pow_sub_cq v hq_prime hq hndvd hm_pos
  have hPE_monic : PE.Monic := Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hm_pos)
  have hPE_deg : PE.natDegree = m := Polynomial.natDegree_X_pow_sub_C _
  have hPE_split : (PE.map (algebraMap K ΩK)).Splits :=
    IsSepClosed.splits_of_separable _ (hPE_irr.separable.map)
  obtain ⟨πK, hπK_eval⟩ := hPE_split.exists_eval_eq_zero (by
    rw [hPE_monic.degree_map, Polynomial.degree_eq_natDegree hPE_monic.ne_zero, hPE_deg]
    exact_mod_cast Nat.ne_of_gt hm_pos)
  have hπK_mem : Polynomial.eval₂ (algebraMap K ΩK) πK PE = 0 := by
    rwa [← Polynomial.eval_map]
  have hπK_pow : πK ^ m = ((c * q : ℕ) : ΩK) := by
    have h0 : πK ^ m - ((c * q : ℕ) : ΩK) = 0 := by
      simpa [PE, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] using hπK_mem
    exact sub_eq_zero.mp h0
  have hπK_ne0 : πK ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hm_pos)] at hπK_pow
    have hcq0 : c * q ≠ 0 := Nat.mul_ne_zero (fun hc0 => hndvd (hc0 ▸ dvd_zero q)) hq_prime.ne_zero
    exact absurd hπK_pow.symm (Nat.cast_ne_zero.mpr hcq0)
  let E : IntermediateField K ΩK := IntermediateField.adjoin K {πK}
  have hπK_int : IsIntegral K πK := ⟨PE, hPE_monic, by simpa [Polynomial.aeval_def] using hπK_mem⟩
  have hminE : minpoly K πK = PE :=
    (minpoly.eq_of_irreducible_of_monic hPE_irr (by simpa [Polynomial.aeval_def] using hπK_mem) hPE_monic).symm
  have hfinE : Module.finrank K E = m := by
    rw [IntermediateField.adjoin.finrank hπK_int, hminE, hPE_deg]
  haveI : FiniteDimensional K E := Module.finite_of_finrank_pos (by rw [hfinE]; exact hm_pos)
  have hoddE : Odd (Module.finrank K E) := by rwa [hfinE]
  haveI : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun
      (Subsingleton.elim (algebraMap ℚ E) ((algebraMap K E).comp (algebraMap ℚ K))) q
  -- Step 2: Lift `ζ_4 ∈ K` with `ζ_4^2 = -1`, push into `E`, and prove `¬ IsSquare (d : E)`.
  have hζK_exists : ∃ ζ : K, ζ ^ 2 = -1 := by
    let gZ : ℤ[X] := X ^ 2 + 1
    have hgZ_monic : gZ.Monic := by simpa [gZ] using Polynomial.monic_X_pow_add_C (1 : ℤ) (by decide)
    have hroot : (q : ℤ) ∣ gZ.eval ζ₀ := by simpa [gZ] using hζ_root
    have hcop : IsCoprime (gZ.derivative.eval ζ₀) (q : ℤ) := by
      have hd : gZ.derivative.eval ζ₀ = 2 * ζ₀ := by simp [gZ]
      rwa [hd]
    obtain ⟨ζ, hζ⟩ := exists_root_adicCompletion_of_simple_mod v hq gZ hgZ_monic ζ₀ hroot hcop
    refine ⟨ζ, ?_⟩
    have h0 : ζ ^ 2 + 1 = 0 := by
      simpa [gZ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using hζ
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨ζK, hζK2⟩ := hζK_exists
  let ζE : E := algebraMap K E ζK
  have hζE2 : ζE ^ 2 = -1 := by
    change algebraMap K E ζK ^ 2 = -1
    rw [← map_pow, hζK2, map_neg, map_one]
  have hd_nonsq_K : ¬ IsSquare (d : K) := not_isSquare_intCast_adicCompletion v hq_prime hq d hd_nonsq
  have hd_nonsq_E : ¬ IsSquare (d : E) := by
    simpa only [map_intCast] using not_isSquare_of_odd_finrank (E := E) hoddE hd_nonsq_K
  let πE : E := ⟨πK, IntermediateField.mem_adjoin_simple_self K πK⟩
  have hπE_ne0 : πE ≠ 0 := fun h0 => hπK_ne0 (congrArg Subtype.val h0)
  have hπE_pow : πE ^ m = (c : E) * (q : E) := by
    apply Subtype.ext
    change πK ^ m = (c : ΩK) * (q : ΩK)
    rw [hπK_pow, Nat.cast_mul]
  exact finiteInvAt_sl2_23_eq_zero_of_odd_quad_kummer hfQ hf_monic hfQ_irr iso v E hoddE
    hq_prime hq hndvd hm_pos hd0 ζE hζE2 hd_nonsq_E πE hπE_ne0 hπE_pow hfCoeffs hcert

/-! ## Section 3: Kernel-checked local splitting certificate for `f₂₃` at `q = 13` -/

namespace Local13Data

/-- Approximate roots `(a_i, e_i)` of `f₂₃` in `ℤ[ω, π] / (ω² - 2, π³ - 26)` mod `13⁴`,
generated by `compute/psl23-local-13/01-local-13.gp.txt`. -/
def roots13 : List (List (ℤ × ℤ) × ℕ) := [
  ([(10, 5), (2, 2), (11, 12)], 2),
  ([(10, 5), (5, 5), (7, 10)], 2),
  ([(10, 5), (6, 6), (8, 4)], 2),
  ([(10, 8), (2, 11), (11, 1)], 2),
  ([(10, 8), (5, 8), (7, 3)], 2),
  ([(10, 8), (6, 7), (8, 9)], 2),
  ([(110, 39), (124, 57), (162, 48)], 5),
  ([(110, 130), (124, 112), (162, 121)], 5),
  ([(110, 39), (21, 41), (15, 42)], 5),
  ([(110, 130), (21, 128), (15, 127)], 5),
  ([(110, 39), (24, 71), (161, 79)], 5),
  ([(110, 130), (24, 98), (161, 90)], 5),
  ([(3, 6), (4, 2), (3, 2)], 2),
  ([(3, 6), (10, 5), (9, 6)], 2),
  ([(3, 6), (12, 6), (1, 5)], 2),
  ([(3, 7), (4, 11), (3, 11)], 2),
  ([(3, 7), (10, 8), (9, 7)], 2),
  ([(3, 7), (12, 7), (1, 8)], 2),
  ([(1, 4), (1, 9), (1, 1)], 2),
  ([(1, 4), (3, 1), (9, 9)], 2),
  ([(1, 4), (9, 3), (3, 3)], 2),
  ([(1, 9), (1, 4), (1, 12)], 2),
  ([(1, 9), (3, 12), (9, 4)], 2),
  ([(1, 9), (9, 10), (3, 10)], 2)
]

end Local13Data

/-- Kernel-checked local Hensel splitting certificate for `f₂₃` in `ℚ₁₃(√2, (2·13)^{1/3})`. -/
theorem f23_local13_ok :
    LocalHenselCertQuad.checkLocalRoots 13 2 2 3 4 24 RealRootCert.f23Coeffs Local13Data.roots13 = true := by
  decide +kernel

/-- **Target `T2c-2` (general form, strictly standard axioms):**
For any isomorphism `iso : PSL₂(𝔽₂₃) ≃* Gal(f₂₃.SplittingField / ℚ)` and any finite place `v` of
`ℚ` lying over `13`, the local Brauer invariant of `sl2_23_brauerClass` vanishes at `v`. -/
theorem finiteInvAt_f23_at_13_of_iso
    (iso : PSL2 23 ≃* (f23Q.SplittingField ≃ₐ[ℚ] f23Q.SplittingField))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (h13 : (13 : 𝓞 ℚ) ∈ v.asIdeal) :
    finiteInvAt ℚ v (sl2_23_brauerClass
      { L := f23Q.SplittingField
        to_field := inferInstance
        to_algebra := inferInstance
        to_isGalois := IsGalois.of_separable_splitting_field f23Q_irreducible.separable
        iso := iso }) = 0 :=
  finiteInvAt_sl2_23_eq_zero_of_odd_eisenstein_quad_splitting
    (f := f23) (fQ := f23Q) rfl f23_monic f23Q_irreducible iso v
    (q := 13) (c := 2) (m := 3) (B := 4) (d := 2)
    (by decide) h13 (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (ζ₀ := 5) (by decide)
    ⟨4, -3, by norm_num⟩
    RealRootCert.f23_eq_polyOfListInt.symm
    (by simpa [f23_natDegree] using f23_local13_ok)

end Sl2F23Galois
