/-
# Local Brauer-invariant vanishing at `q = 61` and `q = 113` (Target `T2c-4`)

This module proves `Sl2F23Galois.finiteInvAt_f23_at_61_113_of_iso` (discharging
`Targets.finiteInvAt_f23_at_61_113`), with zero `sorry`, zero `native_decide`, and axioms
⊆ `[propext, Classical.choice, Quot.sound]`.

## Method: General Hensel splitting in Eisenstein extensions + explicit cyclic Kummer lifting

1. **General (non-simple) Hensel root lifting (`exists_isRoot_close_of_deriv_eq_pow_mul_unit`):**
   Over any Henselian local domain `R`, if `π ∈ 𝔪_R \ {0}`, `f(a₀) = π^(2e+1) · w`, and
   `f'(a₀) = π^e · u` with `u ∈ Rˣ`, then the rescaled Taylor polynomial
   `g(Y) = π w + u Y + ∑_{k ≥ 2} (taylor a₀ f)_k π^(e(k-2)) Y^k` satisfies
   `(π^e)^2 g(Y) = f(a₀ + π^e Y)`, `g(0) ∈ 𝔪_R`, and `g'(0) = u ∈ Rˣ`. Tau Ceti's non-monic
   Hensel lemma (`Polynomial.exists_isRoot_sub_mem`) lifts `0` to `y ∈ 𝔪_R` with `g(y) = 0`,
   giving `r = a₀ + π^e y` with `f(r) = 0`. Two such roots `r₁, r₂` are distinct whenever
   `a₁ - a₂ = π^d · u₁₂` (`u₁₂ ∈ Rˣ`) with `d ≤ min(e₁, e₂)`.
2. **Executable `LocalHenselCert` over `(ℤ / q^B ℤ)[π] / (π^m - c·q)`:**
   Evaluates `f` and `f'` on 24 approximate roots in `(ℤ/q^B ℤ)[π]/(π^m - c·q)` and verifies
   `π^(2e_i+1) ∣ f(a_i)`, `f'(a_i) = π^(e_i) · (unit)`, and pairwise separation via iterated
   `shiftDivQ` (`π · evalPi(shiftDivQ z) = c · evalPi(z)`). Verified by `decide +kernel`.
3. **Unified cyclic Kummer lifting (`finiteInvAt_sl2_23_eq_zero_of_kummer_splitting`):**
   When `ζ ∈ K = v.adicCompletion ℚ` satisfies `ζ^m = -1` (so `orderOf ζ = 2m` for `m ∈ {2, 4}`)
   and `q ∤ c`, the Eisenstein polynomial `X^(2m) - c·q` is irreducible over `K`, defining a
   cyclic `C_{2m}`-extension `N = K(η) ⊆ SeparableClosure K` with subfield `M = K(η²)`.
   If `f` has `deg f` distinct roots in `M`, then `f.SplittingField` embeds into `M`, so the
   local Galois homomorphism `G_K → PSL₂(𝔽₂₃)` factors through `Gal(N/K) ≃ ZMod (2m)` killing
   the index-2 element `m`. Lifting the generator to any `s ∈ SL₂(𝔽₂₃)` gives `s^m ∈ {±1}`,
   hence `s^(2m) = 1`, supplying an open-kernel local lift `β : G_K →* SL₂(𝔽₂₃)`, and
   `LocalBrauerBridge.finiteInvAt_sl2_23_eq_zero_of_exists_local_lift` kills `finiteInvAt`.
4. **Instantiation at `q = 61` and `q = 113`:**
   - `q = 61` (`m = 2, c = 1, B = 4, ζ₀ = 11`): `M = ℚ_61(√61) ⊆ N = ℚ_61(61^(1/4))`;
   - `q = 113` (`m = 4, c = 3, B = 2, ζ₀ = 18`): `M = ℚ_113((3·113)^(1/4)) ⊆ N = ℚ_113((3·113)^(1/8))`.
-/
import Sl2F23Galois.LocalBrauerBridge
import Sl2F23Galois.Psl23Poly
import Sl2F23Galois.Psl23Irreducible
import Sl2F23Galois.Psl23TotallyReal
import Sl2F23Galois.Psl23Local23_47
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois

open IsDedekindDomain NumberField Polynomial ValuativeRel TauCeti TauCeti.ClassFieldTheory
open scoped NumberField Polynomial

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ## Section 1: General non-simple Hensel lifting in a Henselian local domain -/

/-- Rescaled Taylor polynomial `g(Y)` satisfying `(π^e)^2 * g(Y) = f(a₀ + π^e * Y)`. -/
private noncomputable def rescaledTaylor {R : Type*} [CommRing R]
    (f : R[X]) (a₀ π : R) (e : ℕ) (u w : R) : R[X] :=
  C (π * w) + C u * X +
    ∑ k ∈ Finset.Icc 2 f.natDegree, C ((taylor a₀ f).coeff k * π ^ (e * (k - 2))) * X ^ k

private lemma rescaledTaylor_eval_mul {R : Type*} [CommRing R]
    (f : R[X]) (a₀ π : R) (e : ℕ) (u w : R)
    (hf : f.eval a₀ = π ^ (2 * e + 1) * w)
    (hdf : f.derivative.eval a₀ = π ^ e * u) (y : R) :
    (π ^ e) ^ 2 * (rescaledTaylor f a₀ π e u w).eval y = f.eval (a₀ + π ^ e * y) := by
  have ht : f.eval (a₀ + π ^ e * y) = (taylor a₀ f).eval (π ^ e * y) := by
    rw [add_comm a₀, ← Polynomial.taylor_eval]
  rw [ht]
  have hdeg : (taylor a₀ f).natDegree ≤ f.natDegree := by
    rw [Polynomial.natDegree_taylor]
  rw [Polynomial.eval_eq_sum_range' (n := f.natDegree + 1) (Nat.lt_succ_of_le hdeg)]
  unfold rescaledTaylor
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_finsetSum, eval_pow, mul_add, Finset.mul_sum]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · -- Degree 0: `f` is constant, so `f'(a₀) = 0`, `π^e * u = 0`, `Icc 2 0 = ∅`.
    have hIcc : Finset.Icc 2 f.natDegree = ∅ := by rw [h0]; rfl
    rw [hIcc, h0, Finset.sum_empty, add_zero, Finset.sum_range_one]
    have hcoeff0 : (taylor a₀ f).coeff 0 = f.eval a₀ := Polynomial.taylor_coeff_zero a₀ f
    have hderiv0 : f.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
    have hpu : π ^ e * u = 0 := by rw [← hdf, hderiv0]; simp
    rw [hcoeff0, hf]
    calc (π ^ e) ^ 2 * (π * w) + (π ^ e) ^ 2 * (u * y)
        = (π ^ e) ^ 2 * (π * w) + (π ^ e) * (π ^ e * u) * y := by ring
      _ = (π ^ e) ^ 2 * (π * w) := by rw [hpu]; ring
      _ = π ^ (2 * e + 1) * w * (π ^ e * y) ^ 0 := by rw [pow_zero, mul_one, ← pow_mul]; ring
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hge2
    · -- Degree 1: `Icc 2 1 = ∅`.
      have hIcc : Finset.Icc 2 f.natDegree = ∅ := by rw [← h1]; rfl
      rw [hIcc, ← h1, Finset.sum_empty, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
      rw [Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one, hf, hdf]
      rw [pow_zero, mul_one, pow_one, ← pow_mul]
      ring
    · -- Degree ≥ 2: split `range (d + 1)` into `{0}`, `{1}`, and `Icc 2 d`.
      have hsplit : Finset.range (f.natDegree + 1) =
          insert 0 (insert 1 (Finset.Icc 2 f.natDegree)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      rw [Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one, hf, hdf]
      rw [pow_zero, mul_one, pow_one]
      have h01 : (π ^ e) ^ 2 * (π * w) + (π ^ e) ^ 2 * (u * y) =
          π ^ (2 * e + 1) * w + π ^ e * u * (π ^ e * y) := by
        rw [← pow_mul]; ring
      rw [h01, add_assoc]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow : (π ^ e) ^ 2 * π ^ (e * (k - 2)) = (π ^ e) ^ k := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        rw [← Nat.mul_add, Nat.add_sub_of_le hk2]
      calc (π ^ e) ^ 2 * ((taylor a₀ f).coeff k * π ^ (e * (k - 2)) * y ^ k)
          = (taylor a₀ f).coeff k * ((π ^ e) ^ 2 * π ^ (e * (k - 2))) * y ^ k := by ring
        _ = (taylor a₀ f).coeff k * ((π ^ e) ^ k * y ^ k) := by rw [hpow]; ring
        _ = (taylor a₀ f).coeff k * (π ^ e * y) ^ k := by rw [mul_pow]

/-- **General non-simple Hensel lifting in a Henselian local domain.**
If `π ∈ 𝔪_R`, `f(a₀) = π^(2e+1) * w`, and `f'(a₀) = π^e * u` with `IsUnit u`, then there exists
`y ∈ 𝔪_R` such that `a₀ + π^e * y` is an exact root of `f`. -/
theorem exists_isRoot_close_of_deriv_eq_pow_mul_unit
    {R : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    (f : R[X]) (a₀ π : R) (hπ_mem : π ∈ IsLocalRing.maximalIdeal R)
    (e : ℕ) (u w : R) (hu : IsUnit u)
    (hf : f.eval a₀ = π ^ (2 * e + 1) * w)
    (hdf : f.derivative.eval a₀ = π ^ e * u) :
    ∃ y : R, y ∈ IsLocalRing.maximalIdeal R ∧ f.IsRoot (a₀ + π ^ e * y) := by
  let g := rescaledTaylor f a₀ π e u w
  have hg0 : g.eval 0 ∈ IsLocalRing.maximalIdeal R := by
    have hval : g.eval 0 = π * w := by
      unfold g rescaledTaylor
      simp only [eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero, eval_finsetSum, eval_pow]
      have hsum0 : ∑ k ∈ Finset.Icc 2 f.natDegree,
          (taylor a₀ f).coeff k * π ^ (e * (k - 2)) * (0 : R) ^ k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [zero_pow hk0, mul_zero]
      rw [hsum0, add_zero]
    rw [hval]
    exact Ideal.mul_mem_right w _ hπ_mem
  have hgd0 : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (g.derivative.eval 0)) := by
    have hdval : g.derivative.eval 0 = u := by
      unfold g rescaledTaylor
      simp only [derivative_add, derivative_C, zero_add, derivative_mul, derivative_X, mul_one,
        derivative_sum, derivative_X_pow, eval_add, eval_C, eval_finsetSum, eval_mul,
        eval_pow, eval_X, zero_mul]
      have hsum0 : ∑ k ∈ Finset.Icc 2 f.natDegree,
          (taylor a₀ f).coeff k * π ^ (e * (k - 2)) * ((k : R) * (0 : R) ^ (k - 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 : k - 1 ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [zero_pow hk1, mul_zero, mul_zero]
      rw [hsum0, add_zero]
    rw [hdval]
    exact hu.map _
  obtain ⟨y, hy_root, hy_mem⟩ :=
    Polynomial.exists_isRoot_sub_mem (J := IsLocalRing.maximalIdeal R) g (a₀ := 0) hg0 hgd0
  rw [sub_zero] at hy_mem
  refine ⟨y, hy_mem, ?_⟩
  rw [Polynomial.IsRoot, ← rescaledTaylor_eval_mul f a₀ π e u w hf hdf y]
  have hy0 : g.eval y = 0 := hy_root
  rw [hy0, mul_zero]

/-- Two Hensel-lifted roots `a₁ + π^e₁ * y₁` and `a₂ + π^e₂ * y₂` (`y₁, y₂ ∈ 𝔪_R`) are distinct
whenever `a₁ - a₂ = π^d * u` with `IsUnit u` and `d ≤ min e₁ e₂`. -/
theorem root_ne_of_sub_eq_pow_mul_unit
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {π a₁ a₂ y₁ y₂ u : R} {e₁ e₂ d : ℕ}
    (hπ_ne : π ≠ 0)
    (hy₁ : y₁ ∈ IsLocalRing.maximalIdeal R) (hy₂ : y₂ ∈ IsLocalRing.maximalIdeal R)
    (hu : IsUnit u) (hd₁ : d ≤ e₁) (hd₂ : d ≤ e₂)
    (hsub : a₁ - a₂ = π ^ d * u) :
    a₁ + π ^ e₁ * y₁ ≠ a₂ + π ^ e₂ * y₂ := by
  intro heq
  have h1 : a₁ - a₂ = π ^ e₂ * y₂ - π ^ e₁ * y₁ := by
    linear_combination heq
  rw [hsub] at h1
  have hfac : π ^ e₂ * y₂ - π ^ e₁ * y₁ =
      π ^ d * (π ^ (e₂ - d) * y₂ - π ^ (e₁ - d) * y₁) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      Nat.add_sub_of_le hd₂, Nat.add_sub_of_le hd₁]
  rw [hfac] at h1
  have hu_eq : u = π ^ (e₂ - d) * y₂ - π ^ (e₁ - d) * y₁ :=
    mul_left_cancel₀ (pow_ne_zero d hπ_ne) h1
  have hu_mem : u ∈ IsLocalRing.maximalIdeal R := by
    rw [hu_eq]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hy₂) (Ideal.mul_mem_left _ _ hy₁)
  exact ((IsLocalRing.mem_maximalIdeal u).mp hu_mem) hu

/-! ## Section 2: Executable `LocalHenselCert` over `(ℤ / q^B ℤ)[π] / (π^m - c·q)` -/

namespace LocalHenselCert

/-- Evaluate an ascending coefficient list `[c₀, c₁, …]` at `π` in any commutative ring. -/
def evalPi {R : Type*} [CommRing R] (π : R) : List ℤ → R
  | [] => 0
  | x :: xs => (x : R) + π * evalPi π xs

def splitLast : List ℤ → List ℤ × ℤ
  | [] => ([], 0)
  | [x] => ([], x)
  | x :: xs =>
      let p := splitLast xs
      (x :: p.1, p.2)

def mulByPi (cq : ℤ) (v : List ℤ) : List ℤ :=
  let p := splitLast v
  (p.2 * cq) :: p.1

def scaleAddMod (M a : ℤ) : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => ((a * x + y) % M) :: scaleAddMod M a xs ys
  | _, _ => []

def polyMulMod (cq M : ℤ) (a b : List ℤ) : List ℤ :=
  a.foldr (fun c acc => scaleAddMod M c b (mulByPi cq acc)) (List.replicate b.length 0)

def addConstMod (M k : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => ((x + k) % M) :: xs

def evalPolyMod (cq M : ℤ) (coeffsAsc a : List ℤ) : List ℤ :=
  coeffsAsc.foldr (fun c acc => addConstMod M c (polyMulMod cq M acc a)) (List.replicate a.length 0)

def subList : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x - y) :: subList xs ys
  | _, _ => []

def derivCoeffsAux (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => ((k : ℤ) * c) :: derivCoeffsAux (k + 1) cs

def derivCoeffs : List ℤ → List ℤ
  | [] => []
  | _ :: cs => derivCoeffsAux 1 cs

def shiftDivQ (q c : ℤ) : List ℤ → Option (List ℤ)
  | [] => none
  | z0 :: zs => if z0 % q == 0 then some (zs.map (c * ·) ++ [z0 / q]) else none

def shiftDivQIter (q c : ℤ) : ℕ → List ℤ → Option (List ℤ)
  | 0, v => some v
  | k + 1, v =>
      match shiftDivQ q c v with
      | none => none
      | some w => shiftDivQIter q c k w

def checkUnitHead (q : ℤ) (v : List ℤ) : Bool :=
  match v with
  | [] => false
  | z0 :: _ => z0 % q != 0

def checkSepUpTo (q c : ℤ) (v : List ℤ) : ℕ → Bool
  | 0 => checkUnitHead q v
  | k + 1 =>
      if checkUnitHead q v then true
      else
        match shiftDivQ q c v with
        | none => false
        | some w => checkSepUpTo q c w k

def checkRootEntry (q c : ℤ) (m B : ℕ) (fCoeffs dfCoeffs : List ℤ) (entry : List ℤ × ℕ) : Bool :=
  let a := entry.1
  let e := entry.2
  let M := q ^ B
  let cq := c * q
  (a.length == m) &&
  decide (2 * e + 1 ≤ m * B) &&
  (shiftDivQIter q c (2 * e + 1) (evalPolyMod cq M fCoeffs a)).isSome &&
  match shiftDivQIter q c e (evalPolyMod cq M dfCoeffs a) with
  | none => false
  | some w => checkUnitHead q w

def checkAllPairs (q c : ℤ) : List (List ℤ × ℕ) → Bool
  | [] => true
  | x :: xs =>
      xs.all (fun y => checkSepUpTo q c (subList x.1 y.1) (min x.2 y.2)) &&
      checkAllPairs q c xs

def checkLocalRoots (q c : ℤ) (m B deg : ℕ) (fCoeffs : List ℤ) (roots : List (List ℤ × ℕ)) : Bool :=
  let dfCoeffs := derivCoeffs fCoeffs
  decide (0 < m) &&
  (roots.length == deg) &&
  roots.all (checkRootEntry q c m B fCoeffs dfCoeffs) &&
  checkAllPairs q c roots

/-! ### Soundness lemmas for `LocalHenselCert` -/

private lemma evalPi_replicate_zero {R : Type*} [CommRing R] (π : R) :
    ∀ k : ℕ, evalPi π (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, evalPi, evalPi_replicate_zero π k]

private lemma splitLast_length : ∀ (v : List ℤ), 0 < v.length → (splitLast v).1.length + 1 = v.length
  | [], h => by simp at h
  | [_], _ => rfl
  | _ :: y :: ys, _ => by
      have ih := splitLast_length (y :: ys) (by simp)
      simp only [splitLast, List.length_cons] at ih ⊢
      omega

private lemma evalPi_splitLast {R : Type*} [CommRing R] (π : R) :
    ∀ (v : List ℤ), 0 < v.length →
      evalPi π v = evalPi π (splitLast v).1 + ((splitLast v).2 : R) * π ^ (v.length - 1)
  | [], h => by simp at h
  | [x], _ => by simp [splitLast, evalPi]
  | x :: y :: ys, _ => by
      have ih := evalPi_splitLast π (y :: ys) (by simp)
      simp only [splitLast, evalPi, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih, mul_add]
      have hpow : π * (((splitLast (y :: ys)).2 : R) * π ^ ys.length) =
          ((splitLast (y :: ys)).2 : R) * π ^ (ys.length + 1) := by
        rw [pow_succ]; ring
      rw [hpow, add_assoc]

private lemma mulByPi_length (cq : ℤ) {v : List ℤ} (hv : 0 < v.length) :
    (mulByPi cq v).length = v.length := by
  unfold mulByPi
  simp only [List.length_cons]
  exact splitLast_length v hv

private lemma evalPi_mulByPi {R : Type*} [CommRing R] {π : R} {m : ℕ} {cq : ℤ}
    (hm : 0 < m) (hπm : π ^ m = (cq : R)) {v : List ℤ} (hv : v.length = m) :
    evalPi π (mulByPi cq v) = π * evalPi π v := by
  have hvpos : 0 < v.length := by omega
  unfold mulByPi
  simp only [evalPi, Int.cast_mul]
  rw [evalPi_splitLast π v hvpos, hv]
  have hpow : π * π ^ (m - 1) = π ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [mul_add, ← mul_assoc, mul_comm π ((splitLast v).2 : R), mul_assoc, hpow, hπm]
  ring

private lemma scaleAddMod_length (M a : ℤ) :
    ∀ (xs ys : List ℤ), xs.length = ys.length → (scaleAddMod M a xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [scaleAddMod, scaleAddMod_length M a xs ys h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma evalPi_scaleAddMod {R : Type*} [CommRing R] (π : R) (M a : ℤ) :
    ∀ (xs ys : List ℤ), xs.length = ys.length →
      ∃ t : R, evalPi π (scaleAddMod M a xs ys) =
        (a : R) * evalPi π xs + evalPi π ys + (M : R) * t
  | [], [], _ => ⟨0, by simp [scaleAddMod, evalPi]⟩
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      obtain ⟨t, ht⟩ := evalPi_scaleAddMod π M a xs ys h
      let q0 : ℤ := (a * x + y) / M
      have hmod : (a * x + y) % M = a * x + y + M * (-q0) := by
        have hdiv := Int.emod_add_mul_ediv (a * x + y) M
        linarith
      refine ⟨(-q0 : R) + π * t, ?_⟩
      simp only [scaleAddMod, evalPi, hmod, Int.cast_add, Int.cast_mul, Int.cast_neg]
      rw [ht]
      ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma polyMulMod_length {m : ℕ} (hm : 0 < m) (cq M : ℤ) (a b : List ℤ) (hb : b.length = m) :
    (polyMulMod cq M a b).length = m := by
  unfold polyMulMod
  induction a with
  | nil => simp [hb]
  | cons c cs ih =>
      simp only [List.foldr_cons]
      have hml : (mulByPi cq (cs.foldr (fun c acc => scaleAddMod M c b (mulByPi cq acc))
          (List.replicate b.length 0))).length = m :=
        mulByPi_length cq (by rw [ih]; exact hm) |>.trans ih
      rw [scaleAddMod_length M c b _ (hb.trans hml.symm), hb]

private lemma evalPi_polyMulMod {R : Type*} [CommRing R] {π : R} {m : ℕ} {cq M : ℤ}
    (hm : 0 < m) (hπm : π ^ m = (cq : R)) (a b : List ℤ) (hb : b.length = m) :
    ∃ t : R, evalPi π (polyMulMod cq M a b) = evalPi π a * evalPi π b + (M : R) * t := by
  unfold polyMulMod
  induction a with
  | nil => exact ⟨0, by simp [evalPi, evalPi_replicate_zero]⟩
  | cons c cs ih =>
      obtain ⟨t1, ht1⟩ := ih
      let acc := cs.foldr (fun c acc => scaleAddMod M c b (mulByPi cq acc)) (List.replicate b.length 0)
      have hlen_acc : acc.length = m := polyMulMod_length hm cq M cs b hb
      have hlen_mul : (mulByPi cq acc).length = m :=
        (mulByPi_length cq (by rw [hlen_acc]; exact hm)).trans hlen_acc
      obtain ⟨t2, ht2⟩ := evalPi_scaleAddMod π M c b (mulByPi cq acc) (hb.trans hlen_mul.symm)
      refine ⟨π * t1 + t2, ?_⟩
      simp only [List.foldr_cons, evalPi]
      change evalPi π (scaleAddMod M c b (mulByPi cq acc)) = _
      rw [ht2, evalPi_mulByPi hm hπm hlen_acc, ht1]
      ring

private lemma addConstMod_length (M k : ℤ) (v : List ℤ) :
    (addConstMod M k v).length = v.length := by
  cases v <;> simp [addConstMod]

private lemma evalPi_addConstMod {R : Type*} [CommRing R] (π : R) (M k : ℤ)
    {v : List ℤ} (hv : 0 < v.length) :
    ∃ t : R, evalPi π (addConstMod M k v) = evalPi π v + (k : R) + (M : R) * t := by
  cases v with
  | nil => simp at hv
  | cons x xs =>
      let q0 : ℤ := (x + k) / M
      have hmod : (x + k) % M = x + k + M * (-q0) := by
        have hdiv := Int.emod_add_mul_ediv (x + k) M
        linarith
      refine ⟨(-q0 : R), ?_⟩
      simp only [addConstMod, evalPi, hmod, Int.cast_add, Int.cast_mul, Int.cast_neg]
      ring

private lemma evalPolyMod_length {m : ℕ} (hm : 0 < m) (cq M : ℤ) (cs a : List ℤ) (ha : a.length = m) :
    (evalPolyMod cq M cs a).length = m := by
  unfold evalPolyMod
  induction cs with
  | nil => simp [ha]
  | cons c cs ih =>
      simp only [List.foldr_cons]
      rw [addConstMod_length, polyMulMod_length hm cq M _ a ha]

private lemma evalPi_evalPolyMod {R : Type*} [CommRing R] {π : R} {m : ℕ} {cq M : ℤ}
    (hm : 0 < m) (hπm : π ^ m = (cq : R)) (cs a : List ℤ) (ha : a.length = m) :
    ∃ t : R, evalPi π (evalPolyMod cq M cs a) =
      ((RealRootCert.polyOfListInt cs).map (Int.castRingHom R)).eval (evalPi π a) + (M : R) * t := by
  unfold evalPolyMod
  induction cs with
  | nil =>
      exact ⟨0, by simp [RealRootCert.polyOfListInt, evalPi_replicate_zero]⟩
  | cons c cs ih =>
      obtain ⟨t1, ht1⟩ := ih
      have hlen_mul : (polyMulMod cq M
          (cs.foldr (fun c acc => addConstMod M c (polyMulMod cq M acc a)) (List.replicate a.length 0))
          a).length = m := polyMulMod_length hm cq M _ a ha
      obtain ⟨t2, ht2⟩ := evalPi_polyMulMod hm hπm
        (cs.foldr (fun c acc => addConstMod M c (polyMulMod cq M acc a)) (List.replicate a.length 0))
        a ha
      obtain ⟨t3, ht3⟩ := evalPi_addConstMod π M c (v := polyMulMod cq M _ a) (by rw [hlen_mul]; exact hm)
      refine ⟨t1 * evalPi π a + t2 + t3, ?_⟩
      simp only [List.foldr_cons, RealRootCert.polyOfListInt, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.map_X, eval_add, eval_C, eval_mul, eval_X, Int.coe_castRingHom]
      rw [ht3, ht2, ht1]
      ring

private lemma polyOfListInt_derivCoeffsAux : ∀ (k : ℕ) (cs : List ℤ),
    (RealRootCert.polyOfListInt (derivCoeffsAux k cs)) =
      (k : ℤ[X]) * RealRootCert.polyOfListInt cs + X * (RealRootCert.polyOfListInt cs).derivative
  | _, [] => by simp [derivCoeffsAux, RealRootCert.polyOfListInt]
  | k, c :: cs => by
      simp only [derivCoeffsAux, RealRootCert.polyOfListInt, Polynomial.derivative_add,
        Polynomial.derivative_C, zero_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul, polyOfListInt_derivCoeffsAux (k + 1) cs, map_mul, map_natCast]
      push_cast
      ring

private lemma polyOfListInt_derivCoeffs : ∀ (cs : List ℤ),
    RealRootCert.polyOfListInt (derivCoeffs cs) = (RealRootCert.polyOfListInt cs).derivative
  | [] => by simp [derivCoeffs, RealRootCert.polyOfListInt]
  | c :: cs => by
      simp only [derivCoeffs, RealRootCert.polyOfListInt, Polynomial.derivative_add,
        Polynomial.derivative_C, zero_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul, polyOfListInt_derivCoeffsAux 1 cs]
      push_cast
      ring

private lemma evalPi_append {R : Type*} [CommRing R] (π : R) (zs : List ℤ) (a : ℤ) :
    evalPi π (zs ++ [a]) = evalPi π zs + (a : R) * π ^ zs.length := by
  induction zs with
  | nil => simp [evalPi]
  | cons z zs ih =>
      simp only [List.cons_append, evalPi, ih, List.length_cons, pow_succ]
      ring

private lemma evalPi_map_mul {R : Type*} [CommRing R] (π : R) (c : ℤ) (zs : List ℤ) :
    evalPi π (zs.map (c * ·)) = (c : R) * evalPi π zs := by
  induction zs with
  | nil => simp [evalPi]
  | cons z zs ih =>
      simp only [List.map_cons, evalPi, ih, Int.cast_mul]
      ring

private lemma evalPi_shiftDivQ {R : Type*} [CommRing R] {π : R} {m : ℕ} {q c : ℤ}
    (hπm : π ^ m = (c : R) * (q : R)) {v w : List ℤ} (hv : v.length = m)
    (h : shiftDivQ q c v = some w) :
    w.length = m ∧ π * evalPi π w = (c : R) * evalPi π v := by
  cases v with
  | nil => simp [shiftDivQ] at h
  | cons z0 zs =>
      simp only [shiftDivQ, beq_iff_eq] at h
      by_cases hmod : z0 % q = 0
      · simp only [hmod, ↓reduceIte] at h
        cases h
        simp only [List.length_cons] at hv
        have hlen : (zs.map (c * ·) ++ [z0 / q]).length = m := by simp; omega
        refine ⟨hlen, ?_⟩
        rw [evalPi_append, evalPi_map_mul, List.length_map, evalPi]
        have hpow : π * (((z0 / q : ℤ) : R) * π ^ zs.length) = ((z0 / q : ℤ) : R) * π ^ m := by
          rw [← hv, pow_succ]; ring
        have hz0 : (q : ℤ) * (z0 / q) = z0 := by
          have := Int.emod_add_mul_ediv z0 q
          omega
        rw [mul_add, hpow, hπm]
        have hz0R : ((z0 / q : ℤ) : R) * ((c : R) * (q : R)) = (c : R) * (z0 : R) := by
          have hcast : ((q * (z0 / q) : ℤ) : R) = (z0 : R) := congrArg Int.cast hz0
          rw [Int.cast_mul] at hcast
          linear_combination (c : R) * hcast
        linear_combination hz0R
      · simp only [hmod, ↓reduceIte] at h
        simp at h

private lemma evalPi_shiftDivQIter {R : Type*} [CommRing R] {π : R} {m : ℕ} {q c : ℤ}
    (hπm : π ^ m = (c : R) * (q : R)) :
    ∀ (k : ℕ) {v w : List ℤ}, v.length = m → shiftDivQIter q c k v = some w →
      w.length = m ∧ π ^ k * evalPi π w = (c : R) ^ k * evalPi π v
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
          obtain ⟨hv1_len, hv1_eq⟩ := evalPi_shiftDivQ hπm hv h1
          obtain ⟨hw_len, hw_eq⟩ := evalPi_shiftDivQIter hπm k hv1_len h
          refine ⟨hw_len, ?_⟩
          calc π ^ (k + 1) * evalPi π w
              = π * (π ^ k * evalPi π w) := by rw [pow_succ', mul_assoc]
            _ = π * ((c : R) ^ k * evalPi π v1) := by rw [hw_eq]
            _ = (c : R) ^ k * (π * evalPi π v1) := by ring
            _ = (c : R) ^ k * ((c : R) * evalPi π v) := by rw [hv1_eq]
            _ = (c : R) ^ (k + 1) * evalPi π v := by rw [pow_succ']; ring

private lemma evalPi_subList {R : Type*} [CommRing R] (π : R) :
    ∀ (xs ys : List ℤ), xs.length = ys.length →
      evalPi π (subList xs ys) = evalPi π xs - evalPi π ys
  | [], [], _ => by simp [subList, evalPi]
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [subList, evalPi, evalPi_subList π xs ys h, Int.cast_sub]
      ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma subList_length : ∀ (xs ys : List ℤ), xs.length = ys.length →
    (subList xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [subList, subList_length xs ys h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma isUnit_intCast_of_not_dvd {R : Type*} [CommRing R] [IsLocalRing R]
    {q : ℕ} (hq_prime : q.Prime) (hq_mem : (q : R) ∈ IsLocalRing.maximalIdeal R)
    {z : ℤ} (hndvd : z % (q : ℤ) ≠ 0) : IsUnit (z : R) := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
  have hnd : ¬ ((q : ℤ) ∣ z) := fun hd => hndvd (Int.emod_eq_zero_of_dvd hd)
  have hcop : IsCoprime z (q : ℤ) :=
    (hqZ.irreducible.coprime_iff_not_dvd.mpr hnd).symm
  obtain ⟨u, v, huv⟩ := hcop
  by_contra hnu
  have hz_mem : (z : R) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal (z : R)).mpr hnu
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    have hcast : ((u * z + v * (q : ℤ) : ℤ) : R) = 1 := by rw [huv]; simp
    rw [← hcast, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz_mem) (Ideal.mul_mem_left _ _ hq_mem)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private lemma isUnit_evalPi_of_checkUnitHead {R : Type*} [CommRing R] [IsLocalRing R]
    {q : ℕ} (hq_prime : q.Prime) (hq_mem : (q : R) ∈ IsLocalRing.maximalIdeal R)
    {π : R} (hπ_mem : π ∈ IsLocalRing.maximalIdeal R)
    {w : List ℤ} (hw : checkUnitHead (q : ℤ) w = true) : IsUnit (evalPi π w) := by
  cases w with
  | nil => simp [checkUnitHead] at hw
  | cons z0 zs =>
      simp only [checkUnitHead, bne_iff_ne, ne_eq] at hw
      have hz0 : IsUnit (z0 : R) := isUnit_intCast_of_not_dvd hq_prime hq_mem hw
      have htail : π * evalPi π zs ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right _ _ hπ_mem
      apply isUnit_of_map_unit (IsLocalRing.residue R)
      rw [evalPi, map_add, (IsLocalRing.residue_eq_zero_iff _).mpr htail, add_zero]
      exact hz0.map _

private lemma checkSepUpTo_sound {R : Type*} [CommRing R] [IsLocalRing R]
    {q c : ℕ} (hq_prime : q.Prime) (hq_mem : (q : R) ∈ IsLocalRing.maximalIdeal R)
    (hc_unit : IsUnit (c : R))
    {π : R} {m : ℕ} (hπ_mem : π ∈ IsLocalRing.maximalIdeal R)
    (hπm : π ^ m = (c : R) * (q : R)) :
    ∀ (k : ℕ) {v : List ℤ}, v.length = m → checkSepUpTo (q : ℤ) (c : ℤ) v k = true →
      ∃ d ≤ k, ∃ u : R, IsUnit u ∧ evalPi π v = π ^ d * u
  | 0, v, _, h => by
      simp only [checkSepUpTo] at h
      exact ⟨0, le_refl 0, evalPi π v,
        isUnit_evalPi_of_checkUnitHead hq_prime hq_mem hπ_mem h, by simp⟩
  | k + 1, v, hv, h => by
      simp only [checkSepUpTo] at h
      split_ifs at h with hhead
      · exact ⟨0, Nat.zero_le _, evalPi π v,
          isUnit_evalPi_of_checkUnitHead hq_prime hq_mem hπ_mem hhead, by simp⟩
      · cases h1 : shiftDivQ (q : ℤ) (c : ℤ) v with
        | none => simp [h1] at h
        | some w =>
            rw [h1] at h
            obtain ⟨hw_len, hw_eq⟩ := evalPi_shiftDivQ (q := (q : ℤ)) (c := (c : ℤ))
              (by simpa using hπm) hv h1
            simp only [Int.cast_natCast] at hw_eq
            obtain ⟨d, hdk, u, hu, hwu⟩ := checkSepUpTo_sound hq_prime hq_mem hc_unit hπ_mem hπm k hw_len h
            obtain ⟨uc, huc⟩ := id hc_unit
            refine ⟨d + 1, Nat.succ_le_succ hdk, (uc⁻¹ : Rˣ) * u, (uc⁻¹).isUnit.mul hu, ?_⟩
            have hmul : (c : R) * evalPi π v = (c : R) * (π ^ (d + 1) * ((uc⁻¹ : Rˣ) * u)) := by
              rw [← hw_eq, hwu, pow_succ', mul_assoc]
              have hcc : (c : R) * (uc⁻¹ : Rˣ) = 1 := by rw [← huc]; exact uc.mul_inv
              calc π * (π ^ d * u)
                  = 1 * (π * (π ^ d * u)) := (one_mul _).symm
                _ = ((c : R) * (uc⁻¹ : Rˣ)) * (π * (π ^ d * u)) := by rw [hcc]
                _ = (c : R) * (π * (π ^ d * ((uc⁻¹ : Rˣ) * u))) := by ring
            have hci : (uc⁻¹ : Rˣ) * ((c : R) * evalPi π v) =
                (uc⁻¹ : Rˣ) * ((c : R) * (π ^ (d + 1) * ((uc⁻¹ : Rˣ) * u))) := congrArg _ hmul
            have hcc' : (uc⁻¹ : Rˣ) * (c : R) = 1 := by rw [← huc]; exact uc.inv_mul
            simpa [← mul_assoc, hcc'] using hci

/-- **Master soundness theorem for `LocalHenselCert`:**
If `checkLocalRoots` accepts `roots` of length `deg`, then `(polyOfListInt fCoeffs)` has `deg`
pairwise distinct roots in any Henselian local domain `R` containing `π ∈ 𝔪_R \ {0}` with
`π^m = c * q` (`q` prime in `𝔪_R`, `c` a unit in `R`). -/
theorem exists_distinct_roots_of_checkLocalRoots
    {R : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    {q c : ℕ} (hq_prime : q.Prime) (hq_mem : (q : R) ∈ IsLocalRing.maximalIdeal R)
    (hc_unit : IsUnit (c : R))
    {π : R} {m B deg : ℕ} (hπ_mem : π ∈ IsLocalRing.maximalIdeal R) (hπ_ne : π ≠ 0)
    (hπm : π ^ m = (c : R) * (q : R))
    {fCoeffs : List ℤ} {roots : List (List ℤ × ℕ)}
    (hcert : checkLocalRoots (q : ℤ) (c : ℤ) m B deg fCoeffs roots = true) :
    ∃ r : Fin deg → R, Function.Injective r ∧
      ∀ i : Fin deg, ((RealRootCert.polyOfListInt fCoeffs).map (Int.castRingHom R)).IsRoot (r i) := by
  unfold checkLocalRoots at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨hm, hlen⟩, hentries⟩, hpairs⟩
  let fR : R[X] := (RealRootCert.polyOfListInt fCoeffs).map (Int.castRingHom R)
  obtain ⟨uc, huc⟩ := id hc_unit
  have hq_eq_pi : (q : R) = (uc⁻¹ : Rˣ) * π ^ m := by
    have h1 : (uc⁻¹ : Rˣ) * ((c : R) * (q : R)) = (uc⁻¹ : Rˣ) * π ^ m := congrArg _ hπm.symm
    have hcc : (uc⁻¹ : Rˣ) * (c : R) = 1 := by rw [← huc]; exact uc.inv_mul
    simpa [← mul_assoc, hcc] using h1
  -- Step 1: Lift each entry `(a_i, e_i)` to an exact root `r_i = evalPi π a_i + π^e_i * y_i`.
  have hlift_each : ∀ i : Fin deg,
      ∃ y : R, y ∈ IsLocalRing.maximalIdeal R ∧
        fR.IsRoot (evalPi π (roots[i.val]'(by omega)).1 + π ^ (roots[i.val]'(by omega)).2 * y) := by
    intro i
    have hi : i.val < roots.length := by omega
    have hent := hentries roots[i.val] (List.getElem_mem hi)
    unfold checkRootEntry at hent
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hent
    rcases hent with ⟨⟨⟨ha_len, hprec⟩, hf_some⟩, hdf_check⟩
    set a := roots[i.val].1
    set e := roots[i.val].2
    -- Express `fR.eval (evalPi π a)` as `π^(2*e+1) * w`.
    obtain ⟨wf, hwf⟩ := Option.isSome_iff_exists.mp hf_some
    have hfm_len : (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a).length = m :=
      evalPolyMod_length hm _ _ fCoeffs a ha_len
    obtain ⟨_, hwf_eq⟩ := evalPi_shiftDivQIter (q := (q : ℤ)) (c := (c : ℤ))
      (by simpa using hπm) (2 * e + 1) hfm_len hwf
    obtain ⟨tf, htf⟩ := evalPi_evalPolyMod (R := R) hm (cq := (c : ℤ) * (q : ℤ)) (M := (q : ℤ) ^ B)
      (by simpa using hπm) fCoeffs a ha_len
    have hqB : (((q : ℤ) ^ B : ℤ) : R) = ((uc⁻¹ : Rˣ) ^ B : R) * π ^ (m * B) := by
      push_cast
      rw [hq_eq_pi, mul_pow, ← pow_mul]
    have hinv_c : ∀ k : ℕ, ((uc⁻¹ : Rˣ) ^ k : R) * ((c : R) ^ k) = 1 := fun k => by
      rw [← mul_pow, ← huc, Units.inv_mul, one_pow]
    have hf_div : ∃ w : R, fR.eval (evalPi π a) = π ^ (2 * e + 1) * w := by
      refine ⟨((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * evalPi π wf -
        ((uc⁻¹ : Rˣ) ^ B : R) * π ^ (m * B - (2 * e + 1)) * tf, ?_⟩
      have h1 : evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a) =
          π ^ (2 * e + 1) * (((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * evalPi π wf) := by
        simp only [Int.cast_natCast] at hwf_eq
        calc evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a)
            = 1 * evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a) := (one_mul _).symm
          _ = (((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * (c : R) ^ (2 * e + 1)) *
                evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a) := by
              rw [hinv_c (2 * e + 1)]
          _ = ((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) *
                ((c : R) ^ (2 * e + 1) * evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a)) := by
              ring
          _ = ((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * (π ^ (2 * e + 1) * evalPi π wf) := by rw [← hwf_eq]
          _ = π ^ (2 * e + 1) * (((uc⁻¹ : Rˣ) ^ (2 * e + 1) : R) * evalPi π wf) := by ring
      have h2 : fR.eval (evalPi π a) =
          evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) fCoeffs a) -
            (((q : ℤ) ^ B : ℤ) : R) * tf := by
        linear_combination -htf
      rw [h2, h1, hqB]
      have hexp : π ^ (m * B) = π ^ (2 * e + 1) * π ^ (m * B - (2 * e + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hprec]
      rw [hexp]
      ring
    -- Express `fR.derivative.eval (evalPi π a)` as `π^e * u` with `IsUnit u`.
    cases hwd : shiftDivQIter (q : ℤ) (c : ℤ) e
        (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) (derivCoeffs fCoeffs) a) with
    | none => simp [hwd] at hdf_check
    | some wd =>
        rw [hwd] at hdf_check
        have hdm_len : (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) (derivCoeffs fCoeffs) a).length = m :=
          evalPolyMod_length hm _ _ _ a ha_len
        obtain ⟨_, hwd_eq⟩ := evalPi_shiftDivQIter (q := (q : ℤ)) (c := (c : ℤ))
          (by simpa using hπm) e hdm_len hwd
        obtain ⟨td, htd⟩ := evalPi_evalPolyMod (R := R) hm (cq := (c : ℤ) * (q : ℤ)) (M := (q : ℤ) ^ B)
          (by simpa using hπm) (derivCoeffs fCoeffs) a ha_len
        have hdf_eq_fR : ((RealRootCert.polyOfListInt (derivCoeffs fCoeffs)).map (Int.castRingHom R)) =
            fR.derivative := by
          rw [polyOfListInt_derivCoeffs, Polynomial.derivative_map]
        rw [hdf_eq_fR] at htd
        let u0 : R := ((uc⁻¹ : Rˣ) ^ e : R) * evalPi π wd
        have hu0 : IsUnit u0 :=
          ((uc⁻¹).isUnit.pow e).mul (isUnit_evalPi_of_checkUnitHead hq_prime hq_mem hπ_mem hdf_check)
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
        have hdf_div : fR.derivative.eval (evalPi π a) = π ^ e * (u0 - rem) := by
          have h1 : evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) (derivCoeffs fCoeffs) a) =
              π ^ e * u0 := by
            simp only [Int.cast_natCast] at hwd_eq
            calc evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) (derivCoeffs fCoeffs) a)
                = 1 * evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) (derivCoeffs fCoeffs) a) := (one_mul _).symm
              _ = (((uc⁻¹ : Rˣ) ^ e : R) * (c : R) ^ e) *
                    evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) (derivCoeffs fCoeffs) a) := by
                  rw [hinv_c e]
              _ = ((uc⁻¹ : Rˣ) ^ e : R) *
                    ((c : R) ^ e * evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) (derivCoeffs fCoeffs) a)) := by
                  ring
              _ = ((uc⁻¹ : Rˣ) ^ e : R) * (π ^ e * evalPi π wd) := by rw [← hwd_eq]
              _ = π ^ e * u0 := by dsimp only [u0]; ring
          have h2 : fR.derivative.eval (evalPi π a) =
              evalPi π (evalPolyMod ((c : ℤ) * (q : ℤ)) ((q : ℤ) ^ B) (derivCoeffs fCoeffs) a) -
                (((q : ℤ) ^ B : ℤ) : R) * td := by
            linear_combination -htd
          rw [h2, h1, hqB]
          have hexp : π ^ (m * B) = π ^ e * π ^ (m * B - e) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hexp]
          dsimp only [rem]
          ring
        obtain ⟨w, hw⟩ := hf_div
        exact exists_isRoot_close_of_deriv_eq_pow_mul_unit fR (evalPi π a) π hπ_mem e
          (u0 - rem) w hu_unit hw hdf_div
  -- Step 2: Choose the lifted roots and verify pairwise injectivity from `hpairs`.
  choose y hy_mem hy_root using hlift_each
  let r : Fin deg → R := fun i =>
    evalPi π (roots[i.val]'(by omega)).1 + π ^ (roots[i.val]'(by omega)).2 * y i
  have hpairs_extract : ∀ (L : List (List ℤ × ℕ)), checkAllPairs (q : ℤ) (c : ℤ) L = true →
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        checkSepUpTo (q : ℤ) (c : ℤ) (subList L[i].1 L[j].1) (min L[i].2 L[j].2) = true := by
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
    obtain ⟨d, hd_le, u, hu, hsub_eq⟩ := checkSepUpTo_sound hq_prime hq_mem hc_unit hπ_mem hπm
      (min roots[i.val].2 roots[j.val].2)
      (by rw [subList_length _ _ (by omega), hai_len]) hsep
    rw [evalPi_subList π _ _ (by omega)] at hsub_eq
    exact root_ne_of_sub_eq_pow_mul_unit hπ_ne (hy_mem i) (hy_mem j) hu
      (le_trans hd_le (min_le_left _ _)) (le_trans hd_le (min_le_right _ _)) hsub_eq
  have hr_inj : Function.Injective r := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd hij (hr_ne_of_lt i j hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (hr_ne_of_lt j i hgt)
  exact ⟨r, hr_inj, hy_root⟩

end LocalHenselCert

/-! ## Section 3: Eisenstein irreducibility and unified cyclic Kummer lifting -/

/-- For a prime `q : ℕ` lying in a finite place `v` of `ℚ`, `q` is a uniformizer of
`v.adicCompletion ℚ`: `(q : 𝒪[K]) ∈ 𝓂[K] \ 𝓂[K]^2`. -/
lemma prime_mem_maximalIdeal_and_not_mem_sq
    (v : HeightOneSpectrum (𝓞 ℚ)) {q : ℕ} (hq_prime : q.Prime) (hq : (q : 𝓞 ℚ) ∈ v.asIdeal) :
    let K := v.adicCompletion ℚ
    ((q : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K]) ∧
    ((q : 𝒪[K]) ∉ IsLocalRing.maximalIdeal 𝒪[K] ^ 2) := by
  let K := v.adicCompletion ℚ
  have hq_mem : (q : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      v.isUnit_natCast_integer_adicCompletion_iff (K := ℚ) q]
    exact not_not.mpr hq
  refine ⟨hq_mem, ?_⟩
  -- Show `v.asIdeal = Ideal.span {(q : 𝓞 ℚ)}`, hence `Valued.v (q : K) = WithZero.exp (-1)`.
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
  have hv_span : v.asIdeal = Ideal.span {(q : 𝓞 ℚ)} := by
    have hle : Ideal.span {(q : 𝓞 ℚ)} ≤ v.asIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)
    exact (hmax.eq_of_le v.isPrime.ne_top hle).symm
  have hval_q : Valued.v (q : K) = WithZero.exp (-1 : ℤ) := by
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
  -- If `(q : 𝒪[K]) ∈ 𝓂[K]^2`, then since `𝓂[K] = Ideal.span {ϖ}` with `Valued.v ϖ ≤ exp (-1)`,
  -- we get `Valued.v q ≤ exp (-2) < exp (-1)`, contradiction.
  intro hsq
  obtain ⟨ϖ, hϖ_irred⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hmax_span : IsLocalRing.maximalIdeal 𝒪[K] = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irred
  rw [hmax_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨z, hz⟩ := hsq
  have hval_eq : Valued.v (q : K) = Valued.v (ϖ : K) ^ 2 * Valued.v (z : K) := by
    have hK : (q : K) = (ϖ : K) ^ 2 * (z : K) := by
      have := congrArg (fun x : 𝒪[K] => (x : K)) hz
      simpa using this
    rw [hK, map_mul, map_pow]
  have hϖ_lt : Valued.v (ϖ : K) < 1 := by
    have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
      rw [hmax_span]; exact Ideal.subset_span (Set.mem_singleton ϖ)
    have hϖ_nu : ¬ IsUnit ϖ := (IsLocalRing.mem_maximalIdeal ϖ).mp hϖ_mem
    have hϖ_le : Valued.v (ϖ : K) ≤ 1 := by
      have hmem : (ϖ : K) ∈ v.adicCompletionIntegers ℚ := by
        change (ϖ : K) ∈ (v.adicCompletionIntegers ℚ).toSubring
        rw [← v.integer_eq_adicCompletionIntegers]
        exact ϖ.2
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mp hmem
    refine lt_of_le_of_ne hϖ_le fun heq => hϖ_nu ?_
    have hϖ_ne : (ϖ : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at heq; exact zero_ne_one heq
    have hinv_mem : (ϖ : K)⁻¹ ∈ 𝒪[K] := by
      let x : K := (ϖ : K)⁻¹
      change x ∈ 𝒪[K]
      rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
        HeightOneSpectrum.mem_adicCompletionIntegers]
      change Valued.v (ϖ : K)⁻¹ ≤ 1
      rw [map_inv₀, heq, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(ϖ : K)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hϖ_ne)⟩
  have hϖ_le_exp : Valued.v (ϖ : K) ≤ WithZero.exp (-1 : ℤ) := by
    cases h : Valued.v (ϖ : K) with
    | zero => exact zero_le
    | coe g =>
        rw [h] at hϖ_lt
        have hg : Multiplicative.toAdd g < 0 := by
          have : g < 1 := WithZero.coe_lt_coe.mp hϖ_lt
          exact this
        have hle : Multiplicative.toAdd g ≤ (-1 : ℤ) := by omega
        change WithZero.coe g ≤ WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))
        rw [WithZero.coe_le_coe]
        exact hle
  have hz_le : Valued.v (z : K) ≤ 1 := by
    have hmem : (z : K) ∈ v.adicCompletionIntegers ℚ := by
      change (z : K) ∈ (v.adicCompletionIntegers ℚ).toSubring
      rw [← v.integer_eq_adicCompletionIntegers]
      exact z.2
    exact (HeightOneSpectrum.mem_adicCompletionIntegers (K := ℚ) (v := v)).mp hmem
  have hle_exp2 : Valued.v (q : K) ≤ WithZero.exp (-2 : ℤ) := by
    rw [hval_eq]
    calc Valued.v (ϖ : K) ^ 2 * Valued.v (z : K)
        ≤ WithZero.exp (-1 : ℤ) ^ 2 * 1 :=
          mul_le_mul' (pow_le_pow_left' hϖ_le_exp 2) hz_le
      _ = WithZero.exp (-2 : ℤ) := by
          rw [mul_one, ← WithZero.exp_nsmul]; rfl
  rw [hval_q] at hle_exp2
  have : (-1 : ℤ) ≤ -2 := WithZero.exp_le_exp.mp hle_exp2
  omega

/-- Over `K = v.adicCompletion ℚ` (with `q` prime in `v` and `q ∤ c`), the Eisenstein polynomial
`X ^ n - C ((c * q : ℕ) : K)` is irreducible for every `n ≥ 1`. -/
lemma irreducible_X_pow_sub_cq
    (v : HeightOneSpectrum (𝓞 ℚ)) {q c n : ℕ}
    (hq_prime : q.Prime) (hq : (q : 𝓞 ℚ) ∈ v.asIdeal) (hndvd : ¬ q ∣ c) (hn : 0 < n) :
    Irreducible (X ^ n - C ((c * q : ℕ) : v.adicCompletion ℚ)) := by
  let K := v.adicCompletion ℚ
  obtain ⟨hq_mem, hq_not_sq⟩ := prime_mem_maximalIdeal_and_not_mem_sq v hq_prime hq
  have hc_unit : IsUnit (c : 𝒪[K]) := by
    apply LocalHenselCert.isUnit_intCast_of_not_dvd hq_prime hq_mem (z := (c : ℤ))
    intro hmod
    exact hndvd (Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hmod))
  let P : (𝒪[K])[X] := X ^ n - C ((c * q : ℕ) : 𝒪[K])
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hn)
  have hP_deg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C _
  have hP_eis : P.IsEisensteinAt (IsLocalRing.maximalIdeal 𝒪[K]) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show P.leadingCoeff = 1 from hP_monic.leadingCoeff]
      exact (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top ∘ (Ideal.eq_top_iff_one _).mpr
    · intro k hk
      have hkn : k < n := by rwa [← hP_deg]
      have hcoeff : P.coeff k = if k = 0 then -((c * q : ℕ) : 𝒪[K]) else 0 := by
        simp only [P, coeff_sub, coeff_X_pow, coeff_C, Nat.ne_of_lt hkn, ↓reduceIte, zero_sub]
        split_ifs <;> simp
      rw [hcoeff]
      split_ifs
      · rw [neg_mem_iff, Nat.cast_mul]
        exact Ideal.mul_mem_left (IsLocalRing.maximalIdeal 𝒪[K]) (c : 𝒪[K]) hq_mem
      · exact Ideal.zero_mem _
    · have hc0 : P.coeff 0 = -((c * q : ℕ) : 𝒪[K]) := by
        simp [P, Polynomial.coeff_X_pow, Nat.ne_of_lt hn]
      rw [hc0, neg_mem_iff, Nat.cast_mul]
      intro hmem
      obtain ⟨uc, huc⟩ := id hc_unit
      have hq_sq : (q : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ 2 := by
        have hmul := Ideal.mul_mem_left (IsLocalRing.maximalIdeal 𝒪[K] ^ 2) ((uc⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) hmem
        have hcc : ((uc⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) * (c : 𝒪[K]) = 1 := by rw [← huc]; exact uc.inv_mul
        simpa [← mul_assoc, hcc] using hmul
      exact hq_not_sq hq_sq
  have hP_irr : Irreducible P :=
    hP_eis.irreducible (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).isPrime hP_monic.isPrimitive
      (by rw [hP_deg]; exact hn)
  have hmap_eq : P.map (algebraMap 𝒪[K] K) = X ^ n - C ((c * q : ℕ) : K) := by
    simp [P]
  rw [← hmap_eq]
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_monic.isPrimitive).mp
    hP_irr

set_option maxHeartbeats 400000 in
/-- **Unified cyclic Kummer lifting theorem (`T2c-4` core):**
Suppose `v` is a finite place of `ℚ` above a prime `q`, `m` is a positive power of 2 (here we take
`m = 2^k` with `k ≥ 1`, so `ζ^m = -1` implies `orderOf ζ = 2m`), `q ∤ c`, `ζ₀` gives a simple
mod-`q` root of `X^m + 1`, and `LocalHenselCert.checkLocalRoots` certifies `f.natDegree` distinct
roots of `f` in `K[π]/(π^m - c·q)`. Then for any `PSL₂(𝔽₂₃)`-realization supported on
`f.SplittingField`, `finiteInvAt ℚ v (sl2_23_brauerClass r) = 0`. -/
theorem finiteInvAt_sl2_23_eq_zero_of_kummer_splitting
    {f : ℤ[X]} {fQ : ℚ[X]} (hfQ : fQ = f.map (Int.castRingHom ℚ))
    (hf_monic : f.Monic)
    (hfQ_irr : Irreducible fQ)
    (iso : PSL2 23 ≃* (fQ.SplittingField ≃ₐ[ℚ] fQ.SplittingField))
    (v : HeightOneSpectrum (𝓞 ℚ))
    {q c k B : ℕ} (hq_prime : q.Prime) (hq : (q : 𝓞 ℚ) ∈ v.asIdeal)
    (hndvd : ¬ q ∣ c)
    (ζ₀ : ℤ)
    (hζ_root : (q : ℤ) ∣ ζ₀ ^ (2 ^ k) + 1)
    (hζ_cop : IsCoprime (((2 ^ k : ℕ) : ℤ) * ζ₀ ^ (2 ^ k - 1)) (q : ℤ))
    {fCoeffs : List ℤ} (hfCoeffs : RealRootCert.polyOfListInt fCoeffs = f)
    {roots : List (List ℤ × ℕ)}
    (hcert : LocalHenselCert.checkLocalRoots (q : ℤ) (c : ℤ) (2 ^ k) B f.natDegree fCoeffs roots = true) :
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
  let m : ℕ := 2 ^ k
  have hm_pos : 0 < m := Nat.pow_pos (by decide)
  have h2m_pos : 0 < 2 * m := by omega
  -- Step 1: Obtain `ζ ∈ K` with `ζ ^ m = -1` (hence `orderOf ζ = 2 * m`).
  have hζ_exists : ∃ ζ : K, ζ ^ m = -1 := by
    let gZ : ℤ[X] := X ^ m + 1
    have hgZ_monic : gZ.Monic := by
      simpa [gZ] using Polynomial.monic_X_pow_add_C (1 : ℤ) (Nat.ne_of_gt hm_pos)
    have hroot : (q : ℤ) ∣ gZ.eval ζ₀ := by simpa [gZ] using hζ_root
    have hcop : IsCoprime (gZ.derivative.eval ζ₀) (q : ℤ) := by
      have hd : gZ.derivative.eval ζ₀ = ((m : ℤ) * ζ₀ ^ (m - 1)) := by
        simp [gZ, Polynomial.derivative_X_pow]
      rwa [hd]
    obtain ⟨ζ, hζ⟩ := exists_root_adicCompletion_of_simple_mod v hq gZ hgZ_monic ζ₀ hroot hcop
    refine ⟨ζ, ?_⟩
    have h0 : ζ ^ m + 1 = 0 := by
      simpa [gZ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using hζ
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨ζ, hζm⟩ := hζ_exists
  have hζ2m : ζ ^ (2 * m) = 1 := by
    rw [mul_comm, pow_mul, hζm]; norm_num
  have hζ_ne0 : ζ ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.ne_of_gt hm_pos)] at hζm; norm_num at hζm
  have hζ_order : orderOf ζ = 2 * m := by
    have hdvd : orderOf ζ ∣ 2 * m := orderOf_dvd_of_pow_eq_one hζ2m
    have hpow2 : 2 * m = 2 ^ (k + 1) := by dsimp only [m]; ring
    rw [hpow2] at hdvd
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases eq_or_lt_of_le hj_le with rfl | hlt
    · rw [hj_eq, ← hpow2]
    · have hjk : j ≤ k := Nat.lt_succ_iff.mp hlt
      have hdvd_m : orderOf ζ ∣ m := by
        rw [hj_eq]; exact Nat.pow_dvd_pow 2 hjk
      have h1 : ζ ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_m
      rw [hζm] at h1
      have : (-1 : K) ≠ 1 := by
        intro h; have : (2 : K) = 0 := by linear_combination -h
        exact two_ne_zero this
      exact absurd h1 this
  have hζ_pow_inj : ∀ a b : ℕ, a < 2 * m → b < 2 * m → ζ ^ a = ζ ^ b → a = b := by
    intro a b ha hb hab
    have haux : ∀ x y : ℕ, x < y → y < 2 * m → ζ ^ x ≠ ζ ^ y := by
      intro x y hxy hy hEq
      have h1 : ζ ^ x * 1 = ζ ^ x * ζ ^ (y - x) := by
        rw [mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hxy)]
        exact hEq
      have hpow1 : ζ ^ (y - x) = 1 := (mul_left_cancel₀ (pow_ne_zero x hζ_ne0) h1).symm
      have hdvd : 2 * m ∣ y - x := hζ_order ▸ orderOf_dvd_of_pow_eq_one hpow1
      have hle : 2 * m ≤ y - x := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (haux a b hlt hb)
    · rfl
    · exact absurd hab.symm (haux b a hgt ha)
  have hζ_pow_mod : ∀ a : ℕ, ζ ^ a = ζ ^ (a % (2 * m)) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a (2 * m), pow_add, pow_mul, hζ2m, one_pow, one_mul]
  -- Step 2: Construct `N = K(η)` (`η^(2m) = c*q`) and `M = K(η^2) ≤ N` inside `Ω`.
  let PN : K[X] := X ^ (2 * m) - C ((c * q : ℕ) : K)
  have hPN_irr : Irreducible PN := irreducible_X_pow_sub_cq v hq_prime hq hndvd h2m_pos
  have hPN_monic : PN.Monic := Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt h2m_pos)
  have hPN_sep : PN.Separable := hPN_irr.separable
  have hPN_split : (PN.map (algebraMap K Ω)).Splits :=
    IsSepClosed.splits_of_separable _ (hPN_sep.map)
  have hPN_deg : PN.natDegree = 2 * m := Polynomial.natDegree_X_pow_sub_C _
  obtain ⟨η, hη_eval⟩ := hPN_split.exists_eval_eq_zero (by
    rw [hPN_monic.degree_map, Polynomial.degree_eq_natDegree hPN_monic.ne_zero, hPN_deg]
    exact_mod_cast Nat.ne_of_gt h2m_pos)
  have hη_mem : Polynomial.eval₂ (algebraMap K Ω) η PN = 0 := by
    rwa [← Polynomial.eval_map]
  have hη_pow : η ^ (2 * m) = ((c * q : ℕ) : Ω) := by
    have h0 : η ^ (2 * m) - ((c * q : ℕ) : Ω) = 0 := by
      simpa [PN, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] using hη_mem
    exact sub_eq_zero.mp h0
  have hη_ne0 : η ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt h2m_pos)] at hη_pow
    have hcq0 : c * q ≠ 0 := Nat.mul_ne_zero (fun hc0 => hndvd (hc0 ▸ dvd_zero q)) hq_prime.ne_zero
    exact absurd hη_pow.symm (Nat.cast_ne_zero.mpr hcq0)
  let N : IntermediateField K Ω := IntermediateField.adjoin K {η}
  let πΩ : Ω := η ^ 2
  have hπΩ_memN : πΩ ∈ N := pow_mem (IntermediateField.mem_adjoin_simple_self K η) 2
  let M : IntermediateField K Ω := IntermediateField.adjoin K {πΩ}
  have hMN : M ≤ N := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact hπΩ_memN
  have hη_int : IsIntegral K η := ⟨PN, hPN_monic, by
    simpa [Polynomial.aeval_def] using hη_mem⟩
  have hminN : minpoly K η = PN :=
    (minpoly.eq_of_irreducible_of_monic hPN_irr (by simpa [Polynomial.aeval_def] using hη_mem) hPN_monic).symm
  have hfinN : Module.finrank K N = 2 * m := by
    rw [IntermediateField.adjoin.finrank hη_int, hminN, hPN_deg]
  haveI : FiniteDimensional K N := Module.finite_of_finrank_pos (by rw [hfinN]; exact h2m_pos)
  haveI : Module.Finite K M := Module.Finite.of_injective (IntermediateField.inclusion hMN).toLinearMap
    (IntermediateField.inclusion hMN).injective
  -- Step 3: Show `N / K` is Galois with `Gal(N/K) ≃* Multiplicative (ZMod (2 * m))`.
  have hN_normal : Normal K N := by
    have hsplitN : (PN.map (algebraMap K N)).Splits := by
      have hfac : PN.map (algebraMap K N) =
          ∏ j : Fin (2 * m), (X - C ((algebraMap K N (ζ ^ j.val)) * ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩)) := by
        apply Polynomial.map_injective (N.val.toRingHom) N.val.injective
        rw [Polynomial.map_map, Polynomial.map_prod]
        have hcomp : N.val.toRingHom.comp (algebraMap K N) = algebraMap K Ω :=
          RingHom.ext fun x => N.val.commutes x
        rw [hcomp]
        -- Both sides are monic of degree `2 * m` and agree on `2 * m` distinct roots `ζ^j * η`.
        let P1 : Polynomial Ω := PN.map (algebraMap K Ω)
        let rts : Fin (2 * m) → Ω := fun j => (algebraMap K Ω (ζ ^ j.val)) * η
        have hrts_inj : Function.Injective rts := by
          intro i j hij
          have h1 : algebraMap K Ω (ζ ^ i.val) = algebraMap K Ω (ζ ^ j.val) :=
            mul_right_cancel₀ hη_ne0 hij
          have h2 : ζ ^ i.val = ζ ^ j.val := (algebraMap K Ω).injective h1
          exact Fin.ext (hζ_pow_inj i.val j.val i.isLt j.isLt h2)
        have hrts_root : ∀ j : Fin (2 * m), P1.IsRoot (rts j) := by
          intro j
          simp only [P1, PN, rts, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
            Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
          rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j.val (2 * m), pow_mul, hζ2m, one_pow,
            map_one, one_mul, hη_pow, map_natCast, sub_self]
        have hP1_monic : P1.Monic := hPN_monic.map _
        have hP1_deg : P1.natDegree = 2 * m := by rw [hPN_monic.natDegree_map, hPN_deg]
        let P2 : Polynomial Ω := ∏ j : Fin (2 * m), (X - C (rts j))
        have hP2_monic : P2.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
        have hP2_deg : P2.natDegree = 2 * m := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
          simp
        have hdvd : P2 ∣ P1 := by
          refine Fintype.prod_dvd_of_coprime ?_ fun j => Polynomial.dvd_iff_isRoot.mpr (hrts_root j)
          intro i j hij
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
            (sub_ne_zero.mpr (fun h => hij (hrts_inj h))))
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
        intro j _
        simp [rts]
      rw [hfac]
      exact Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C _
    -- Since `N = K(η)` and `PN` splits over `N`, `N` is normal over `K`.
    have hgen : Algebra.adjoin K (PN.rootSet N) = ⊤ := by
      rw [eq_top_iff]
      intro ⟨x, hx⟩ _
      have hx_alg : x ∈ Algebra.adjoin K ({η} : Set Ω) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hη_int.isAlgebraic]
        exact hx
      have hle : Algebra.adjoin K ({η} : Set Ω) ≤
          (Algebra.adjoin K (PN.rootSet N)).map N.val := by
        rw [Algebra.adjoin_le_iff]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        refine ⟨⟨η, IntermediateField.mem_adjoin_simple_self K η⟩, ?_, rfl⟩
        apply Algebra.subset_adjoin
        rw [Polynomial.mem_rootSet]
        refine ⟨hPN_monic.ne_zero, ?_⟩
        apply N.val.injective
        change N.val (Polynomial.aeval ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩ PN) = N.val 0
        rw [← Polynomial.aeval_algHom_apply, map_zero]
        simpa [Polynomial.aeval_def] using hη_mem
      obtain ⟨y, hy, hyx⟩ := hle hx_alg
      have : y = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← this]
    haveI : Polynomial.IsSplittingField K N PN := ⟨hsplitN, hgen⟩
    exact Normal.of_isSplittingField PN
  haveI : IsGalois K N := ⟨⟩
  -- Construct `χ : (N ≃ₐ[K] N) ≃* Multiplicative (ZMod (2 * m))`.
  haveI : NeZero (2 * m) := ⟨Nat.ne_of_gt h2m_pos⟩
  have hgal_img : ∀ γ : N ≃ₐ[K] N,
      ∃ a : ZMod (2 * m),
        (γ ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩ : Ω) =
          algebraMap K Ω (ζ ^ a.val) * η := by
    intro γ
    let ηN : N := ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩
    have hpow : (γ ηN : Ω) ^ (2 * m) = ((c * q : ℕ) : Ω) := by
      have h1 : γ (ηN ^ (2 * m)) = algebraMap K N ((c * q : ℕ) : K) := by
        rw [show ηN ^ (2 * m) = algebraMap K N ((c * q : ℕ) : K) from
          Subtype.ext (by simpa using hη_pow), γ.commutes]
      have h2 := congrArg N.val h1
      simpa using h2
    let ratio : Ω := (γ ηN : Ω) * η⁻¹
    have hratio_pow : ratio ^ (2 * m) = 1 := by
      dsimp only [ratio]
      rw [mul_pow, inv_pow, hpow, hη_pow, mul_inv_cancel₀
        (by rw [← hη_pow]; exact pow_ne_zero (2 * m) hη_ne0)]
    -- The `2 * m` powers `ζ^j` are all roots of `X^(2m) - 1` in `Ω`, so `ratio = ζ^j` for some `j`.
    have hmem : ratio ∈ Finset.univ.image (fun j : Fin (2 * m) => algebraMap K Ω (ζ ^ j.val)) := by
      let P1 : Polynomial Ω := X ^ (2 * m) - 1
      have hP1_ne : P1 ≠ 0 := (Polynomial.monic_X_pow_sub_C (1 : Ω) (Nat.ne_of_gt h2m_pos)).ne_zero
      let S : Finset Ω := Finset.univ.image (fun j : Fin (2 * m) => algebraMap K Ω (ζ ^ j.val))
      have hS_card : S.card = 2 * m := by
        rw [Finset.card_image_of_injective _ fun i j hij => by
          have h1 : ζ ^ i.val = ζ ^ j.val := (algebraMap K Ω).injective hij
          exact Fin.ext (hζ_pow_inj i.val j.val i.isLt j.isLt h1)]
        simp
      have hS_sub : S ⊆ P1.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨j, _, rfl⟩ := hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP1_ne]
        simp only [P1, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        rw [← map_pow, ← pow_mul, mul_comm j.val (2 * m), pow_mul, hζ2m, one_pow, map_one, sub_self]
      have hcard_le : P1.roots.toFinset.card ≤ 2 * m := by
        calc P1.roots.toFinset.card ≤ P1.roots.card := Multiset.toFinset_card_le _
          _ ≤ P1.natDegree := Polynomial.card_roots' _
          _ = 2 * m := Polynomial.natDegree_X_pow_sub_C _
      have hSeq : S = P1.roots.toFinset :=
        Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card]; exact hcard_le)
      change ratio ∈ S
      rw [hSeq, Multiset.mem_toFinset, Polynomial.mem_roots hP1_ne]
      simp [P1, hratio_pow]
    rw [Finset.mem_image] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    refine ⟨(j.val : ZMod (2 * m)), ?_⟩
    have hval : ((j.val : ZMod (2 * m)).val) = j.val := ZMod.val_natCast_of_lt j.isLt
    rw [hval, hj]
    dsimp only [ratio]
    rw [mul_assoc, inv_mul_cancel₀ hη_ne0, mul_one]
  choose χFun hχFun using hgal_img
  have hχ_uniq : ∀ (γ : N ≃ₐ[K] N) (a : ZMod (2 * m)),
      (γ ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩ : Ω) =
        algebraMap K Ω (ζ ^ a.val) * η → χFun γ = a := by
    intro γ a ha
    have heq := (hχFun γ).symm.trans ha
    have h1 : ζ ^ (χFun γ).val = ζ ^ a.val := (algebraMap K Ω).injective (mul_right_cancel₀ hη_ne0 heq)
    have h3 : (χFun γ).val = a.val :=
      hζ_pow_inj (χFun γ).val a.val (ZMod.val_lt _) (ZMod.val_lt _) h1
    exact ZMod.val_injective (2 * m) h3
  let χHom : (N ≃ₐ[K] N) →* Multiplicative (ZMod (2 * m)) :=
    { toFun := fun γ => Multiplicative.ofAdd (χFun γ)
      map_one' := by
        change Multiplicative.ofAdd (χFun 1) = Multiplicative.ofAdd 0
        congr 1
        apply hχ_uniq 1 0
        simp
      map_mul' := fun γ₁ γ₂ => by
        change Multiplicative.ofAdd (χFun (γ₁ * γ₂)) =
          Multiplicative.ofAdd (χFun γ₁ + χFun γ₂)
        congr 1
        apply hχ_uniq (γ₁ * γ₂) (χFun γ₁ + χFun γ₂)
        let ηN : N := ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩
        have h2 : γ₂ ηN = algebraMap K N (ζ ^ (χFun γ₂).val) * ηN := Subtype.ext (hχFun γ₂)
        have h12 : (γ₁ * γ₂) ηN = γ₁ (γ₂ ηN) := rfl
        rw [h12, h2, map_mul, γ₁.commutes]
        change algebraMap K Ω (ζ ^ (χFun γ₂).val) * (γ₁ ηN : Ω) = _
        rw [hχFun γ₁, ← mul_assoc, ← map_mul, ← pow_add]
        have hpow_eq : ζ ^ ((χFun γ₂).val + (χFun γ₁).val) = ζ ^ (χFun γ₁ + χFun γ₂).val := by
          rw [add_comm (χFun γ₂).val (χFun γ₁).val, hζ_pow_mod, ZMod.val_add]
        rw [hpow_eq] }
  have hχ_inj : Function.Injective χHom := by
    intro γ₁ γ₂ h
    have hadd : χFun γ₁ = χFun γ₂ := Multiplicative.ofAdd.injective h
    have hη_eq : γ₁ ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩ =
        γ₂ ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩ :=
      Subtype.ext ((hχFun γ₁).trans (by rw [hadd]; exact (hχFun γ₂).symm))
    apply AlgEquiv.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    let Eqγ : IntermediateField K Ω :=
      { carrier := {y : Ω | ∃ hy : y ∈ N, (γ₁ ⟨y, hy⟩ : Ω) = (γ₂ ⟨y, hy⟩ : Ω)}
        mul_mem' := fun ⟨haN, ha⟩ ⟨hbN, hb⟩ =>
          ⟨N.mul_mem haN hbN, by
            change (γ₁ (⟨_, haN⟩ * ⟨_, hbN⟩) : Ω) = (γ₂ (⟨_, haN⟩ * ⟨_, hbN⟩) : Ω)
            rw [map_mul, map_mul]; exact congrArg₂ (· * ·) ha hb⟩
        add_mem' := fun ⟨haN, ha⟩ ⟨hbN, hb⟩ =>
          ⟨N.add_mem haN hbN, by
            change (γ₁ (⟨_, haN⟩ + ⟨_, hbN⟩) : Ω) = (γ₂ (⟨_, haN⟩ + ⟨_, hbN⟩) : Ω)
            rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb⟩
        algebraMap_mem' := fun a =>
          ⟨N.algebraMap_mem a, by
            change (γ₁ (algebraMap K N a) : Ω) = (γ₂ (algebraMap K N a) : Ω)
            rw [γ₁.commutes, γ₂.commutes]⟩
        inv_mem' := fun _ ⟨haN, ha⟩ =>
          ⟨N.inv_mem haN, by
            change (γ₁ (⟨_, haN⟩⁻¹) : Ω) = (γ₂ (⟨_, haN⟩⁻¹) : Ω)
            rw [map_inv₀, map_inv₀]; exact congrArg Inv.inv ha⟩ }
    have hle : N ≤ Eqγ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨IntermediateField.mem_adjoin_simple_self K η, congrArg N.val hη_eq⟩
    obtain ⟨_, hEq⟩ := hle hx
    exact hEq
  have hχ_bij : Function.Bijective χHom := by
    have hcard : Nat.card (N ≃ₐ[K] N) = Nat.card (Multiplicative (ZMod (2 * m))) := by
      rw [IsGalois.card_aut_eq_finrank, hfinN, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card]
    exact hχ_inj.bijective_of_nat_card_le (le_of_eq hcard.symm)
  let χEquiv : (N ≃ₐ[K] N) ≃* Multiplicative (ZMod (2 * m)) := MulEquiv.ofBijective χHom hχ_bij
  -- Check that `γ_m := χEquiv.symm (Multiplicative.ofAdd (m : ZMod (2 * m)))` fixes `M`.
  have hfixM_of_mul2 : ∀ γ : N ≃ₐ[K] N, 2 * χFun γ = 0 →
      ∀ x : N, (x : Ω) ∈ M → γ x = x := by
    intro γ h2γ x hxM
    have hπ_fix : γ ⟨πΩ, hπΩ_memN⟩ = ⟨πΩ, hπΩ_memN⟩ := by
      apply Subtype.ext
      have h1 : (⟨πΩ, hπΩ_memN⟩ : N) = ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩ ^ 2 := rfl
      rw [h1, map_pow]
      change (γ ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩ : Ω) ^ 2 = η ^ 2
      rw [hχFun γ, mul_pow, ← map_pow, ← pow_mul]
      have h2m_dvd : 2 * m ∣ (χFun γ).val * 2 := by
        have h0 : ((2 * (χFun γ).val : ℕ) : ZMod (2 * m)) = 0 := by
          push_cast; simpa using h2γ
        have := (ZMod.natCast_eq_zero_iff _ _).mp h0
        simpa [mul_comm] using this
      have hζ1 : ζ ^ ((χFun γ).val * 2) = 1 := by
        obtain ⟨t, ht⟩ := h2m_dvd
        rw [ht, pow_mul, hζ2m, one_pow]
      rw [hζ1, map_one, one_mul]
    let Fixγ : IntermediateField K Ω :=
      { carrier := {y : Ω | ∃ hy : y ∈ N, (γ ⟨y, hy⟩ : Ω) = y}
        mul_mem' := fun ⟨haN, ha⟩ ⟨hbN, hb⟩ =>
          ⟨N.mul_mem haN hbN, by
            change (γ (⟨_, haN⟩ * ⟨_, hbN⟩) : Ω) = _
            rw [map_mul]; exact congrArg₂ (· * ·) ha hb⟩
        add_mem' := fun ⟨haN, ha⟩ ⟨hbN, hb⟩ =>
          ⟨N.add_mem haN hbN, by
            change (γ (⟨_, haN⟩ + ⟨_, hbN⟩) : Ω) = _
            rw [map_add]; exact congrArg₂ (· + ·) ha hb⟩
        algebraMap_mem' := fun a =>
          ⟨N.algebraMap_mem a, by
            change (γ (algebraMap K N a) : Ω) = algebraMap K Ω a
            rw [γ.commutes]; rfl⟩
        inv_mem' := fun _ ⟨haN, ha⟩ =>
          ⟨N.inv_mem haN, by
            change (γ (⟨_, haN⟩⁻¹) : Ω) = _
            rw [map_inv₀]; exact congrArg Inv.inv ha⟩ }
    have hle : M ≤ Fixγ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨hπΩ_memN, congrArg N.val hπ_fix⟩
    obtain ⟨_, hfix⟩ := hle hxM
    exact Subtype.ext hfix
  -- Step 4: Certify `f.natDegree` distinct roots of `f` in `M`, hence `f.SplittingField` embeds into `M`.
  letI := finiteIntermediateFieldValuativeRel K Ω M
  letI := finiteIntermediateFieldTopology K Ω M
  haveI := finiteIntermediateField_isNonarchimedeanLocalField K Ω M
  haveI := finiteIntermediateField_valuativeExtension K Ω M
  haveI : HenselianLocalRing 𝒪[M] := TauCeti.henselianLocalRing_integer M
  have hqM_mem : (q : 𝒪[M]) ∈ IsLocalRing.maximalIdeal 𝒪[M] := by
    have hqK_mem := (prime_mem_maximalIdeal_and_not_mem_sq v hq_prime hq).1
    have hqK_lt : ValuativeRel.valuation K (q : K) < 1 := by
      by_contra h
      push Not at h
      have hne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
      have hinv : (q : K)⁻¹ ∈ 𝒪[K] := by
        change ValuativeRel.valuation K (q : K)⁻¹ ≤ 1
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h
      exact (IsLocalRing.mem_maximalIdeal _).mp hqK_mem
        (isUnit_iff_exists_inv.mpr ⟨⟨(q : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩)
    have hqM_lt : ValuativeRel.valuation M (q : M) < 1 := by
      rw [← (ValuativeRel.valuation M).vlt_one_iff]
      have h1 : algebraMap K M (q : K) <ᵥ algebraMap K M 1 :=
        (ValuativeExtension.vlt_iff_vlt (A := K) (B := M)).mpr
          ((ValuativeRel.valuation K).vlt_one_iff.mpr hqK_lt)
      simpa using h1
    rw [IsLocalRing.mem_maximalIdeal]
    intro ⟨u, hu⟩
    have hu_le : ValuativeRel.valuation M ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 ≤ 1 := ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).2
    have hmul : ValuativeRel.valuation M (q : M) * ValuativeRel.valuation M ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 = 1 := by
      rw [← map_mul]
      have h1 : (q : M) * ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 = 1 := by
        have hO : (q : 𝒪[M]) * ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]) = 1 := by rw [← hu]; exact u.mul_inv
        have := congrArg (fun x : 𝒪[M] => x.1) hO
        simpa using this
      rw [h1, map_one]
    have hle1 : ValuativeRel.valuation M (q : M) * ValuativeRel.valuation M ((u⁻¹ : 𝒪[M]ˣ) : 𝒪[M]).1 ≤
        ValuativeRel.valuation M (q : M) * 1 :=
      mul_le_mul' (le_refl _) hu_le
    rw [hmul, mul_one] at hle1
    exact not_lt_of_ge hle1 hqM_lt
  have hcM_unit : IsUnit (c : 𝒪[M]) := by
    apply LocalHenselCert.isUnit_intCast_of_not_dvd hq_prime hqM_mem (z := (c : ℤ))
    intro hmod
    exact hndvd (Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hmod))
  let πM : M := ⟨πΩ, IntermediateField.mem_adjoin_simple_self K πΩ⟩
  have hπM_pow : πM ^ m = (c : M) * (q : M) := by
    apply Subtype.ext
    change (η ^ 2) ^ m = ((c : Ω) * (q : Ω))
    rw [← pow_mul, hη_pow, Nat.cast_mul]
  have hπM_memO : πM ∈ 𝒪[M] := by
    -- `πM ^ m = c * q ∈ 𝒪[M]`, and `𝒪[M]` is integrally closed!
    have hval_le : ValuativeRel.valuation M πM ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hpow_gt : (1 : ValueGroupWithZero M) < ValuativeRel.valuation M (πM ^ m) := by
        rw [map_pow]
        exact one_lt_pow₀ hgt (Nat.ne_of_gt hm_pos)
      rw [hπM_pow] at hpow_gt
      have hcq_le : ValuativeRel.valuation M ((c : M) * (q : M)) ≤ 1 := by
        change ((c : M) * (q : M)) ∈ 𝒪[M]
        exact mul_mem (natCast_mem _ c) (natCast_mem _ q)
      exact not_lt.mpr hcq_le hpow_gt
    exact hval_le
  let πO : 𝒪[M] := ⟨πM, hπM_memO⟩
  have hπO_pow : πO ^ m = (c : 𝒪[M]) * (q : 𝒪[M]) := Subtype.ext (by simpa using hπM_pow)
  have hπO_mem : πO ∈ IsLocalRing.maximalIdeal 𝒪[M] := by
    have hpow_mem : πO ^ m ∈ IsLocalRing.maximalIdeal 𝒪[M] := by
      rw [hπO_pow]
      exact Ideal.mul_mem_left (IsLocalRing.maximalIdeal 𝒪[M]) (c : 𝒪[M]) hqM_mem
    exact (IsLocalRing.maximalIdeal.isMaximal 𝒪[M]).isPrime.mem_of_pow_mem m hpow_mem
  have hπO_ne : πO ≠ 0 := by
    intro h0
    have h1 : πΩ = 0 := congrArg (fun x : 𝒪[M] => x.1.1) h0
    exact hη_ne0 (eq_zero_of_pow_eq_zero h1)
  obtain ⟨rO, hrO_inj, hrO_root⟩ :=
    LocalHenselCert.exists_distinct_roots_of_checkLocalRoots (R := 𝒪[M])
      hq_prime hqM_mem hcM_unit hπO_mem hπO_ne hπO_pow hcert
  -- Step 5: Every root of `fQ` in `Ω` lies in `M`, so `τ (σ x) ∈ M` for all `x : L`.
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) := IsSepClosed.lift
  let σ : L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let ι : L →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) := τ.comp σ
  have hroots_in_M : ∀ α ∈ fQ.rootSet L, ι α ∈ M := by
    intro α hα
    -- Build the `Finset Ω` of `f.natDegree` distinct roots `(rO i).1.1`.
    let rΩ : Fin f.natDegree → Ω := fun i => (rO i).1.1
    have hrΩ_inj : Function.Injective rΩ :=
      fun i j hij => hrO_inj (Subtype.ext (Subtype.ext hij))
    let fΩ : Polynomial Ω := fQ.map (algebraMap ℚ Ω)
    have hfΩ_ne : fΩ ≠ 0 := by
      dsimp only [fΩ]; rw [hfQ]; exact ((hf_monic.map _).map _).ne_zero
    have hfΩ_deg : fΩ.natDegree = f.natDegree := by
      dsimp only [fΩ]; rw [hfQ, (hf_monic.map (Int.castRingHom ℚ)).natDegree_map, hf_monic.natDegree_map]
    let S : Finset Ω := Finset.univ.image rΩ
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
        congr 1
        exact RingHom.ext_int _ _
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
      have h0 : Polynomial.aeval α fQ = 0 := (Polynomial.mem_rootSet.mp hα).2
      have h1 : Polynomial.aeval (ι α) fQ = 0 := by
        rw [Polynomial.aeval_algHom_apply, h0, map_zero]
      simpa [fΩ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using h1
    rw [← hSeq, Finset.mem_image] at hια_mem
    obtain ⟨i, _, hi⟩ := hια_mem
    rw [← hi]
    exact (rO i).1.2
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
          rw [ι.commutes]
          exact M.algebraMap_mem (algebraMap ℚ K q) }
    have hES : E ≤ S := by
      rw [Algebra.adjoin_le_iff]
      exact hroots_in_M
    have hxE : x ∈ E := by rw [hE_top]; trivial
    exact hES hxE
  -- Step 6: Factor `φLoc` through `N.val.restrictNormalHom : G_K →* Gal(N/K)`, lift to `SL₂(𝔽₂₃)`,
  -- and conclude via `LocalBrauerBridge.finiteInvAt_sl2_23_eq_zero_of_exists_local_lift`.
  let φLoc : AbsoluteGaloisGroup K →* PSL2 23 :=
    (sl2_23_embeddingProblem r).π.comp (absoluteGaloisGroupMap τ).toMonoidHom
  let resN : AbsoluteGaloisGroup K →* (N ≃ₐ[K] N) := N.val.restrictNormalHom
  have hφ_of_fixM : ∀ g : AbsoluteGaloisGroup K, (∀ y ∈ M, g y = y) → φLoc g = 1 := by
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
    exact (congrArg τ h1).trans (h2.trans (hfix (ι x) (hL_in_M x)))
  have hresN_surj : Function.Surjective resN :=
    AlgHom.restrictNormalHom_surjective N.val
  have hker_le : resN.ker ≤ φLoc.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    apply hφ_of_fixM g
    intro y hyM
    have hyN : y ∈ N := hMN hyM
    have hcomm := N.val.restrictNormalHom_commutes g ⟨y, hyN⟩
    have h1 : (resN g ⟨y, hyN⟩ : Ω) = g y := hcomm
    rw [hg] at h1
    exact h1.symm
  -- Lift `φLoc` along `χEquiv ∘ resN : G_K →* Multiplicative (ZMod (2 * m))`.
  let g1 : AbsoluteGaloisGroup K :=
    (hresN_surj (χEquiv.symm (Multiplicative.ofAdd (1 : ZMod (2 * m))))).choose
  have hg1 : χEquiv (resN g1) = Multiplicative.ofAdd (1 : ZMod (2 * m)) := by
    rw [(hresN_surj _).choose_spec, χEquiv.apply_symm_apply]
  obtain ⟨s, hs⟩ := projSL2_23_surjective (φLoc g1)
  have hsm_ker : s ^ m ∈ projSL2_23.ker := by
    rw [MonoidHom.mem_ker, map_pow, hs, ← map_pow]
    apply hφ_of_fixM (g1 ^ m)
    intro y hyM
    have hyN : y ∈ N := hMN hyM
    have hcomm := N.val.restrictNormalHom_commutes (g1 ^ m) ⟨y, hyN⟩
    have h2χ : 2 * χFun (resN (g1 ^ m)) = 0 := by
      have hEq : χEquiv (resN (g1 ^ m)) = Multiplicative.ofAdd (m : ZMod (2 * m)) := by
        rw [map_pow, map_pow, hg1]
        change Multiplicative.ofAdd (m • (1 : ZMod (2 * m))) = _
        simp
      have hFun : χFun (resN (g1 ^ m)) = (m : ZMod (2 * m)) :=
        Multiplicative.ofAdd.injective hEq
      rw [hFun]
      have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
      rw [Nat.cast_mul, Nat.cast_ofNat] at this
      exact this
    have hfix := hfixM_of_mul2 (resN (g1 ^ m)) h2χ ⟨y, hyN⟩ hyM
    exact hcomm.symm.trans (congrArg N.val hfix)
  have hs2m : s ^ (2 * m) = 1 := by
    have hneg : s ^ m = 1 ∨ s ^ m = -1 := by
      have hcenter : s ^ m ∈ Subgroup.center (SL2 23) := by
        simpa [projSL2_23, QuotientGroup.ker_mk'] using hsm_ker
      exact (SL2.mem_center_iff (s ^ m)).mp hcenter
    rw [mul_comm, pow_mul]
    rcases hneg with h | h <;> simp [h]
  -- Define `β₀ : Multiplicative (ZMod (2 * m)) →* SL2 23` sending `1 ↦ s`.
  let β0 : Multiplicative (ZMod (2 * m)) →* SL2 23 :=
    { toFun := fun a => s ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        change s ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          s ^ (Multiplicative.toAdd a).val * s ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) (2 * m)
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hs2m, one_pow, one_mul] }
  let β : AbsoluteGaloisGroup K →* SL2 23 := β0.comp (χEquiv.toMonoidHom.comp resN)
  have hcomp : projSL2_23.comp β = φLoc := by
    ext g
    let a : ZMod (2 * m) := Multiplicative.toAdd (χEquiv (resN g))
    have hga : χEquiv (resN (g * (g1 ^ a.val)⁻¹)) = 1 := by
      rw [map_mul, map_mul, map_inv, map_inv, map_pow, map_pow, hg1]
      change Multiplicative.ofAdd a * (Multiplicative.ofAdd (a.val • (1 : ZMod (2 * m))))⁻¹ = 1
      simp
    have hker : g * (g1 ^ a.val)⁻¹ ∈ resN.ker := by
      rw [MonoidHom.mem_ker]
      exact χEquiv.injective (by rwa [map_one])
    have hφ_eq : φLoc g = φLoc g1 ^ a.val := by
      have h1 : φLoc (g * (g1 ^ a.val)⁻¹) = 1 := hker_le hker
      rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at h1
      exact h1
    change projSL2_23 (s ^ a.val) = φLoc g
    rw [map_pow, hs, hφ_eq]
  have hopen_β : IsOpen (β.ker : Set (AbsoluteGaloisGroup K)) := by
    have hle_ker : resN.ker ≤ β.ker := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      change β0 (χEquiv (resN g)) = 1
      rw [hg, map_one, map_one]
    have hopen_resN : IsOpen (resN.ker : Set (AbsoluteGaloisGroup K)) := by
      have hfix_le : N.fixingSubgroup ≤ resN.ker := by
        intro g hg
        rw [MonoidHom.mem_ker]
        apply AlgEquiv.ext
        rintro ⟨y, hyN⟩
        apply Subtype.ext
        have hcomm : (resN g ⟨y, hyN⟩ : Ω) = g y := N.val.restrictNormalHom_commutes g ⟨y, hyN⟩
        exact hcomm.trans (hg ⟨y, hyN⟩)
      exact Subgroup.isOpen_mono hfix_le (IntermediateField.fixingSubgroup_isOpen N)
    exact Subgroup.isOpen_mono hle_ker hopen_resN
  exact finiteInvAt_sl2_23_eq_zero_of_exists_local_lift r v τ β hopen_β hcomp

/-! ## Section 4: Kernel-checked local splitting certificates for `f₂₃` at `q = 61` and `q = 113` -/

namespace Local61_113Data

/-- Approximate roots `(a_i, e_i)` of `f₂₃` in `ℤ[π]/(π² - 61)` mod `61⁴`,
generated by `compute/psl23-local-61-113/01-local-61-113.gp.txt`. -/
def roots61 : List (List ℤ × ℕ) := [
  ([13540703, 1515619], 1),
  ([13540703, 12330222], 1),
  ([3753916, 2853713], 1),
  ([3753916, 10992128], 1),
  ([8841517, 5503542], 3),
  ([8841517, 8342299], 3),
  ([4790087, 9081894], 1),
  ([4790087, 4763947], 1),
  ([13767863, 3942584], 3),
  ([13767863, 9903257], 3),
  ([4881373, 3824854], 3),
  ([4881373, 10020987], 3),
  ([8747528, 6097601], 1),
  ([8747528, 7748240], 1),
  ([5760942, 12873656], 3),
  ([5760942, 972185], 3),
  ([1475872, 13205440], 1),
  ([1475872, 640401], 1),
  ([9935469, 11875523], 1),
  ([9935469, 1970318], 1),
  ([5444647, 9418445], 3),
  ([5444647, 4427396], 3),
  ([9058051, 12394779], 1),
  ([9058051, 1451062], 1)
]

/-- Approximate roots `(a_i, e_i)` of `f₂₃` in `ℤ[π]/(π⁴ - 3·113)` mod `113²`,
generated by `compute/psl23-local-61-113/01-local-61-113.gp.txt`. -/
def roots113 : List (List ℤ × ℕ) := [
  ([2376, 11626, 292, 20], 3),
  ([2376, 11896, 12477, 4107], 3),
  ([2376, 1143, 292, 12749], 3),
  ([2376, 873, 12477, 8662], 3),
  ([11204, 8078, 5316, 11254], 3),
  ([11204, 10091, 7453, 11312], 3),
  ([11204, 4691, 5316, 1515], 3),
  ([11204, 2678, 7453, 1457], 3),
  ([3574, 3061, 5903, 9114], 3),
  ([3574, 11789, 6866, 6009], 3),
  ([3574, 9708, 5903, 3655], 3),
  ([3574, 980, 6866, 6760], 3),
  ([6513, 10332, 5296, 4618], 3),
  ([6513, 8193, 7473, 7231], 3),
  ([6513, 2437, 5296, 8151], 3),
  ([6513, 4576, 7473, 5538], 3),
  ([9024, 10617, 4796, 8256], 3),
  ([9024, 10321, 7973, 4754], 3),
  ([9024, 2152, 4796, 4513], 3),
  ([9024, 2448, 7973, 8015], 3),
  ([8809, 10534, 7859, 10220], 3),
  ([8809, 8850, 4910, 4561], 3),
  ([8809, 2235, 7859, 2549], 3),
  ([8809, 3919, 4910, 8208], 3)
]

end Local61_113Data

/-- Kernel-checked local Hensel splitting certificate for `f₂₃` in `ℚ₆₁(√61)`. -/
theorem f23_local61_ok :
    LocalHenselCert.checkLocalRoots 61 1 2 4 24 RealRootCert.f23Coeffs Local61_113Data.roots61 = true := by
  decide +kernel

/-- Kernel-checked local Hensel splitting certificate for `f₂₃` in `ℚ₁₁₃((3·113)^{1/4})`. -/
theorem f23_local113_ok :
    LocalHenselCert.checkLocalRoots 113 3 4 2 24 RealRootCert.f23Coeffs Local61_113Data.roots113 = true := by
  decide +kernel

/-- **Target `T2c-4` (general form, strictly standard axioms):**
For any isomorphism `iso : PSL₂(𝔽₂₃) ≃* Gal(f₂₃.SplittingField / ℚ)` and any finite place `v` of
`ℚ` lying over `61` or `113`, the local Brauer invariant of `sl2_23_brauerClass` vanishes at `v`. -/
theorem finiteInvAt_f23_at_61_113_of_iso
    (iso : PSL2 23 ≃* (f23Q.SplittingField ≃ₐ[ℚ] f23Q.SplittingField))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (61 : 𝓞 ℚ) ∈ v.asIdeal ∨ (113 : 𝓞 ℚ) ∈ v.asIdeal) :
    finiteInvAt ℚ v (sl2_23_brauerClass
      { L := f23Q.SplittingField
        to_field := inferInstance
        to_algebra := inferInstance
        to_isGalois := IsGalois.of_separable_splitting_field f23Q_irreducible.separable
        iso := iso }) = 0 := by
  rcases hv with hv61 | hv113
  · exact finiteInvAt_sl2_23_eq_zero_of_kummer_splitting
      (f := f23) (fQ := f23Q) rfl f23_monic f23Q_irreducible iso v
      (q := 61) (c := 1) (k := 1) (B := 4)
      (by decide) hv61 (by decide)
      (ζ₀ := 11) (by decide)
      ⟨25, -9, by norm_num⟩
      RealRootCert.f23_eq_polyOfListInt.symm
      (by simpa [f23_natDegree] using f23_local61_ok)
  · exact finiteInvAt_sl2_23_eq_zero_of_kummer_splitting
      (f := f23) (fQ := f23Q) rfl f23_monic f23Q_irreducible iso v
      (q := 113) (c := 3) (k := 2) (B := 2)
      (by decide) hv113 (by decide)
      (ζ₀ := 18) (by decide)
      ⟨52, -10735, by norm_num⟩
      RealRootCert.f23_eq_polyOfListInt.symm
      (by simpa [f23_natDegree] using f23_local113_ok)

end Sl2F23Galois
