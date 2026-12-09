/-
# Kernel-checked irreducibility of `f₂₃` over `ℚ` (Target `T1a`)

This module proves `Sl2F23Galois.f23Q_irreducible : Irreducible f23Q` with zero `sorry`, zero
`native_decide`, and axioms ⊆ `[propext, Classical.choice, Quot.sound]`.

## Method

1. **Zero-duplication pure-kernel `(ZMod p)[X]` certificate verifier
   (`Sl2F23Galois.PolyZModCert`):**
   Represents polynomials in `(ZMod p)[X]` as ascending coefficient lists `List ℕ`.
   - `checkMulMod p gList a b q r` checks `a * b ≡ g * q + r (mod p)`, certifying
     `G ∣ evalAsc p a * evalAsc p b - evalAsc p r`.
   - `checkPowTable p gList p1 P Qs` checks a table `P[j] ≡ (X^p)^j (mod G)` for `0 ≤ j < d`
     from `G ∣ X^p - evalAsc p p1`.
   - `checkFrobChain p P R` checks the linear Frobenius recurrence `R[k+1] = ∑_j (R[k])_j · P[j]`
     using `(evalAsc p a)^p = (evalAsc p a).comp (X^p)` in `(ZMod p)[X]`, certifying
     `G ∣ X^(p^k) - evalAsc p R[k]` for every `k < R.length` with zero call-by-name duplication in
     Lean's kernel reducer.
   - `checkBezout p gList (listSub p R[m] [0, 1]) u v` certifies `IsCoprime (X^(p^m) - X) G`.
   Together with `Sl2F23Galois.rabin_irreducible_iff` (this project's **Mathlib-only**
   `Sl2F23Galois/Rabin.lean`; it does not depend on Tau Ceti), this gives a fast, reusable
   kernel certificate for irreducibility over `(ZMod p)[X]`.
2. **Factor irreducibility at `p = 17` and `p = 73`:**
   - `h17 := h17Z mod 17` (degree `23`, prime factor `23` ⇒ `m = 1`).
   - `h73a := h73aZ mod 73` (degree `12`, prime factors `2, 3` ⇒ `m ∈ {6, 4}`).
   - `h73b := h73bZ mod 73` (degree `12`, prime factors `2, 3` ⇒ `m ∈ {6, 4}`).
3. **Two-prime subset-sum closure (`T1a`):**
   By Gauss's lemma, every monic divisor `g ∈ ℚ[X]` of `f23Q` lifts to a monic divisor
   `gZ ∈ ℤ[X]` of `f23`. Reducing modulo `17` (`f23 ≡ X * h17`) forces
   `g.natDegree ∈ {0, 1, 23, 24}`; reducing modulo `73` (`f23 ≡ h73a * h73b`) forces
   `g.natDegree ∈ {0, 12, 24}`. Applying `irreducible_of_two_subset_sum_sets` and
   `subset_sum_intersection` (`Sl2F23Galois.Psl23Poly`) closes `Irreducible f23Q`.
-/
import Sl2F23Galois.Psl23Poly
import Sl2F23Galois.Rabin
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Sl2F23Galois

open Polynomial
open scoped Polynomial

/-! ## Section 1: Pure-kernel `(ZMod p)[X]` arithmetic and Rabin certificate engine -/

namespace PolyZModCert

/-- Evaluate an ascending coefficient list `[a₀, a₁, …, aₖ]` in `(ZMod p)[X]`. -/
noncomputable def evalAsc (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | c :: cs => C (c : ZMod p) + X * evalAsc p cs

@[simp] lemma evalAsc_nil (p : ℕ) : evalAsc p [] = 0 := rfl

@[simp] lemma evalAsc_cons (p c : ℕ) (cs : List ℕ) :
    evalAsc p (c :: cs) = C (c : ZMod p) + X * evalAsc p cs := rfl

lemma evalAsc_one (p : ℕ) : evalAsc p [1] = 1 := by simp [evalAsc]

lemma evalAsc_X (p : ℕ) : evalAsc p [0, 1] = X := by simp [evalAsc]

lemma evalAsc_replicate_zero_append_one (p : ℕ) : ∀ d : ℕ,
    evalAsc p (List.replicate d 0 ++ [1]) = X ^ d
  | 0 => by simp [evalAsc]
  | d + 1 => by
    simp only [List.replicate_succ, List.cons_append, evalAsc_cons, Nat.cast_zero, map_zero,
      zero_add, evalAsc_replicate_zero_append_one p d, pow_succ']

/-- Coefficientwise addition modulo `p`. -/
def listAdd (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => ((a + b) % p) :: listAdd p as bs

/-- Coefficientwise negation modulo `p`. -/
def listNeg (p : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map (fun x => (p - x % p) % p)

/-- Coefficientwise subtraction modulo `p`. -/
def listSub (p : ℕ) (as bs : List ℕ) : List ℕ :=
  listAdd p as (listNeg p bs)

/-- Scalar multiplication modulo `p`. -/
def listScale (p c : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map (fun x => (c * x) % p)

/-- Dense polynomial multiplication modulo `p` (ascending order). -/
def listMul (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => listAdd p (listScale p a bs) (0 :: listMul p as bs)

/-- Linear combination `∑_j c_j · P_j (mod p)` of precomputed power lists `P`. -/
def linComb (p : ℕ) : List (List ℕ) → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | pj :: ps, c :: cs => listAdd p (listScale p c pj) (linComb p ps cs)

/-- Boolean checks modulo `p`. -/
def listAllZero (p : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (x % p == 0) && listAllZero p xs

def listIsOne (p : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (x % p == 1 % p) && listAllZero p xs

def listIsX (p : ℕ) : List ℕ → Bool
  | x :: y :: xs => (x % p == 0) && (y % p == 1 % p) && listAllZero p xs
  | _ => false

def listEqMod (p : ℕ) : List ℕ → List ℕ → Bool
  | [], bs => listAllZero p bs
  | as, [] => listAllZero p as
  | a :: as, b :: bs => (a % p == b % p) && listEqMod p as bs

lemma evalAsc_listAdd (p : ℕ) : ∀ as bs : List ℕ,
    evalAsc p (listAdd p as bs) = evalAsc p as + evalAsc p bs
  | [], bs => by simp [listAdd]
  | a :: as, [] => by simp [listAdd]
  | a :: as, b :: bs => by
    simp only [listAdd, evalAsc_cons, ZMod.natCast_mod, Nat.cast_add, map_add,
      evalAsc_listAdd p as bs]
    ring

lemma evalAsc_listNeg {p : ℕ} (hp : 0 < p) : ∀ xs : List ℕ,
    evalAsc p (listNeg p xs) = -evalAsc p xs
  | [] => by simp [listNeg]
  | x :: xs => by
    have hle : x % p ≤ p := le_of_lt (Nat.mod_lt x hp)
    have hcast : (((p - x % p) % p : ℕ) : ZMod p) = -(x : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
    change evalAsc p (((p - x % p) % p) :: listNeg p xs) = -evalAsc p (x :: xs)
    simp only [evalAsc_cons, hcast, map_neg, evalAsc_listNeg hp xs]
    ring

lemma evalAsc_listSub {p : ℕ} (hp : 0 < p) (as bs : List ℕ) :
    evalAsc p (listSub p as bs) = evalAsc p as - evalAsc p bs := by
  rw [listSub, evalAsc_listAdd, evalAsc_listNeg hp, sub_eq_add_neg]

lemma evalAsc_listScale (p c : ℕ) : ∀ xs : List ℕ,
    evalAsc p (listScale p c xs) = C (c : ZMod p) * evalAsc p xs
  | [] => by simp [listScale]
  | x :: xs => by
    change evalAsc p (((c * x) % p) :: listScale p c xs) = C (c : ZMod p) * evalAsc p (x :: xs)
    simp only [evalAsc_cons, ZMod.natCast_mod, Nat.cast_mul, map_mul, evalAsc_listScale p c xs]
    ring

lemma evalAsc_listMul (p : ℕ) : ∀ as bs : List ℕ,
    evalAsc p (listMul p as bs) = evalAsc p as * evalAsc p bs
  | [], bs => by simp [listMul]
  | a :: as, bs => by
    simp only [listMul, evalAsc_listAdd, evalAsc_listScale, evalAsc_cons, Nat.cast_zero, map_zero,
      zero_add, evalAsc_listMul p as bs]
    ring

lemma evalAsc_eq_zero_of_listAllZero (p : ℕ) : ∀ xs : List ℕ,
    listAllZero p xs = true → evalAsc p xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [listAllZero, Bool.and_eq_true, beq_iff_eq] at h
    have hx : (x : ZMod p) = 0 := by
      rw [← ZMod.natCast_mod x p, h.1, Nat.cast_zero]
    simp [evalAsc_cons, hx, evalAsc_eq_zero_of_listAllZero p xs h.2]

lemma evalAsc_eq_one_of_listIsOne (p : ℕ) : ∀ xs : List ℕ,
    listIsOne p xs = true → evalAsc p xs = 1
  | [], h => by simp [listIsOne] at h
  | x :: xs, h => by
    simp only [listIsOne, Bool.and_eq_true, beq_iff_eq] at h
    have hx : (x : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod x p, h.1, ZMod.natCast_mod, Nat.cast_one]
    simp [evalAsc_cons, hx, evalAsc_eq_zero_of_listAllZero p xs h.2]

lemma evalAsc_eq_X_of_listIsX (p : ℕ) : ∀ xs : List ℕ,
    listIsX p xs = true → evalAsc p xs = X
  | [], h => by simp [listIsX] at h
  | [_], h => by simp [listIsX] at h
  | x :: y :: xs, h => by
    simp only [listIsX, Bool.and_eq_true, beq_iff_eq] at h
    have hx : (x : ZMod p) = 0 := by
      rw [← ZMod.natCast_mod x p, h.1.1, Nat.cast_zero]
    have hy : (y : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod y p, h.1.2, ZMod.natCast_mod, Nat.cast_one]
    simp [evalAsc_cons, hx, hy, evalAsc_eq_zero_of_listAllZero p xs h.2]

lemma evalAsc_eq_of_listEqMod (p : ℕ) : ∀ as bs : List ℕ,
    listEqMod p as bs = true → evalAsc p as = evalAsc p bs
  | [], bs, h => by
    simp only [evalAsc_nil]
    exact (evalAsc_eq_zero_of_listAllZero p bs h).symm
  | a :: as, [], h => by
    simp only [evalAsc_nil]
    exact evalAsc_eq_zero_of_listAllZero p (a :: as) h
  | a :: as, b :: bs, h => by
    simp only [listEqMod, Bool.and_eq_true, beq_iff_eq] at h
    have hab : (a : ZMod p) = (b : ZMod p) := by
      rw [← ZMod.natCast_mod a p, h.1, ZMod.natCast_mod b p]
    simp only [evalAsc_cons, hab, evalAsc_eq_of_listEqMod p as bs h.2]

/-- Certify `a * b ≡ r (mod G)` via an explicit quotient witness `q`: `a * b ≡ G * q + r (mod p)`. -/
def checkMulMod (p : ℕ) (gList a b q r : List ℕ) : Bool :=
  listEqMod p (listMul p a b) (listAdd p (listMul p gList q) r)

lemma dvd_sub_of_checkMulMod {p : ℕ} {gList a b q r : List ℕ}
    (h : checkMulMod p gList a b q r = true) :
    evalAsc p gList ∣ evalAsc p a * evalAsc p b - evalAsc p r := by
  have heq := evalAsc_eq_of_listEqMod p _ _ h
  rw [evalAsc_listMul, evalAsc_listAdd, evalAsc_listMul] at heq
  exact ⟨evalAsc p q, by linear_combination heq⟩

/-- Combine congruences `G ∣ U - evalAsc a`, `G ∣ V - evalAsc b`, and `checkMulMod` into
`G ∣ U * V - evalAsc r`. -/
lemma dvd_mul_sub_of_checkMulMod {p : ℕ} {gList a b q r : List ℕ} {U V : (ZMod p)[X]}
    (hU : evalAsc p gList ∣ U - evalAsc p a)
    (hV : evalAsc p gList ∣ V - evalAsc p b)
    (hM : checkMulMod p gList a b q r = true) :
    evalAsc p gList ∣ U * V - evalAsc p r := by
  have h1 := dvd_sub_of_checkMulMod hM
  have hsplit : U * V - evalAsc p r =
      (U - evalAsc p a) * V + evalAsc p a * (V - evalAsc p b) +
        (evalAsc p a * evalAsc p b - evalAsc p r) := by ring
  rw [hsplit]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hU V) (dvd_mul_of_dvd_right hV _)) h1

/-- Verify a step-by-step power table `P = [P_k, P_{k+1}, …]` where `P_{j+1} ≡ P_j * P1 (mod G)`. -/
def checkPowSteps (p : ℕ) (gList p1 : List ℕ) : List (List ℕ) → List (List ℕ) → Bool
  | [_], [] => true
  | cur :: nxt :: rest, q :: qs =>
    checkMulMod p gList cur p1 q nxt && checkPowSteps p gList p1 (nxt :: rest) qs
  | _, _ => false

lemma dvd_sub_of_checkPowSteps {p : ℕ} {gList p1 : List ℕ} {P1 : (ZMod p)[X]}
    (hP1 : evalAsc p gList ∣ P1 - evalAsc p p1) :
    ∀ (ps qs : List (List ℕ)) (k : ℕ),
      checkPowSteps p gList p1 ps qs = true →
      (∀ h0 : 0 < ps.length, evalAsc p gList ∣ P1 ^ k - evalAsc p ps[0]) →
      ∀ j, (hj : j < ps.length) → evalAsc p gList ∣ P1 ^ (k + j) - evalAsc p ps[j]
  | [], _, _, h, _, _, _ => by simp [checkPowSteps] at h
  | [cur], [], k, _, h0, j, hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simpa using h0 (by simp)
  | [cur], _ :: _, _, h, _, _, _ => by simp [checkPowSteps] at h
  | cur :: nxt :: rest, [], _, h, _, _, _ => by simp [checkPowSteps] at h
  | cur :: nxt :: rest, q :: qs, k, h, h0, j, hj => by
    simp only [checkPowSteps, Bool.and_eq_true] at h
    cases j with
    | zero => simpa only [add_zero] using h0 (by simp)
    | succ j' =>
      have hcur : evalAsc p gList ∣ P1 ^ k - evalAsc p cur := h0 (by simp)
      have hnxt : evalAsc p gList ∣ P1 ^ (k + 1) - evalAsc p nxt := by
        rw [pow_succ]
        exact dvd_mul_sub_of_checkMulMod hcur hP1 h.1
      have ih := dvd_sub_of_checkPowSteps hP1 (nxt :: rest) qs (k + 1) h.2
        (fun _ => hnxt) j' (by simpa using Nat.lt_of_succ_lt_succ hj)
      simpa only [List.getElem_cons_succ, show k + (j' + 1) = (k + 1) + j' by omega] using ih

/-- Full power-table verifier: `P = [1, p1, p1^2 mod G, …, p1^(d-1) mod G]`. -/
def checkPowTable (p : ℕ) (gList p1 : List ℕ) (ps qs : List (List ℕ)) : Bool :=
  match ps with
  | p0 :: p1' :: rest =>
    listIsOne p p0 && listEqMod p p1' p1 && checkPowSteps p gList p1 (p1' :: rest) qs
  | _ => false

lemma dvd_sub_of_checkPowTable {p : ℕ} {gList p1 : List ℕ} {P1 : (ZMod p)[X]}
    (hP1 : evalAsc p gList ∣ P1 - evalAsc p p1)
    {ps qs : List (List ℕ)} (htab : checkPowTable p gList p1 ps qs = true) :
    ∀ j, (hj : j < ps.length) → evalAsc p gList ∣ P1 ^ j - evalAsc p ps[j] := by
  cases ps with
  | nil => simp [checkPowTable] at htab
  | cons p0 ps1 =>
    cases ps1 with
    | nil => simp [checkPowTable] at htab
    | cons p1' rest =>
      simp only [checkPowTable, Bool.and_eq_true] at htab
      intro j hj
      cases j with
      | zero =>
        simp only [pow_zero, List.getElem_cons_zero,
          evalAsc_eq_one_of_listIsOne p p0 htab.1.1, sub_self, dvd_zero]
      | succ j' =>
        have h1 : evalAsc p gList ∣ P1 ^ 1 - evalAsc p p1' := by
          rw [pow_one, evalAsc_eq_of_listEqMod p p1' p1 htab.1.2]
          exact hP1
        have hres := dvd_sub_of_checkPowSteps hP1 (p1' :: rest) qs 1 htab.2
          (fun _ => h1) j' (by simpa using Nat.lt_of_succ_lt_succ hj)
        simpa only [List.getElem_cons_succ, add_comm 1 j'] using hres

/-- Frobenius endomorphism on `evalAsc p cs` in `(ZMod p)[X]`: `(a(X))^p = a(X^p)`. -/
lemma evalAsc_pow_prime_eq_comp {p : ℕ} [Fact p.Prime] :
    ∀ cs : List ℕ, (evalAsc p cs) ^ p = (evalAsc p cs).comp (X ^ p)
  | [] => by
    simp only [evalAsc_nil, Polynomial.zero_comp]
    exact zero_pow (Fact.out : p.Prime).ne_zero
  | c :: cs => by
    simp only [evalAsc_cons, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp]
    rw [add_pow_char (C (c : ZMod p)) (X * evalAsc p cs) p, mul_pow, ← Polynomial.C_pow,
      ZMod.pow_card, evalAsc_pow_prime_eq_comp cs]

/-- Linear combination against a power table evaluates `a.comp P1` modulo `G`. -/
lemma dvd_comp_sub_linComb {p : ℕ} {G P1 : (ZMod p)[X]} :
    ∀ (k : ℕ) (ps : List (List ℕ)) (cs : List ℕ),
      cs.length ≤ ps.length →
      (∀ j, (hj : j < ps.length) → G ∣ P1 ^ (k + j) - evalAsc p ps[j]) →
      G ∣ P1 ^ k * (evalAsc p cs).comp P1 - evalAsc p (linComb p ps cs)
  | k, ps, [], _, _ => by
    cases ps <;> simp [linComb]
  | k, [], c :: cs, hlen, _ => by
    simp at hlen
  | k, pj :: ps', c :: cs, hlen, hP => by
    have h0 : G ∣ P1 ^ k - evalAsc p pj := by
      have h := hP 0 (by simp)
      rw [add_zero] at h
      exact h
    have hP' : ∀ j, (hj : j < ps'.length) → G ∣ P1 ^ ((k + 1) + j) - evalAsc p ps'[j] := by
      intro j hj
      have h := hP (j + 1) (Nat.succ_lt_succ hj)
      have hexp : (k + 1) + j = k + (j + 1) := by omega
      rw [hexp]
      simpa using h
    have ih := dvd_comp_sub_linComb (k + 1) ps' cs (Nat.le_of_succ_le_succ hlen) hP'
    simp only [evalAsc_cons, linComb, evalAsc_listAdd, evalAsc_listScale,
      Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hsplit :
        P1 ^ k * (C (c : ZMod p) + P1 * (evalAsc p cs).comp P1) -
            (C (c : ZMod p) * evalAsc p pj + evalAsc p (linComb p ps' cs)) =
          C (c : ZMod p) * (P1 ^ k - evalAsc p pj) +
            (P1 ^ (k + 1) * (evalAsc p cs).comp P1 - evalAsc p (linComb p ps' cs)) := by
      rw [pow_succ]
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right h0 _) ih

/-- Verify a Frobenius remainder chain `R = [R₀, R₁, …, R_d]` via `R_{k+1} = linComb p P R_k`. -/
def checkFrobChain (p : ℕ) (ps : List (List ℕ)) : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | r :: r' :: rest =>
    Nat.ble r.length ps.length && listEqMod p (linComb p ps r) r' &&
      checkFrobChain p ps (r' :: rest)

lemma dvd_sub_of_checkFrobChain {p : ℕ} [Fact p.Prime] {G : (ZMod p)[X]} {ps : List (List ℕ)}
    (hP : ∀ j, (hj : j < ps.length) → G ∣ (X ^ p) ^ j - evalAsc p ps[j]) :
    ∀ (rs : List (List ℕ)),
      checkFrobChain p ps rs = true →
      ∀ (k : ℕ) (hk : k < rs.length),
        G ∣ (evalAsc p (rs[0]'(by omega))) ^ (p ^ k) - evalAsc p rs[k]
  | [], _, _, hk => by simp at hk
  | [r], _, k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp
  | r :: r' :: rest, hchain, 0, _ => by
    simp
  | r :: r' :: rest, hchain, k + 1, hk => by
    simp only [checkFrobChain, Bool.and_eq_true, Nat.ble_eq] at hchain
    have hlen : r.length ≤ ps.length := hchain.1.1
    have hcomp : G ∣ (evalAsc p r).comp (X ^ p) - evalAsc p (linComb p ps r) := by
      have h := dvd_comp_sub_linComb 0 ps r hlen (by simpa using hP)
      simpa using h
    have hstep : G ∣ (evalAsc p r) ^ p - evalAsc p r' := by
      rw [evalAsc_pow_prime_eq_comp r, ← evalAsc_eq_of_listEqMod p _ _ hchain.1.2]
      exact hcomp
    have hstepPow : G ∣ ((evalAsc p r) ^ p) ^ (p ^ k) - (evalAsc p r') ^ (p ^ k) :=
      dvd_trans hstep (sub_dvd_pow_sub_pow _ _ (p ^ k))
    have hk' : k < (r' :: rest).length := by simpa using Nat.lt_of_succ_lt_succ hk
    have ih := dvd_sub_of_checkFrobChain hP (r' :: rest) hchain.2 k hk'
    have hsum : (evalAsc p r) ^ (p ^ (k + 1)) - evalAsc p (r :: r' :: rest)[k + 1] =
        (((evalAsc p r) ^ p) ^ (p ^ k) - (evalAsc p r') ^ (p ^ k)) +
        ((evalAsc p r') ^ (p ^ k) - evalAsc p ((r' :: rest)[k]'hk')) := by
      rw [pow_succ', pow_mul]
      simp only [List.getElem_cons_succ]
      ring
    simp only [List.getElem_cons_zero]
    rw [hsum]
    exact dvd_add hstepPow ih

/-- Check a Bézout identity `u * g + v * diff ≡ 1 (mod p)`. -/
def checkBezout (p : ℕ) (gList diff u v : List ℕ) : Bool :=
  listIsOne p (listAdd p (listMul p u gList) (listMul p v diff))

/-- Certify `IsCoprime (X ^ (p ^ m) - X) G` from `G ∣ X ^ (p ^ m) - evalAsc p rm` and a Bézout
pair `(u, v)` against `rm - X`. -/
lemma isCoprime_X_pow_sub_X_of_chain {p m : ℕ} (hp : 0 < p) {gList rm u v : List ℕ}
    (hdvd : evalAsc p gList ∣ X ^ (p ^ m) - evalAsc p rm)
    (hbez : checkBezout p gList (listSub p rm [0, 1]) u v = true) :
    IsCoprime (X ^ (p ^ m) - X) (evalAsc p gList) := by
  obtain ⟨q, hq⟩ := hdvd
  have h1 : evalAsc p u * evalAsc p gList + evalAsc p v * (evalAsc p rm - X) = 1 := by
    have h := evalAsc_eq_one_of_listIsOne p _ hbez
    rw [evalAsc_listAdd, evalAsc_listMul, evalAsc_listMul, evalAsc_listSub hp, evalAsc_X] at h
    exact h
  refine ⟨evalAsc p v, evalAsc p u - evalAsc p v * q, ?_⟩
  linear_combination h1 + evalAsc p v * hq

end PolyZModCert

/-! ## Section 2: General Gauss-lemma & two-factor degree restriction helpers -/

/-- Any monic rational divisor of `f.map (Int.castRingHom ℚ)` (for monic `f : ℤ[X]`) lifts to a
monic integer divisor of `f` of the same degree. -/
theorem exists_monic_int_dvd_of_monic_rat_dvd {f : ℤ[X]} (hf : f.Monic) {g : ℚ[X]}
    (hg : g.Monic) (hdvd : g ∣ f.map (Int.castRingHom ℚ)) :
    ∃ gZ : ℤ[X], gZ.Monic ∧ gZ ∣ f ∧ gZ.natDegree = g.natDegree := by
  have hdvd' : g ∣ f.map (algebraMap ℤ ℚ) := by simpa [Int.castRingHom] using hdvd
  obtain ⟨gZ, hgZ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R := ℤ) (K := ℚ) hf hdvd'
  rw [hg.leadingCoeff, map_one, mul_one] at hgZ
  have hgZ_mon : gZ.Monic := by
    have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    have hlc : (algebraMap ℤ ℚ) gZ.leadingCoeff = (algebraMap ℤ ℚ) 1 := by
      rw [← Polynomial.leadingCoeff_map_of_injective hinj, hgZ, hg.leadingCoeff, map_one]
    exact hinj hlc
  have hgZ_dvd : gZ ∣ f :=
    hf.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) hgZ_mon (hgZ.symm ▸ hdvd')
  have hgZ_deg : gZ.natDegree = g.natDegree := by
    rw [← hgZ, hgZ_mon.natDegree_map]
  exact ⟨gZ, hgZ_mon, hgZ_dvd, hgZ_deg⟩

/-- If `a, b ∈ F[X]` are irreducible over a field `F`, then any divisor `g ∣ a * b` has degree
in `{0, deg a, deg b, deg a + deg b}`. -/
theorem natDegree_mem_of_dvd_mul_of_irreducible {F : Type*} [Field F] {a b g : F[X]}
    (ha : Irreducible a) (hb : Irreducible b) (hg : g ∣ a * b) :
    g.natDegree = 0 ∨ g.natDegree = a.natDegree ∨ g.natDegree = b.natDegree ∨
      g.natDegree = a.natDegree + b.natDegree := by
  have hab0 : a * b ≠ 0 := mul_ne_zero ha.ne_zero hb.ne_zero
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero hab0 hg
  have haP : Prime a := ha.prime
  by_cases hag : a ∣ g
  · obtain ⟨k, rfl⟩ := hag
    have hk0 : k ≠ 0 := right_ne_zero_of_mul hg0
    have hkb : k ∣ b := (mul_dvd_mul_iff_left ha.ne_zero).mp hg
    rcases hb.dvd_iff.mp hkb with hku | hka
    · right; left
      rw [Polynomial.natDegree_mul ha.ne_zero hk0, Polynomial.natDegree_eq_zero_of_isUnit hku,
        add_zero]
    · right; right; right
      obtain ⟨u, hu⟩ := hka
      have hu_deg : (u : F[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hkd : k.natDegree = b.natDegree := by
        rw [← hu, Polynomial.natDegree_mul hb.ne_zero u.ne_zero, hu_deg, add_zero]
      rw [Polynomial.natDegree_mul ha.ne_zero hk0, hkd]
  · obtain ⟨w, hw⟩ := hg
    have haw : a ∣ w := (haP.dvd_or_dvd ⟨b, hw.symm⟩).resolve_left hag
    obtain ⟨w', rfl⟩ := haw
    have hgb : g ∣ b := ⟨w', mul_left_cancel₀ ha.ne_zero (by linear_combination hw)⟩
    rcases hb.dvd_iff.mp hgb with hgu | hga
    · left
      exact Polynomial.natDegree_eq_zero_of_isUnit hgu
    · right; right; left
      obtain ⟨u, hu⟩ := hga
      have hu_deg : (u : F[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      rw [← hu, Polynomial.natDegree_mul hb.ne_zero u.ne_zero, hu_deg, add_zero]

/-! ## Section 3: Rabin certificate witnesses and proofs for `h17`, `h73a`, `h73b` -/

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private instance : Fact (Nat.Prime 73) := ⟨by decide⟩

namespace RabinData

def h17List : List ℕ :=
  [10, 8, 14, 1, 13, 6, 0, 6, 7, 0, 13, 14, 4, 7, 11, 16, 2, 1, 0, 6, 12, 8, 14, 1]
def h17P1 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def h17Pows : List (List ℕ) := [
  [1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [12, 6, 6, 10, 4, 15, 16, 5, 7, 7, 3, 9, 16, 5, 3, 9, 11, 1, 0, 0, 16, 14, 16],
  [12, 14, 8, 16, 6, 13, 15, 9, 16, 1, 10, 0, 10, 6, 3, 13, 16, 3, 8, 5, 13, 5, 5],
  [12, 11, 14, 15, 3, 11, 3, 0, 16, 15, 11, 5, 15, 7, 13, 0, 7, 6, 16, 11, 16, 14, 15],
  [16, 14, 8, 11, 11, 1, 12, 2, 13, 16, 6, 10, 8, 5, 6, 7, 0, 8, 10, 15, 12, 3, 14],
  [0, 10, 3, 1, 6, 5, 14, 5, 0, 12, 1, 10, 16, 15, 15, 11, 15, 6, 12, 10, 9, 8, 2],
  [12, 5, 0, 8, 4, 15, 8, 14, 3, 7, 3, 9, 0, 7, 1, 0, 10, 15, 2, 12, 1, 1, 6],
  [3, 8, 14, 1, 11, 4, 14, 0, 15, 8, 1, 2, 8, 1, 5, 15, 12, 2, 3, 3, 0, 12, 10],
  [9, 15, 0, 15, 0, 1, 13, 2, 15, 12, 6, 4, 5, 16, 13, 2, 11, 12, 10, 9, 11, 4, 6],
  [4, 12, 3, 12, 14, 6, 2, 3, 7, 2, 16, 0, 7, 10, 11, 13, 8, 9, 1, 6, 14, 12, 11],
  [14, 4, 2, 6, 16, 16, 1, 3, 12, 11, 4, 16, 13, 8, 9, 5, 9, 11, 2, 6, 6, 0, 13],
  [13, 16, 10, 15, 4, 9, 5, 1, 8, 5, 2, 14, 13, 3, 10, 13, 12, 15, 2, 12, 11, 16, 2],
  [10, 6, 6, 2, 5, 7, 2, 2, 2, 9, 3, 2, 14, 5, 3, 7, 15, 14, 2, 7, 5, 6, 4],
  [7, 2, 16, 0, 3, 1, 12, 7, 5, 0, 5, 15, 4, 6, 16, 6, 11, 6, 9, 6, 2, 0, 2],
  [1, 4, 3, 8, 8, 0, 11, 11, 13, 11, 2, 0, 4, 12, 7, 3, 5, 7, 14, 12, 11, 12, 10],
  [4, 11, 14, 11, 10, 3, 1, 2, 12, 10, 4, 12, 1, 7, 13, 6, 0, 7, 16, 9, 16, 1, 2],
  [11, 0, 3, 14, 6, 6, 6, 13, 0, 14, 6, 13, 11, 13, 6, 0, 16, 7, 8, 14, 0, 2, 15],
  [6, 0, 11, 0, 8, 10, 16, 9, 10, 15, 15, 13, 1, 9, 15, 5, 5, 10, 7, 13, 11, 12, 15],
  [16, 15, 1, 12, 14, 7, 16, 9, 15, 13, 13, 9, 3, 16, 15, 10, 15, 3, 11, 7, 7, 6, 4],
  [12, 3, 11, 9, 4, 5, 12, 12, 14, 10, 2, 3, 8, 3, 0, 12, 0, 6, 2, 15, 16, 3, 11],
  [7, 5, 9, 1, 15, 8, 13, 6, 0, 6, 8, 16, 6, 3, 13, 6, 13, 11, 2, 4, 2, 7, 16],
  [12, 7, 11, 10, 15, 13, 4, 10, 11, 2, 14, 11, 2, 4, 2, 9, 4, 10, 6, 13, 16, 0, 9]
]
def h17PowQs : List (List ℕ) := [
  [9, 16, 8, 5, 0, 7, 8, 4, 1, 1, 3, 1],
  [9, 5, 3, 0, 0, 12, 16, 15, 13, 14, 13, 14, 9, 10, 6, 11, 16],
  [9, 7, 11, 13, 4, 1, 16, 16, 11, 10, 12, 3, 10, 3, 16, 3, 5],
  [12, 6, 15, 13, 4, 13, 6, 13, 8, 7, 10, 2, 3, 3, 5, 8, 15],
  [0, 16, 9, 6, 11, 15, 2, 0, 9, 15, 15, 2, 7, 0, 1, 11, 14],
  [9, 11, 16, 16, 6, 1, 12, 9, 15, 4, 16, 7, 16, 13, 1, 14, 2],
  [15, 11, 13, 10, 15, 0, 16, 12, 14, 8, 4, 1, 13, 5, 10, 2, 6],
  [11, 5, 1, 10, 3, 6, 15, 15, 14, 16, 3, 6, 13, 8, 12, 8, 10],
  [3, 10, 13, 3, 2, 3, 2, 4, 6, 5, 14, 7, 8, 1, 12, 5, 6],
  [2, 15, 2, 14, 16, 8, 4, 9, 0, 12, 16, 15, 4, 3, 10, 11, 11],
  [14, 11, 8, 11, 13, 11, 2, 0, 3, 15, 12, 14, 10, 3, 2, 5, 13],
  [16, 7, 2, 14, 15, 10, 0, 8, 12, 8, 2, 5, 5, 12, 10, 5, 2],
  [1, 16, 8, 0, 6, 12, 5, 15, 2, 8, 9, 3, 16, 15, 10, 1, 4],
  [5, 16, 2, 7, 15, 12, 3, 4, 6, 9, 15, 6, 3, 14, 4, 6, 2],
  [3, 5, 4, 2, 1, 1, 8, 14, 1, 4, 7, 13, 11, 16, 6, 8, 10],
  [4, 7, 14, 1, 2, 9, 6, 3, 7, 13, 13, 15, 0, 9, 4, 7, 2],
  [13, 10, 5, 13, 3, 3, 12, 10, 10, 14, 10, 3, 10, 14, 4, 13, 15],
  [12, 11, 10, 15, 12, 4, 10, 6, 6, 6, 11, 2, 10, 5, 11, 6, 15],
  [9, 1, 11, 5, 16, 11, 10, 8, 11, 8, 10, 4, 10, 4, 12, 1, 4],
  [1, 14, 12, 8, 10, 11, 14, 8, 14, 8, 13, 7, 8, 9, 2, 2, 11],
  [9, 4, 12, 5, 3, 3, 0, 6, 2, 3, 7, 9, 2, 16, 5, 4, 16]
]
def h17Chain : List (List ℕ) := [
  [0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [11, 0, 3, 14, 6, 6, 6, 13, 0, 14, 6, 13, 11, 13, 6, 0, 16, 7, 8, 14, 0, 2, 15],
  [8, 9, 16, 16, 10, 12, 15, 9, 8, 2, 12, 8, 13, 11, 1, 8, 13, 16, 15, 7, 16, 14, 9],
  [11, 15, 8, 6, 6, 16, 4, 13, 4, 6, 11, 5, 6, 3, 13, 9, 4, 13, 0, 15, 10, 8, 8],
  [5, 12, 7, 11, 14, 8, 3, 11, 6, 3, 9, 3, 11, 15, 8, 8, 7, 14, 10, 1, 10, 16, 3],
  [6, 5, 12, 13, 14, 0, 1, 16, 9, 8, 15, 14, 3, 1, 0, 15, 4, 10, 2, 6, 12, 7, 9],
  [5, 16, 9, 5, 2, 11, 11, 9, 4, 12, 12, 16, 7, 12, 0, 0, 4, 2, 2, 7, 7, 3, 13],
  [11, 9, 14, 0, 10, 6, 5, 14, 12, 16, 2, 11, 5, 7, 8, 6, 10, 12, 16, 2, 13, 16, 6],
  [8, 7, 0, 2, 0, 0, 5, 9, 8, 5, 13, 9, 2, 8, 4, 6, 8, 8, 2, 5, 11, 16, 10],
  [15, 11, 4, 2, 7, 11, 1, 1, 1, 15, 9, 14, 8, 9, 0, 6, 5, 11, 0, 10, 6, 9, 11],
  [1, 5, 15, 2, 5, 2, 10, 1, 4, 4, 10, 2, 16, 13, 12, 4, 15, 6, 16, 10, 15, 9, 15],
  [7, 16, 15, 9, 15, 8, 5, 13, 10, 12, 0, 2, 16, 16, 0, 2, 9, 0, 1, 0, 12, 4, 7],
  [12, 12, 15, 8, 7, 3, 11, 13, 5, 13, 6, 6, 4, 6, 10, 7, 5, 0, 14, 1, 8, 15, 7],
  [16, 3, 1, 1, 12, 16, 8, 13, 2, 11, 3, 1, 3, 0, 8, 2, 3, 1, 9, 11, 2, 12, 6],
  [16, 15, 4, 13, 8, 15, 10, 7, 9, 1, 3, 8, 3, 3, 13, 3, 8, 15, 10, 0, 9, 9, 5],
  [6, 5, 16, 13, 2, 5, 12, 10, 15, 6, 12, 1, 2, 12, 12, 0, 15, 13, 5, 4, 0, 13, 11],
  [10, 16, 5, 12, 7, 2, 6, 16, 9, 10, 3, 16, 1, 15, 12, 15, 1, 10, 15, 4, 10, 1, 5],
  [11, 8, 10, 7, 2, 13, 8, 3, 6, 9, 15, 7, 7, 10, 2, 11, 4, 15, 2, 12, 5, 10, 8],
  [3, 2, 9, 13, 10, 7, 11, 10, 13, 7, 10, 10, 10, 16, 0, 9, 11, 14, 0, 10, 2, 11, 13],
  [13, 5, 3, 13, 15, 14, 13, 12, 7, 16, 16, 3, 5, 0, 13, 6, 13, 16, 13, 14, 6, 8, 12],
  [16, 6, 4, 0, 4, 1, 13, 1, 1, 1, 15, 6, 2, 2, 4, 7, 3, 4, 8, 15, 15, 0, 7],
  [16, 9, 0, 10, 14, 14, 12, 10, 3, 16, 5, 15, 1, 15, 10, 12, 12, 16, 5, 5, 1, 4, 7],
  [0, 1]
]
def h17_u_1 : List ℕ := [12, 14, 2, 2, 13, 10, 10, 14, 16, 13, 7, 0, 13, 7, 2, 5, 9]
def h17_v_1 : List ℕ := [15, 11, 6, 4, 12, 15, 7, 6, 0, 2, 3, 2, 5, 13, 5, 8, 5, 14, 14, 4, 9, 5, 8]

def h73aList : List ℕ := [6, 1, 42, 53, 72, 59, 57, 24, 54, 9, 17, 4, 1]
def h73aP1 : List ℕ := [60, 36, 31, 71, 4, 42, 5, 36, 65, 29, 62, 62]
def h73a_x16 : List ℕ := [58, 21, 57, 57, 25, 26, 69, 1, 34, 17, 31, 69]
def h73a_qx16 : List ℕ := [39, 63, 72, 69, 1]
def h73a_x32 : List ℕ := [31, 57, 47, 63, 68, 4, 70, 18, 72, 13, 20, 32]
def h73a_qx32 : List ℕ := [8, 18, 38, 10, 26, 9, 7, 52, 49, 53, 16]
def h73a_x64 : List ℕ := [23, 53, 26, 61, 36, 54, 60, 64, 28, 11, 30, 13]
def h73a_qx64 : List ℕ := [59, 35, 20, 10, 8, 29, 30, 68, 52, 31, 2]
def h73a_x72 : List ℕ := [26, 49, 52, 14, 36, 19, 15, 36, 12, 38, 22, 63]
def h73a_qx72 : List ℕ := [20, 25, 54, 2, 43, 24, 51, 13]
def h73a_qx73 : List ℕ := [63]
def h73aPows : List (List ℕ) := [
  [1],
  [60, 36, 31, 71, 4, 42, 5, 36, 65, 29, 62, 62],
  [42, 33, 2, 57, 56, 31, 11, 26, 55, 2, 36, 51],
  [44, 53, 22, 4, 44, 31, 16, 32, 26, 66, 22],
  [10, 70, 34, 55, 31, 4, 67, 53, 48, 65, 49, 5],
  [7, 19, 64, 0, 60, 46, 62, 59, 3, 8, 14, 37],
  [18, 8, 26, 60, 33, 16, 37, 34, 21, 11, 14, 35],
  [22, 48, 1, 31, 71, 15, 18, 67, 64, 33, 60, 60],
  [56, 36, 19, 20, 38, 46, 68, 69, 38, 42, 11, 55],
  [20, 36, 55, 27, 44, 46, 19, 65, 27, 47, 8, 38],
  [50, 22, 35, 51, 35, 47, 49, 12, 55, 22, 7, 14],
  [9, 10, 37, 37, 69, 49, 12, 19, 14, 3, 12, 49]
]
def h73aPowQs : List (List ℕ) := [
  [9, 56, 9, 32, 59, 56, 71, 8, 0, 50, 48],
  [72, 38, 67, 68, 45, 9, 11, 69, 48, 46, 23],
  [49, 32, 22, 17, 19, 64, 71, 17, 0, 50],
  [38, 57, 51, 65, 70, 20, 23, 24, 8, 64, 18],
  [67, 37, 43, 62, 41, 17, 13, 55, 51, 45, 31],
  [6, 33, 37, 58, 68, 27, 15, 35, 69, 52, 53],
  [16, 68, 54, 0, 27, 19, 15, 62, 14, 6, 70],
  [70, 70, 2, 13, 42, 36, 51, 48, 68, 15, 52],
  [70, 51, 0, 51, 45, 30, 30, 60, 19, 71, 20],
  [24, 52, 10, 2, 58, 0, 28, 10, 70, 20, 65]
]
def h73aChain : List (List ℕ) := [
  [0, 1],
  [60, 36, 31, 71, 4, 42, 5, 36, 65, 29, 62, 62],
  [45, 61, 30, 58, 50, 71, 26, 53, 16, 61, 48, 26],
  [6, 64, 3, 10, 65, 30, 9, 53, 26, 50, 57, 49],
  [10, 38, 28, 21, 2, 11, 25, 37, 15, 27, 32, 31],
  [31, 7, 38, 66, 9, 49, 71, 30, 48, 19, 33, 18],
  [11, 65, 37, 24, 70, 61, 51, 4, 26, 49, 53, 8],
  [15, 35, 22, 8, 19, 24, 3, 22, 10, 62, 9, 10],
  [57, 63, 61, 59, 37, 7, 27, 9, 4, 35, 59, 24],
  [26, 70, 13, 33, 28, 6, 46, 66, 31, 36, 12, 15],
  [45, 67, 12, 56, 20, 57, 10, 2, 0, 44, 4, 19],
  [55, 4, 17, 32, 61, 7, 19, 53, 51, 26, 69, 30],
  [0, 1]
]
def h73a_u_6 : List ℕ := [39, 24, 66, 28, 68, 40, 34, 53, 53, 3, 65]
def h73a_v_6 : List ℕ := [12, 33, 65, 20, 42, 17, 8, 44, 64, 50, 70, 1]
def h73a_u_4 : List ℕ := [5, 59, 60, 20, 59, 52, 8, 56, 55, 61, 63]
def h73a_v_4 : List ℕ := [19, 69, 52, 56, 43, 63, 55, 26, 61, 29, 59, 38]

def h73bList : List ℕ := [66, 33, 63, 35, 46, 33, 18, 71, 59, 28, 62, 66, 1]
def h73bP1 : List ℕ := [17, 59, 50, 29, 43, 48, 1, 52, 12, 35, 2, 49]
def h73b_x16 : List ℕ := [47, 58, 69, 42, 25, 2, 43, 28, 40, 61, 21, 49]
def h73b_qx16 : List ℕ := [38, 31, 60, 7, 1]
def h73b_x32 : List ℕ := [56, 72, 30, 22, 9, 6, 71, 63, 65, 56, 65, 47]
def h73b_qx32 : List ℕ := [47, 37, 8, 59, 72, 13, 59, 31, 51, 31, 65]
def h73b_x64 : List ℕ := [53, 27, 13, 18, 57, 71, 17, 49, 33, 19, 42, 43]
def h73b_qx64 : List ℕ := [8, 68, 29, 62, 62, 40, 39, 23, 36, 38, 19]
def h73b_x72 : List ℕ := [14, 57, 41, 40, 3, 3, 68, 51, 30, 17, 32, 65]
def h73b_qx72 : List ℕ := [2, 28, 62, 49, 4, 46, 51, 43]
def h73b_qx73 : List ℕ := [65]
def h73bPows : List (List ℕ) := [
  [1],
  [17, 59, 50, 29, 43, 48, 1, 52, 12, 35, 2, 49],
  [19, 21, 71, 51, 19, 4, 9, 33, 51, 31, 49, 9],
  [70, 18, 7, 28, 59, 17, 50, 53, 13, 56, 45, 58],
  [61, 28, 56, 47, 63, 18, 40, 2, 18, 28, 48, 50],
  [63, 15, 26, 37, 22, 24, 4, 19, 25, 60, 31, 5],
  [42, 4, 53, 44, 15, 13, 3, 57, 8, 64, 44, 19],
  [55, 70, 63, 40, 49, 45, 14, 8, 58, 33, 16, 42],
  [40, 38, 20, 12, 30, 53, 61, 52, 18, 55, 8, 14],
  [65, 55, 59, 11, 40, 43, 6, 20, 22, 8, 7, 21],
  [0, 1, 41, 21, 32, 10, 22, 11, 56, 63, 39, 3],
  [72, 71, 11, 58, 60, 62, 28, 37, 47, 47, 1, 43]
]
def h73bPowQs : List (List ℕ) := [
  [24, 59, 4, 48, 7, 0, 71, 1, 19, 67, 65],
  [16, 65, 8, 6, 9, 44, 1, 59, 65, 31, 3],
  [16, 61, 42, 17, 6, 23, 67, 24, 6, 23, 68],
  [59, 11, 50, 55, 49, 56, 64, 30, 66, 38, 41],
  [72, 2, 15, 49, 18, 24, 51, 37, 37, 32, 26],
  [31, 1, 18, 72, 53, 7, 7, 66, 63, 24, 55],
  [39, 25, 45, 60, 40, 38, 48, 63, 34, 17, 14],
  [6, 3, 6, 36, 54, 22, 40, 14, 70, 39, 29],
  [9, 39, 13, 25, 6, 61, 35, 45, 22, 69, 7],
  [52, 13, 37, 10, 56, 29, 35, 8, 32, 26, 1]
]
def h73bChain : List (List ℕ) := [
  [0, 1],
  [17, 59, 50, 29, 43, 48, 1, 52, 12, 35, 2, 49],
  [71, 58, 43, 26, 11, 9, 25, 8, 62, 18, 9, 3],
  [68, 47, 57, 2, 61, 0, 10, 47, 47, 40, 53, 26],
  [57, 37, 24, 71, 16, 23, 29, 68, 31, 70, 64, 44],
  [42, 38, 25, 30, 6, 47, 13, 35, 50, 14, 34, 3],
  [69, 36, 56, 19, 17, 67, 43, 46, 31, 35, 55, 4],
  [47, 58, 3, 8, 2, 33, 64, 19, 57, 68, 8, 50],
  [72, 46, 12, 62, 20, 45, 46, 70, 61, 22, 24, 11],
  [65, 61, 68, 14, 20, 21, 40, 53, 11, 37, 46, 10],
  [61, 20, 9, 25, 37, 22, 48, 28, 17, 22, 15, 2],
  [22, 50, 18, 6, 59, 50, 46, 12, 59, 4, 55, 17],
  [0, 1]
]
def h73b_u_6 : List ℕ := [45, 2, 10, 34, 69, 37, 19, 67, 55, 32, 41]
def h73b_v_6 : List ℕ := [67, 5, 47, 25, 30, 70, 39, 13, 25, 32, 45, 8]
def h73b_u_4 : List ℕ := [19, 8, 48, 63, 48, 3, 32, 5, 6, 44, 11]
def h73b_v_4 : List ℕ := [19, 10, 62, 32, 19, 31, 11, 8, 11, 51, 26, 18]

end RabinData

open PolyZModCert RabinData

private lemma h17Z_monic : h17Z.Monic := by
  unfold h17Z
  monicity!

private lemma h73aZ_monic : h73aZ.Monic := by
  unfold h73aZ
  monicity!

private lemma h73bZ_monic : h73bZ.Monic := by
  unfold h73bZ
  monicity!

private lemma h17_eq_evalAsc :
    h17Z.map (Int.castRingHom (ZMod 17)) = evalAsc 17 h17List := by
  unfold h17Z h17List
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat, evalAsc_cons, evalAsc_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Polynomial.C_0, Polynomial.C_1, Polynomial.C_ofNat]
  ring

private lemma h73a_eq_evalAsc :
    h73aZ.map (Int.castRingHom (ZMod 73)) = evalAsc 73 h73aList := by
  unfold h73aZ h73aList
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat, evalAsc_cons, evalAsc_nil, Nat.cast_one, Nat.cast_ofNat,
    Polynomial.C_1, Polynomial.C_ofNat]
  ring

private lemma h73b_eq_evalAsc :
    h73bZ.map (Int.castRingHom (ZMod 73)) = evalAsc 73 h73bList := by
  unfold h73bZ h73bList
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat, evalAsc_cons, evalAsc_nil, Nat.cast_one, Nat.cast_ofNat,
    Polynomial.C_1, Polynomial.C_ofNat]
  ring

/-- Helper: certify `G ∣ X^73 - evalAsc 73 p1` from the 5-step addition chain `8 → 16 → 32 → 64 → 72 → 73`. -/
private lemma dvd_X_pow_73_sub {gList x16 q16 x32 q32 x64 q64 x72 q72 p1 q73 : List ℕ}
    (h16 : checkMulMod 73 gList (List.replicate 8 0 ++ [1]) (List.replicate 8 0 ++ [1]) q16 x16 = true)
    (h32 : checkMulMod 73 gList x16 x16 q32 x32 = true)
    (h64 : checkMulMod 73 gList x32 x32 q64 x64 = true)
    (h72 : checkMulMod 73 gList x64 (List.replicate 8 0 ++ [1]) q72 x72 = true)
    (h73 : checkMulMod 73 gList x72 [0, 1] q73 p1 = true) :
    evalAsc 73 gList ∣ X ^ 73 - evalAsc 73 p1 := by
  have hx8 : evalAsc 73 gList ∣ X ^ 8 - evalAsc 73 (List.replicate 8 0 ++ [1]) := by
    rw [evalAsc_replicate_zero_append_one, sub_self]; exact dvd_zero _
  have hx16 : evalAsc 73 gList ∣ X ^ 16 - evalAsc 73 x16 := by
    rw [show (X : (ZMod 73)[X]) ^ 16 = X ^ 8 * X ^ 8 by ring]
    exact dvd_mul_sub_of_checkMulMod hx8 hx8 h16
  have hx32 : evalAsc 73 gList ∣ X ^ 32 - evalAsc 73 x32 := by
    rw [show (X : (ZMod 73)[X]) ^ 32 = X ^ 16 * X ^ 16 by ring]
    exact dvd_mul_sub_of_checkMulMod hx16 hx16 h32
  have hx64 : evalAsc 73 gList ∣ X ^ 64 - evalAsc 73 x64 := by
    rw [show (X : (ZMod 73)[X]) ^ 64 = X ^ 32 * X ^ 32 by ring]
    exact dvd_mul_sub_of_checkMulMod hx32 hx32 h64
  have hx72 : evalAsc 73 gList ∣ X ^ 72 - evalAsc 73 x72 := by
    rw [show (X : (ZMod 73)[X]) ^ 72 = X ^ 64 * X ^ 8 by ring]
    exact dvd_mul_sub_of_checkMulMod hx64 hx8 h72
  have hx1 : evalAsc 73 gList ∣ X - evalAsc 73 [0, 1] := by
    rw [evalAsc_X, sub_self]; exact dvd_zero _
  rw [show (X : (ZMod 73)[X]) ^ 73 = X ^ 72 * X by ring]
  exact dvd_mul_sub_of_checkMulMod hx72 hx1 h73

/-- The degree-`23` factor of `f₂₃ mod 17` is irreducible in `(ZMod 17)[X]`. -/
theorem h17_irreducible : Irreducible (h17Z.map (Int.castRingHom (ZMod 17))) := by
  have hmon : (h17Z.map (Int.castRingHom (ZMod 17))).Monic := h17Z_monic.map _
  have hdeg : (h17Z.map (Int.castRingHom (ZMod 17))).natDegree = 23 := by
    rw [h17Z_monic.natDegree_map]; exact h17Z_natDegree
  rw [← rabinCriterion_iff_irreducible _ hmon]
  have hP1 : evalAsc 17 h17List ∣ X ^ 17 - evalAsc 17 h17P1 := by
    have hEq : h17P1 = List.replicate 17 0 ++ [1] := rfl
    rw [hEq, evalAsc_replicate_zero_append_one, sub_self]
    exact dvd_zero _
  have hP := dvd_sub_of_checkPowTable hP1 (ps := h17Pows) (qs := h17PowQs) rfl
  have hC := dvd_sub_of_checkFrobChain hP h17Chain rfl
  refine ⟨hmon, by omega, ?_, ?_⟩
  · rw [hdeg, Nat.card_zmod, h17_eq_evalAsc]
    have h23 := hC 23 (by decide)
    simpa [h17Chain, evalAsc_X] using h23
  · intro s hs
    rw [hdeg] at hs ⊢
    have hs23 : s = 23 := by
      have hp : s.Prime := Nat.prime_of_mem_primeFactors hs
      have hd : s ∣ 23 := Nat.dvd_of_mem_primeFactors hs
      exact ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp hd).resolve_left hp.ne_one
    subst hs23
    rw [Nat.card_zmod, Nat.div_self (by decide), h17_eq_evalAsc]
    have h1 := hC 1 (by decide)
    have h1' : evalAsc 17 h17List ∣ X ^ (17 ^ 1) - evalAsc 17 h17P1 := by
      simpa [h17Chain, h17P1, evalAsc_X] using h1
    exact isCoprime_X_pow_sub_X_of_chain (by decide) h1' (u := h17_u_1) (v := h17_v_1) rfl

/-- The first degree-`12` factor of `f₂₃ mod 73` is irreducible in `(ZMod 73)[X]`. -/
theorem h73a_irreducible : Irreducible (h73aZ.map (Int.castRingHom (ZMod 73))) := by
  have hmon : (h73aZ.map (Int.castRingHom (ZMod 73))).Monic := h73aZ_monic.map _
  have hdeg : (h73aZ.map (Int.castRingHom (ZMod 73))).natDegree = 12 := by
    rw [h73aZ_monic.natDegree_map]; exact h73Z_natDegree.1
  rw [← rabinCriterion_iff_irreducible _ hmon]
  have hP1 : evalAsc 73 h73aList ∣ X ^ 73 - evalAsc 73 h73aP1 :=
    dvd_X_pow_73_sub (x16 := h73a_x16) (q16 := h73a_qx16) (x32 := h73a_x32) (q32 := h73a_qx32)
      (x64 := h73a_x64) (q64 := h73a_qx64) (x72 := h73a_x72) (q72 := h73a_qx72)
      (q73 := h73a_qx73) rfl rfl rfl rfl rfl
  have hP := dvd_sub_of_checkPowTable hP1 (ps := h73aPows) (qs := h73aPowQs) rfl
  have hC := dvd_sub_of_checkFrobChain hP h73aChain rfl
  refine ⟨hmon, by omega, ?_, ?_⟩
  · rw [hdeg, Nat.card_zmod, h73a_eq_evalAsc]
    have h12 := hC 12 (by decide)
    simpa [h73aChain, evalAsc_X] using h12
  · intro s hs
    rw [hdeg] at hs ⊢
    have hs_cases : s = 2 ∨ s = 3 := by
      have hp : s.Prime := Nat.prime_of_mem_primeFactors hs
      have hd : s ∣ 12 := Nat.dvd_of_mem_primeFactors hs
      have hle : s ≤ 12 := Nat.le_of_dvd (by decide) hd
      interval_cases s <;>
        first | exact Or.inl rfl | exact Or.inr rfl
              | exact absurd hp (by decide) | exact absurd hd (by decide)
    rw [Nat.card_zmod, h73a_eq_evalAsc]
    rcases hs_cases with rfl | rfl
    · have h6 : evalAsc 73 h73aList ∣ X ^ (73 ^ 6) - evalAsc 73 (h73aChain[6]'(by decide)) := by
        simpa [h73aChain, evalAsc_X] using hC 6 (by decide)
      exact isCoprime_X_pow_sub_X_of_chain (by decide) h6 (u := h73a_u_6) (v := h73a_v_6) rfl
    · have h4 : evalAsc 73 h73aList ∣ X ^ (73 ^ 4) - evalAsc 73 (h73aChain[4]'(by decide)) := by
        simpa [h73aChain, evalAsc_X] using hC 4 (by decide)
      exact isCoprime_X_pow_sub_X_of_chain (by decide) h4 (u := h73a_u_4) (v := h73a_v_4) rfl

/-- The second degree-`12` factor of `f₂₃ mod 73` is irreducible in `(ZMod 73)[X]`. -/
theorem h73b_irreducible : Irreducible (h73bZ.map (Int.castRingHom (ZMod 73))) := by
  have hmon : (h73bZ.map (Int.castRingHom (ZMod 73))).Monic := h73bZ_monic.map _
  have hdeg : (h73bZ.map (Int.castRingHom (ZMod 73))).natDegree = 12 := by
    rw [h73bZ_monic.natDegree_map]; exact h73Z_natDegree.2
  rw [← rabinCriterion_iff_irreducible _ hmon]
  have hP1 : evalAsc 73 h73bList ∣ X ^ 73 - evalAsc 73 h73bP1 :=
    dvd_X_pow_73_sub (x16 := h73b_x16) (q16 := h73b_qx16) (x32 := h73b_x32) (q32 := h73b_qx32)
      (x64 := h73b_x64) (q64 := h73b_qx64) (x72 := h73b_x72) (q72 := h73b_qx72)
      (q73 := h73b_qx73) rfl rfl rfl rfl rfl
  have hP := dvd_sub_of_checkPowTable hP1 (ps := h73bPows) (qs := h73bPowQs) rfl
  have hC := dvd_sub_of_checkFrobChain hP h73bChain rfl
  refine ⟨hmon, by omega, ?_, ?_⟩
  · rw [hdeg, Nat.card_zmod, h73b_eq_evalAsc]
    have h12 := hC 12 (by decide)
    simpa [h73bChain, evalAsc_X] using h12
  · intro s hs
    rw [hdeg] at hs ⊢
    have hs_cases : s = 2 ∨ s = 3 := by
      have hp : s.Prime := Nat.prime_of_mem_primeFactors hs
      have hd : s ∣ 12 := Nat.dvd_of_mem_primeFactors hs
      have hle : s ≤ 12 := Nat.le_of_dvd (by decide) hd
      interval_cases s <;>
        first | exact Or.inl rfl | exact Or.inr rfl
              | exact absurd hp (by decide) | exact absurd hd (by decide)
    rw [Nat.card_zmod, h73b_eq_evalAsc]
    rcases hs_cases with rfl | rfl
    · have h6 : evalAsc 73 h73bList ∣ X ^ (73 ^ 6) - evalAsc 73 (h73bChain[6]'(by decide)) := by
        simpa [h73bChain, evalAsc_X] using hC 6 (by decide)
      exact isCoprime_X_pow_sub_X_of_chain (by decide) h6 (u := h73b_u_6) (v := h73b_v_6) rfl
    · have h4 : evalAsc 73 h73bList ∣ X ^ (73 ^ 4) - evalAsc 73 (h73bChain[4]'(by decide)) := by
        simpa [h73bChain, evalAsc_X] using hC 4 (by decide)
      exact isCoprime_X_pow_sub_X_of_chain (by decide) h4 (u := h73b_u_4) (v := h73b_v_4) rfl

/-! ## Section 4: Mod-`17` and mod-`73` factorizations and irreducibility of `f₂₃` over `ℚ` -/

theorem f23_mod17_eq_mul :
    f23.map (Int.castRingHom (ZMod 17)) = X * h17Z.map (Int.castRingHom (ZMod 17)) := by
  rw [f23_mod17, ← fr17Z_map, f23p17_int_fac, w17Z_eq_zero, mul_zero, add_zero,
    Polynomial.map_mul, Polynomial.map_X]

theorem f23_mod73_eq_mul :
    f23.map (Int.castRingHom (ZMod 73)) =
      h73aZ.map (Int.castRingHom (ZMod 73)) * h73bZ.map (Int.castRingHom (ZMod 73)) := by
  rw [f23_mod73, ← fr73Z_map, f23p73_int_fac, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_mul]
  have h73 : ((73 : ℤ[X]).map (Int.castRingHom (ZMod 73))) = 0 := by
    rw [Polynomial.map_ofNat]
    change (C ((73 : ℕ) : ZMod 73)) = 0
    rw [ZMod.natCast_self, map_zero]
  rw [h73, zero_mul, add_zero]

/-- **Target `T1a`: `f₂₃` is irreducible over `ℚ`.** -/
theorem f23Q_irreducible : Irreducible f23Q := by
  refine irreducible_of_two_subset_sum_sets f23Q_monic f23Q_natDegree (by decide)
    (S := (({0, 1, 23, 24} : Finset ℕ) : Set ℕ))
    (T := (({0, 12, 24} : Finset ℕ) : Set ℕ)) ?_ ?_ ?_
  · intro m hmS hmT
    have hmle : m ≤ 24 := by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmT
      omega
    exact subset_sum_intersection m hmle ⟨hmS, hmT⟩
  · intro g hg hdvd
    obtain ⟨gZ, hgZ_mon, hgZ_dvd, hgZ_deg⟩ :=
      exists_monic_int_dvd_of_monic_rat_dvd f23_monic hg hdvd
    have hgp_dvd : gZ.map (Int.castRingHom (ZMod 17)) ∣
        X * h17Z.map (Int.castRingHom (ZMod 17)) := by
      rw [← f23_mod17_eq_mul]
      exact Polynomial.map_dvd _ hgZ_dvd
    have hdeg_g : (gZ.map (Int.castRingHom (ZMod 17))).natDegree = g.natDegree := by
      rw [hgZ_mon.natDegree_map, hgZ_deg]
    have hdeg_h17 : (h17Z.map (Int.castRingHom (ZMod 17))).natDegree = 23 := by
      rw [h17Z_monic.natDegree_map]; exact h17Z_natDegree
    have hcases := natDegree_mem_of_dvd_mul_of_irreducible
      (Polynomial.irreducible_X (R := ZMod 17)) h17_irreducible hgp_dvd
    rw [hdeg_g, Polynomial.natDegree_X, hdeg_h17] at hcases
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro g hg hdvd
    obtain ⟨gZ, hgZ_mon, hgZ_dvd, hgZ_deg⟩ :=
      exists_monic_int_dvd_of_monic_rat_dvd f23_monic hg hdvd
    have hgp_dvd : gZ.map (Int.castRingHom (ZMod 73)) ∣
        h73aZ.map (Int.castRingHom (ZMod 73)) * h73bZ.map (Int.castRingHom (ZMod 73)) := by
      rw [← f23_mod73_eq_mul]
      exact Polynomial.map_dvd _ hgZ_dvd
    have hdeg_g : (gZ.map (Int.castRingHom (ZMod 73))).natDegree = g.natDegree := by
      rw [hgZ_mon.natDegree_map, hgZ_deg]
    have hdeg_a : (h73aZ.map (Int.castRingHom (ZMod 73))).natDegree = 12 := by
      rw [h73aZ_monic.natDegree_map]; exact h73Z_natDegree.1
    have hdeg_b : (h73bZ.map (Int.castRingHom (ZMod 73))).natDegree = 12 := by
      rw [h73bZ_monic.natDegree_map]; exact h73Z_natDegree.2
    have hcases := natDegree_mem_of_dvd_mul_of_irreducible
      h73a_irreducible h73b_irreducible hgp_dvd
    rw [hdeg_g, hdeg_a, hdeg_b] at hcases
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    omega

end Sl2F23Galois
