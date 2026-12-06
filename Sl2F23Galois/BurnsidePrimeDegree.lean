import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Frobenius

/-!
# Burnside's Prime-Degree Theorem (elementary, classification-free)

This module proves **Burnside's 1901 Prime-Degree Theorem** without character theory and without
CFSG: a transitive permutation group `H ≤ S_p` of prime degree `p` that is not 2-transitive is
contained in the 1-dimensional affine group `AGL₁(𝔽_p)` (equivalently, its Sylow `p`-subgroup is
normal), and hence `|H| ∣ p (p - 1)` (and `|H| ∣ p (p - 1) / 2` when `H ≤ A_p` and `p` is odd).

## Proof structure (Schur–Wielandt–Carlitz)

1. **Schur ring closure (`conv_isH0Inv`)**: if `H ≤ Perm (ZMod p)` contains all translations
   `x ↦ x + a`, then the `ℤ`-module of functions `ZMod p → ℤ` constant on `H₀ = stab_H(0)` orbits
   is closed under convolution `(f * g)(x) = ∑ y, f y * g (x - y)`.
2. **Schur's multiplier lemma (`isH0InvSet_mul_unit`)**: via the Frobenius endomorphism
   `f^q ≡ f^{(q)} (mod q)` in `(ZMod q)[ZMod p]` for primes `q < p` and strong induction using
   `Nat.minFac`, every nonzero scalar multiple `u • S` of an `H₀`-invariant subset `S ⊆ ZMod p`
   is again `H₀`-invariant.
3. **Uniform slope subgroup (`pow_sub_eq_pow_sub`)**: if `H` is not 2-transitive, the `H₀`-orbit
   `Δ₁` of a nonzero point is a coset of a proper subgroup `M < (ZMod p)ˣ` of order `d ∣ p - 1`,
   `1 ≤ d < p - 1`, forcing `(g y - g x)^d = (y - x)^d` for all `g ∈ H` and `x, y : ZMod p`.
4. **Carlitz's lemma (`exists_affine_of_pow_sub_eq`)**: expanding `(g x - g a)^d = (x - a)^d`
   and using `Matrix.rank_transpose` on the `(d + 1) × p` Vandermonde matrix shows that
   `x ↦ (g x)^k` lies in `span {1, x, ..., x^d}` for every `k ≤ d`. If `2 ≤ deg(g) ≤ d`, choosing
   `q = d / deg(g) + 1 ≤ d` produces a nonzero polynomial `P^q - Q` of degree `q * deg(g) < p`
   vanishing on all of `ZMod p`, contradiction. Thus `deg(g) = 1`, i.e. `g x = a * x + b`.

## Main statements

* `Sl2F23Galois.burnside_prime_degree_affine`
* `Sl2F23Galois.burnside_prime_degree_card_dvd`
* `Sl2F23Galois.burnside_prime_degree_card_dvd_of_le_alternating`

## References

* W. Burnside, *On some properties of groups of odd order*, Proc. London Math. Soc. 33 (1901).
* H. Wielandt, *Finite Permutation Groups* (1964), Theorem 25.4.
* L. Carlitz, *A theorem on permutations in a finite field*, Proc. AMS 11 (1960), 456–459.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Sl2F23Galois

open Polynomial BigOperators
open scoped Matrix

section SchurRing

variable {p : ℕ} [Fact p.Prime]

/-- A function `ZMod p → ℤ` is invariant under the point stabilizer `H₀ = stab_H(0)`. -/
private def IsH0Inv (H : Subgroup (Equiv.Perm (ZMod p))) (f : ZMod p → ℤ) : Prop :=
  ∀ h ∈ H, h 0 = 0 → ∀ x : ZMod p, f (h x) = f x

/-- A predicate/set on `ZMod p` is invariant under `H₀ = stab_H(0)`. -/
private def IsH0InvSet (H : Subgroup (Equiv.Perm (ZMod p))) (S : Set (ZMod p)) : Prop :=
  ∀ h ∈ H, h 0 = 0 → ∀ x : ZMod p, h x ∈ S ↔ x ∈ S

/-- Convolution on `ZMod p → ℤ`. -/
private def conv (f g : ZMod p → ℤ) : ZMod p → ℤ :=
  fun x => ∑ y : ZMod p, f y * g (x - y)

/-- Iterated convolution power on `ZMod p → ℤ`. -/
private def convPow (f : ZMod p → ℤ) : ℕ → (ZMod p → ℤ)
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => conv (convPow f n) f

/-- **Step 1 (Schur ring closure):** If `H` contains all translations on `ZMod p`, then the
convolution of two `H₀`-invariant functions is `H₀`-invariant. -/
private lemma conv_isH0Inv {H : Subgroup (Equiv.Perm (ZMod p))}
    (htrans : ∀ a : ZMod p, Equiv.addRight a ∈ H)
    {f g : ZMod p → ℤ} (hf : IsH0Inv H f) (hg : IsH0Inv H g) :
    IsH0Inv H (conv f g) := by
  classical
  let H0 := { h : H // h.1 0 = 0 }
  -- Bijection `ZMod p × H0 ≃ H` given by `(y, h₀) ↦ τ_y * h₀`.
  let τ : ZMod p → H := fun a => ⟨Equiv.addRight a, htrans a⟩
  have hτ_apply : ∀ a x : ZMod p, (τ a).1 x = x + a := fun _ _ => rfl
  let e : ZMod p × H0 ≃ H :=
    { toFun := fun ⟨y, h₀⟩ => τ y * h₀.1
      invFun := fun u => (u.1 0, ⟨τ (-(u.1 0)) * u, by
        change (Equiv.addRight (-(u.1 0))) (u.1 0) = 0
        simp⟩)
      left_inv := fun ⟨y, h₀⟩ => by
        have h0 : (τ y * h₀.1).1 0 = y := by
          change (Equiv.addRight y) (h₀.1.1 0) = y
          rw [h₀.2]; simp
        refine Prod.ext h0 (Subtype.ext (Subtype.ext ?_))
        ext x
        change (Equiv.addRight (-(τ y * h₀.1).1 0)) ((Equiv.addRight y) (h₀.1.1 x)) = h₀.1.1 x
        rw [h0]
        simp [Equiv.addRight]
      right_inv := fun u => by
        apply Subtype.ext
        ext x
        change (Equiv.addRight (u.1 0)) ((Equiv.addRight (-(u.1 0))) (u.1 x)) = u.1 x
        simp [Equiv.addRight] }
  -- Group-level convolution `Φ k = ∑ u : H, f (u 0) * g ((u⁻¹ * k) 0)`.
  let Φ : H → ℤ := fun k => ∑ u : H, f (u.1 0) * g ((u⁻¹ * k).1 0)
  have hΦ_eq : ∀ k : H, Φ k = (Fintype.card H0 : ℤ) * conv f g (k.1 0) := by
    intro k
    have hsum : Φ k = ∑ p : ZMod p × H0, f ((e p).1 0) * g (((e p)⁻¹ * k).1 0) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    rw [hsum, Fintype.sum_prod_type]
    have hterm : ∀ y : ZMod p, ∀ h₀ : H0,
        f ((e (y, h₀)).1 0) * g (((e (y, h₀))⁻¹ * k).1 0) = f y * g (k.1 0 - y) := by
      intro y h₀
      have h1 : (e (y, h₀)).1 0 = y := by
        change (Equiv.addRight y) (h₀.1.1 0) = y
        rw [h₀.2]; simp
      have h2 : ((e (y, h₀))⁻¹ * k).1 0 = h₀.1⁻¹.1 (k.1 0 - y) := by
        have hτinv : (τ y)⁻¹.1 = Equiv.addRight (-y) := by
          ext z
          apply (Equiv.addRight y).injective
          change (Equiv.addRight y) ((Equiv.addRight y).symm z) = (z + -y) + y
          rw [Equiv.apply_symm_apply]
          abel
        change (h₀.1⁻¹.1 ((τ y)⁻¹.1 (k.1 0))) = h₀.1⁻¹.1 (k.1 0 - y)
        rw [hτinv]
        simp [sub_eq_add_neg]
      have hinv0 : h₀.1⁻¹.1 0 = 0 := by
        have := congrArg h₀.1⁻¹.1 h₀.2
        simpa using this.symm
      rw [h1, h2, hg h₀.1⁻¹.1 h₀.1⁻¹.2 hinv0 (k.1 0 - y)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    rfl
  have hΦ_inv : ∀ (h : H), h.1 0 = 0 → ∀ k : H, Φ (h * k) = Φ k := by
    intro h hh0 k
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun u => ?_).symm
    change f (u.1 0) * g ((u⁻¹ * k).1 0) = f ((h * u).1 0) * g (((h * u)⁻¹ * (h * k)).1 0)
    have h1 : (h * u).1 0 = h.1 (u.1 0) := rfl
    have h2 : (h * u)⁻¹ * (h * k) = u⁻¹ * k := by group
    rw [h1, h2, hf h.1 h.2 hh0 (u.1 0)]
  intro h hh hh0 x
  let hH : H := ⟨h, hh⟩
  have hcard_pos : (0 : ℤ) < (Fintype.card H0 : ℤ) := by
    have : Nonempty H0 := ⟨⟨1, rfl⟩⟩
    exact_mod_cast Fintype.card_pos (α := H0)
  have heq := hΦ_inv hH hh0 (τ x)
  rw [hΦ_eq, hΦ_eq] at heq
  have hx1 : (hH * τ x).1 0 = h x := by
    change h ((Equiv.addRight x) 0) = h x
    simp
  have hx2 : (τ x).1 0 = x := by
    change (Equiv.addRight x) 0 = x
    simp
  rw [hx1, hx2] at heq
  exact mul_left_cancel₀ (ne_of_gt hcard_pos) heq

private lemma convPow_isH0Inv {H : Subgroup (Equiv.Perm (ZMod p))}
    (htrans : ∀ a : ZMod p, Equiv.addRight a ∈ H)
    {f : ZMod p → ℤ} (hf : IsH0Inv H f) (n : ℕ) :
    IsH0Inv H (convPow f n) := by
  induction n with
  | zero =>
    intro h _ hh0 x
    simp only [convPow]
    by_cases hx : x = 0
    · subst hx; simp [hh0]
    · have hne : h x ≠ 0 := fun h0 => hx (h.injective (h0.trans hh0.symm))
      simp [hx, hne]
  | succ n ih =>
    exact conv_isH0Inv htrans ih hf

/-- Convert `f : ZMod p → ℤ` to an element of `AddMonoidAlgebra (ZMod q) (ZMod p)`. -/
private noncomputable def toAMA (q : ℕ) (f : ZMod p → ℤ) :
    AddMonoidAlgebra (ZMod q) (ZMod p) :=
  ∑ x : ZMod p, AddMonoidAlgebra.single x (f x : ZMod q)

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

private lemma toAMA_apply (q : ℕ) (f : ZMod p → ℤ) (x : ZMod p) :
    (toAMA q f).coeff x = (f x : ZMod q) := by
  classical
  rw [toAMA, AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp

private lemma toAMA_conv (q : ℕ) (f g : ZMod p → ℤ) :
    toAMA q (conv f g) = toAMA q f * toAMA q g := by
  classical
  ext x
  rw [toAMA_apply, conv, Int.cast_sum]
  simp only [toAMA, Int.cast_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  rw [AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hbij : ∀ z : ZMod p, (y + z = x) ↔ (x - y = z) := fun z =>
    ⟨fun h => (eq_sub_of_add_eq' h).symm, fun h => by rw [← h, add_sub_cancel]⟩
  simp_rw [hbij]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

private lemma toAMA_convPow (q : ℕ) (f : ZMod p → ℤ) (n : ℕ) :
    toAMA q (convPow f n) = (toAMA q f) ^ n := by
  induction n with
  | zero =>
    ext x
    change (toAMA q (convPow f 0)).coeff x = ((1 : AddMonoidAlgebra (ZMod q) (ZMod p))).coeff x
    rw [toAMA_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [convPow]
    by_cases hx : x = 0 <;> simp [hx, eq_comm]
  | succ n ih =>
    rw [convPow, toAMA_conv, ih, pow_succ]

/-- In `AddMonoidAlgebra (ZMod q) (ZMod p)` for prime `q`, raising a sum to the `q`-th power
distributes over the sum (Frobenius endomorphism). -/
private lemma toAMA_pow_prime (q : ℕ) [Fact q.Prime] (f : ZMod p → ℤ) :
    (toAMA q f) ^ q = ∑ x : ZMod p, AddMonoidAlgebra.single (q • x) (f x : ZMod q) := by
  have hnat_single : ∀ n : ℕ,
      (n : AddMonoidAlgebra (ZMod q) (ZMod p)) =
        AddMonoidAlgebra.single (0 : ZMod p) (n : ZMod q) := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Nat.cast_succ, ihm, Nat.cast_succ, AddMonoidAlgebra.single_add]
      rfl
  have : CharP (AddMonoidAlgebra (ZMod q) (ZMod p)) q := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro h
      have h0 : ((n : AddMonoidAlgebra (ZMod q) (ZMod p)).coeff 0) = 0 := by rw [h]; rfl
      rw [hnat_single n, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h0
      simp only [↓reduceIte] at h0
      exact (ZMod.natCast_eq_zero_iff n q).mp h0
    · intro h
      rw [hnat_single n, (ZMod.natCast_eq_zero_iff n q).mpr h, AddMonoidAlgebra.single_zero]
  have _ : ExpChar (AddMonoidAlgebra (ZMod q) (ZMod p)) q :=
    ExpChar.prime (Fact.out : q.Prime)
  have hfrob := map_sum (frobenius (AddMonoidAlgebra (ZMod q) (ZMod p)) q)
    (fun x : ZMod p => AddMonoidAlgebra.single x (f x : ZMod q)) Finset.univ
  simp only [frobenius_def] at hfrob
  rw [toAMA, hfrob]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddMonoidAlgebra.single_pow, ZMod.pow_card]

/-- **Step 2a (Schur's prime multiplier lemma):** For a prime `q < p` and an `H₀`-invariant
subset `S ⊆ ZMod p`, the dilated set `(q : ZMod p) • S` is `H₀`-invariant. -/
private lemma isH0InvSet_mul_prime {H : Subgroup (Equiv.Perm (ZMod p))}
    (htrans : ∀ a : ZMod p, Equiv.addRight a ∈ H)
    {S : Set (ZMod p)} (hS : IsH0InvSet H S) {q : ℕ} (hq : q.Prime) (hqp : q < p) :
    IsH0InvSet H { z : ZMod p | ∃ x ∈ S, (q : ZMod p) * x = z } := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let ind : ZMod p → ℤ := fun x => if x ∈ S then 1 else 0
  have hind : IsH0Inv H ind := by
    intro h hh hh0 x
    simp only [ind, hS h hh hh0 x]
  have hpow : IsH0Inv H (convPow ind q) := convPow_isH0Inv htrans hind q
  have hqne : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.pos hqp
  let qU : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hqne
  have heval : ∀ z : ZMod p,
      ((convPow ind q z : ℤ) : ZMod q) =
        if (qU⁻¹ : ZMod p) * z ∈ S then (1 : ZMod q) else 0 := by
    intro z
    rw [← toAMA_apply q (convPow ind q) z, toAMA_convPow, toAMA_pow_prime]
    rw [AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, nsmul_eq_mul]
    have huniq : ∀ x : ZMod p, (q : ZMod p) * x = z ↔ x = (qU⁻¹ : ZMod p) * z := fun x => by
      constructor
      · intro h
        have h1 := congrArg (fun t => (qU⁻¹ : ZMod p) * t) h
        have hinv : (qU⁻¹ : ZMod p) * (q : ZMod p) = 1 := Units.inv_mul qU
        rw [← mul_assoc, hinv, one_mul] at h1
        exact h1
      · intro h
        have hmul : (q : ZMod p) * (qU⁻¹ : ZMod p) = 1 := Units.mul_inv qU
        rw [h, ← mul_assoc, hmul, one_mul]
    simp_rw [huniq]
    rw [Finset.sum_ite_eq' Finset.univ ((qU⁻¹ : ZMod p) * z) (fun x => (ind x : ZMod q))]
    rw [ite_eq_left (Finset.mem_univ _)]
    dsimp only [ind]
    split_ifs <;> simp
  have hmem_iff : ∀ z : ZMod p,
      (∃ x ∈ S, (q : ZMod p) * x = z) ↔ (qU⁻¹ : ZMod p) * z ∈ S := fun z => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hinv : (qU⁻¹ : ZMod p) * (q : ZMod p) = 1 := Units.inv_mul qU
      rwa [← mul_assoc, hinv, one_mul]
    · intro hz
      refine ⟨(qU⁻¹ : ZMod p) * z, hz, ?_⟩
      have hmul : (q : ZMod p) * (qU⁻¹ : ZMod p) = 1 := Units.mul_inv qU
      rw [← mul_assoc, hmul, one_mul]
  intro h hh hh0 z
  simp only [Set.mem_ofPred_eq, hmem_iff]
  have hcast : ((convPow ind q (h z) : ℤ) : ZMod q) = ((convPow ind q z : ℤ) : ZMod q) :=
    congrArg (fun t : ℤ => (t : ZMod q)) (hpow h hh hh0 z)
  rw [heval, heval] at hcast
  by_cases h1 : (qU⁻¹ : ZMod p) * h z ∈ S <;> by_cases h2 : (qU⁻¹ : ZMod p) * z ∈ S
  · exact iff_of_true h1 h2
  · rw [ite_eq_left h1, ite_eq_right h2] at hcast
    exact absurd hcast one_ne_zero
  · rw [ite_eq_right h1, ite_eq_left h2] at hcast
    exact absurd hcast.symm one_ne_zero
  · exact iff_of_false h1 h2

/-- **Step 2b (Schur's multiplier lemma for all units):** For every `u : (ZMod p)ˣ` and every
`H₀`-invariant subset `S ⊆ ZMod p`, `u • S` is `H₀`-invariant. -/
private lemma isH0InvSet_mul_unit {H : Subgroup (Equiv.Perm (ZMod p))}
    (htrans : ∀ a : ZMod p, Equiv.addRight a ∈ H)
    {S : Set (ZMod p)} (hS : IsH0InvSet H S) (u : (ZMod p)ˣ) :
    IsH0InvSet H { z : ZMod p | ∃ x ∈ S, (u : ZMod p) * x = z } := by
  -- Strong induction on `n = (u : ZMod p).val`, with `1 ≤ n < p`.
  have hnat : ∀ n : ℕ, 1 ≤ n → n < p →
      IsH0InvSet H { z : ZMod p | ∃ x ∈ S, (n : ZMod p) * x = z } := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn1 hnp
      by_cases h1 : n = 1
      · subst h1
        have hset : { z : ZMod p | ∃ x ∈ S, ((1 : ℕ) : ZMod p) * x = z } = S := by
          ext z; simp
        rwa [hset]
      · have hgt : 1 < n := by omega
        set q := n.minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hqdvd : q ∣ n := Nat.minFac_dvd n
        have hqle : q ≤ n := Nat.le_of_dvd (by omega) hqdvd
        have hqp : q < p := lt_of_le_of_lt hqle hnp
        set m := n / q
        have hqm : q * m = n := Nat.mul_div_cancel' hqdvd
        have hm_pos : 1 ≤ m := by
          have : 0 < m := Nat.div_pos hqle hq.pos
          omega
        have hm_lt : m < n := Nat.div_lt_self (by omega) hq.one_lt
        have hSm : IsH0InvSet H { z : ZMod p | ∃ x ∈ S, (m : ZMod p) * x = z } :=
          ih m hm_lt hm_pos (lt_trans hm_lt hnp)
        have hSqm := isH0InvSet_mul_prime htrans hSm hq hqp
        have hset : { z : ZMod p | ∃ y ∈ { w : ZMod p | ∃ x ∈ S, (m : ZMod p) * x = w },
              (q : ZMod p) * y = z } =
            { z : ZMod p | ∃ x ∈ S, (n : ZMod p) * x = z } := by
          ext z
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, by rw [← hqm, Nat.cast_mul, mul_assoc]⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨(m : ZMod p) * x, ⟨x, hx, rfl⟩, by rw [← hqm, Nat.cast_mul, mul_assoc]⟩
        rwa [hset] at hSqm
  have hval_ne : (u : ZMod p).val ≠ 0 := by
    intro h0
    have : (u : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero]
    exact u.ne_zero this
  have hval_lt : (u : ZMod p).val < p := ZMod.val_lt _
  have hres := hnat (u : ZMod p).val (by omega) hval_lt
  simpa only [ZMod.natCast_zmod_val] using hres

/-- **Step 3:** If `H` contains all translations on `ZMod p` and is not 2-transitive, there is a
proper divisor `d ∣ p - 1` (`1 ≤ d < p - 1`) such that `(g y - g x) ^ d = (y - x) ^ d` for all
`g ∈ H` and `x, y : ZMod p`. -/
private lemma pow_sub_eq_pow_sub {H : Subgroup (Equiv.Perm (ZMod p))}
    (htrans : ∀ a : ZMod p, Equiv.addRight a ∈ H)
    (hnot2 : ¬ ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 → ∃ h ∈ H, h 0 = 0 ∧ h x = y) :
    ∃ d : ℕ, 1 ≤ d ∧ d < p - 1 ∧ d ∣ p - 1 ∧
      ∀ g ∈ H, ∀ x y : ZMod p, (g y - g x) ^ d = (y - x) ^ d := by
  classical
  push Not at hnot2
  obtain ⟨x₀, y₀, hx₀, hy₀, hno⟩ := hnot2
  let Δ₁ : Set (ZMod p) := { z : ZMod p | ∃ h ∈ H, h 0 = 0 ∧ h x₀ = z }
  have hx₀_mem : x₀ ∈ Δ₁ := ⟨1, H.one_mem, rfl, rfl⟩
  have h0_not : (0 : ZMod p) ∉ Δ₁ := by
    rintro ⟨h, _, hh0, hhx⟩
    exact hx₀ (h.injective (hhx.trans hh0.symm))
  have hy₀_not : y₀ ∉ Δ₁ := fun ⟨h, hh, hh0, hhx⟩ => hno h hh hh0 hhx
  have hΔ₁_inv : IsH0InvSet H Δ₁ := by
    intro h hh hh0 z
    constructor
    · rintro ⟨k, hk, hk0, hkx⟩
      refine ⟨h⁻¹ * k, H.mul_mem (H.inv_mem hh) hk, ?_, ?_⟩
      · change h⁻¹ (k 0) = 0
        rw [hk0]
        exact h.injective (by simp [hh0])
      · change h⁻¹ (k x₀) = z
        rw [hkx]
        exact h.symm_apply_apply z
    · rintro ⟨k, hk, hk0, hkx⟩
      exact ⟨h * k, H.mul_mem hh hk, by change h (k 0) = 0; rw [hk0, hh0],
        by change h (k x₀) = h z; rw [hkx]⟩
  -- Stabilizer `M ≤ (ZMod p)ˣ` of `Δ₁` under multiplication.
  let M : Subgroup (ZMod p)ˣ :=
    { carrier := { m : (ZMod p)ˣ | ∀ z : ZMod p, (m : ZMod p) * z ∈ Δ₁ ↔ z ∈ Δ₁ }
      mul_mem' := fun {a b} ha hb z => by
        rw [Units.val_mul, mul_assoc, ha, hb]
      one_mem' := fun z => by simp
      inv_mem' := fun {a} ha z => by
        have h := ha ((a⁻¹ : (ZMod p)ˣ) * z)
        have hmul : (a : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv a
        have hmulz : (a : ZMod p) * (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * z) = z := by
          rw [← mul_assoc, hmul, one_mul]
        rw [hmulz] at h
        exact h.symm }
  -- Every `a ∈ Δ₁` satisfies `a = m * x₀` for some `m ∈ M`.
  have hΔ₁_eq : ∀ a : ZMod p, a ∈ Δ₁ → ∃ m ∈ M, (m : ZMod p) * x₀ = a := by
    intro a ha
    have ha_ne : a ≠ 0 := fun h0 => h0_not (h0 ▸ ha)
    let u : (ZMod p)ˣ := Units.mk0 (a * x₀⁻¹) (mul_ne_zero ha_ne (inv_ne_zero hx₀))
    have hu_x₀ : (u : ZMod p) * x₀ = a := by
      change a * x₀⁻¹ * x₀ = a
      rw [mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
    let uΔ : Set (ZMod p) := { z : ZMod p | ∃ x ∈ Δ₁, (u : ZMod p) * x = z }
    have huΔ_inv : IsH0InvSet H uΔ := isH0InvSet_mul_unit htrans hΔ₁_inv u
    have ha_in_uΔ : a ∈ uΔ := ⟨x₀, hx₀_mem, hu_x₀⟩
    -- Since `Δ₁` is the `H₀`-orbit of `a` (as `a ∈ Δ₁`), `Δ₁ ⊆ uΔ`.
    have hsub : Δ₁ ⊆ uΔ := by
      intro z hz
      obtain ⟨h1, hh1, hh10, hh1x⟩ := ha
      obtain ⟨h2, hh2, hh20, hh2x⟩ := hz
      have hcomp_mem : h2 * h1⁻¹ ∈ H := H.mul_mem hh2 (H.inv_mem hh1)
      have hcomp_0 : (h2 * h1⁻¹) 0 = 0 := by
        change h2 (h1⁻¹ 0) = 0
        have : h1⁻¹ 0 = 0 := h1.injective (by simp [hh10])
        rw [this, hh20]
      have hcomp_a : (h2 * h1⁻¹) a = z := by
        change h2 (h1⁻¹ a) = z
        rw [← hh1x]
        change h2 (h1.symm (h1 x₀)) = z
        rw [Equiv.symm_apply_apply, hh2x]
      rw [← hcomp_a]
      exact (huΔ_inv _ hcomp_mem hcomp_0 a).mpr ha_in_uΔ
    -- `Δ₁` and `uΔ` have the same finite cardinality, so `Δ₁ = uΔ`.
    have hcard_eq : (Set.toFinset uΔ).card = (Set.toFinset Δ₁).card := by
      have himg : Set.toFinset uΔ = (Set.toFinset Δ₁).image (fun x => (u : ZMod p) * x) := by
        ext z; simp [uΔ]
      rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ u.ne_zero)]
    have heq_finset : Set.toFinset Δ₁ = Set.toFinset uΔ :=
      Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hsub) (le_of_eq hcard_eq)
    have hu_mem_M : u ∈ M := by
      intro z
      have h1 : (u : ZMod p) * z ∈ Δ₁ ↔ (u : ZMod p) * z ∈ uΔ := by
        simpa using (Finset.ext_iff.mp heq_finset ((u : ZMod p) * z))
      rw [h1]
      simp only [uΔ, Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, hux⟩ => (mul_left_cancel₀ u.ne_zero hux) ▸ hx, fun hz => ⟨z, hz, rfl⟩⟩
    exact ⟨u, hu_mem_M, hu_x₀⟩
  -- Set `d = Nat.card M`.
  let d := Nat.card M
  have hd_pos : 1 ≤ d := by
    have : 0 < Nat.card M := Nat.card_pos
    omega
  have hd_dvd : d ∣ p - 1 := by
    have h1 := Subgroup.card_subgroup_dvd_card M
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime)] at h1
    exact h1
  have hd_lt : d < p - 1 := by
    -- The map `m ↦ m * x₀` embeds `M` into `(ZMod p)ˣ \ {Units.mk0 y₀ hy₀}`.
    have hne_top : M ≠ ⊤ := by
      intro htop
      let u0 : (ZMod p)ˣ := Units.mk0 (y₀ * x₀⁻¹) (mul_ne_zero hy₀ (inv_ne_zero hx₀))
      have hu0_mem : u0 ∈ M := htop.symm ▸ Subgroup.mem_top u0
      have hy0_mem : (u0 : ZMod p) * x₀ ∈ Δ₁ := (hu0_mem x₀).mpr hx₀_mem
      have : (u0 : ZMod p) * x₀ = y₀ := by
        change y₀ * x₀⁻¹ * x₀ = y₀
        rw [mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
      exact hy₀_not (this ▸ hy0_mem)
    have hlt_card : Nat.card M < Nat.card (ZMod p)ˣ := by
      have hle : Nat.card M ≤ Nat.card (ZMod p)ˣ :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card M)
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        apply hne_top
        exact Subgroup.eq_top_of_card_eq M (by simpa [Nat.card_eq_fintype_card] using h)
    rwa [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime)] at hlt_card
  -- For every `h ∈ H₀` and `z : ZMod p`, `(h z) ^ d = z ^ d`.
  have hH0_pow : ∀ h ∈ H, h 0 = 0 → ∀ z : ZMod p, (h z) ^ d = z ^ d := by
    intro h hh hh0 z
    by_cases hz : z = 0
    · subst hz; rw [hh0]
    · let v : (ZMod p)ˣ := Units.mk0 (z * x₀⁻¹) (mul_ne_zero hz (inv_ne_zero hx₀))
      have hvx : (v : ZMod p) * x₀ = z := by
        change z * x₀⁻¹ * x₀ = z
        rw [mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
      let vΔ : Set (ZMod p) := { w : ZMod p | ∃ x ∈ Δ₁, (v : ZMod p) * x = w }
      have hvΔ_inv : IsH0InvSet H vΔ := isH0InvSet_mul_unit htrans hΔ₁_inv v
      have hz_mem : z ∈ vΔ := ⟨x₀, hx₀_mem, hvx⟩
      obtain ⟨a, ha, hva⟩ := (hvΔ_inv h hh hh0 z).mpr hz_mem
      obtain ⟨m, hm, hmx⟩ := hΔ₁_eq a ha
      have hhz : h z = (m : ZMod p) * z := by
        rw [← hva, ← hmx, ← hvx]
        ring
      have hm_pow : (m : ZMod p) ^ d = 1 := by
        have h1 : (⟨m, hm⟩ : M) ^ Fintype.card M = 1 := pow_card_eq_one
        have hd_eq : d = Fintype.card M := Nat.card_eq_fintype_card
        rw [← hd_eq] at h1
        have h2 := congrArg (fun x : M => ((x : (ZMod p)ˣ) : ZMod p)) h1
        simpa using h2
      rw [hhz, mul_pow, hm_pow, one_mul]
  refine ⟨d, hd_pos, hd_lt, hd_dvd, ?_⟩
  intro g hg x y
  let h : Equiv.Perm (ZMod p) := Equiv.addRight (-(g x)) * g * Equiv.addRight x
  have hh_mem : h ∈ H := H.mul_mem (H.mul_mem (htrans _) hg) (htrans _)
  have hh0 : h 0 = 0 := by
    change g (0 + x) + -(g x) = 0
    simp
  have hhyx : h (y - x) = g y - g x := by
    change g (y - x + x) + -(g x) = g y - g x
    simp [sub_eq_add_neg]
  simpa only [hhyx] using hH0_pow h hh_mem hh0 (y - x)

end SchurRing

section Carlitz

variable {p : ℕ} [Fact p.Prime]

/-- **Step 4 (Carlitz 1960):** Let `d` be a proper divisor of `p - 1` (`1 ≤ d < p - 1`).
Any permutation `g : Equiv.Perm (ZMod p)` satisfying `(g y - g x) ^ d = (y - x) ^ d` for all
`x, y : ZMod p` is affine: `g x = a * x + b` with `a : (ZMod p)ˣ`. -/
private lemma exists_affine_of_pow_sub_eq {d : ℕ} (hd1 : 1 ≤ d) (hdlt : d < p - 1)
    (hddvd : d ∣ p - 1) (g : Equiv.Perm (ZMod p))
    (hg : ∀ x y : ZMod p, (g y - g x) ^ d = (y - x) ^ d) :
    ∃ (a : (ZMod p)ˣ) (b : ZMod p), ∀ x : ZMod p, g x = (a : ZMod p) * x + b := by
  have hp : p.Prime := Fact.out
  by_cases hd_eq1 : d = 1
  · refine ⟨1, g 0, fun x => ?_⟩
    have h := hg 0 x
    rw [hd_eq1, pow_one, pow_one, sub_zero] at h
    simp only [Units.val_one, one_mul]
    exact eq_add_of_sub_eq h
  · -- Here `2 ≤ d` and `2 * d ≤ p - 1 < p`.
    have hd2 : 2 ≤ d := by omega
    have h2d_lt : 2 * d < p := by
      obtain ⟨k, hk⟩ := hddvd
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp at hk; have := hp.two_le; omega
        · simp at hk; omega
        · omega
      have hle : d * 2 ≤ d * k := Nat.mul_le_mul_left d hk2
      omega
    have hdp : d < p := by omega
    -- Subspace `W` of functions `ZMod p → ZMod p` represented by polynomials of degree `≤ d`.
    let W : Submodule (ZMod p) (ZMod p → ZMod p) :=
      Submodule.span (ZMod p) (Set.range (fun k : Fin (d + 1) => fun x : ZMod p => x ^ (k : ℕ)))
    -- Every `f_a(x) = (g x - g a)^d = (x - a)^d` lies in `W`.
    have hfa_mem : ∀ a : ZMod p, (fun x : ZMod p => (g x - g a) ^ d) ∈ W := by
      intro a
      have hfun : (fun x : ZMod p => (g x - g a) ^ d) =
          ∑ k : Fin (d + 1),
            ((d.choose (k : ℕ) : ZMod p) * (-a) ^ (d - (k : ℕ))) •
              (fun x : ZMod p => x ^ (k : ℕ)) := by
        ext x
        rw [hg a x, sub_eq_add_neg, add_pow]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Fin.sum_univ_eq_sum_range (fun k => x ^ k * (-a) ^ (d - k) * (d.choose k : ZMod p))]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hfun]
      exact Submodule.sum_mem W fun k _ =>
        Submodule.smul_mem W _ (Submodule.subset_span ⟨k, rfl⟩)
    -- Vandermonde matrix `A a i = (g a) ^ i` has full column rank `d + 1`, so its transpose
    -- `Aᵀ.mulVecLin : (ZMod p → ZMod p) →ₗ[ZMod p] (Fin (d + 1) → ZMod p)` is surjective.
    let A : Matrix (ZMod p) (Fin (d + 1)) (ZMod p) := Matrix.of fun a i => (g a) ^ (i : ℕ)
    have hA_inj : Function.Injective A.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let P : Polynomial (ZMod p) := ∑ i : Fin (d + 1), C (v i) * X ^ (i : ℕ)
      have hP_deg : P.natDegree ≤ d := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le d, fun i _ => ?_⟩
        exact (Polynomial.natDegree_C_mul_X_pow_le (v i) (i : ℕ)).trans (Nat.lt_succ_iff.mp i.isLt)
      have hP_eval : ∀ y : ZMod p, P.eval y = 0 := by
        intro y
        have hgy := congrFun hv (g.symm y)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
          Equiv.apply_symm_apply, Pi.zero_apply] at hgy
        have hev : P.eval y = ∑ i : Fin (d + 1), v i * y ^ (i : ℕ) := by
          change Polynomial.evalRingHom y P = _
          simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
            Polynomial.eval_C, Polynomial.eval_X]
        rw [hev]
        simpa only [mul_comm] using hgy
      have hP_zero : P = 0 := by
        by_contra hPne
        have hroots : ∀ y ∈ (Finset.univ : Finset (ZMod p)), y ∈ P.roots := fun y _ =>
          (Polynomial.mem_roots hPne).mpr (hP_eval y)
        have hle : p ≤ P.roots.card := by
          have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ P.roots := fun y hy => hroots y hy
          have hcard_le := Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)
          simpa [ZMod.card] using hcard_le
        have hlt := (Polynomial.card_roots' P).trans hP_deg
        omega
      ext i
      have hcoeff := congrArg (fun Q : Polynomial (ZMod p) => Q.coeff (i : ℕ)) hP_zero
      rw [Polynomial.coeff_zero] at hcoeff
      have hsumc : P.coeff (i : ℕ) = v i := by
        change Polynomial.lcoeff (ZMod p) (i : ℕ) P = v i
        simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        have hiff : ∀ x : Fin (d + 1), ((i : ℕ) = (x : ℕ)) ↔ (i = x) := fun x =>
          Fin.ext_iff.symm
        simp_rw [hiff]
        simp
      rwa [hsumc] at hcoeff
    have hAT_surj : Function.Surjective Aᵀ.mulVecLin := by
      have hrankA : A.rank = d + 1 := by
        rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hA_inj,
          Module.finrank_fin_fun]
      have hrankAT : Module.finrank (ZMod p) (LinearMap.range Aᵀ.mulVecLin) =
          Module.finrank (ZMod p) (Fin (d + 1) → ZMod p) := by
        rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, hrankA, Module.finrank_fin_fun]
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq hrankAT
    -- Deduce that `x ↦ (g x) ^ k` lies in `W` for every `k ≤ d`.
    have hgk_mem : ∀ k : ℕ, k ≤ d → (fun x : ZMod p => (g x) ^ k) ∈ W := by
      intro k hk
      let j : Fin (d + 1) := ⟨d - k, by omega⟩
      obtain ⟨c, hc⟩ := hAT_surj (Pi.single j (1 : ZMod p))
      have hsum_mem : (∑ a : ZMod p, c a • (fun x : ZMod p => (g x - g a) ^ d)) ∈ W :=
        Submodule.sum_mem W fun a _ => Submodule.smul_mem W (c a) (hfa_mem a)
      -- Evaluate the linear combination: every term except `i = j` cancels!
      have hlin : (∑ a : ZMod p, c a • (fun x : ZMod p => (g x - g a) ^ d)) =
          ((d.choose (j : ℕ) : ZMod p) * (-1 : ZMod p) ^ (j : ℕ)) •
            (fun x : ZMod p => (g x) ^ k) := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hexp : ∀ a : ZMod p,
            c a * (g x - g a) ^ d =
              ∑ i : Fin (d + 1),
                (d.choose (i : ℕ) : ZMod p) * (-1 : ZMod p) ^ (i : ℕ) *
                  (g x) ^ (d - (i : ℕ)) * (c a * (g a) ^ (i : ℕ)) := by
          intro a
          rw [sub_eq_add_neg, add_pow]
          rw [← Fin.sum_univ_eq_sum_range (fun i =>
            (g x) ^ i * (-(g a)) ^ (d - i) * (d.choose i : ZMod p))]
          -- Reindex `i ↦ d - i` via `Fin.revPerm`.
          rw [← Equiv.sum_comp Fin.revPerm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hrev : (Fin.revPerm i : ℕ) = d - (i : ℕ) := by
            simp [Fin.revPerm, Fin.val_rev]
          have hrev2 : d - (d - (i : ℕ)) = (i : ℕ) := by
            have := Nat.lt_succ_iff.mp i.isLt
            omega
          have hch : d.choose (d - (i : ℕ)) = d.choose (i : ℕ) :=
            Nat.choose_symm (Nat.lt_succ_iff.mp i.isLt)
          rw [hrev, hrev2, hch, neg_eq_neg_one_mul, mul_pow]
          ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have hcollapse : ∀ i : Fin (d + 1),
            (∑ a : ZMod p,
              (d.choose (i : ℕ) : ZMod p) * (-1 : ZMod p) ^ (i : ℕ) *
                (g x) ^ (d - (i : ℕ)) * (c a * (g a) ^ (i : ℕ))) =
            if i = j then
              (d.choose (j : ℕ) : ZMod p) * (-1 : ZMod p) ^ (j : ℕ) * (g x) ^ k
            else 0 := by
          intro i
          rw [← Finset.mul_sum]
          have hci : (∑ a : ZMod p, c a * (g a) ^ (i : ℕ)) =
              (Pi.single j (1 : ZMod p) : Fin (d + 1) → ZMod p) i := by
            have h := congrFun hc i
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, mul_comm] using h
          rw [hci]
          by_cases hij : i = j
          · subst hij
            have hdk : d - (j : ℕ) = k := by simp [j]; omega
            simp [hdk]
          · simp [hij]
        simp_rw [hcollapse]
        simp
      rw [hlin] at hsum_mem
      -- The scalar `C(d, j) * (-1)^j` is nonzero in `ZMod p` since `d < p` and `p` is prime.
      have hch_ne : (d.choose (j : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have hfac : (j : ℕ).factorial * (d - (j : ℕ)).factorial * d.choose (j : ℕ) =
            d.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp j.isLt)
          linarith
        have hpdvd : p ∣ d.factorial := by
          rw [← hfac]; exact dvd_mul_of_dvd_right hdvd _
        exact absurd (hp.dvd_factorial.mp hpdvd) (not_le.mpr hdp)
      have hsc_ne : (d.choose (j : ℕ) : ZMod p) * (-1 : ZMod p) ^ (j : ℕ) ≠ 0 :=
        mul_ne_zero hch_ne (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      have hres := Submodule.smul_mem W
        (((d.choose (j : ℕ) : ZMod p) * (-1 : ZMod p) ^ (j : ℕ))⁻¹) hsum_mem
      rw [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hres
      exact hres
    -- Helper: every `f ∈ W` is represented by a polynomial of degree `≤ d`.
    have hex_poly : ∀ f ∈ W, ∃ Q : Polynomial (ZMod p), Q.natDegree ≤ d ∧
        ∀ x : ZMod p, Q.eval x = f x := by
      intro f hf
      refine Submodule.span_induction (p := fun f _ =>
          ∃ Q : Polynomial (ZMod p), Q.natDegree ≤ d ∧ ∀ x : ZMod p, Q.eval x = f x) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨k, rfl⟩
        exact ⟨X ^ (k : ℕ), by rw [Polynomial.natDegree_X_pow]; exact Nat.lt_succ_iff.mp k.isLt,
          fun x => by simp⟩
      · exact ⟨0, Nat.zero_le d, fun _ => by simp⟩
      · rintro f₁ f₂ _ _ ⟨Q₁, hQ₁, he₁⟩ ⟨Q₂, hQ₂, he₂⟩
        exact ⟨Q₁ + Q₂, (Polynomial.natDegree_add_le Q₁ Q₂).trans (max_le hQ₁ hQ₂),
          fun x => by simp [he₁ x, he₂ x]⟩
      · rintro c f₁ _ ⟨Q₁, hQ₁, he₁⟩
        exact ⟨C c * Q₁, (Polynomial.natDegree_C_mul_le c Q₁).trans hQ₁,
          fun x => by simp [he₁ x]⟩
    -- Extract `P` representing `g` with `deg P ≤ d`.
    obtain ⟨P, hP_deg, hP_eval⟩ := hex_poly _ (hgk_mem 1 (by omega))
    simp only [pow_one] at hP_eval
    have hP_ne0 : P ≠ 0 := by
      intro h0
      have h00 := hP_eval 0
      have h01 := hP_eval 1
      rw [h0, Polynomial.eval_zero] at h00 h01
      exact zero_ne_one (g.injective (h00.symm.trans h01))
    -- `deg P` cannot be `0` (since `g` is injective and `p ≥ 2`).
    have hP_pos : 1 ≤ P.natDegree := by
      by_contra hlt
      have hdeg0 : P.natDegree = 0 := by omega
      have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have h00 := hP_eval 0
      have h01 := hP_eval 1
      rw [hconst, Polynomial.eval_C] at h00 h01
      exact zero_ne_one (g.injective (h00.symm.trans h01))
    -- `deg P` cannot be `≥ 2`: otherwise `q = d / deg P + 1 ≤ d` gives `d < q * deg P < p`.
    have hP_eq1 : P.natDegree = 1 := by
      by_contra hne1
      have hm2 : 2 ≤ P.natDegree := by omega
      set m := P.natDegree
      set q := d / m + 1
      have hq_le : q ≤ d := by
        have hdm : d / m ≤ d / 2 := Nat.div_le_div_left hm2 (by omega)
        omega
      have hqm_gt : d < q * m := by
        have h := Nat.lt_mul_div_succ d (show 0 < m by omega)
        rwa [mul_comm] at h
      have hqm_lt : q * m < p := by
        have h1 : (d / m) * m ≤ d := Nat.div_mul_le_self d m
        have h2 : q * m = (d / m) * m + m := by simp [q, add_mul]
        omega
      obtain ⟨Q, hQ_deg, hQ_eval⟩ := hex_poly _ (hgk_mem q hq_le)
      let R : Polynomial (ZMod p) := P ^ q - Q
      have hPq_deg : (P ^ q).natDegree = q * m := Polynomial.natDegree_pow P q
      have hR_deg : R.natDegree = q * m := by
        dsimp only [R]
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact hPq_deg
        · rw [Polynomial.natDegree_neg, hPq_deg]; omega
      have hR_ne0 : R ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hR_deg
        omega
      have hR_eval : ∀ x : ZMod p, R.eval x = 0 := by
        intro x
        simp only [R, Polynomial.eval_sub, Polynomial.eval_pow, hP_eval x, hQ_eval x, sub_self]
      have hle : p ≤ R.roots.card := by
        have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ R.roots := fun y _ =>
          (Polynomial.mem_roots hR_ne0).mpr (hR_eval y)
        have hcard_le := Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)
        simpa [ZMod.card] using hcard_le
      have hlt : R.roots.card < p := (Polynomial.card_roots' R).trans_lt (hR_deg ▸ hqm_lt)
      omega
    -- Finally, `deg P = 1` gives `P = C a * X + C b` with `a ≠ 0`.
    have hP_lin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hP_eq1)
    have ha_ne : P.coeff 1 ≠ 0 := by
      rw [← hP_eq1]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne0
    refine ⟨Units.mk0 (P.coeff 1) ha_ne, P.coeff 0, fun x => ?_⟩
    rw [← hP_eval x]
    conv_lhs => rw [hP_lin]
    simp [Units.mk0]

end Carlitz

section MainTheorems

/-- **Burnside's Prime-Degree Theorem (coordinate form):** If `H ≤ Perm (ZMod p)` (`p` prime)
contains all translations and is not 2-transitive, then every element of `H` is an affine map
`x ↦ a * x + b` (`a ∈ (ZMod p)ˣ`). -/
theorem burnside_prime_degree_affine {p : ℕ} [Fact p.Prime]
    {H : Subgroup (Equiv.Perm (ZMod p))}
    (htrans : ∀ a : ZMod p, Equiv.addRight a ∈ H)
    (hnot2 : ¬ ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 → ∃ h ∈ H, h 0 = 0 ∧ h x = y) :
    ∀ g ∈ H, ∃ (a : (ZMod p)ˣ) (b : ZMod p), ∀ x : ZMod p, g x = (a : ZMod p) * x + b := by
  obtain ⟨d, hd1, hdlt, hddvd, hpow⟩ := pow_sub_eq_pow_sub htrans hnot2
  exact fun g hg => exists_affine_of_pow_sub_eq hd1 hdlt hddvd g (hpow g hg)

/-- The 1-dimensional affine subgroup `AGL₁(ZMod p) ≤ Perm (ZMod p)`. -/
def affinePermSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (Equiv.Perm (ZMod p)) where
  carrier := { g : Equiv.Perm (ZMod p) |
    ∃ (a : (ZMod p)ˣ) (b : ZMod p), ∀ x : ZMod p, g x = (a : ZMod p) * x + b }
  mul_mem' := by
    rintro f g ⟨a₁, b₁, hf⟩ ⟨a₂, b₂, hg⟩
    refine ⟨a₁ * a₂, (a₁ : ZMod p) * b₂ + b₁, fun x => ?_⟩
    change f (g x) = _
    rw [hf, hg]
    push_cast
    ring
  one_mem' := ⟨1, 0, fun x => by simp⟩
  inv_mem' := by
    rintro f ⟨a, b, hf⟩
    refine ⟨a⁻¹, -(((a⁻¹ : (ZMod p)ˣ) : ZMod p) * b), fun x => ?_⟩
    apply f.injective
    have hinv : f (f⁻¹ x) = x := Equiv.apply_symm_apply f x
    rw [hinv, hf]
    have ha : (a : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv a
    calc x = 1 * x + (b + -(1 * b)) := by ring
      _ = (a : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * x +
            (b + -((a : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * b)) := by rw [ha]
      _ = (a : ZMod p) * (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * x +
            -(((a⁻¹ : (ZMod p)ˣ) : ZMod p) * b)) + b := by ring

/-- Cardinality of `AGL₁(ZMod p)` is `p * (p - 1)`. -/
theorem card_affinePermSubgroup (p : ℕ) [Fact p.Prime] :
    Nat.card (affinePermSubgroup p) = p * (p - 1) := by
  let e : (ZMod p)ˣ × ZMod p ≃ affinePermSubgroup p :=
    { toFun := fun ⟨a, b⟩ =>
        ⟨(Equiv.mulLeft₀ (a : ZMod p) a.ne_zero).trans (Equiv.addRight b),
         ⟨a, b, fun x => rfl⟩⟩
      invFun := fun g =>
        (Units.mk0 (g.1 1 - g.1 0) (sub_ne_zero.mpr (fun h => one_ne_zero (g.1.injective h))),
         g.1 0)
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (Units.ext ?_) ?_
        · change (a : ZMod p) * 1 + b - ((a : ZMod p) * 0 + b) = (a : ZMod p)
          ring
        · change (a : ZMod p) * 0 + b = b
          ring
      right_inv := fun g => by
        obtain ⟨a, b, hg⟩ := g.2
        apply Subtype.ext
        ext x
        have h0 : g.1 0 = b := by rw [hg 0]; ring
        have h1 : g.1 1 - g.1 0 = (a : ZMod p) := by rw [hg 1, hg 0]; ring
        change (g.1 1 - g.1 0) * x + g.1 0 = g.1 x
        rw [h1, h0, hg x] }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime), mul_comm]

/-- For odd prime `p`, `AGL₁(ZMod p)` contains an odd permutation (multiplication by a generator
of `(ZMod p)ˣ`, which is a `(p - 1)`-cycle). -/
private lemma exists_sign_neg_one_mem_affinePermSubgroup (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ g ∈ affinePermSubgroup p, Equiv.Perm.sign g = -1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let σ : Equiv.Perm (ZMod p) := Equiv.mulLeft₀ (r : ZMod p) r.ne_zero
  have hσ_mem : σ ∈ affinePermSubgroup p := ⟨r, 0, fun x => by simp [σ]⟩
  -- `σ` fixes `0` and acts as a single `(p - 1)`-cycle on `(ZMod p) \ {0}`.
  have hord : orderOf r = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hr, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hσ_pow : ∀ k : ℕ, ∀ x : ZMod p, (σ ^ k) x = (r : ZMod p) ^ k * x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change (r : ZMod p) * ((r : ZMod p) ^ k * x) = _
      rw [← mul_assoc, ← pow_succ']
  have hσ_cycle : σ.IsCycle := by
    refine ⟨1, ?_, fun x hx => ?_⟩
    · intro h1
      have hr1 : r = 1 := Units.ext (by simpa [σ] using h1)
      rw [hr1, orderOf_one] at hord
      have := hp.two_le
      omega
    · have hx0 : x ≠ 0 := fun h0 => hx (by simp [σ, h0])
      obtain ⟨k, hk⟩ := hr (Units.mk0 x hx0)
      refine ⟨k, ?_⟩
      have hpow_z : ∀ n : ℤ, (σ ^ n) 1 = ((r ^ n : (ZMod p)ˣ) : ZMod p) := by
        intro n
        cases n with
        | ofNat n => simp [hσ_pow n 1]
        | negSucc n =>
          have h1 := hσ_pow (n + 1) ((σ ^ Int.negSucc n) 1)
          have h2 : (σ ^ (n + 1)) ((σ ^ Int.negSucc n) 1) = 1 := by
            rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
            have : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
            rw [this, zpow_zero]; rfl
          rw [h2] at h1
          have hmul : ((r ^ Int.negSucc n : (ZMod p)ˣ) : ZMod p) *
              ((r : ZMod p) ^ (n + 1)) = 1 := by
            have : (r ^ Int.negSucc n) * (r ^ (n + 1)) = 1 := by
              rw [← zpow_natCast, ← zpow_add]
              have : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
              rw [this, zpow_zero]
            have hval := congrArg Units.val this
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at hval
            exact hval
          calc (σ ^ Int.negSucc n) 1
              = 1 * (σ ^ Int.negSucc n) 1 := (one_mul _).symm
            _ = ((r ^ Int.negSucc n : (ZMod p)ˣ) : ZMod p) * (r : ZMod p) ^ (n + 1) *
                  (σ ^ Int.negSucc n) 1 := by rw [hmul]
            _ = ((r ^ Int.negSucc n : (ZMod p)ˣ) : ZMod p) * 1 := by
                  rw [mul_assoc, ← h1]
            _ = _ := mul_one _
      change r ^ k = Units.mk0 x hx0 at hk
      rw [hpow_z k, hk]
      rfl
  have hsupp : σ.support = Finset.univ.erase 0 := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h hx; subst hx; exact h (by simp [σ])
    · intro hx h
      have hr1 : r = 1 := Units.ext (by
        have h' : (r : ZMod p) * x = 1 * x := by simpa [σ] using h
        exact mul_right_cancel₀ hx h')
      rw [hr1, orderOf_one] at hord
      have := hp.two_le
      omega
  have hcard_supp : σ.support.card = p - 1 := by
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hsign : Equiv.Perm.sign σ = -1 := by
    rw [hσ_cycle.sign, hcard_supp]
    have heven : Even (p - 1) := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
      exact ⟨k, by omega⟩
    rw [Even.neg_one_pow heven]
  exact ⟨σ, hσ_mem, hsign⟩

/-- Cardinality of `AGL₁(ZMod p) ∩ A_p` is `p * ((p - 1) / 2)` for odd prime `p`. -/
theorem card_affinePermSubgroup_inf_alternating (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (affinePermSubgroup p ⊓ alternatingGroup (ZMod p) : Subgroup (Equiv.Perm (ZMod p))) =
      p * ((p - 1) / 2) := by
  let A := affinePermSubgroup p
  let φ : A →* ℤˣ := Equiv.Perm.sign.comp A.subtype
  have hsurj : Function.Surjective φ := by
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · obtain ⟨g, hg, hsign⟩ := exists_sign_neg_one_mem_affinePermSubgroup p hp2
      exact ⟨⟨g, hg⟩, hsign⟩
  have hker_card : Nat.card φ.ker * Nat.card ℤˣ = Nat.card A := by
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    have hlag := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_eq_card, hq] at hlag
    exact hlag
  have hker_eq : Nat.card (A ⊓ alternatingGroup (ZMod p) : Subgroup (Equiv.Perm (ZMod p))) =
      Nat.card φ.ker := by
    refine Nat.card_congr
      { toFun := fun ⟨g, hgA, hgAlt⟩ => ⟨⟨g, hgA⟩, hgAlt⟩
        invFun := fun ⟨⟨g, hgA⟩, hgKer⟩ => ⟨g, hgA, hgKer⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hz_card : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hker_eq]
  rw [hz_card, card_affinePermSubgroup p] at hker_card
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have heven : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k, by omega⟩
  have hmul : p * ((p - 1) / 2) * 2 = p * (p - 1) := by
    rw [mul_assoc, Nat.div_mul_cancel heven]
  omega

/-- A transitive permutation group of prime degree contains a full cycle. -/
private lemma exists_full_cycle_of_isPretransitive_of_prime {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] (hcard : Fintype.card α = p)
    {H : Subgroup (Equiv.Perm α)} (htrans : MulAction.IsPretransitive H α) :
    ∃ c : Equiv.Perm α, c ∈ H ∧ c.IsCycle ∧ c.support = Finset.univ := by
  classical
  have hp : p.Prime := Fact.out
  let a : α := Classical.choice (Fintype.card_pos_iff.mp (hcard.symm ▸ hp.pos))
  have horbit : MulAction.orbit H a = Set.univ := MulAction.orbit_eq_univ H a
  have hdvd : p ∣ Fintype.card H := by
    refine ⟨Fintype.card (MulAction.stabilizer H a), ?_⟩
    simpa [horbit, hcard, mul_comm] using
      (MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := H) a).symm
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hord : orderOf (g : Equiv.Perm α) = p := (Subgroup.orderOf_coe g).trans hg
  have hcyc : (g : Equiv.Perm α).IsCycle :=
    Equiv.Perm.isCycle_of_prime_order'' (hcard.symm ▸ hp) (hcard.symm ▸ hord)
  have hsupp : (g : Equiv.Perm α).support = Finset.univ :=
    Finset.eq_univ_of_card (g : Equiv.Perm α).support (by rw [hcyc.orderOf.symm.trans hord, hcard])
  exact ⟨g, g.2, hcyc, hsupp⟩

/-- Conjugation of permutation groups along an equivalence `α ≃ β`, as a `MulEquiv`. -/
private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := e.permCongr
  map_mul' f g := by ext x; simp [Equiv.permCongr_apply]

/-- Coordinate conjugation of a transitive non-2-transitive prime-degree group into `AGL₁(ZMod p)`. -/
private lemma exists_equiv_map_le_affine {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] (hcard : Fintype.card α = p)
    {H : Subgroup (Equiv.Perm α)} (htrans : MulAction.IsPretransitive H α)
    (hnot2 : ∃ x₀ : α, ¬ ∀ y z : α, y ≠ x₀ → z ≠ x₀ → ∃ h ∈ H, h x₀ = x₀ ∧ h y = z) :
    ∃ e : α ≃ ZMod p, H.map (permCongrMulEquiv e).toMonoidHom ≤ affinePermSubgroup p := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hcH, hc_cyc, hc_supp⟩ := exists_full_cycle_of_isPretransitive_of_prime hcard htrans
  obtain ⟨x₀, hx₀_not2⟩ := hnot2
  have hord_c : orderOf c = p := by
    rw [hc_cyc.orderOf, hc_supp, Finset.card_univ, hcard]
  have hpow_zmod : ∀ k : ℕ, c ^ (k % p) = c ^ k := fun k => by
    rw [← hord_c, pow_mod_orderOf]
  let f : ZMod p → α := fun k => (c ^ k.val) x₀
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hlt_a : a.val < p := ZMod.val_lt a
    have hlt_b : b.val < p := ZMod.val_lt b
    have hpow_eq : c ^ a.val = c ^ b.val := by
      have hfix : ((c ^ a.val)⁻¹ * (c ^ b.val)) x₀ = x₀ := by
        change (c ^ a.val)⁻¹ (f b) = x₀
        rw [← hab]
        exact Equiv.symm_apply_apply (c ^ a.val) x₀
      have hmem_zp : (c ^ a.val)⁻¹ * (c ^ b.val) ∈ Subgroup.zpowers c :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) _))
          (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) _)
      obtain ⟨m, hm⟩ := hmem_zp
      rw [← hm] at hfix
      have h1 : (c ^ a.val)⁻¹ * (c ^ b.val) = 1 := by
        rw [← hm]
        ext x
        have hx_in : x ∈ c.support := by rw [hc_supp]; exact Finset.mem_univ x
        have hx0_in : x₀ ∈ c.support := by rw [hc_supp]; exact Finset.mem_univ x₀
        obtain ⟨j, rfl⟩ := hc_cyc.sameCycle (Equiv.Perm.mem_support.mp hx0_in)
          (Equiv.Perm.mem_support.mp hx_in)
        change (c ^ m) ((c ^ j) x₀) = (c ^ j) x₀
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply, hfix]
      exact inv_mul_eq_one.mp h1
    have hmod : a.val ≡ b.val [MOD orderOf c] := pow_eq_pow_iff_modEq.mp hpow_eq
    rw [hord_c, Nat.ModEq, Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hmod
    exact ZMod.val_injective p hmod
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [ZMod.card, hcard]⟩
  let e : α ≃ ZMod p := (Equiv.ofBijective f hf_bij).symm
  have he_x0 : e x₀ = 0 := by
    apply (Equiv.ofBijective f hf_bij).injective
    rw [Equiv.apply_symm_apply]
    change x₀ = (c ^ (0 : ZMod p).val) x₀
    simp
  let φ : Equiv.Perm α ≃* Equiv.Perm (ZMod p) := permCongrMulEquiv e
  let H' : Subgroup (Equiv.Perm (ZMod p)) := H.map φ.toMonoidHom
  have hφc : φ c = Equiv.addRight (1 : ZMod p) := by
    ext k
    change e (c (e.symm k)) = k + 1
    apply (Equiv.ofBijective f hf_bij).injective
    rw [Equiv.apply_symm_apply]
    change c ((c ^ k.val) x₀) = (c ^ (k + 1).val) x₀
    have hk1 : (k + 1).val = (k.val + 1) % p := by
      rw [ZMod.val_add, ZMod.val_one]
    rw [hk1, hpow_zmod, pow_succ']
    rfl
  have htrans' : ∀ a : ZMod p, Equiv.addRight a ∈ H' := by
    intro a
    have h1 : Equiv.addRight (1 : ZMod p) ∈ H' := ⟨c, hcH, hφc⟩
    have hpow : (Equiv.addRight (1 : ZMod p)) ^ a.val ∈ H' := Subgroup.pow_mem H' h1 a.val
    have heq : (Equiv.addRight (1 : ZMod p)) ^ a.val = Equiv.addRight a := by
      have hpow_add : ∀ n : ℕ, (Equiv.addRight (1 : ZMod p)) ^ n = Equiv.addRight (n : ZMod p) := by
        intro n
        induction n with
        | zero => ext x; simp
        | succ n ih =>
          rw [pow_succ', ih]
          ext x
          change (x + (n : ZMod p)) + 1 = x + ((n + 1 : ℕ) : ZMod p)
          push_cast; ring
      rw [hpow_add, ZMod.natCast_zmod_val]
    rwa [heq] at hpow
  have hnot2' : ¬ ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 → ∃ h ∈ H', h 0 = 0 ∧ h x = y := by
    intro h2
    apply hx₀_not2
    intro y z hy hz
    have hey : e y ≠ 0 := fun h0 => hy (e.injective (h0.trans he_x0.symm))
    have hez : e z ≠ 0 := fun h0 => hz (e.injective (h0.trans he_x0.symm))
    obtain ⟨h', ⟨h, hhH, rfl⟩, hh0, hhy⟩ := h2 (e y) (e z) hey hez
    refine ⟨h, hhH, ?_, ?_⟩
    · have hh0' : e (h (e.symm 0)) = 0 := hh0
      rw [← he_x0, Equiv.symm_apply_apply] at hh0'
      exact e.injective hh0'
    · have hhy' : e (h (e.symm (e y))) = e z := hhy
      rw [Equiv.symm_apply_apply] at hhy'
      exact e.injective hhy'
  exact ⟨e, fun g hg => burnside_prime_degree_affine htrans' hnot2' g hg⟩

/-- **Burnside's Prime-Degree Theorem (coordinate-free divisibility):** If `H ≤ Perm α` acts
transitively on a type `α` of prime cardinality `p`, and is not 2-transitive (some point stabilizer
is not transitive on the remaining `p - 1` points), then `|H| ∣ p * (p - 1)`. -/
theorem burnside_prime_degree_card_dvd {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] (hcard : Fintype.card α = p)
    {H : Subgroup (Equiv.Perm α)} (htrans : MulAction.IsPretransitive H α)
    (hnot2 : ∃ x₀ : α, ¬ ∀ y z : α, y ≠ x₀ → z ≠ x₀ → ∃ h ∈ H, h x₀ = x₀ ∧ h y = z) :
    Nat.card H ∣ p * (p - 1) := by
  obtain ⟨e, hle⟩ := exists_equiv_map_le_affine hcard htrans hnot2
  let φ : Equiv.Perm α ≃* Equiv.Perm (ZMod p) := permCongrMulEquiv e
  have hcard_H : Nat.card H = Nat.card (H.map φ.toMonoidHom) :=
    Nat.card_congr (Equiv.ofBijective (fun x : H => (⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩ : H.map φ.toMonoidHom))
      ⟨fun a b h => Subtype.ext (φ.injective (congrArg Subtype.val h)),
       fun ⟨_, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩)
  rw [hcard_H, ← card_affinePermSubgroup p]
  exact Subgroup.card_dvd_of_le hle

/-- **Burnside's Prime-Degree Theorem inside `A_p`:** For an odd prime `p`, a transitive subgroup
`H ≤ A_p` that is not 2-transitive has order dividing `p * ((p - 1) / 2)`. -/
theorem burnside_prime_degree_card_dvd_of_le_alternating {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hcard : Fintype.card α = p)
    {H : Subgroup (Equiv.Perm α)} (hAlt : H ≤ alternatingGroup α)
    (htrans : MulAction.IsPretransitive H α)
    (hnot2 : ∃ x₀ : α, ¬ ∀ y z : α, y ≠ x₀ → z ≠ x₀ → ∃ h ∈ H, h x₀ = x₀ ∧ h y = z) :
    Nat.card H ∣ p * ((p - 1) / 2) := by
  obtain ⟨e, hle_aff⟩ := exists_equiv_map_le_affine hcard htrans hnot2
  let φ : Equiv.Perm α ≃* Equiv.Perm (ZMod p) := permCongrMulEquiv e
  have hle_alt : H.map φ.toMonoidHom ≤ alternatingGroup (ZMod p) := by
    rintro _ ⟨h, hhH, rfl⟩
    rw [Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign (e.permCongr h) = 1
    rw [Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp (hAlt hhH)
  have hcard_H : Nat.card H = Nat.card (H.map φ.toMonoidHom) :=
    Nat.card_congr (Equiv.ofBijective (fun x : H => (⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩ : H.map φ.toMonoidHom))
      ⟨fun a b h => Subtype.ext (φ.injective (congrArg Subtype.val h)),
       fun ⟨_, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩)
  rw [hcard_H, ← card_affinePermSubgroup_inf_alternating p hp2]
  exact Subgroup.card_dvd_of_le (le_inf hle_aff hle_alt)

end MainTheorems

end Sl2F23Galois
