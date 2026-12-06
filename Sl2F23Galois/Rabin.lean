/-
# Mathlib-only Rabin irreducibility criterion

This module proves Rabin's prime-divisor irreducibility criterion over finite fields using
**only Mathlib** (zero Tau Ceti imports), allowing the entire `PSL₂(𝔽₂₃)` polynomial and Galois
certification stack (`Psl23Poly`, `Psl23Irreducible`, `FrobeniusBridge`, `GaloisCertVerifier`,
`CentralLifting`, `LocalLiftingTame`, `Sl2SnapEndgame`) to be completely independent of Tau Ceti.

Mathlib provides the full-divisor criterion
`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime`; reducing from all proper
divisors `m ∣ n` to maximal proper divisors `n / s` (`s` prime dividing `n`) uses
`Polynomial.dvd_pow_pow_sub_self_of_dvd`.
-/
import Mathlib.FieldTheory.Finite.Extension

set_option autoImplicit false

namespace Sl2F23Galois

open Polynomial
open scoped Polynomial

/-- **Rabin's irreducibility conditions** (Mathlib-only): `f ∈ F[X]` is monic of positive degree
`n`, divides `X ^ q ^ n - X`, and is coprime to `X ^ q ^ (n / s) - X` for every prime `s ∣ n`. -/
structure RabinCriterion {F : Type*} [Field F] [Finite F] (f : F[X]) : Prop where
  monic : f.Monic
  natDegree_pos : 0 < f.natDegree
  dvd_frobenius : f ∣ X ^ (Nat.card F ^ f.natDegree) - X
  coprime : ∀ s ∈ f.natDegree.primeFactors,
    IsCoprime (X ^ (Nat.card F ^ (f.natDegree / s)) - X) f

/-- **Rabin's irreducibility criterion (Mathlib-only).** A monic polynomial over a finite field
satisfies `Sl2F23Galois.RabinCriterion` if and only if it is irreducible. -/
theorem rabinCriterion_iff_irreducible {F : Type*} [Field F] [Finite F] (f : F[X]) (hf : f.Monic) :
    RabinCriterion f ↔ Irreducible f := by
  constructor
  · intro h
    refine irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime.2
      ⟨h.natDegree_pos, h.dvd_frobenius, fun m ⟨k, hk⟩ hmn => ?_⟩
    obtain ⟨s, hs, hsk⟩ := Nat.exists_prime_and_dvd (n := k) (by rintro rfl; simp [hk] at hmn)
    have hsn : s ∈ f.natDegree.primeFactors := Nat.mem_primeFactors.2
      ⟨hs, hk ▸ dvd_mul_of_dvd_right hsk m, h.natDegree_pos.ne'⟩
    have hm : m ∣ f.natDegree / s := Nat.dvd_div_of_mul_dvd_right (hk ▸ mul_dvd_mul_left m hsk)
    exact (h.coprime s hsn).symm.of_isCoprime_of_dvd_right (dvd_pow_pow_sub_self_of_dvd hm)
  · intro hi
    have hn := hi.natDegree_pos
    refine ⟨hf, hn, hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 dvd_rfl, fun s hs => ?_⟩
    exact ((irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime.1 hi).2.2 _
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hs))
      (Nat.div_lt_self hn (Nat.prime_of_mem_primeFactors hs).one_lt).ne).symm

end Sl2F23Galois
