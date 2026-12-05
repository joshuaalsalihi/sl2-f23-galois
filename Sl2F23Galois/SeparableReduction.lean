
import Sl2F23Galois.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Invariant.Galois

/-!
# Unramifiedness of splitting fields at primes of separable reduction

* `Sl2F23Galois.not_dvd_discr_splittingField_of_separable_map`: if `f : ℤ[X]` is monic and
  separable over `ℚ`, and `f mod p` is separable, then `p` does not divide the discriminant of
  the splitting field of `f` over `ℚ`.

This lemma was previously part of `Sl2F23Galois.DirectProducts`. It lives in its own module so
that `Sl2F23Galois.FrobeniusBridge` can use it without importing `DirectProducts`.
-/

set_option linter.style.haveILetI false


namespace Sl2F23Galois

open Polynomial
open scoped NumberField

/-- If `f : ℤ[X]` is monic and separable over `ℚ`, and `p` is a prime such that the reduction
`f mod p` in `(ZMod p)[X]` is separable, then `p` does not divide the absolute discriminant of
the splitting field of `f` over `ℚ`. -/
theorem not_dvd_discr_splittingField_of_separable_map (f : ℤ[X]) (hf : f.Monic)
    (hsepQ : (f.map (Int.castRingHom ℚ)).Separable)
    {p : ℕ} (hp : p.Prime)
    (hsepP : (f.map (Int.castRingHom (ZMod p))).Separable) :
    haveI : NumberField (f.map (Int.castRingHom ℚ)).SplittingField := {}
    ¬ (p : ℤ) ∣ NumberField.discr (f.map (Int.castRingHom ℚ)).SplittingField := by
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let L := fQ.SplittingField
  haveI : NumberField L := {}
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsepQ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [NumberField.not_dvd_discr_iff_forall_liesOver L (𝓞 L) hpZ]
  intro P hPmax hPlies
  rw [← Ideal.ramificationIdx_eq_one_iff]
  haveI : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have hunder : P.under ℤ = Ideal.span {(p : ℤ)} := hPlies.over.symm
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ)) (P.under ℤ) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (P.under ℤ) P Gal(L/ℚ)] at hcard
  rw [← hcard]
  -- Show the inertia subgroup at `P` is trivial.
  have htriv : ∀ σ : Ideal.inertia Gal(L/ℚ) P, σ = 1 := by
    intro ⟨σ, hσ⟩
    ext1
    apply Polynomial.Gal.ext
    intro r hr
    by_contra hne
    -- Both `r` and `σ r` are algebraic integers and roots of `f` in `𝓞 L`.
    have hroot_r : Polynomial.aeval r fQ = 0 := (Polynomial.mem_rootSet.mp hr).2
    have hroot_sr : Polynomial.aeval (σ r) fQ = 0 :=
      (Polynomial.mem_rootSet.mp (Polynomial.rootSet_mapsTo σ.toAlgHom hr)).2
    have heval_eq : ∀ x : L, Polynomial.eval₂ (algebraMap ℤ L) x f = Polynomial.aeval x fQ := by
      intro x
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
    have hint_r : IsIntegral ℤ r := ⟨f, hf, by rw [heval_eq, hroot_r]⟩
    have hint_sr : IsIntegral ℤ (σ r) := ⟨f, hf, by rw [heval_eq, hroot_sr]⟩
    let rO : 𝓞 L := ⟨r, hint_r⟩
    let srO : 𝓞 L := ⟨σ r, hint_sr⟩
    have hneO : srO ≠ rO := fun h => hne (congrArg Subtype.val h)
    let fO : (𝓞 L)[X] := f.map (algebraMap ℤ (𝓞 L))
    have hinjO : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective _ _
    have hisRoot_r : fO.IsRoot rO := by
      apply hinjO
      rw [map_zero, ← Polynomial.eval₂_hom, Polynomial.eval₂_map]
      have : (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ L :=
        (IsScalarTower.algebraMap_eq ℤ (𝓞 L) L).symm
      rw [this, heval_eq]
      exact hroot_r
    have hisRoot_sr : fO.IsRoot srO := by
      apply hinjO
      rw [map_zero, ← Polynomial.eval₂_hom, Polynomial.eval₂_map]
      have : (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ L :=
        (IsScalarTower.algebraMap_eq ℤ (𝓞 L) L).symm
      rw [this, heval_eq]
      exact hroot_sr
    -- Factor `fO = (X - C rO) * (X - C srO) * h` in `(𝓞 L)[X]`.
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hisRoot_r
    have hgsr : g.IsRoot srO := by
      have h0 : fO.eval srO = 0 := hisRoot_sr
      rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hneO)
    obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hgsr
    have hfac : fO = (X - C rO) * (X - C srO) * h := by
      rw [hg, hh, mul_assoc]
    -- Reduce modulo `P`: since `σ` is in inertia at `P`, `srO ≡ rO (mod P)`.
    let mkP : 𝓞 L →+* (𝓞 L ⧸ P) := Ideal.Quotient.mk P
    have hmod_eq : mkP srO = mkP rO := by
      have hsub : srO - rO ∈ P := by
        have hmem := P.mem_inertia.mp hσ rO
        have hsmul : σ • rO = srO := Subtype.ext rfl
        rw [hsmul] at hmem
        exact hmem
      exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hsub)
    let fK : (𝓞 L ⧸ P)[X] := fO.map mkP
    have hsq_dvd : (X - C (mkP rO)) * (X - C (mkP rO)) ∣ fK := by
      refine ⟨h.map mkP, ?_⟩
      change fO.map mkP = (X - C (mkP rO)) * (X - C (mkP rO)) * h.map mkP
      rw [hfac, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hmod_eq]
    -- Yet `fK` is the image of `f mod p` under `ZMod p →+* (𝓞 L ⧸ P)`, hence separable!
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
    have hp0 : (p : 𝓞 L ⧸ P) = 0 := by
      have hp_mem : (p : ℤ) ∈ P.under ℤ := by rw [hunder]; exact Ideal.subset_span rfl
      have : mkP (algebraMap ℤ (𝓞 L) p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
      simpa using this
    haveI : CharP (𝓞 L ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    let φ : ZMod p →+* (𝓞 L ⧸ P) := ZMod.castHom (dvd_refl p) (𝓞 L ⧸ P)
    have hfK_eq : fK = (f.map (Int.castRingHom (ZMod p))).map φ := by
      dsimp only [fK, fO]
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact Subsingleton.elim _ _
    have hsepK : fK.Separable := by
      rw [hfK_eq]
      exact hsepP.map
    have hunit : IsUnit (X - C (mkP rO)) := hsepK.squarefree _ hsq_dvd
    exact Polynomial.not_isUnit_X_sub_C (mkP rO) hunit
  haveI : Unique (Ideal.inertia Gal(L/ℚ) P) := ⟨⟨1⟩, htriv⟩
  exact Nat.card_unique


end Sl2F23Galois
