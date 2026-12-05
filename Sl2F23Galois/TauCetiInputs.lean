/-
Inputs taken from Tau Ceti (https://github.com/TauCetiProject/TauCeti, tag `main-2026-12-03`),
restated over `ℚ` and finite fields for the `SL₂(𝔽₂₃)` Galois-realization proof.

Tau Ceti is written by AI agents and kernel-checked; how faithful its intermediate definitions
are to textbook definitions is tracked in `FIDELITY.md`. Crucially, the final target
`Sl2F23Galois.sl2_f23_isRealizable` (`Challenge.lean`) mentions only Mathlib definitions, so
once Comparator verifies `Solution.lean` against `Challenge.lean` with standard axioms, the
final theorem's soundness does not depend on any Tau Ceti definition.
-/
import Sl2F23Galois
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.BrauerTorsion
import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Cohomology
import TauCeti.FieldTheory.Finite.Irreducible.Rabin
import Mathlib.NumberTheory.NumberField.Basic

set_option autoImplicit false

namespace Sl2F23Galois

open IsDedekindDomain NumberField
open scoped NumberField Polynomial

/-! ## 1. Global Brauer group of `ℚ`: Albert–Brauer–Hasse–Noether and Reciprocity -/

/-- **Albert–Brauer–Hasse–Noether over `ℚ`** (from `TauCeti.ClassFieldTheory.brLocalization_injective`):
a Brauer class of `ℚ` that is trivial at every place is trivial. -/
theorem brauer_hasse_principle_rat :
    Function.Injective (TauCeti.ClassFieldTheory.brLocalization ℚ) :=
  TauCeti.ClassFieldTheory.brLocalization_injective ℚ

/-- **Brauer reciprocity / sum formula over `ℚ`**
(from `TauCeti.ClassFieldTheory.sumLocalInv_brLocalization_eq_zero`):
the local invariants of every global Brauer class of `ℚ` sum to `0` in `ℚ/ℤ`. -/
theorem brauer_sum_formula_rat (x : TauCeti.ClassFieldTheory.Br ℚ) :
    TauCeti.ClassFieldTheory.sumLocalInv ℚ (TauCeti.ClassFieldTheory.brLocalization ℚ x) = 0 :=
  TauCeti.ClassFieldTheory.sumLocalInv_brLocalization_eq_zero ℚ x

/-- **Reciprocity + Hasse principle over `ℚ` (omitting one finite place).**
If a global Brauer class `x ∈ Br(ℚ)` has vanishing local invariant at every infinite place and at
every finite place other than a single finite place `v₀`, then the sum formula forces the local
invariant at `v₀` to vanish as well, and Albert–Brauer–Hasse–Noether yields `x = 0`. -/
theorem brauer_eq_zero_of_except_one_finite_place
    (x : TauCeti.ClassFieldTheory.Br ℚ)
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (h_inf : ∀ w : InfinitePlace ℚ, TauCeti.ClassFieldTheory.infiniteInvAt ℚ w x = 0)
    (h_fin : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v₀ →
      TauCeti.ClassFieldTheory.finiteInvAt ℚ v x = 0) :
    x = 0 := by
  classical
  have hsupp : TauCeti.ClassFieldTheory.brauerSupport ℚ x ⊆ {v₀} := by
    intro v hv
    rw [Finset.mem_singleton]
    by_contra hne
    exact (TauCeti.ClassFieldTheory.mem_brauerSupport ℚ).mp hv (h_fin v hne)
  have hsum := TauCeti.ClassFieldTheory.sumLocalInv_brLocalization ℚ x hsupp
  rw [brauer_sum_formula_rat x, Finset.sum_singleton,
    Finset.sum_eq_zero (fun w _ => h_inf w), add_zero] at hsum
  have hv₀ : TauCeti.ClassFieldTheory.finiteInvAt ℚ v₀ x = 0 := hsum.symm
  have hall_fin : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      TauCeti.ClassFieldTheory.finiteInvAt ℚ v x = 0 := fun v => by
    by_cases hv : v = v₀
    · exact hv ▸ hv₀
    · exact h_fin v hv
  apply brauer_hasse_principle_rat
  rw [map_zero]
  refine Prod.ext (DFinsupp.ext fun v => ?_) (funext fun w => ?_)
  · simp only [TauCeti.ClassFieldTheory.brLocalization_fst_apply]
    exact (TauCeti.ClassFieldTheory.finiteInvAt_eq_zero_iff ℚ v x).mp (hall_fin v)
  · simp only [TauCeti.ClassFieldTheory.brLocalization_snd_apply]
    exact (TauCeti.ClassFieldTheory.infiniteInvAt_eq_zero_iff ℚ w x).mp (h_inf w)

/-- **Reciprocity + Hasse principle over `ℚ` (omitting the prime `2`).**
If a Brauer class `x ∈ Br(ℚ)` vanishes at the infinite place of `ℚ` and at every odd prime
(every finite place `v` with `2 ∉ v.asIdeal`), then `x = 0`. -/
theorem brauer_eq_zero_of_infinite_and_odd_vanish
    (x : TauCeti.ClassFieldTheory.Br ℚ)
    (h_inf : ∀ w : InfinitePlace ℚ, TauCeti.ClassFieldTheory.infiniteInvAt ℚ w x = 0)
    (h_odd : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∉ v.asIdeal →
      TauCeti.ClassFieldTheory.finiteInvAt ℚ v x = 0) :
    x = 0 := by
  -- Construct the unique finite place `v₂` above `2` via `Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ`.
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have h2_prime : Prime (2 : 𝓞 ℚ) := by
    have h2Z : Prime (2 : ℤ) := Int.prime_two
    have he2 : e.toMulEquiv (2 : 𝓞 ℚ) = (2 : ℤ) := map_ofNat e 2
    rw [← he2] at h2Z
    exact (MulEquiv.prime_iff e.toMulEquiv).mp h2Z
  let P₂ : Ideal (𝓞 ℚ) := Ideal.span {(2 : 𝓞 ℚ)}
  have hP₂_prime : P₂.IsPrime := (Ideal.span_singleton_prime h2_prime.ne_zero).mpr h2_prime
  have hP₂_ne_bot : P₂ ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact h2_prime.ne_zero
  let v₂ : HeightOneSpectrum (𝓞 ℚ) := ⟨P₂, hP₂_prime, hP₂_ne_bot⟩
  apply brauer_eq_zero_of_except_one_finite_place x v₂ h_inf
  intro v hv
  apply h_odd v
  intro h2mem
  have hle : P₂ ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem v.asIdeal).2 h2mem
  have hmax : P₂.IsMaximal := hP₂_prime.isMaximal hP₂_ne_bot
  have heq : P₂ = v.asIdeal := hmax.eq_of_le v.isPrime.ne_top hle
  exact hv (HeightOneSpectrum.ext heq.symm)

/-! ## 2. Kummer `2`-torsion injection `H²(G_ℚ, μ₂) ↪ Br(ℚ)` -/

/-- **Kummer injection on explicit `H²` over `ℚ`**
(from `TauCeti.explicitCoeff2_kummerShortExact_incl_injective`):
`H²(G_ℚ, μ₂) → H²(G_ℚ, (ℚˢ)ˣ)` is injective. -/
theorem explicitH2_mu2_to_units_injective_rat :
    Function.Injective
      (TauCeti.ContCohomology.explicitCoeff2 (TauCeti.AbsoluteGaloisGroup ℚ)
        (TauCeti.KummerCoeff ℚ 2)
        (TauCeti.kummerShortExact ℚ 2 (by norm_num : IsUnit (2 : ℚ))).inclDistribMulActionHom
        continuous_of_discreteTopology) :=
  TauCeti.explicitCoeff2_kummerShortExact_incl_injective ℚ (by norm_num : IsUnit (2 : ℚ))

/-- **Canonical `H²(G_ℚ, 𝔽₂) ↪ H²(G_ℚ, (ℚˢ)ˣ)`**
(from `TauCeti.h2MuToUnits_injective`). -/
theorem h2_f2_to_units_injective_rat :
    Function.Injective (TauCeti.h2MuToUnits ℚ).hom :=
  TauCeti.h2MuToUnits_injective ℚ

/-! ## 3. Embedding-problem cohomological obstruction -/

/-- **Cohomological criterion for finite embedding problems over `G_ℚ`**
(from `TauCeti.FiniteEmbeddingProblem.exists_isSolution_iff_obstruction_eq_zero`). -/
theorem embedding_solvable_iff_obstruction_eq_zero
    (P : TauCeti.FiniteEmbeddingProblem.{0, 0, 0} (TauCeti.AbsoluteGaloisGroup ℚ))
    [TopologicalSpace P.E] [DiscreteTopology P.E]
    [TopologicalSpace P.Q] [DiscreteTopology P.Q]
    (hcomm : ∀ x ∈ P.α.ker, ∀ y ∈ P.α.ker, x * y = y * x) :
    (∃ β : TauCeti.AbsoluteGaloisGroup ℚ →* P.E, P.IsSolution β) ↔
      P.obstruction hcomm = 0 :=
  P.exists_isSolution_iff_obstruction_eq_zero hcomm

/-! ## 4. Rabin irreducibility over finite fields -/

/-- **Rabin's irreducibility criterion** (from `Polynomial.rabin_iff_irreducible` in Tau Ceti):
a monic polynomial over a finite field is irreducible iff it satisfies `Polynomial.RabinCriterion`. -/
theorem rabin_irreducible_iff {F : Type*} [Field F] [Finite F] (f : F[X]) (hf : f.Monic) :
    Polynomial.RabinCriterion f ↔ Irreducible f :=
  Polynomial.rabin_iff_irreducible f hf

end Sl2F23Galois
