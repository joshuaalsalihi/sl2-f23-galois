
import Sl2F23Galois.Basic
import Sl2F23Galois.SeparableReduction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The Frobenius bridge: factorization type and decomposition-group orbits

This library module connects the factorization of a monic irreducible integer polynomial `f : ℤ[X]`
modulo a prime `p` to the permutation action of the decomposition group (and of a Frobenius element)
on the roots of `f` in its splitting field `L = (f.map (Int.castRingHom ℚ)).SplittingField`.

## Main results

### 1. Stem-field orbit lemma (arbitrary prime, ramified or unramified)

* `Sl2F23Galois.primesOverEquivCosetOrbits`: for any Galois number field `L / ℚ`, intermediate
  field `E : IntermediateField ℚ L`, prime ideal `p` of `ℤ`, and prime `P` of `𝓞 L` above `p`
  with decomposition group `D = stabilizer Gal(L/ℚ) P`, primes of `𝓞 E` above `p` correspond
  bijectively to `D`-orbits on `Gal(L/ℚ) ⧸ E.fixingSubgroup`.
* `Sl2F23Galois.ramificationIdx_eq_inertiaCosetOrbitSize` and
  `Sl2F23Galois.ramificationIdx_mul_inertiaDeg_eq_cosetOrbitSize`: for each prime
  `Q = (g⁻¹ • P).under (𝓞 E)` above `p`, we have `e(Q / ℤ) = |I · (gH)|` and
  `e(Q / ℤ) * f(Q / ℤ) = |D · (gH)|`, where `I = inertia Gal(L/ℚ) P`.
* `Sl2F23Galois.galEquivAut`, `Sl2F23Galois.cosetEquivRootSet`,
  `Sl2F23Galois.primesOverEquivOrbits`, `Sl2F23Galois.ramificationIdx_eq_inertiaOrbitSize`,
  `Sl2F23Galois.ramificationIdx_mul_inertiaDeg_eq_orbitSize`, and
  `Sl2F23Galois.residueDegree_eq_orbitSize`: the stem-field specialization for `E = ℚ⟮θ⟯` where
  `θ` is a root of an irreducible `fQ : ℚ[X]` in `L = fQ.SplittingField`, identifying cosets with
  `fQ.rootSet L`.

### 2. Kummer–Dedekind bridge and Dedekind's Frobenius theorem

* `Sl2F23Galois.orbitSizes`: the multiset of cardinalities of the orbits of a group `G` acting on
  a finite type `α`.
* `Sl2F23Galois.not_dvd_exponent_of_separable_map`: if `f : ℤ[X]` is monic, irreducible over `ℚ`,
  and `f mod p` is separable, then `p` does not divide `RingOfIntegers.exponent θ₀` for a primitive
  integral root `θ₀ : 𝓞 K`.
* `Sl2F23Galois.factorizationType_eq_orbitType`: under the same hypotheses, the multiset of
  degrees of the monic irreducible factors of `f mod p` equals `orbitSizes D (fQ.rootSet L)` for
  the decomposition group `D = stabilizer Gal(L/ℚ) P`.
* `Sl2F23Galois.isCyclic_decompositionGroup_of_separable_map`: when `f mod p` is separable, the
  decomposition group `D` is cyclic.
* `Sl2F23Galois.exists_frobenius_orbitType_eq_factorizationType` and
  `Sl2F23Galois.exists_frobenius_cycleType_eq_factorizationType`: there exists a Frobenius
  automorphism `φ ∈ Gal(L/ℚ)` whose orbit sizes (respectively, `Equiv.Perm.cycleType`) on the
  roots of `f` equal the degrees (respectively, degrees `≥ 2`) of the irreducible factors of
  `f mod p`.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false


namespace Sl2F23Galois

open Polynomial NumberField Ideal MulAction IntermediateField
open scoped NumberField Pointwise

noncomputable section

/-! ## Section 0: Orbit-size multisets -/

/-- The multiset of cardinalities of the orbits of a group `G` acting on a finite type `α`. -/
def orbitSizes (G α : Type*) [Group G] [MulAction G α] [Finite α] : Multiset ℕ := by
  classical
  haveI : Finite (MulAction.orbitRel.Quotient G α) :=
    Finite.of_surjective Quotient.mk'' (fun ω => Quotient.exists_rep ω)
  haveI : Fintype (MulAction.orbitRel.Quotient G α) := Fintype.ofFinite _
  exact (Finset.univ : Finset (MulAction.orbitRel.Quotient G α)).val.map
    (fun ω => Nat.card (MulAction.orbitRel.Quotient.orbit ω))

private theorem orbitSizes_eq_map_of_equiv {G α β : Type*} [Group G] [MulAction G α] [Finite α]
    [Fintype β] (e : β ≃ MulAction.orbitRel.Quotient G α) (g : β → ℕ)
    (hg : ∀ b, g b = Nat.card (MulAction.orbitRel.Quotient.orbit (e b))) :
    (Finset.univ : Finset β).val.map g = orbitSizes G α := by
  classical
  unfold orbitSizes
  set instQ : Fintype (MulAction.orbitRel.Quotient G α) := Fintype.ofFinite _
  have hfun : g = (fun ω => Nat.card (MulAction.orbitRel.Quotient.orbit ω)) ∘ e := funext hg
  rw [hfun, ← Multiset.map_map]
  congr 1
  have hfin : (Finset.univ.map e.toEmbedding : Finset (MulAction.orbitRel.Quotient G α)) =
      @Finset.univ _ instQ := by
    ext x
    simp
  rw [← hfin]
  rfl

private theorem finset_val_map_eq_univ_map {α β : Type*} (s : Finset α) (f : α → β) :
    s.val.map f = (Finset.univ : Finset s).val.map (fun x => f x.1) := by
  rw [Finset.univ_eq_attach]
  have h : (fun x : s => f x.1) = f ∘ Subtype.val := rfl
  rw [h, ← Multiset.map_map, Finset.attach_val, Multiset.attach_map_val]

/-! ## Section 1: Intermediate-field double-coset orbit lemma -/

section IntermediateFieldOrbits

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
variable (E : IntermediateField ℚ L)

private lemma isGaloisGroup_of_intermediateField_eq {H : Subgroup Gal(L/ℚ)}
    {E₁ E₂ : IntermediateField ℚ L} (heq : E₁ = E₂) [IsGaloisGroup H E₁ L] :
    IsGaloisGroup H E₂ L :=
  heq ▸ inferInstance

theorem isGaloisGroup_rat_ringOfIntegers :
    IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L

theorem isGaloisGroup_fixingSubgroup_ringOfIntegers :
    IsGaloisGroup E.fixingSubgroup (𝓞 E) (𝓞 L) := by
  haveI : IsGaloisGroup E.fixingSubgroup
      (FixedPoints.intermediateField (F := ℚ) (E := L) E.fixingSubgroup) L :=
    IsGaloisGroup.subgroup Gal(L/ℚ) ℚ L E.fixingSubgroup
  have hfix : (FixedPoints.intermediateField (F := ℚ) (E := L) E.fixingSubgroup) = E :=
    IsGalois.fixedField_fixingSubgroup E
  haveI : IsGaloisGroup E.fixingSubgroup E L :=
    isGaloisGroup_of_intermediateField_eq hfix
  exact IsGaloisGroup.of_isFractionRing E.fixingSubgroup (𝓞 E) (𝓞 L) E L

theorem smul_under_eq_of_mem_fixingSubgroup (h : E.fixingSubgroup) (Q : Ideal (𝓞 L)) :
    ((h : Gal(L/ℚ)) • Q).under (𝓞 E) = Q.under (𝓞 E) := by
  ext x
  simp only [Ideal.mem_under]
  constructor
  · intro hx
    have h1 := Ideal.smul_mem_pointwise_smul (h⁻¹ : Gal(L/ℚ)) (algebraMap (𝓞 E) (𝓞 L) x)
      ((h : Gal(L/ℚ)) • Q) hx
    rw [inv_smul_smul] at h1
    have hfix : (h⁻¹ : Gal(L/ℚ)) • (algebraMap (𝓞 E) (𝓞 L) x) = algebraMap (𝓞 E) (𝓞 L) x := by
      apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      change (h⁻¹ : Gal(L/ℚ)) (x : L) = (x : L)
      exact ((IntermediateField.mem_fixingSubgroup_iff E) (h⁻¹ : Gal(L/ℚ))).mp (inv_mem h.2)
        x.1.1 x.1.2
    rwa [hfix] at h1
  · intro hx
    have hfix : (h : Gal(L/ℚ)) • (algebraMap (𝓞 E) (𝓞 L) x) = algebraMap (𝓞 E) (𝓞 L) x := by
      apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      change (h : Gal(L/ℚ)) (x : L) = (x : L)
      exact ((IntermediateField.mem_fixingSubgroup_iff E) (h : Gal(L/ℚ))).mp h.2 x.1.1 x.1.2
    rw [← hfix]
    exact Ideal.smul_mem_pointwise_smul _ _ _ hx

theorem under_smul_inv_mem_primesOver (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] (g : Gal(L/ℚ)) :
    (g⁻¹ • P).under (𝓞 E) ∈ Ideal.primesOver p (𝓞 E) := by
  haveI : (g⁻¹ • P).IsPrime := Ideal.IsPrime.smul g⁻¹
  haveI : (g⁻¹ • P).LiesOver p := by
    rw [Ideal.liesOver_iff]
    have h := Ideal.LiesOver.over (P := P) (p := p)
    ext z
    simp only [Ideal.mem_under]
    constructor
    · intro hz
      rw [h] at hz
      have h2 : g⁻¹ • algebraMap ℤ (𝓞 L) z = algebraMap ℤ (𝓞 L) z := by
        apply FaithfulSMul.algebraMap_injective (𝓞 L) L
        change g⁻¹ (algebraMap ℤ L z) = algebraMap ℤ L z
        rw [IsScalarTower.algebraMap_apply ℤ ℚ L]
        exact g⁻¹.commutes _
      rw [← h2]
      exact Ideal.smul_mem_pointwise_smul _ _ _ hz
    · intro hz
      have h1 := Ideal.smul_mem_pointwise_smul g (algebraMap ℤ (𝓞 L) z) (g⁻¹ • P) hz
      rw [smul_inv_smul] at h1
      have h2 : g • algebraMap ℤ (𝓞 L) z = algebraMap ℤ (𝓞 L) z := by
        apply FaithfulSMul.algebraMap_injective (𝓞 L) L
        change g (algebraMap ℤ L z) = algebraMap ℤ L z
        rw [IsScalarTower.algebraMap_apply ℤ ℚ L]
        exact g.commutes _
      rw [h2] at h1
      rw [h]
      exact h1
  refine ⟨Ideal.IsPrime.under (𝓞 E) (g⁻¹ • P), ?_⟩
  rw [Ideal.liesOver_iff, Ideal.under_under]
  exact Ideal.LiesOver.over (P := g⁻¹ • P) (p := p)

/-- For a Galois number field `L / ℚ`, an intermediate field `E`, a prime ideal `p` of `ℤ`, and a
prime `P` of `𝓞 L` lying over `p` with decomposition group `D = stabilizer Gal(L/ℚ) P`, the map
`g ↦ (g⁻¹ • P).under (𝓞 E)` induces a bijection between the `D`-orbits on
`Gal(L/ℚ) ⧸ E.fixingSubgroup` and `Ideal.primesOver p (𝓞 E)`. -/
def primesOverEquivCosetOrbits (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    Ideal.primesOver p (𝓞 E) ≃
      MulAction.orbitRel.Quotient (MulAction.stabilizer Gal(L/ℚ) P)
        (Gal(L/ℚ) ⧸ E.fixingSubgroup) := by
  let D := MulAction.stabilizer Gal(L/ℚ) P
  let H := E.fixingSubgroup
  let onCoset : Gal(L/ℚ) ⧸ H → Ideal.primesOver p (𝓞 E) :=
    Quotient.lift
      (fun g : Gal(L/ℚ) =>
        ⟨(g⁻¹ • P).under (𝓞 E), under_smul_inv_mem_primesOver E p P g⟩)
      (by
        intro g₁ g₂ hrel
        have hmem : g₁⁻¹ * g₂ ∈ H := (QuotientGroup.leftRel_apply (s := H)).mp hrel
        apply Subtype.ext
        change (g₁⁻¹ • P).under (𝓞 E) = (g₂⁻¹ • P).under (𝓞 E)
        have h : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        rw [h, mul_inv_rev, mul_smul]
        exact (smul_under_eq_of_mem_fixingSubgroup E ⟨(g₁⁻¹ * g₂)⁻¹, inv_mem hmem⟩ (g₁⁻¹ • P)).symm)
  let toPrime : MulAction.orbitRel.Quotient D (Gal(L/ℚ) ⧸ H) → Ideal.primesOver p (𝓞 E) :=
    Quotient.lift onCoset (by
      intro x₁ x₂ ⟨⟨d, hd⟩, hdx⟩
      induction x₂ using Quotient.inductionOn' with
      | h g =>
        subst hdx
        change onCoset ((d * g : Gal(L/ℚ)) : Gal(L/ℚ) ⧸ H) = onCoset (g : Gal(L/ℚ) ⧸ H)
        apply Subtype.ext
        change ((d * g)⁻¹ • P).under (𝓞 E) = (g⁻¹ • P).under (𝓞 E)
        rw [mul_inv_rev, mul_smul]
        have hdinv : d⁻¹ • P = P := (inv_mem (G := Gal(L/ℚ)) hd : d⁻¹ ∈ D)
        rw [hdinv])
  have hbij : Function.Bijective toPrime := by
    haveI : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := isGaloisGroup_rat_ringOfIntegers
    haveI : IsGaloisGroup H (𝓞 E) (𝓞 L) := isGaloisGroup_fixingSubgroup_ringOfIntegers E
    constructor
    · intro ω₁ ω₂ heq
      induction ω₁ using Quotient.inductionOn' with
      | h x₁ =>
        induction ω₂ using Quotient.inductionOn' with
        | h x₂ =>
          induction x₁ using Quotient.inductionOn' with
          | h g₁ =>
            induction x₂ using Quotient.inductionOn' with
            | h g₂ =>
              have hunder : (g₁⁻¹ • P).under (𝓞 E) = (g₂⁻¹ • P).under (𝓞 E) :=
                congrArg Subtype.val heq
              set Q := (g₁⁻¹ • P).under (𝓞 E)
              haveI : (g₁⁻¹ • P).IsPrime := Ideal.IsPrime.smul g₁⁻¹
              haveI : (g₂⁻¹ • P).IsPrime := Ideal.IsPrime.smul g₂⁻¹
              haveI : (g₁⁻¹ • P).LiesOver Q := ⟨rfl⟩
              haveI : (g₂⁻¹ • P).LiesOver Q := ⟨hunder⟩
              obtain ⟨⟨h, hh⟩, hsmul⟩ :=
                Ideal.exists_smul_eq_of_isGaloisGroup Q (g₂⁻¹ • P) (g₁⁻¹ • P) H
              have hsmul' : h • (g₂⁻¹ • P) = g₁⁻¹ • P := hsmul
              have hdmem : g₁ * h * g₂⁻¹ ∈ D := by
                change (g₁ * h * g₂⁻¹) • P = P
                rw [mul_smul, mul_smul, hsmul', smul_inv_smul]
              apply Quotient.sound'
              refine ⟨⟨g₁ * h * g₂⁻¹, hdmem⟩, ?_⟩
              change ((g₁ * h * g₂⁻¹ * g₂ : Gal(L/ℚ)) : Gal(L/ℚ) ⧸ H) =
                (g₁ : Gal(L/ℚ) ⧸ H)
              rw [mul_assoc, inv_mul_cancel, mul_one]
              exact QuotientGroup.eq.mpr (by
                have : (g₁ * h)⁻¹ * g₁ = h⁻¹ := by group
                rw [this]
                exact inv_mem hh)
    · intro ⟨Q, hQprime, hQlies⟩
      haveI := hQprime
      haveI := hQlies
      obtain ⟨⟨P', hP'prime, hP'lies⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) Q
      haveI := hP'prime
      haveI := hP'lies
      haveI : P'.LiesOver p := Ideal.LiesOver.trans P' Q p
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P P' Gal(L/ℚ)
      refine ⟨Quotient.mk'' ((g⁻¹ : Gal(L/ℚ)) : Gal(L/ℚ) ⧸ H), ?_⟩
      apply Subtype.ext
      change (((g⁻¹)⁻¹ • P).under (𝓞 E)) = Q
      rw [inv_inv, hg]
      exact (Ideal.LiesOver.over (P := P') (p := Q)).symm
  exact (Equiv.ofBijective toPrime hbij).symm

@[simp]
theorem primesOverEquivCosetOrbits_symm_mk (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] (g : Gal(L/ℚ)) :
    ((primesOverEquivCosetOrbits E p P).symm
      (Quotient.mk'' (g : Gal(L/ℚ) ⧸ E.fixingSubgroup)) : Ideal (𝓞 E)) =
      (g⁻¹ • P).under (𝓞 E) :=
  rfl

private lemma stabilizer_coset_card_eq_inertia (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] (g : Gal(L/ℚ)) :
    Nat.card (MulAction.stabilizer (Ideal.inertia Gal(L/ℚ) P)
      (g : Gal(L/ℚ) ⧸ E.fixingSubgroup)) =
      Nat.card (Ideal.inertia E.fixingSubgroup (g⁻¹ • P)) := by
  let I := Ideal.inertia Gal(L/ℚ) P
  let H := E.fixingSubgroup
  refine Nat.card_congr
    { toFun := fun ⟨⟨σ, hσ⟩, hstab⟩ =>
        have hmemH : g⁻¹ * σ * g ∈ H := by
          have heq : ((σ * g : Gal(L/ℚ)) : Gal(L/ℚ) ⧸ H) = (g : Gal(L/ℚ) ⧸ H) := hstab
          have hrel := QuotientGroup.eq.mp heq
          have : g⁻¹ * σ * g = ((σ * g)⁻¹ * g)⁻¹ := by group
          rw [this]
          exact inv_mem hrel
        have hmemI : (⟨g⁻¹ * σ * g, hmemH⟩ : H) ∈ Ideal.inertia H (g⁻¹ • P) := by
          rw [Ideal.mem_inertia]
          intro x
          have h1 : σ • (g • x) - g • x ∈ P := (Ideal.mem_inertia.mp hσ) (g • x)
          have h2 : g⁻¹ • (σ • (g • x) - g • x) ∈ g⁻¹ • P :=
            Ideal.smul_mem_pointwise_smul _ _ _ h1
          have h3 : g⁻¹ • (σ • (g • x) - g • x) = (g⁻¹ * σ * g) • x - x := by
            apply Subtype.ext
            change (g⁻¹ : L ≃ₐ[ℚ] L) (σ (g x) - g x) = (g⁻¹ * σ * g : L ≃ₐ[ℚ] L) x - x
            simp [map_sub]
          rw [h3] at h2
          exact h2
        ⟨⟨g⁻¹ * σ * g, hmemH⟩, hmemI⟩
      invFun := fun ⟨⟨h, hh⟩, hinert⟩ =>
        have hmemI : g * h * g⁻¹ ∈ I := by
          rw [Ideal.mem_inertia]
          intro x
          have h1 : h • (g⁻¹ • x) - g⁻¹ • x ∈ g⁻¹ • P :=
            (Ideal.mem_inertia.mp hinert) (g⁻¹ • x)
          have h2 : g • (h • (g⁻¹ • x) - g⁻¹ • x) ∈ g • (g⁻¹ • P) :=
            Ideal.smul_mem_pointwise_smul _ _ _ h1
          rw [smul_inv_smul] at h2
          have h3 : g • (h • (g⁻¹ • x) - g⁻¹ • x) = (g * h * g⁻¹) • x - x := by
            apply Subtype.ext
            change (g : L ≃ₐ[ℚ] L) (h (g⁻¹ x) - g⁻¹ x) = (g * h * g⁻¹ : L ≃ₐ[ℚ] L) x - x
            simp [map_sub]
          rw [h3] at h2
          exact h2
        have hstab : (⟨g * h * g⁻¹, hmemI⟩ : I) • (g : Gal(L/ℚ) ⧸ H) = (g : Gal(L/ℚ) ⧸ H) := by
          change ((g * h * g⁻¹ * g : Gal(L/ℚ)) : Gal(L/ℚ) ⧸ H) = (g : Gal(L/ℚ) ⧸ H)
          rw [mul_assoc, inv_mul_cancel, mul_one]
          exact QuotientGroup.eq.mpr (by
            have : (g * h)⁻¹ * g = h⁻¹ := by group
            rw [this]
            exact inv_mem hh)
        ⟨⟨g * h * g⁻¹, hmemI⟩, hstab⟩
      left_inv := fun ⟨⟨σ, _⟩, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; group
      right_inv := fun ⟨⟨h, _⟩, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; group }

private lemma stabilizer_coset_card_eq_decomp (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] (g : Gal(L/ℚ)) :
    Nat.card (MulAction.stabilizer (MulAction.stabilizer Gal(L/ℚ) P)
      (g : Gal(L/ℚ) ⧸ E.fixingSubgroup)) =
      Nat.card (MulAction.stabilizer E.fixingSubgroup (g⁻¹ • P)) := by
  let D := MulAction.stabilizer Gal(L/ℚ) P
  let H := E.fixingSubgroup
  refine Nat.card_congr
    { toFun := fun ⟨⟨σ, hσ⟩, hstab⟩ =>
        have hmemH : g⁻¹ * σ * g ∈ H := by
          have heq : ((σ * g : Gal(L/ℚ)) : Gal(L/ℚ) ⧸ H) = (g : Gal(L/ℚ) ⧸ H) := hstab
          have hrel := QuotientGroup.eq.mp heq
          have : g⁻¹ * σ * g = ((σ * g)⁻¹ * g)⁻¹ := by group
          rw [this]
          exact inv_mem hrel
        have hmemD : (⟨g⁻¹ * σ * g, hmemH⟩ : H) ∈ MulAction.stabilizer H (g⁻¹ • P) := by
          change (g⁻¹ * σ * g) • (g⁻¹ • P) = g⁻¹ • P
          rw [mul_smul, mul_smul, smul_inv_smul]
          have hσP : σ • P = P := hσ
          rw [hσP]
        ⟨⟨g⁻¹ * σ * g, hmemH⟩, hmemD⟩
      invFun := fun ⟨⟨h, hh⟩, hdec⟩ =>
        have hmemD : g * h * g⁻¹ ∈ D := by
          change (g * h * g⁻¹) • P = P
          have hhP : h • (g⁻¹ • P) = g⁻¹ • P := hdec
          rw [mul_smul, mul_smul, hhP, smul_inv_smul]
        have hstab : (⟨g * h * g⁻¹, hmemD⟩ : D) • (g : Gal(L/ℚ) ⧸ H) = (g : Gal(L/ℚ) ⧸ H) := by
          change ((g * h * g⁻¹ * g : Gal(L/ℚ)) : Gal(L/ℚ) ⧸ H) = (g : Gal(L/ℚ) ⧸ H)
          rw [mul_assoc, inv_mul_cancel, mul_one]
          exact QuotientGroup.eq.mpr (by
            have : (g * h)⁻¹ * g = h⁻¹ := by group
            rw [this]
            exact inv_mem hh)
        ⟨⟨g * h * g⁻¹, hmemD⟩, hstab⟩
      left_inv := fun ⟨⟨σ, _⟩, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; group
      right_inv := fun ⟨⟨h, _⟩, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; group }

private lemma card_inertia_smul (P : Ideal (𝓞 L)) (g : Gal(L/ℚ)) :
    Nat.card (Ideal.inertia Gal(L/ℚ) (g⁻¹ • P)) = Nat.card (Ideal.inertia Gal(L/ℚ) P) := by
  refine Nat.card_congr
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨g * σ * g⁻¹, by
          rw [Ideal.mem_inertia]
          intro x
          have h1 : σ • (g⁻¹ • x) - g⁻¹ • x ∈ g⁻¹ • P := (Ideal.mem_inertia.mp hσ) (g⁻¹ • x)
          have h2 : g • (σ • (g⁻¹ • x) - g⁻¹ • x) ∈ g • (g⁻¹ • P) :=
            Ideal.smul_mem_pointwise_smul _ _ _ h1
          rw [smul_inv_smul] at h2
          have h3 : g • (σ • (g⁻¹ • x) - g⁻¹ • x) = (g * σ * g⁻¹) • x - x := by
            apply Subtype.ext
            change (g : L ≃ₐ[ℚ] L) (σ (g⁻¹ x) - g⁻¹ x) = (g * σ * g⁻¹ : L ≃ₐ[ℚ] L) x - x
            simp [map_sub]
          rw [h3] at h2
          exact h2⟩
      invFun := fun ⟨τ, hτ⟩ =>
        ⟨g⁻¹ * τ * g, by
          rw [Ideal.mem_inertia]
          intro x
          have h1 : τ • (g • x) - g • x ∈ P := (Ideal.mem_inertia.mp hτ) (g • x)
          have h2 : g⁻¹ • (τ • (g • x) - g • x) ∈ g⁻¹ • P :=
            Ideal.smul_mem_pointwise_smul _ _ _ h1
          have h3 : g⁻¹ • (τ • (g • x) - g • x) = (g⁻¹ * τ * g) • x - x := by
            apply Subtype.ext
            change (g⁻¹ : L ≃ₐ[ℚ] L) (τ (g x) - g x) = (g⁻¹ * τ * g : L ≃ₐ[ℚ] L) x - x
            simp [map_sub]
          rw [h3] at h2
          exact h2⟩
      left_inv := fun ⟨σ, _⟩ => by apply Subtype.ext; group
      right_inv := fun ⟨τ, _⟩ => by apply Subtype.ext; group }

private lemma card_stabilizer_smul (P : Ideal (𝓞 L)) (g : Gal(L/ℚ)) :
    Nat.card (MulAction.stabilizer Gal(L/ℚ) (g⁻¹ • P)) =
      Nat.card (MulAction.stabilizer Gal(L/ℚ) P) := by
  refine Nat.card_congr
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨g * σ * g⁻¹, by
          change (g * σ * g⁻¹) • P = P
          have hσP : σ • (g⁻¹ • P) = g⁻¹ • P := hσ
          rw [mul_smul, mul_smul, hσP, smul_inv_smul]⟩
      invFun := fun ⟨τ, hτ⟩ =>
        ⟨g⁻¹ * τ * g, by
          change (g⁻¹ * τ * g) • (g⁻¹ • P) = g⁻¹ • P
          have hτP : τ • P = P := hτ
          rw [mul_smul, mul_smul, smul_inv_smul, hτP]⟩
      left_inv := fun ⟨σ, _⟩ => by apply Subtype.ext; group
      right_inv := fun ⟨τ, _⟩ => by apply Subtype.ext; group }

/-- For a prime `Q = (g⁻¹ • P).under (𝓞 E)` of an intermediate field `E` above a nonzero prime
ideal `p` of `ℤ`, its ramification index over `ℤ` equals the cardinality of the inertia-group
orbit `I · (gH)` on `Gal(L/ℚ) ⧸ E.fixingSubgroup`. -/
theorem ramificationIdx_eq_inertiaCosetOrbitSize (p : Ideal ℤ) [p.IsPrime] [NeZero p]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] (g : Gal(L/ℚ)) :
    ((g⁻¹ • P).under (𝓞 E)).ramificationIdx ℤ =
      Nat.card (MulAction.orbit (Ideal.inertia Gal(L/ℚ) P)
        (g : Gal(L/ℚ) ⧸ E.fixingSubgroup)) := by
  haveI : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := isGaloisGroup_rat_ringOfIntegers
  haveI : IsGaloisGroup E.fixingSubgroup (𝓞 E) (𝓞 L) :=
    isGaloisGroup_fixingSubgroup_ringOfIntegers E
  set P' := g⁻¹ • P
  set Q := P'.under (𝓞 E)
  have hQmem := under_smul_inv_mem_primesOver E p P g
  haveI : Q.IsPrime := hQmem.1
  haveI : Q.LiesOver p := hQmem.2
  haveI : P'.IsPrime := Ideal.IsPrime.smul g⁻¹
  haveI : P'.LiesOver Q := ⟨rfl⟩
  haveI : P'.LiesOver p := Ideal.LiesOver.trans P' Q p
  haveI : P.IsMaximal := ‹P.IsPrime›.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := p) (NeZero.ne p) P)
  haveI : P'.IsMaximal := ‹P'.IsPrime›.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := p) (NeZero.ne p) P')
  haveI : Q.IsMaximal := ‹Q.IsPrime›.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := p) (NeZero.ne p) Q)
  have htow : Q.ramificationIdx ℤ * P'.ramificationIdx (𝓞 E) = P'.ramificationIdx ℤ :=
    (Ideal.ramificationIdx_tower (R := ℤ) Q P').symm
  have hG : Nat.card (Ideal.inertia Gal(L/ℚ) P') = P'.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ)) p P',
      Ideal.ramificationIdxIn_eq_ramificationIdx p P' Gal(L/ℚ)]
  have hH : Nat.card (Ideal.inertia E.fixingSubgroup P') = P'.ramificationIdx (𝓞 E) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := E.fixingSubgroup) Q P',
      Ideal.ramificationIdxIn_eq_ramificationIdx Q P' E.fixingSubgroup]
  have horb := Nat.card_congr
    (MulAction.orbitProdStabilizerEquivGroup (Ideal.inertia Gal(L/ℚ) P)
      (g : Gal(L/ℚ) ⧸ E.fixingSubgroup))
  rw [Nat.card_prod, stabilizer_coset_card_eq_inertia E p P g, hH, ← card_inertia_smul P g, hG,
    ← htow] at horb
  have hpos : 0 < P'.ramificationIdx (𝓞 E) := by
    rw [← hH]; exact Nat.card_pos
  exact mul_right_cancel₀ hpos.ne' horb.symm

/-- For a prime `Q = (g⁻¹ • P).under (𝓞 E)` of an intermediate field `E` above a nonzero prime
ideal `p` of `ℤ`, the product `e(Q / ℤ) * f(Q / ℤ)` equals the cardinality of the
decomposition-group orbit `D · (gH)` on `Gal(L/ℚ) ⧸ E.fixingSubgroup`. -/
theorem ramificationIdx_mul_inertiaDeg_eq_cosetOrbitSize (p : Ideal ℤ) [p.IsPrime] [NeZero p]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] (g : Gal(L/ℚ)) :
    ((g⁻¹ • P).under (𝓞 E)).ramificationIdx ℤ * ((g⁻¹ • P).under (𝓞 E)).inertiaDeg ℤ =
      Nat.card (MulAction.orbit (MulAction.stabilizer Gal(L/ℚ) P)
        (g : Gal(L/ℚ) ⧸ E.fixingSubgroup)) := by
  haveI : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := isGaloisGroup_rat_ringOfIntegers
  haveI : IsGaloisGroup E.fixingSubgroup (𝓞 E) (𝓞 L) :=
    isGaloisGroup_fixingSubgroup_ringOfIntegers E
  set P' := g⁻¹ • P
  set Q := P'.under (𝓞 E)
  have hQmem := under_smul_inv_mem_primesOver E p P g
  haveI : Q.IsPrime := hQmem.1
  haveI : Q.LiesOver p := hQmem.2
  haveI : P'.IsPrime := Ideal.IsPrime.smul g⁻¹
  haveI : P'.LiesOver Q := ⟨rfl⟩
  haveI : P'.LiesOver p := Ideal.LiesOver.trans P' Q p
  haveI : P.IsMaximal := ‹P.IsPrime›.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := p) (NeZero.ne p) P)
  haveI : P'.IsMaximal := ‹P'.IsPrime›.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := p) (NeZero.ne p) P')
  haveI : Q.IsMaximal := ‹Q.IsPrime›.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := p) (NeZero.ne p) Q)
  have htow_e : Q.ramificationIdx ℤ * P'.ramificationIdx (𝓞 E) = P'.ramificationIdx ℤ :=
    (Ideal.ramificationIdx_tower (R := ℤ) Q P').symm
  have htow_f : Q.inertiaDeg ℤ * P'.inertiaDeg (𝓞 E) = P'.inertiaDeg ℤ :=
    (Ideal.inertiaDeg_tower (R := ℤ) Q P').symm
  have hG : Nat.card (MulAction.stabilizer Gal(L/ℚ) P') =
      P'.ramificationIdx ℤ * P'.inertiaDeg ℤ := by
    rw [Ideal.card_stabilizer_eq (G := Gal(L/ℚ)) p P',
      Ideal.ramificationIdxIn_eq_ramificationIdx p P' Gal(L/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg p P' Gal(L/ℚ)]
  have hH : Nat.card (MulAction.stabilizer E.fixingSubgroup P') =
      P'.ramificationIdx (𝓞 E) * P'.inertiaDeg (𝓞 E) := by
    have h1 := Ideal.card_stabilizer_eq (G := E.fixingSubgroup) Q P'
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx Q P' E.fixingSubgroup,
      Ideal.inertiaDegIn_eq_inertiaDeg Q P' E.fixingSubgroup] at h1
    refine (Nat.card_congr ?_).trans h1
    exact Equiv.subtypeEquivRight (fun _ => by
      simp only [MulAction.mem_stabilizer_iff]
      rfl)
  have horb := Nat.card_congr
    (MulAction.orbitProdStabilizerEquivGroup (MulAction.stabilizer Gal(L/ℚ) P)
      (g : Gal(L/ℚ) ⧸ E.fixingSubgroup))
  rw [Nat.card_prod, stabilizer_coset_card_eq_decomp E p P g, hH, ← card_stabilizer_smul P g, hG,
    ← htow_e, ← htow_f] at horb
  have hmul : (Q.ramificationIdx ℤ * P'.ramificationIdx (𝓞 E)) *
      (Q.inertiaDeg ℤ * P'.inertiaDeg (𝓞 E)) =
      (Q.ramificationIdx ℤ * Q.inertiaDeg ℤ) *
      (P'.ramificationIdx (𝓞 E) * P'.inertiaDeg (𝓞 E)) := by ring
  rw [hmul] at horb
  have hpos : 0 < P'.ramificationIdx (𝓞 E) * P'.inertiaDeg (𝓞 E) := by
    rw [← hH]; exact Nat.card_pos
  exact mul_right_cancel₀ hpos.ne' horb.symm

end IntermediateFieldOrbits

/-! ## Section 2: Stem-field orbit lemma on roots -/

section StemFieldOrbits

variable {fQ : ℚ[X]}

/-- The canonical group isomorphism identifying `p.Gal` with `Gal(p.SplittingField/K)`. -/
def galEquivAut {K : Type*} [Field K] (p : K[X]) :
    p.Gal ≃* Gal(p.SplittingField/K) where
  toFun σ := σ
  invFun σ := σ
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The Galois-equivariant bijection between cosets
`Gal(fQ.SplittingField/ℚ) ⧸ ℚ⟮θ⟯.fixingSubgroup` and the root set `fQ.rootSet fQ.SplittingField`,
sending `g H ↦ g • θ`. -/
def cosetEquivRootSet (hirr : Irreducible fQ) (θ : fQ.rootSet fQ.SplittingField) :
    Gal(fQ.SplittingField/ℚ) ⧸ (ℚ⟮(θ : fQ.SplittingField)⟯).fixingSubgroup ≃
      fQ.rootSet fQ.SplittingField := by
  let L := fQ.SplittingField
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr.separable
  have hstab : ∀ g : Gal(L/ℚ), (galEquivAut fQ).symm g • θ = θ ↔
      g ∈ (ℚ⟮(θ : L)⟯).fixingSubgroup := by
    intro g
    rw [Subtype.ext_iff, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hg x hx
      have hfix : Set.EqOn (g.toAlgHom : L →ₐ[ℚ] L) (AlgHom.id ℚ L) {(θ : L)} := by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact hg
      let Eeq : IntermediateField ℚ L :=
        { AlgHom.equalizer g.toAlgHom (AlgHom.id ℚ L) with
          inv_mem' := fun x (hx : g x = x) => by
            change g x⁻¹ = x⁻¹
            rw [map_inv₀, hx] }
      have hsub : ℚ⟮(θ : L)⟯ ≤ Eeq := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact hfix hy
      exact hsub hx
    · intro hg
      exact hg (θ : L) (IntermediateField.mem_adjoin_simple_self ℚ (θ : L))
  have htrans : ∀ x y : fQ.rootSet L, ∃ g : Gal(L/ℚ), (galEquivAut fQ).symm g • x = y := by
    intro x y
    have hmin : minpoly ℚ (x : L) = minpoly ℚ (y : L) := by
      have hx : aeval (x : L) fQ = 0 := (Polynomial.mem_rootSet.mp x.2).2
      have hy : aeval (y : L) fQ = 0 := (Polynomial.mem_rootSet.mp y.2).2
      have hx_int : IsIntegral ℚ (x : L) :=
        ⟨fQ * C fQ.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hirr.ne_zero,
          by rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def, hx, zero_mul]⟩
      have hy_int : IsIntegral ℚ (y : L) :=
        ⟨fQ * C fQ.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hirr.ne_zero,
          by rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def, hy, zero_mul]⟩
      have hdx : minpoly ℚ (x : L) ∣ fQ := minpoly.dvd ℚ (x : L) hx
      have hdy : minpoly ℚ (y : L) ∣ fQ := minpoly.dvd ℚ (y : L) hy
      have hax : Associated (minpoly ℚ (x : L)) fQ :=
        ((hirr.dvd_iff.mp hdx).resolve_left (minpoly.irreducible hx_int).not_isUnit).symm
      have hay : Associated (minpoly ℚ (y : L)) fQ :=
        ((hirr.dvd_iff.mp hdy).resolve_left (minpoly.irreducible hy_int).not_isUnit).symm
      exact Polynomial.eq_of_monic_of_associated (minpoly.monic hx_int) (minpoly.monic hy_int)
        (hax.trans hay.symm)
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (E := L)).mp hmin.symm
    exact ⟨g, Subtype.ext hg⟩
  let toRoot : Gal(L/ℚ) ⧸ (ℚ⟮(θ : L)⟯).fixingSubgroup → fQ.rootSet L :=
    Quotient.lift (fun g : Gal(L/ℚ) => (galEquivAut fQ).symm g • θ) (by
      intro g₁ g₂ hrel
      have hmem : g₁⁻¹ * g₂ ∈ (ℚ⟮(θ : L)⟯).fixingSubgroup :=
        (QuotientGroup.leftRel_apply (s := (ℚ⟮(θ : L)⟯).fixingSubgroup)).mp hrel
      have h1 : (galEquivAut fQ).symm (g₁⁻¹ * g₂) • θ = θ := (hstab _).mpr hmem
      calc (galEquivAut fQ).symm g₁ • θ
          = (galEquivAut fQ).symm g₁ • ((galEquivAut fQ).symm (g₁⁻¹ * g₂) • θ) := by rw [h1]
        _ = (galEquivAut fQ).symm g₂ • θ := by rw [← mul_smul, ← map_mul, mul_inv_cancel_left])
  refine Equiv.ofBijective toRoot ⟨?_, ?_⟩
  · intro x₁ x₂ heq
    induction x₁ using Quotient.inductionOn' with
    | h g₁ =>
      induction x₂ using Quotient.inductionOn' with
      | h g₂ =>
        change (galEquivAut fQ).symm g₁ • θ = (galEquivAut fQ).symm g₂ • θ at heq
        apply QuotientGroup.eq.mpr
        rw [← hstab, map_mul, map_inv, mul_smul, ← heq, inv_smul_smul]
  · intro r
    obtain ⟨g, hg⟩ := htrans θ r
    exact ⟨(g : Gal(L/ℚ) ⧸ (ℚ⟮(θ : L)⟯).fixingSubgroup), hg⟩

theorem cosetEquivRootSet_mk (hirr : Irreducible fQ) (θ : fQ.rootSet fQ.SplittingField)
    (g : Gal(fQ.SplittingField/ℚ)) :
    cosetEquivRootSet hirr θ
      (g : Gal(fQ.SplittingField/ℚ) ⧸ (ℚ⟮(θ : fQ.SplittingField)⟯).fixingSubgroup) =
      (galEquivAut fQ).symm g • θ :=
  rfl

theorem cosetEquivRootSet_smul (hirr : Irreducible fQ) (θ : fQ.rootSet fQ.SplittingField)
    (g : Gal(fQ.SplittingField/ℚ))
    (x : Gal(fQ.SplittingField/ℚ) ⧸ (ℚ⟮(θ : fQ.SplittingField)⟯).fixingSubgroup) :
    cosetEquivRootSet hirr θ (g • x) = (galEquivAut fQ).symm g • cosetEquivRootSet hirr θ x := by
  induction x using Quotient.inductionOn' with
  | h k =>
    change cosetEquivRootSet hirr θ ((g * k : Gal(fQ.SplittingField/ℚ)) : _) =
      (galEquivAut fQ).symm g • ((galEquivAut fQ).symm k • θ)
    rw [cosetEquivRootSet_mk, map_mul, mul_smul]

private lemma mem_stabilizer_galEquivAut {P : Ideal (𝓞 fQ.SplittingField)} {σ : fQ.Gal} :
    galEquivAut fQ σ ∈ MulAction.stabilizer Gal(fQ.SplittingField/ℚ) P ↔
      σ ∈ MulAction.stabilizer fQ.Gal P := by
  simp only [MulAction.mem_stabilizer_iff]
  rfl

private lemma mem_inertia_galEquivAut {P : Ideal (𝓞 fQ.SplittingField)} {σ : fQ.Gal} :
    galEquivAut fQ σ ∈ Ideal.inertia Gal(fQ.SplittingField/ℚ) P ↔
      σ ∈ Ideal.inertia fQ.Gal P := by
  simp only [Ideal.mem_inertia]
  rfl

/-- **Stem-field orbit bijection.** For an irreducible polynomial `fQ : ℚ[X]`, a root
`θ` in `L = fQ.SplittingField`, a prime ideal `p` of `ℤ`, and a prime `P` of `𝓞 L` above `p`
with decomposition group `D = stabilizer fQ.Gal P`, primes of `𝓞 ℚ⟮θ⟯` above `p` correspond
bijectively to `D`-orbits on `fQ.rootSet L`. -/
def primesOverEquivOrbits (hirr : Irreducible fQ) (θ : fQ.rootSet fQ.SplittingField)
    (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 fQ.SplittingField)) [P.IsPrime] [P.LiesOver p] :
    Ideal.primesOver p (𝓞 ℚ⟮(θ : fQ.SplittingField)⟯) ≃
      MulAction.orbitRel.Quotient (MulAction.stabilizer fQ.Gal P)
        (fQ.rootSet fQ.SplittingField) := by
  let L := fQ.SplittingField
  haveI : NumberField L := {}
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr.separable
  let eRoot := cosetEquivRootSet hirr θ
  let eOrb : MulAction.orbitRel.Quotient (MulAction.stabilizer Gal(L/ℚ) P)
        (Gal(L/ℚ) ⧸ (ℚ⟮(θ : L)⟯).fixingSubgroup) ≃
      MulAction.orbitRel.Quotient (MulAction.stabilizer fQ.Gal P) (fQ.rootSet L) :=
    Quotient.congr eRoot (by
      intro x y
      constructor
      · rintro ⟨⟨d, hd⟩, hdy⟩
        have hd' : (galEquivAut fQ).symm d ∈ MulAction.stabilizer fQ.Gal P :=
          mem_stabilizer_galEquivAut.mp (by rwa [MulEquiv.apply_symm_apply])
        refine ⟨⟨(galEquivAut fQ).symm d, hd'⟩, ?_⟩
        change (galEquivAut fQ).symm d • eRoot y = eRoot x
        rw [← cosetEquivRootSet_smul hirr θ d y]
        exact congrArg eRoot hdy
      · rintro ⟨⟨d, hd⟩, hd_eq⟩
        refine ⟨⟨galEquivAut fQ d, mem_stabilizer_galEquivAut.mpr hd⟩, eRoot.injective ?_⟩
        change eRoot (galEquivAut fQ d • y) = eRoot x
        rw [cosetEquivRootSet_smul, MulEquiv.symm_apply_apply]
        exact hd_eq)
  exact (primesOverEquivCosetOrbits ℚ⟮(θ : L)⟯ p P).trans eOrb

private lemma card_orbit_equiv {G₁ G₂ α β : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ α] [MulAction G₂ β] (eG : G₁ ≃* G₂) (e : α ≃ β)
    (he : ∀ (g : G₁) (a : α), e (g • a) = eG g • e a) (a : α) :
    Nat.card (MulAction.orbit G₂ (e a)) = Nat.card (MulAction.orbit G₁ a) := by
  refine Nat.card_congr
    { toFun := fun ⟨y, hy⟩ =>
        ⟨e.symm y, by
          obtain ⟨g, rfl⟩ := hy
          refine ⟨eG.symm g, e.injective ?_⟩
          rw [e.apply_symm_apply, he, eG.apply_symm_apply]⟩
      invFun := fun ⟨x, hx⟩ =>
        ⟨e x, by
          obtain ⟨g, rfl⟩ := hx
          exact ⟨eG g, (he g a).symm⟩⟩
      left_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x) }

/-- **Ramification index = inertia orbit size.** For any prime `Q` of `𝓞 ℚ⟮θ⟯` above a nonzero
prime `p` of `ℤ`, if `Q` corresponds via `primesOverEquivOrbits` to the `D`-orbit of a root `r`,
then `Q.ramificationIdx ℤ` equals the cardinality of the inertia-group orbit `I · r`. -/
theorem ramificationIdx_eq_inertiaOrbitSize (hirr : Irreducible fQ)
    (θ : fQ.rootSet fQ.SplittingField)
    (p : Ideal ℤ) [p.IsPrime] [NeZero p]
    (P : Ideal (𝓞 fQ.SplittingField)) [P.IsPrime] [P.LiesOver p]
    (Q : Ideal.primesOver p (𝓞 ℚ⟮(θ : fQ.SplittingField)⟯))
    (r : fQ.rootSet fQ.SplittingField)
    (hr : r ∈ MulAction.orbitRel.Quotient.orbit (primesOverEquivOrbits hirr θ p P Q)) :
    (Q : Ideal (𝓞 ℚ⟮(θ : fQ.SplittingField)⟯)).ramificationIdx ℤ =
      Nat.card (MulAction.orbit (Ideal.inertia fQ.Gal P) r) := by
  let L := fQ.SplittingField
  haveI : NumberField L := {}
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr.separable
  obtain ⟨x, hx⟩ := (cosetEquivRootSet hirr θ).surjective r
  induction x using Quotient.inductionOn' with
  | h g =>
    have hQeq : (Q : Ideal (𝓞 ℚ⟮(θ : L)⟯)) = (g⁻¹ • P).under (𝓞 ℚ⟮(θ : L)⟯) := by
      have h1 : primesOverEquivOrbits hirr θ p P Q = Quotient.mk'' r := by
        rw [MulAction.orbitRel.Quotient.mem_orbit] at hr
        exact hr.symm
      have h2 : (primesOverEquivOrbits hirr θ p P).symm (Quotient.mk'' r) = Q := by
        rw [← h1, Equiv.symm_apply_apply]
      rw [← h2]
      change ((primesOverEquivCosetOrbits ℚ⟮(θ : L)⟯ p P).symm
        (Quotient.mk'' ((cosetEquivRootSet hirr θ).symm r)) : Ideal (𝓞 ℚ⟮(θ : L)⟯)) = _
      rw [← hx, Equiv.symm_apply_apply]
      rfl
    let eI : Ideal.inertia Gal(L/ℚ) P ≃* Ideal.inertia fQ.Gal P :=
      { toFun := fun ⟨σ, hσ⟩ =>
          ⟨(galEquivAut fQ).symm σ,
            mem_inertia_galEquivAut.mp (by rwa [MulEquiv.apply_symm_apply])⟩
        invFun := fun ⟨σ, hσ⟩ => ⟨galEquivAut fQ σ, mem_inertia_galEquivAut.mpr hσ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ => rfl }
    rw [hQeq, ramificationIdx_eq_inertiaCosetOrbitSize ℚ⟮(θ : L)⟯ p P g, ← hx]
    exact (card_orbit_equiv eI (cosetEquivRootSet hirr θ)
      (fun i c => cosetEquivRootSet_smul hirr θ i.1 c) _).symm

/-- **`e(Q) * f(Q) = |D-orbit|`.** For any prime `Q` of `𝓞 ℚ⟮θ⟯` above a nonzero prime `p` of `ℤ`,
the product `Q.ramificationIdx ℤ * Q.inertiaDeg ℤ` equals the cardinality of the corresponding
decomposition-group orbit on `fQ.rootSet fQ.SplittingField`. -/
theorem ramificationIdx_mul_inertiaDeg_eq_orbitSize (hirr : Irreducible fQ)
    (θ : fQ.rootSet fQ.SplittingField)
    (p : Ideal ℤ) [p.IsPrime] [NeZero p]
    (P : Ideal (𝓞 fQ.SplittingField)) [P.IsPrime] [P.LiesOver p]
    (Q : Ideal.primesOver p (𝓞 ℚ⟮(θ : fQ.SplittingField)⟯)) :
    (Q : Ideal (𝓞 ℚ⟮(θ : fQ.SplittingField)⟯)).ramificationIdx ℤ *
      (Q : Ideal (𝓞 ℚ⟮(θ : fQ.SplittingField)⟯)).inertiaDeg ℤ =
      Nat.card (MulAction.orbitRel.Quotient.orbit (primesOverEquivOrbits hirr θ p P Q)) := by
  let L := fQ.SplittingField
  haveI : NumberField L := {}
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr.separable
  set ω := primesOverEquivOrbits hirr θ p P Q with hω
  obtain ⟨r, hr⟩ := Quotient.exists_rep ω
  obtain ⟨x, hx⟩ := (cosetEquivRootSet hirr θ).surjective r
  induction x using Quotient.inductionOn' with
  | h g =>
    have hQeq : (Q : Ideal (𝓞 ℚ⟮(θ : L)⟯)) = (g⁻¹ • P).under (𝓞 ℚ⟮(θ : L)⟯) := by
      have h2 : (primesOverEquivOrbits hirr θ p P).symm ⟦r⟧ = Q := by
        rw [hr, hω, Equiv.symm_apply_apply]
      rw [← h2]
      change ((primesOverEquivCosetOrbits ℚ⟮(θ : L)⟯ p P).symm
        (Quotient.mk'' ((cosetEquivRootSet hirr θ).symm r)) : Ideal (𝓞 ℚ⟮(θ : L)⟯)) = _
      rw [← hx, Equiv.symm_apply_apply]
      rfl
    let eD : MulAction.stabilizer Gal(L/ℚ) P ≃* MulAction.stabilizer fQ.Gal P :=
      { toFun := fun ⟨σ, hσ⟩ =>
          ⟨(galEquivAut fQ).symm σ,
            mem_stabilizer_galEquivAut.mp (by rwa [MulEquiv.apply_symm_apply])⟩
        invFun := fun ⟨σ, hσ⟩ => ⟨galEquivAut fQ σ, mem_stabilizer_galEquivAut.mpr hσ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ => rfl }
    rw [hQeq, ramificationIdx_mul_inertiaDeg_eq_cosetOrbitSize ℚ⟮(θ : L)⟯ p P g, ← hr,
      MulAction.orbitRel.Quotient.orbit_mk, ← hx]
    exact (card_orbit_equiv eD (cosetEquivRootSet hirr θ)
      (fun d c => cosetEquivRootSet_smul hirr θ d.1 c) _).symm

/-- **Residue degree = decomposition orbit size (unramified case).** When `P` is
unramified over `ℤ` (`P.ramificationIdx ℤ = 1`), the residue degree `Q.inertiaDeg ℤ` of each prime
`Q` of `𝓞 ℚ⟮θ⟯` above `p` equals the cardinality of the corresponding `D`-orbit on the roots of
`fQ`. -/
theorem residueDegree_eq_orbitSize (hirr : Irreducible fQ)
    (θ : fQ.rootSet fQ.SplittingField)
    (p : Ideal ℤ) [p.IsPrime] [NeZero p]
    (P : Ideal (𝓞 fQ.SplittingField)) [P.IsPrime] [P.LiesOver p]
    (hunram : P.ramificationIdx ℤ = 1)
    (Q : Ideal.primesOver p (𝓞 ℚ⟮(θ : fQ.SplittingField)⟯)) :
    (Q : Ideal (𝓞 ℚ⟮(θ : fQ.SplittingField)⟯)).inertiaDeg ℤ =
      Nat.card (MulAction.orbitRel.Quotient.orbit (primesOverEquivOrbits hirr θ p P Q)) := by
  let L := fQ.SplittingField
  haveI : NumberField L := {}
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr.separable
  haveI : IsGaloisGroup fQ.Gal ℤ (𝓞 L) := isGaloisGroup_rat_ringOfIntegers
  have hQ1 : (Q : Ideal (𝓞 ℚ⟮(θ : L)⟯)).ramificationIdx ℤ = 1 := by
    obtain ⟨r, hr⟩ : ∃ r, r ∈ MulAction.orbitRel.Quotient.orbit (primesOverEquivOrbits hirr θ p P Q) := by
      obtain ⟨r, hr⟩ := Quotient.exists_rep (primesOverEquivOrbits hirr θ p P Q)
      exact ⟨r, by rw [← hr, MulAction.orbitRel.Quotient.orbit_mk]; exact MulAction.mem_orbit_self r⟩
    rw [ramificationIdx_eq_inertiaOrbitSize hirr θ p P Q r hr]
    have hIcard : Nat.card (Ideal.inertia fQ.Gal P) = 1 := by
      haveI : P.IsMaximal := ‹P.IsPrime›.isMaximal
        (Ideal.ne_bot_of_liesOver_of_ne_bot (p := p) (NeZero.ne p) P)
      rw [Ideal.card_inertia_eq_ramificationIdxIn (G := fQ.Gal) p P,
        Ideal.ramificationIdxIn_eq_ramificationIdx p P fQ.Gal, hunram]
    haveI : Subsingleton (Ideal.inertia fQ.Gal P) :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [hIcard])
    haveI : Unique (MulAction.orbit (Ideal.inertia fQ.Gal P) r) :=
      ⟨⟨⟨r, MulAction.mem_orbit_self r⟩⟩, fun ⟨y, ⟨i, hi⟩⟩ => by
        apply Subtype.ext
        dsimp only at hi
        rw [Subsingleton.elim i 1, one_smul] at hi
        exact hi.symm⟩
    exact Nat.card_unique
  have hprod := ramificationIdx_mul_inertiaDeg_eq_orbitSize hirr θ p P Q
  rw [hQ1, one_mul] at hprod
  exact hprod

end StemFieldOrbits

/-! ## Section 3: Separable reduction implies `p` does not divide `RingOfIntegers.exponent` -/

section ConductorCoprime

/-- For a monic polynomial `f : ℤ[X]` whose cast to `ℚ[X]` is irreducible, and an algebraic
integer `θ₀ : 𝓞 K` in a number field `K` that is a root of `f`, we have `minpoly ℤ θ₀ = f`. -/
theorem minpoly_int_eq_of_monic_irreducible {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {θ₀ : 𝓞 K} (hroot : Polynomial.aeval θ₀ f = 0) :
    minpoly ℤ θ₀ = f := by
  have hθ_int : IsIntegral ℤ θ₀ := ⟨f, hf, hroot⟩
  have hmin_map : (minpoly ℤ θ₀).map (Int.castRingHom ℚ) = f.map (Int.castRingHom ℚ) := by
    have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
    rw [hcast, ← minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K) ℚ K hθ_int,
      ← hcast]
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (hf.map (Int.castRingHom ℚ))).symm
    have h1 : algebraMap (𝓞 K) K (Polynomial.aeval θ₀ f) = 0 := by rw [hroot, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    have hcomp : (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) =
        (algebraMap ℚ K).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
    rw [hcomp] at h1
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using h1
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmin_map

/-- If `f : ℤ[X]` is monic and irreducible over `ℚ`, `K` is a number field generated over `ℚ` by
an algebraic integer root `θ₀ : 𝓞 K` of `f`, and `p` is a prime such that `f mod p` is separable,
then `p` does not divide `RingOfIntegers.exponent θ₀`. -/
theorem not_dvd_exponent_of_separable_map {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {p : ℕ} [Fact p.Prime]
    (hsepP : (f.map (Int.castRingHom (ZMod p))).Separable)
    (θ₀ : 𝓞 K) (hroot : Polynomial.aeval θ₀ f = 0)
    (hgen : IntermediateField.adjoin ℚ ({(θ₀ : K)} : Set K) = ⊤) :
    ¬ p ∣ RingOfIntegers.exponent θ₀ := by
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let L := fQ.SplittingField
  haveI : NumberField L := {}
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr.separable
  have hθQ_int : IsIntegral ℚ (θ₀ : K) := θ₀.2.tower_top
  let pbTop : PowerBasis ℚ (↥(IntermediateField.adjoin ℚ ({(θ₀ : K)} : Set K))) :=
    IntermediateField.adjoin.powerBasis hθQ_int
  let eTop : ↥(IntermediateField.adjoin ℚ ({(θ₀ : K)} : Set K)) ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  let pb : PowerBasis ℚ K := pbTop.map eTop
  have hpb_gen : pb.gen = (θ₀ : K) := by
    rfl
  have hpb_int : IsIntegral ℤ pb.gen := by
    rw [hpb_gen]; exact θ₀.2
  have hrootK : Polynomial.aeval (θ₀ : K) fQ = 0 := by
    have h1 : algebraMap (𝓞 K) K (Polynomial.aeval θ₀ f) = 0 := by rw [hroot, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    have hcomp : (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) =
        (algebraMap ℚ K).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
    rw [hcomp] at h1
    simpa [fQ, Polynomial.aeval_def, Polynomial.eval₂_map] using h1
  have hminQ : minpoly ℚ pb.gen = fQ := by
    have hmonicQ : fQ.Monic := hf.map (Int.castRingHom ℚ)
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmonicQ).symm
    rw [hpb_gen]; exact hrootK
  -- Discriminant `d = Algebra.discr ℚ pb.basis` is an integer `dZ : ℤ` lying in `conductor ℤ θ₀`.
  set d : ℚ := Algebra.discr ℚ pb.basis
  have hd_int : IsIntegral ℤ d :=
    Algebra.discr_isIntegral ℚ (fun i => by rw [pb.basis_eq_pow i]; exact hpb_int.pow _)
  obtain ⟨dZ, hdZ⟩ : ∃ dZ : ℤ, algebraMap ℤ ℚ dZ = d :=
    IsIntegrallyClosed.isIntegral_iff.mp hd_int
  have hdZ_cond : (dZ : 𝓞 K) ∈ conductor ℤ θ₀ := by
    rw [mem_conductor_iff]
    intro z
    have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := ℤ) (K := ℚ) (L := K) hpb_int z.2
    change d • (z : K) ∈ _ at hmem
    rw [← hdZ, algebraMap_smul, hpb_gen] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem ⊢
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q, ?_⟩
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have haeval : algebraMap (𝓞 K) K (Polynomial.aeval θ₀ q) = Polynomial.aeval (θ₀ : K) q := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
    change algebraMap (𝓞 K) K (Polynomial.aeval θ₀ q) = _
    change Polynomial.aeval (θ₀ : K) q = _ at hq
    rw [haeval, hq, map_mul, map_intCast]
    simp [zsmul_eq_mul]
  have hexp_dvd : RingOfIntegers.exponent θ₀ ∣ dZ.natAbs := by
    have hmem : dZ ∈ Ideal.under ℤ (conductor ℤ θ₀) := by
      rw [Ideal.mem_under]
      simpa using hdZ_cond
    have hle : Ideal.span {dZ} ≤ Ideal.under ℤ (conductor ℤ θ₀) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have hdvdI : Ideal.under ℤ (conductor ℤ θ₀) ∣ Ideal.span {dZ} := Ideal.dvd_iff_le.mpr hle
    rw [← Int.ideal_span_absNorm_eq_self (Ideal.under ℤ (conductor ℤ θ₀)),
      Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hdvdI
    exact Int.natCast_dvd.mp hdvdI
  intro hp_exp
  have hp_dZ : (p : ℤ) ∣ dZ := Int.natCast_dvd.mpr (hp_exp.trans hexp_dvd)
  have hd_norm : d = (-1 : ℚ) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2) *
      Algebra.norm ℚ (Polynomial.aeval pb.gen fQ.derivative) := by
    have h := Algebra.discr_powerBasis_eq_norm ℚ pb
    rwa [hminQ] at h
  -- Embed `K` into `L = fQ.SplittingField` by sending `pb.gen` to a root `r` of `fQ` in `L`.
  have hroots_ne : (fQ.aroots L).card ≠ 0 := by
    rw [Polynomial.aroots_def, ← Polynomial.Splits.natDegree_eq_card_roots (SplittingField.splits fQ),
      Polynomial.natDegree_map]
    exact hirr.natDegree_pos.ne'
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hroots_ne)
  have hr_root : Polynomial.aeval r fQ = 0 := by
    rw [Polynomial.aroots_def, Polynomial.mem_roots (Polynomial.map_ne_zero hirr.ne_zero),
      Polynomial.IsRoot, Polynomial.eval_map] at hr
    exact hr
  let ι : K →ₐ[ℚ] L := pb.lift r (by rw [hminQ]; exact hr_root)
  letI : Algebra K L := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun q => (ι.commutes q).symm)
  haveI : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  set m : ℕ := Module.finrank K L
  have hm_pos : 0 < m := Module.finrank_pos
  have hι_gen : algebraMap K L pb.gen = r := pb.lift_gen r _
  have hnorm_pow :
      algebraMap ℚ L ((Algebra.norm ℚ (Polynomial.aeval pb.gen fQ.derivative)) ^ m) =
        ∏ σ : Gal(L/ℚ), σ (Polynomial.aeval r fQ.derivative) := by
    have h1 : Algebra.norm ℚ (algebraMap K L (Polynomial.aeval pb.gen fQ.derivative)) =
        (Algebra.norm ℚ (Polynomial.aeval pb.gen fQ.derivative)) ^ m := by
      rw [← Algebra.norm_norm (R := ℚ) (S := K), Algebra.norm_algebraMap, map_pow]
    have h2 : algebraMap K L (Polynomial.aeval pb.gen fQ.derivative) =
        Polynomial.aeval r fQ.derivative := by
      change ι (Polynomial.aeval pb.gen fQ.derivative) = _
      rw [← Polynomial.aeval_algHom_apply]
      change Polynomial.aeval (algebraMap K L pb.gen) fQ.derivative = _
      rw [hι_gen]
    rw [← h1, h2, Algebra.norm_eq_prod_automorphisms]
  have hr_intL : IsIntegral ℤ r := by
    refine ⟨f, hf, ?_⟩
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L :=
      Subsingleton.elim _ _
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at hr_root
    exact hr_root
  haveI : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp Fact.out)
  have hp_ne_bot : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨⟨P, hPprime, hPlies⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) (Ideal.span {(p : ℤ)})
  haveI := hPprime
  haveI := hPlies
  haveI : P.IsMaximal := hPprime.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) hp_ne_bot P)
  let rL : 𝓞 L := ⟨r, hr_intL⟩
  have hprod_in_OL :
      algebraMap ℤ (𝓞 L) (dZ ^ m) =
        ((-1 : 𝓞 L) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2)) ^ m *
          ∏ σ : Gal(L/ℚ), Polynomial.aeval (σ • rL) f.derivative := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    have hlhs : algebraMap (𝓞 L) L (algebraMap ℤ (𝓞 L) (dZ ^ m)) = algebraMap ℚ L (d ^ m) := by
      rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 L) L, IsScalarTower.algebraMap_apply ℤ ℚ L,
        map_pow, hdZ]
    rw [hlhs, hd_norm, mul_pow, map_mul, map_pow, map_pow, map_neg, map_one, hnorm_pow]
    rw [map_mul, map_pow, map_pow, map_neg, map_one, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun σ _ => ?_
    have hσ_aeval : σ (Polynomial.aeval r fQ.derivative) =
        Polynomial.aeval (σ r) fQ.derivative := by
      rw [Polynomial.aeval_algHom_apply]
    rw [hσ_aeval]
    have hfderiv : fQ.derivative = f.derivative.map (Int.castRingHom ℚ) := by
      simp [fQ, Polynomial.derivative_map]
    rw [hfderiv]
    have hcoe : algebraMap (𝓞 L) L (Polynomial.aeval (σ • rL) f.derivative) =
        Polynomial.aeval (σ r) (f.derivative.map (Int.castRingHom ℚ)) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      have h1 : (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) =
          (algebraMap ℚ L).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
      rw [h1]
      rfl
    exact hcoe.symm
  have hmemP : algebraMap ℤ (𝓞 L) (dZ ^ m) ∈ P := by
    have hdvd_pow : (p : ℤ) ∣ dZ ^ m := dvd_pow hp_dZ hm_pos.ne'
    obtain ⟨k, hk⟩ := hdvd_pow
    rw [hk, map_mul]
    have hpP : algebraMap ℤ (𝓞 L) (p : ℤ) ∈ P := by
      have hp_under : (p : ℤ) ∈ P.under ℤ := by
        rw [← Ideal.LiesOver.over (P := P) (p := Ideal.span {(p : ℤ)})]
        exact Ideal.subset_span rfl
      exact hp_under
    exact P.mul_mem_right _ hpP
  rw [hprod_in_OL] at hmemP
  have hunit_not_mem :
      (((-1 : 𝓞 L) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2)) ^ m) ∉ P := by
    intro hmem
    have h1 : IsUnit ((((-1 : 𝓞 L) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2)) ^ m)) :=
      ((isUnit_one.neg).pow _).pow _
    exact hPprime.ne_top (P.eq_top_of_isUnit_mem hmem h1)
  have hprodP : (∏ σ : Gal(L/ℚ), Polynomial.aeval (σ • rL) f.derivative) ∈ P :=
    (hPprime.mem_or_mem hmemP).resolve_left hunit_not_mem
  obtain ⟨σ, -, hσP⟩ := (hPprime.prod_mem_iff).mp hprodP
  let mkP : 𝓞 L →+* (𝓞 L ⧸ P) := Ideal.Quotient.mk P
  haveI : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have hp0 : (p : 𝓞 L ⧸ P) = 0 := by
    have hp_mem : (p : ℤ) ∈ P.under ℤ := by
      rw [← Ideal.LiesOver.over (P := P) (p := Ideal.span {(p : ℤ)})]
      exact Ideal.subset_span rfl
    have : mkP (algebraMap ℤ (𝓞 L) p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
    simpa using this
  haveI : CharP (𝓞 L ⧸ P) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
  let φ : ZMod p →+* (𝓞 L ⧸ P) := ZMod.castHom (dvd_refl p) (𝓞 L ⧸ P)
  let fK : (𝓞 L ⧸ P)[X] := (f.map (algebraMap ℤ (𝓞 L))).map mkP
  have hfK_eq : fK = (f.map (Int.castRingHom (ZMod p))).map φ := by
    dsimp only [fK]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hsepK : fK.Separable := by
    rw [hfK_eq]
    exact hsepP.map
  let rbar : 𝓞 L ⧸ P := mkP (σ • rL)
  have hfK_root : fK.eval rbar = 0 := by
    have hrootL : Polynomial.aeval (σ • rL) f = 0 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have h1 : (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) =
          (algebraMap ℚ L).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
      rw [h1, ← Polynomial.eval₂_map]
      change Polynomial.aeval (σ r) fQ = 0
      rw [Polynomial.aeval_algHom_apply, hr_root, map_zero]
    have h0 : mkP (Polynomial.aeval (σ • rL) f) = 0 := by rw [hrootL, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h0
    simpa [fK, rbar, Polynomial.eval_map, Polynomial.eval₂_map] using h0
  have hfK'_root : fK.derivative.eval rbar = 0 := by
    have h0 : mkP (Polynomial.aeval (σ • rL) f.derivative) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hσP
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h0
    have hderiv : fK.derivative = (f.derivative.map (algebraMap ℤ (𝓞 L))).map mkP := by
      simp [fK, Polynomial.derivative_map]
    rw [hderiv]
    simpa [rbar, Polynomial.eval_map, Polynomial.eval₂_map] using h0
  obtain ⟨u, v, huv⟩ := hsepK
  have h1 : (u * fK + v * fK.derivative).eval rbar = (1 : (𝓞 L ⧸ P)[X]).eval rbar :=
    congrArg (Polynomial.eval rbar) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hfK_root, hfK'_root,
    mul_zero, add_zero] at h1
  exact zero_ne_one h1

end ConductorCoprime

/-! ## Section 4: Factorization type = Decomposition orbit type -/

section FactorizationBridge

/-- **The Frobenius bridge.** Let `f : ℤ[X]` be monic such that `fQ = f.map ℚ` is
irreducible over `ℚ`, and let `p` be a prime such that `f mod p` is separable in `(ZMod p)[X]`.
Let `L = fQ.SplittingField` and let `P` be a prime ideal of `𝓞 L` lying over `span {(p : ℤ)}`,
with decomposition group `D = stabilizer Gal(L/ℚ) P`. Then the multiset of degrees of the monic
irreducible factors of `f mod p` equals `orbitSizes D (fQ.rootSet L)`. -/
theorem factorizationType_eq_orbitType {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {p : ℕ} [Fact p.Prime]
    (hsepP : (f.map (Int.castRingHom (ZMod p))).Separable)
    (P : Ideal (𝓞 (f.map (Int.castRingHom ℚ)).SplittingField))
    [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    (UniqueFactorizationMonoid.normalizedFactors
      (f.map (Int.castRingHom (ZMod p)))).map Polynomial.natDegree =
      orbitSizes (MulAction.stabilizer (f.map (Int.castRingHom ℚ)).Gal P)
        ((f.map (Int.castRingHom ℚ)).rootSet
          (f.map (Int.castRingHom ℚ)).SplittingField) := by
  classical
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let L := fQ.SplittingField
  haveI : NumberField L := {}
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr.separable
  haveI : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp Fact.out)
  haveI : NeZero (Ideal.span {(p : ℤ)}) := ⟨by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  haveI : P.IsMaximal := ‹P.IsPrime›.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (NeZero.ne _) P)
  have hndvd : ¬ (p : ℤ) ∣ NumberField.discr L :=
    not_dvd_discr_splittingField_of_separable_map f hf hirr.separable Fact.out hsepP
  have hunram : P.ramificationIdx ℤ = 1 := by
    have h := (NumberField.not_dvd_discr_iff_forall_liesOver L (𝓞 L)
      (Nat.prime_iff_prime_int.mp Fact.out)).mp hndvd P inferInstance inferInstance
    exact Ideal.ramificationIdx_eq_one_iff.mpr h
  have hroots_ne : (fQ.aroots L).card ≠ 0 := by
    rw [Polynomial.aroots_def, ← Polynomial.Splits.natDegree_eq_card_roots (SplittingField.splits fQ),
      Polynomial.natDegree_map]
    exact hirr.natDegree_pos.ne'
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hroots_ne)
  have hr_set : r ∈ fQ.rootSet L := by
    rw [Polynomial.rootSet_def]
    exact Multiset.mem_toFinset.mpr hr
  let θ : fQ.rootSet L := ⟨r, hr_set⟩
  let K := ℚ⟮(θ : L)⟯
  haveI : NumberField K := {}
  let θK : K := ⟨(θ : L), IntermediateField.mem_adjoin_simple_self ℚ (θ : L)⟩
  have hθ_intK : IsIntegral ℤ θK := by
    refine ⟨f, hf, ?_⟩
    apply Subtype.ext
    have h1 := (Polynomial.mem_rootSet.mp θ.2).2
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L :=
      Subsingleton.elim _ _
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at h1
    change K.val.toRingHom (Polynomial.eval₂ (algebraMap ℤ K) θK f) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp2 : K.val.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ L :=
      Subsingleton.elim _ _
    rw [hcomp2]
    exact h1
  let θ₀ : 𝓞 K := ⟨θK, hθ_intK⟩
  have hroot_θ₀ : Polynomial.aeval θ₀ f = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    apply Subtype.ext
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
    have h1 := (Polynomial.mem_rootSet.mp θ.2).2
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L :=
      Subsingleton.elim _ _
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at h1
    change K.val.toRingHom
      (Polynomial.eval₂ ((algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K))) (θ₀ : K) f) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp2 : K.val.toRingHom.comp ((algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K))) =
        algebraMap ℤ L := Subsingleton.elim _ _
    rw [hcomp2]
    exact h1
  have hminZ : minpoly ℤ θ₀ = f :=
    minpoly_int_eq_of_monic_irreducible hf hirr hroot_θ₀
  have hgenK : IntermediateField.adjoin ℚ ({(θ₀ : K)} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxmem : (x : L) ∈ ℚ⟮(θ : L)⟯ := x.2
    have hle : ℚ⟮(θ : L)⟯ ≤ (IntermediateField.adjoin ℚ ({(θ₀ : K)} : Set K)).map K.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨(θ₀ : K), IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _), rfl⟩
    obtain ⟨z, hz, hzx⟩ := hle hxmem
    have : z = x := Subtype.ext hzx
    rwa [← this]
  have hexp : ¬ p ∣ RingOfIntegers.exponent θ₀ :=
    not_dvd_exponent_of_separable_map hf hirr hsepP θ₀ hroot_θ₀ hgenK
  let e₁ := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (p := p) hexp
  let e₂ := primesOverEquivOrbits hirr θ (Ideal.span {(p : ℤ)}) P
  let e : RingOfIntegers.monicFactorsMod θ₀ p ≃
      MulAction.orbitRel.Quotient (MulAction.stabilizer fQ.Gal P) (fQ.rootSet L) :=
    e₁.symm.trans e₂
  have hfp_ne : f.map (Int.castRingHom (ZMod p)) ≠ 0 :=
    (hf.map (Int.castRingHom (ZMod p))).ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors
      (f.map (Int.castRingHom (ZMod p)))).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hfp_ne).mp hsepP.squarefree
  have htoFinset : (RingOfIntegers.monicFactorsMod θ₀ p).val =
      UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom (ZMod p))) := by
    simp only [RingOfIntegers.monicFactorsMod, hminZ, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnodup]
  rw [← htoFinset, finset_val_map_eq_univ_map]
  refine orbitSizes_eq_map_of_equiv e (fun q => q.1.natDegree) (fun q => ?_)
  have hdeg : (e₁.symm q : Ideal (𝓞 K)).inertiaDeg ℤ = q.1.natDegree :=
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hexp q.2
  have horb : (e₁.symm q : Ideal (𝓞 K)).inertiaDeg ℤ =
      Nat.card (MulAction.orbitRel.Quotient.orbit (e₂ (e₁.symm q))) :=
    residueDegree_eq_orbitSize hirr θ (Ideal.span {(p : ℤ)}) P hunram (e₁.symm q)
  exact hdeg.symm.trans horb

end FactorizationBridge

/-! ## Section 5: Dedekind's Frobenius element and cycle type -/

section FrobeniusCycleType

/-- When `f mod p` is separable, the decomposition group `D = stabilizer Gal(L/ℚ) P` at any prime
`P` of `𝓞 L` above `p` is cyclic. -/
theorem isCyclic_decompositionGroup_of_separable_map {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {p : ℕ} [Fact p.Prime]
    (hsepP : (f.map (Int.castRingHom (ZMod p))).Separable)
    (P : Ideal (𝓞 (f.map (Int.castRingHom ℚ)).SplittingField))
    [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    IsCyclic (MulAction.stabilizer (f.map (Int.castRingHom ℚ)).Gal P) := by
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let L := fQ.SplittingField
  haveI : NumberField L := {}
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr.separable
  haveI : IsGaloisGroup fQ.Gal ℤ (𝓞 L) := isGaloisGroup_rat_ringOfIntegers
  haveI : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp Fact.out)
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp_ne_bot : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  haveI : P.IsMaximal := ‹P.IsPrime›.isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) hp_ne_bot P)
  letI : Field (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ideal.Quotient.field _
  letI : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  letI : Algebra (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 L ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq (P.over_def (Ideal.span {(p : ℤ)})))
  have hndvd : ¬ (p : ℤ) ∣ NumberField.discr L :=
    not_dvd_discr_splittingField_of_separable_map f hf hirr.separable Fact.out hsepP
  have hunram : P.ramificationIdx ℤ = 1 := by
    have h := (NumberField.not_dvd_discr_iff_forall_liesOver L (𝓞 L)
      (Nat.prime_iff_prime_int.mp Fact.out)).mp hndvd P inferInstance inferInstance
    exact Ideal.ramificationIdx_eq_one_iff.mpr h
  have hIcard : Nat.card (Ideal.inertia fQ.Gal P) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := fQ.Gal) (Ideal.span {(p : ℤ)}) P,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P fQ.Gal, hunram]
  haveI : Subsingleton (Ideal.inertia fQ.Gal P) :=
    Finite.card_le_one_iff_subsingleton.mp (by rw [hIcard])
  have hIbot : P.inertia (MulAction.stabilizer fQ.Gal P) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro ⟨σ, hσD⟩ hσI
    have hmem : σ ∈ P.inertia fQ.Gal := Ideal.mem_inertia.mpr (Ideal.mem_inertia.mp hσI)
    have h1 : (⟨σ, hmem⟩ : P.inertia fQ.Gal) = 1 := Subsingleton.elim _ _
    have hσ1 : σ = 1 := congrArg Subtype.val h1
    exact Subtype.ext hσ1
  have eQuot : MulAction.stabilizer fQ.Gal P ≃*
      MulAction.stabilizer fQ.Gal P ⧸ P.inertia (MulAction.stabilizer fQ.Gal P) :=
    (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hIbot.symm)
  have eRes : MulAction.stabilizer fQ.Gal P ⧸ P.inertia (MulAction.stabilizer fQ.Gal P) ≃*
      Gal((𝓞 L ⧸ P) / (ℤ ⧸ Ideal.span {(p : ℤ)})) :=
    Ideal.Quotient.stabilizerQuotientInertiaEquiv fQ.Gal (Ideal.span {(p : ℤ)}) P
  have eFull : MulAction.stabilizer fQ.Gal P ≃*
      Gal((𝓞 L ⧸ P) / (ℤ ⧸ Ideal.span {(p : ℤ)})) :=
    eQuot.trans eRes
  haveI : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  haveI : Module.Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 L ⧸ P) := by
    haveI : Module.Finite ℤ (𝓞 L ⧸ P) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ P).toLinearMap Ideal.Quotient.mk_surjective
    exact Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 L ⧸ P)
  haveI : Finite (𝓞 L ⧸ P) := Module.finite_of_finite (ℤ ⧸ Ideal.span {(p : ℤ)})
  haveI : IsCyclic Gal((𝓞 L ⧸ P) / (ℤ ⧸ Ideal.span {(p : ℤ)})) := inferInstance
  exact isCyclic_of_surjective eFull.symm.toMonoidHom eFull.symm.surjective

private lemma zpow_mem_support {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (n : ℤ) {x : α} (hx : x ∈ c.support) :
    (c ^ n) x ∈ c.support := by
  rw [Equiv.Perm.mem_support] at hx ⊢
  intro h
  apply hx
  have hcomm : c ((c ^ n) x) = (c ^ n) (c x) := by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, Commute.zpow_right (Commute.refl c)]
  rw [hcomm] at h
  exact (c ^ n).injective h

private lemma zpow_eq_of_mem_cycleFactorsFinset {α : Type*} [Fintype α] [DecidableEq α]
    {π c : Equiv.Perm α} (hc : c ∈ π.cycleFactorsFinset) :
    ∀ (n : ℤ) {x : α}, x ∈ c.support → (c ^ n) x = (π ^ n) x := by
  have hc_eq : ∀ y ∈ c.support, c y = π y := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  intro n
  induction n using Int.induction_on with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hkx : (c ^ (k : ℤ)) x ∈ c.support := zpow_mem_support c k hx
    rw [add_comm (k : ℤ) 1, zpow_one_add, zpow_one_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hc_eq _ hkx, ih hx]
  | pred k ih =>
    intro x hx
    have hkx : (c ^ (-(k : ℤ) - 1)) x ∈ c.support := zpow_mem_support c (-(k : ℤ) - 1) hx
    apply π.injective
    rw [← hc_eq _ hkx, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← zpow_one_add, ← zpow_one_add, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) from by omega,
      ih hx]

private lemma card_orbit_zpowers_eq_card_support {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (c : Equiv.Perm α) (hc : c ∈ π.cycleFactorsFinset)
    (a : α) (ha : a ∈ c.support) :
    Nat.card (MulAction.orbit (Subgroup.zpowers π) a) = c.support.card := by
  have hc_cycle : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hset : MulAction.orbit (Subgroup.zpowers π) a = (c.support : Set α) := by
    ext x
    constructor
    · rintro ⟨⟨_, n, rfl⟩, rfl⟩
      change (π ^ n) a ∈ c.support
      rw [← zpow_eq_of_mem_cycleFactorsFinset hc n ha]
      exact zpow_mem_support c n ha
    · intro hx
      obtain ⟨n, rfl⟩ := hc_cycle.sameCycle (Equiv.Perm.mem_support.mp ha) (Equiv.Perm.mem_support.mp hx)
      exact ⟨⟨π ^ n, n, rfl⟩, (zpow_eq_of_mem_cycleFactorsFinset hc n ha).symm⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma cycleType_eq_filter_orbitSizes {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    π.cycleType = (orbitSizes (Subgroup.zpowers π) α).filter (2 ≤ ·) := by
  classical
  unfold orbitSizes
  set instQ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π) α) := Fintype.ofFinite _
  let nonTriv := (@Finset.univ _ instQ).filter
    (fun ω => 2 ≤ Nat.card (MulAction.orbitRel.Quotient.orbit ω))
  have hrhs :
      ((@Finset.univ _ instQ).val.map
        (fun ω => Nat.card (MulAction.orbitRel.Quotient.orbit ω))).filter (2 ≤ ·) =
      nonTriv.val.map (fun ω => Nat.card (MulAction.orbitRel.Quotient.orbit ω)) := by
    rw [Multiset.filter_map]
    rfl
  rw [hrhs, Equiv.Perm.cycleType_def]
  let toOrb : π.cycleFactorsFinset → nonTriv := fun ⟨c, hc⟩ =>
    let hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    let a : α := hc_cyc.nonempty_support.choose
    have ha : a ∈ c.support := hc_cyc.nonempty_support.choose_spec
    ⟨Quotient.mk'' a, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [MulAction.orbitRel.Quotient.orbit_mk, card_orbit_zpowers_eq_card_support π c hc a ha]
      exact hc_cyc.two_le_card_support⟩
  have hcard_toOrb : ∀ c : π.cycleFactorsFinset,
      c.1.support.card = Nat.card (MulAction.orbitRel.Quotient.orbit (toOrb c).1) := by
    intro ⟨c, hc⟩
    dsimp only [toOrb]
    rw [MulAction.orbitRel.Quotient.orbit_mk,
      card_orbit_zpowers_eq_card_support π c hc _
        ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support.choose_spec)]
  have hbij : Function.Bijective toOrb := by
    constructor
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
      apply Subtype.ext
      have h1 : (toOrb ⟨c₁, hc₁⟩).1 = (toOrb ⟨c₂, hc₂⟩).1 := congrArg Subtype.val heq
      have ha₁ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1.nonempty_support.choose_spec
      have ha₂ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂).1.nonempty_support.choose_spec
      set a₁ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1.nonempty_support.choose
      set a₂ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂).1.nonempty_support.choose
      have horb_eq : MulAction.orbit (Subgroup.zpowers π) a₁ =
          MulAction.orbit (Subgroup.zpowers π) a₂ := by
        have := congrArg MulAction.orbitRel.Quotient.orbit h1
        simpa [toOrb, MulAction.orbitRel.Quotient.orbit_mk] using this
      have hmem₂ : a₁ ∈ MulAction.orbit (Subgroup.zpowers π) a₂ := by
        rw [← horb_eq]; exact MulAction.mem_orbit_self a₁
      have ha₁_in_c₂ : a₁ ∈ c₂.support := by
        obtain ⟨⟨_, n, rfl⟩, hna⟩ := hmem₂
        change (π ^ n) a₂ = a₁ at hna
        rw [← hna, ← zpow_eq_of_mem_cycleFactorsFinset hc₂ n ha₂]
        exact zpow_mem_support c₂ n ha₂
      by_contra hne
      have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc₁ hc₂ hne
      exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) ha₁ ha₁_in_c₂
    · rintro ⟨ω, hω⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep ω
      have hcard2 : 2 ≤ Nat.card (MulAction.orbit (Subgroup.zpowers π) a) := by
        simpa [nonTriv, MulAction.orbitRel.Quotient.orbit_mk] using (Finset.mem_filter.mp hω).2
      have hne_fix : π a ≠ a := by
        intro hfix
        have hsub : ∀ y ∈ MulAction.orbit (Subgroup.zpowers π) a, y = a := by
          rintro y ⟨⟨_, n, rfl⟩, rfl⟩
          change (π ^ n) a = a
          induction n using Int.induction_on with
          | zero => simp
          | succ k ih => rw [add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, ih, hfix]
          | pred k ih =>
            apply π.injective
            rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
              show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) from by omega, ih, hfix]
        haveI : Unique (MulAction.orbit (Subgroup.zpowers π) a) :=
          ⟨⟨⟨a, MulAction.mem_orbit_self a⟩⟩, fun ⟨x, hx⟩ => Subtype.ext (hsub x hx)⟩
        have h1 : Nat.card (MulAction.orbit (Subgroup.zpowers π) a) = 1 := Nat.card_unique
        omega
      let c := π.cycleOf a
      have hc : c ∈ π.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hne_fix)
      have ha_c : a ∈ c.support :=
        Equiv.Perm.mem_support_cycleOf_iff.mpr
          ⟨Equiv.Perm.SameCycle.refl _ _, Equiv.Perm.mem_support.mpr hne_fix⟩
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      dsimp only [toOrb]
      apply Quotient.sound'
      have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      set b := hc_cyc.nonempty_support.choose
      have hb := hc_cyc.nonempty_support.choose_spec
      obtain ⟨n, hnb⟩ := hc_cyc.sameCycle (Equiv.Perm.mem_support.mp ha_c)
        (Equiv.Perm.mem_support.mp hb)
      exact ⟨⟨π ^ n, n, rfl⟩, by
        change (π ^ n) a = b
        rw [← zpow_eq_of_mem_cycleFactorsFinset hc n ha_c, hnb]⟩
  let e := Equiv.ofBijective toOrb hbij
  rw [finset_val_map_eq_univ_map π.cycleFactorsFinset (Finset.card ∘ Equiv.Perm.support),
    finset_val_map_eq_univ_map nonTriv (fun ω => Nat.card (MulAction.orbitRel.Quotient.orbit ω))]
  have hfun : (fun c : π.cycleFactorsFinset => (Finset.card ∘ Equiv.Perm.support) c.1) =
      (fun ω : nonTriv => Nat.card (MulAction.orbitRel.Quotient.orbit ω.1)) ∘ e :=
    funext hcard_toOrb
  rw [hfun, ← Multiset.map_map]
  congr 1
  have : (Finset.univ.map e.toEmbedding : Finset nonTriv) = Finset.univ := by ext x; simp
  rw [← this]; rfl

/-- **Dedekind's Frobenius orbit theorem.** If `f : ℤ[X]` is monic and irreducible
over `ℚ`, and `p` is a prime such that `f mod p` is separable, then there exists a Frobenius
automorphism `φ ∈ Gal(L/ℚ)` whose orbit sizes `orbitSizes (Subgroup.zpowers φ) (fQ.rootSet L)`
equal the multiset of degrees of the monic irreducible factors of `f mod p`. -/
theorem exists_frobenius_orbitType_eq_factorizationType {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {p : ℕ} [Fact p.Prime]
    (hsepP : (f.map (Int.castRingHom (ZMod p))).Separable) :
    ∃ φ : (f.map (Int.castRingHom ℚ)).Gal,
      (UniqueFactorizationMonoid.normalizedFactors
        (f.map (Int.castRingHom (ZMod p)))).map Polynomial.natDegree =
      orbitSizes (Subgroup.zpowers φ)
        ((f.map (Int.castRingHom ℚ)).rootSet
          (f.map (Int.castRingHom ℚ)).SplittingField) := by
  classical
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let L := fQ.SplittingField
  haveI : NumberField L := {}
  haveI : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp Fact.out)
  obtain ⟨⟨P, hPprime, hPlies⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) (Ideal.span {(p : ℤ)})
  haveI := hPprime
  haveI := hPlies
  haveI hcyc : IsCyclic (MulAction.stabilizer fQ.Gal P) :=
    isCyclic_decompositionGroup_of_separable_map hf hirr hsepP P
  obtain ⟨⟨φ, hφD⟩, hgen⟩ := hcyc.exists_generator
  have hsub_eq : Subgroup.zpowers φ = MulAction.stabilizer fQ.Gal P := by
    ext g
    constructor
    · rintro ⟨n, rfl⟩
      exact zpow_mem hφD n
    · intro hg
      obtain ⟨n, hn⟩ := hgen ⟨g, hg⟩
      exact ⟨n, congrArg Subtype.val hn⟩
  refine ⟨φ, ?_⟩
  rw [factorizationType_eq_orbitType hf hirr hsepP P]
  let e : MulAction.orbitRel.Quotient (MulAction.stabilizer fQ.Gal P) (fQ.rootSet L) ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers φ) (fQ.rootSet L) :=
    Quotient.congr (Equiv.refl (fQ.rootSet L)) (by
      intro x y
      constructor
      · rintro ⟨⟨g, hg⟩, hgx⟩
        exact ⟨⟨g, hsub_eq.symm ▸ hg⟩, hgx⟩
      · rintro ⟨⟨g, hg⟩, hgx⟩
        exact ⟨⟨g, hsub_eq ▸ hg⟩, hgx⟩)
  unfold orbitSizes
  set instD : Fintype (MulAction.orbitRel.Quotient (MulAction.stabilizer fQ.Gal P) (fQ.rootSet L)) :=
    Fintype.ofFinite _
  exact orbitSizes_eq_map_of_equiv e
    (fun ω => Nat.card (MulAction.orbitRel.Quotient.orbit ω)) (fun ω => by
      obtain ⟨r, rfl⟩ := Quotient.exists_rep ω
      change Nat.card (MulAction.orbitRel.Quotient.orbit (Quotient.mk'' r)) =
        Nat.card (MulAction.orbitRel.Quotient.orbit (Quotient.mk'' r))
      rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.orbitRel.Quotient.orbit_mk]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
      constructor
      · rintro ⟨⟨g, hg⟩, hgx⟩; exact ⟨⟨g, hsub_eq.symm ▸ hg⟩, hgx⟩
      · rintro ⟨⟨g, hg⟩, hgx⟩; exact ⟨⟨g, hsub_eq ▸ hg⟩, hgx⟩)

/-- **Dedekind's cycle-type theorem.** If `f : ℤ[X]` is monic and irreducible over
`ℚ`, and `p` is a prime such that `f mod p` is separable, then there exists a Frobenius element
`φ ∈ Gal(L/ℚ)` whose permutation `Sl2F23Galois.rootAction fQ φ` on the roots of `f` has
`Equiv.Perm.cycleType` equal to the multiset of degrees `≥ 2` of the monic irreducible factors of
`f mod p`. -/
theorem exists_frobenius_cycleType_eq_factorizationType {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {p : ℕ} [Fact p.Prime]
    (hsepP : (f.map (Int.castRingHom (ZMod p))).Separable)
    [DecidableEq ((f.map (Int.castRingHom ℚ)).rootSet
      (f.map (Int.castRingHom ℚ)).SplittingField)] :
    ∃ φ : (f.map (Int.castRingHom ℚ)).Gal,
      (Sl2F23Galois.rootAction (f.map (Int.castRingHom ℚ)) φ).cycleType =
        ((UniqueFactorizationMonoid.normalizedFactors
          (f.map (Int.castRingHom (ZMod p)))).map Polynomial.natDegree).filter (2 ≤ ·) := by
  let fQ := f.map (Int.castRingHom ℚ)
  let L := fQ.SplittingField
  obtain ⟨φ, hφ⟩ := exists_frobenius_orbitType_eq_factorizationType hf hirr hsepP
  refine ⟨φ, ?_⟩
  rw [hφ, cycleType_eq_filter_orbitSizes (Sl2F23Galois.rootAction fQ φ)]
  congr 1
  have hpow : ∀ (n : ℤ) (x : fQ.rootSet L),
      ((Sl2F23Galois.rootAction fQ φ) ^ n) x = (φ ^ n) • x := by
    intro n x
    rw [← map_zpow]
    rfl
  let e : MulAction.orbitRel.Quotient (Subgroup.zpowers (Sl2F23Galois.rootAction fQ φ))
        (fQ.rootSet L) ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers φ) (fQ.rootSet L) :=
    Quotient.congr (Equiv.refl (fQ.rootSet L)) (by
      intro x y
      constructor
      · rintro ⟨⟨_, n, rfl⟩, h⟩
        refine ⟨⟨φ ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, ?_⟩
        change (φ ^ n) • y = x
        rw [← hpow]
        exact h
      · rintro ⟨⟨_, n, rfl⟩, h⟩
        refine ⟨⟨(Sl2F23Galois.rootAction fQ φ) ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, ?_⟩
        change ((Sl2F23Galois.rootAction fQ φ) ^ n) y = x
        rw [hpow]
        exact h)
  unfold orbitSizes
  set instP : Fintype (MulAction.orbitRel.Quotient
      (Subgroup.zpowers (Sl2F23Galois.rootAction fQ φ)) (fQ.rootSet L)) := Fintype.ofFinite _
  exact orbitSizes_eq_map_of_equiv e
    (fun ω => Nat.card (MulAction.orbitRel.Quotient.orbit ω)) (fun ω => by
      obtain ⟨r, rfl⟩ := Quotient.exists_rep ω
      change Nat.card (MulAction.orbitRel.Quotient.orbit (Quotient.mk'' r)) =
        Nat.card (MulAction.orbitRel.Quotient.orbit (Quotient.mk'' r))
      rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.orbitRel.Quotient.orbit_mk]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
      constructor
      · rintro ⟨⟨_, n, rfl⟩, h⟩
        refine ⟨⟨φ ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, ?_⟩
        change (φ ^ n) • r = y
        rw [← hpow]
        exact h
      · rintro ⟨⟨_, n, rfl⟩, h⟩
        refine ⟨⟨(Sl2F23Galois.rootAction fQ φ) ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, ?_⟩
        change ((Sl2F23Galois.rootAction fQ φ) ^ n) r = y
        rw [hpow]
        exact h)

end FrobeniusCycleType

end

end Sl2F23Galois
