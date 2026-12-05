
import Sl2F23Galois.Basic
import Sl2F23Galois.FrobeniusBridge
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.IndexNormal
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.FieldTheory.Finite.Basic

/-!
# Verified polynomial Galois-group certificates

This module supplies the kernel-checked bridge from explicit polynomials to the permutation-theoretic
data consumed by `Sl2F23Galois.FrobeniusBridge` and, eventually, to
`Sl2F23Galois.IsRealizable ℚ G`.  It contains three independent blocks.

## 1. The discriminant-square criterion

* `Sl2F23Galois.rootAction_mem_alternatingGroup_iff_isSquare_discr`: for a monic separable
  polynomial `f` over a field `K` with `2 ≠ 0`, the Galois action on the roots of `f` consists of
  even permutations if and only if `discr f` is a square in `K`.  The proof compares the
  Vandermonde product of the roots with the resultant `Res(f, f')` and uses the sign formula
  `σ V = sign(rootAction σ) * V`.

## 2. Kernel-checked mod-`p` certificates

* `Sl2F23Galois.separable_of_bezout`: an explicit Bézout identity `u * f + v * f' = 1` certifies
  separability.
* `Sl2F23Galois.separable_map_zmod_of_bezout`: a Bézout certificate `U * f + V * f' = C D` over
  `ℤ` with `0 < D < p` certifies that `f mod p` is separable.
* `Sl2F23Galois.normalizedFactors_eq_of_prod_factorization` and
  `Sl2F23Galois.normalizedFactors_natDegree_eq_of_prod_factorization`: an explicit factorization
  `f = C c * ∏ i ∈ s, g i` into monic irreducible factors gives the exact normalized factorization
  and its degree multiset, in the shape consumed by
  `Sl2F23Galois.exists_frobenius_cycleType_eq_factorizationType`.
* `Sl2F23Galois.irreducible_map_rat_of_irreducible_map_zmod`: a monic integer polynomial whose
  reduction mod `p` is irreducible is irreducible over `ℚ`.

## 3. The resolvent orbit bridge

* `Sl2F23Galois.orbitSizes_eq_map_natDegree_of_resolvent`: for a finite `Gal(L/K)`-set `T`, a
  `Gal(L/K)`-equivariant injection `s : T → L` and monic irreducible pairwise distinct factors
  `q : ι → K[X]` with `∏ i, q i = ∏ t, (X - C (s t))` over `L`, the multiset of orbit sizes of
  `Gal(L/K)` on `T` equals the multiset of the degrees of the `q i`.  Applied to a `k`-subset sum
  resolvent this is the upper-bound mechanism `G ≤ H` used for separating candidate Galois groups
  (for example the `182 + 182` triple-sum resolvent of the degree-14 `PSL₂(𝔽₁₃)` polynomial).

All results are proved within the standard three axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no `native_decide`.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


namespace Sl2F23Galois

open Polynomial IntermediateField
open scoped Polynomial

universe u v w

noncomputable section

/-! ## Section 1: The discriminant-square criterion for arbitrary degree

For a monic separable polynomial `f` over a field `K` of characteristic different from two, the
Galois action on the roots of `f` is by even permutations if and only if `discr f` is a square
in `K`.  This generalizes `Sl2F23Galois.CubicS3.not_isSquare_discr_iff_surjective_rootAction`
from degree three to arbitrary degree. -/

/-- The Vandermonde product `∏_{i < j} (α i - α j)` attached to an enumeration `α` of the roots. -/
private def vander {L : Type*} [CommRing L] {n : ℕ} (α : Fin n → L) : L :=
  ∏ j, ∏ i ∈ Finset.Iio j, (α i - α j)

/-- Permuting the indices multiplies the Vandermonde product by the sign of the permutation. -/
private lemma vander_perm {L : Type*} [CommRing L] {n : ℕ} (α : Fin n → L)
    (τ : Equiv.Perm (Fin n)) :
    vander (fun i => α (τ i)) = (Equiv.Perm.sign τ : ℤˣ) * vander α :=
  Equiv.Perm.prod_Iio_comp_eq_sign_mul_prod τ (f := fun i j => α i - α j)
    (fun i j => by ring)

private lemma prod_Iio_swap {L : Type*} [CommRing L] {n : ℕ} (α : Fin n → L) :
    (∏ i, ∏ j ∈ Finset.Iio i, (α j - α i)) = vander α :=
  rfl

private lemma prod_Ioi_swap {L : Type*} [CommRing L] {n : ℕ} (α : Fin n → L) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j)) = vander α := by
  rw [vander]
  exact Finset.prod_comm' (s := Finset.univ) (t := fun i => Finset.Ioi i) (t' := Finset.univ)
    (s' := fun j => Finset.Iio j) (f := fun i j => α i - α j) (fun x y => by
      simp [Finset.mem_Iio, Finset.mem_Ioi, and_comm])

private lemma prod_Iio_eq_neg_pow_mul_vander {L : Type*} [CommRing L] {n : ℕ} (α : Fin n → L) :
    (∏ i, ∏ j ∈ Finset.Iio i, (α i - α j)) = (-1) ^ (n * (n - 1) / 2) * vander α := by
  have h1 : ∀ i : Fin n, (∏ j ∈ Finset.Iio i, (α i - α j)) =
      (-1) ^ (Finset.Iio i).card * (∏ j ∈ Finset.Iio i, (α j - α i)) := by
    intro i
    calc (∏ j ∈ Finset.Iio i, (α i - α j))
        = ∏ j ∈ Finset.Iio i, (-(α j - α i)) :=
          Finset.prod_congr rfl fun j _ => by ring
      _ = (-1) ^ (Finset.Iio i).card * (∏ j ∈ Finset.Iio i, (α j - α i)) :=
          Finset.prod_neg _
  calc (∏ i, ∏ j ∈ Finset.Iio i, (α i - α j))
      = ∏ i, ((-1) ^ (Finset.Iio i).card * ∏ j ∈ Finset.Iio i, (α j - α i)) :=
        Finset.prod_congr rfl fun i _ => h1 i
    _ = (∏ i, (-1) ^ (Finset.Iio i).card) * (∏ i, ∏ j ∈ Finset.Iio i, (α j - α i)) :=
        Finset.prod_mul_distrib
    _ = (-1) ^ (∑ i, (Finset.Iio i).card) * (∏ i, ∏ j ∈ Finset.Iio i, (α j - α i)) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = (-1) ^ (n * (n - 1) / 2) * vander α := by
        rw [prod_Iio_swap]
        congr 2
        calc (∑ i : Fin n, (Finset.Iio i).card) = ∑ i : Fin n, (i : ℕ) :=
              Finset.sum_congr rfl fun i _ => Fin.card_Iio i
          _ = ∑ i ∈ Finset.range n, i := Fin.sum_univ_eq_sum_range (fun i => i) n
          _ = n * (n - 1) / 2 := Finset.sum_range_id n

private lemma disjoint_Iio_Ioi {n : ℕ} (i : Fin n) : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb hab
  rw [hab] at ha
  exact absurd (Finset.mem_Iio.mp ha) (not_lt.mpr (Finset.mem_Ioi.mp hb).le)

private lemma univ_erase_eq_Iio_union_Ioi {n : ℕ} (i : Fin n) :
    (Finset.univ.erase i : Finset (Fin n)) = Finset.Iio i ∪ Finset.Ioi i := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
    Finset.mem_Ioi]
  exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩

private lemma prod_erase_eq_mul {L : Type*} [CommRing L] {n : ℕ} (α : Fin n → L) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      (∏ j ∈ Finset.Iio i, (α i - α j)) * (∏ j ∈ Finset.Ioi i, (α i - α j)) := by
  rw [univ_erase_eq_Iio_union_Ioi]
  exact Finset.prod_union (disjoint_Iio_Ioi i)

private lemma vander_mul_self_eq_prod_erase {L : Type*} [CommRing L] {n : ℕ} (α : Fin n → L) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      (-1) ^ (n * (n - 1) / 2) * (vander α * vander α) := by
  rw [Finset.prod_congr rfl (fun i _ => prod_erase_eq_mul α i), Finset.prod_mul_distrib]
  rw [prod_Iio_eq_neg_pow_mul_vander, prod_Ioi_swap]
  ring

/-! ### The Vandermonde square equals the discriminant -/

private lemma erase_map_enum {L : Type*} [DecidableEq L] {n : ℕ} {α : Fin n → L}
    (hα : Function.Injective α) (i : Fin n) :
    (Finset.univ.val.map α).erase (α i) = (Finset.univ.erase i).val.map α := by
  have hnd : (Finset.univ.val.map α).Nodup :=
    (Finset.univ : Finset (Fin n)).nodup.map hα
  rw [hnd.erase_eq_filter, Multiset.filter_map]
  congr 1
  apply (Multiset.Nodup.ext ?_ ?_).mpr
  · intro a
    simp only [Multiset.mem_filter, Finset.mem_val, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun h => ⟨fun hai => h (by rw [hai]), trivial⟩, fun h ha => h.1 (hα ha)⟩
  · exact (Finset.univ : Finset (Fin n)).nodup.filter _
  · exact (Finset.univ.erase i).nodup

/-- The square of the Vandermonde product of an enumeration of the roots of a monic polynomial
equals the discriminant, mapped to the splitting field. -/
private lemma vander_sq_eq_discr {K : Type*} [Field K] {f : K[X]} (hm : f.Monic)
    (hn : 0 < f.natDegree) (α : Fin f.natDegree → f.SplittingField)
    (hα_inj : Function.Injective α)
    (hα_root : ∀ i, α i ∈ f.rootSet f.SplittingField) :
    (vander α) ^ 2 = algebraMap K f.SplittingField f.discr := by
  classical
  let L := f.SplittingField
  let g : L[X] := f.map (algebraMap K L)
  have hg_monic : g.Monic := hm.map (algebraMap K L)
  have hg_split : g.Splits := SplittingField.splits f
  have hg_prod : g = ∏ i : Fin f.natDegree, (X - C (α i)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _) hg_monic ?_ ?_
    · refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        exact Polynomial.pairwise_coprime_X_sub_C hα_inj hij
      · intro i _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map]
        simpa [Polynomial.aeval_def] using (Polynomial.mem_rootSet.mp (hα_root i)).2
    · rw [hm.natDegree_map (algebraMap K L),
        Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      simp
  have hg_roots : g.roots = (Finset.univ : Finset (Fin f.natDegree)).val.map α := by
    have hne : (∏ i : Fin f.natDegree, (X - C (α i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (α i)
    rw [hg_prod, Polynomial.roots_prod (fun i => X - C (α i)) Finset.univ hne]
    simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hg_deg : g.natDegree = f.natDegree := hm.natDegree_map (algebraMap K L)
  have hg_pos : 0 < g.natDegree := by rw [hg_deg]; exact hn
  -- (A) the resultant equals the product of the derivative evaluations at the roots
  have hA : Polynomial.resultant g g.derivative g.natDegree (g.natDegree - 1) =
      ∏ i : Fin f.natDegree, g.derivative.eval (α i) := by
    have h1 := Polynomial.resultant_eq_prod_eval g g.derivative (g.natDegree - 1)
      (Polynomial.natDegree_derivative_le g) hg_split
    rw [h1, hg_monic.leadingCoeff, one_pow, one_mul, hg_roots, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod]
    rfl
  -- (B) the derivative at a root is the product over the other roots
  have hB : ∀ i : Fin f.natDegree, g.derivative.eval (α i) =
      ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    intro i
    have hroot : α i ∈ g.roots := by
      rw [hg_roots]
      exact Multiset.mem_map_of_mem α (Finset.mem_univ i)
    rw [hg_split.eval_root_derivative hg_monic hroot, hg_roots, erase_map_enum hα_inj i,
      Multiset.map_map]
    rfl
  -- (C) multiply out
  have hprod : Polynomial.resultant g g.derivative g.natDegree (g.natDegree - 1) =
      (-1 : L) ^ (f.natDegree * (f.natDegree - 1) / 2) * (vander α * vander α) := by
    rw [hA, Finset.prod_congr rfl (fun i _ => hB i), vander_mul_self_eq_prod_erase]
  have hres : Polynomial.resultant g g.derivative g.natDegree (g.natDegree - 1) =
      (-1 : L) ^ (f.natDegree * (f.natDegree - 1) / 2) * g.discr := by
    have h := Polynomial.resultant_deriv (f := g)
      (Polynomial.natDegree_pos_iff_degree_pos.mp hg_pos)
    rw [hg_monic.leadingCoeff, mul_one] at h
    have hE : g.natDegree * (g.natDegree - 1) / 2 = f.natDegree * (f.natDegree - 1) / 2 := by
      rw [hg_deg]
    rw [hE] at h
    exact h
  have hdiscr_map : g.discr = algebraMap K L f.discr := by
    have hf_deg : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hn
    have h1 := Polynomial.resultant_deriv (f := f) hf_deg
    have h2 : algebraMap K L
          (Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1)) =
        (-1 : L) ^ (f.natDegree * (f.natDegree - 1) / 2) * algebraMap K L f.discr := by
      have h3 := congrArg (algebraMap K L) h1
      simp only [map_mul, map_pow, map_neg, map_one] at h3
      rw [hm.leadingCoeff, map_one, mul_one] at h3
      exact h3
    have h4 : Polynomial.resultant g g.derivative g.natDegree (g.natDegree - 1) =
        (-1 : L) ^ (f.natDegree * (f.natDegree - 1) / 2) * algebraMap K L f.discr := by
      have h5 := (Polynomial.resultant_map_map (f := f) (g := f.derivative)
        (m := f.natDegree) (n := f.natDegree - 1) (φ := algebraMap K L)).trans h2
      rw [← Polynomial.derivative_map] at h5
      rw [show Polynomial.resultant g g.derivative f.natDegree (f.natDegree - 1) =
          Polynomial.resultant g g.derivative g.natDegree (g.natDegree - 1) from by
            rw [hg_deg]] at h5
      exact h5
    rw [h4] at hres
    exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : L) ≠ 0)) hres).symm
  have hcancel : vander α * vander α = g.discr := by
    have h := hprod.symm.trans hres
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : L) ≠ 0)) h
  rw [← hdiscr_map, pow_two]
  exact hcancel

/-! ### The criterion -/

/-- **Discriminant-square criterion.**  For a monic separable polynomial `f` over a field `K` with
`2 ≠ 0`, the Galois action on the roots of `f` consists of even permutations if and only if
`discr f` is a square in `K`. -/
theorem rootAction_mem_alternatingGroup_iff_isSquare_discr {K : Type*} [Field K] (f : K[X])
    [DecidableEq (f.rootSet f.SplittingField)] (hm : f.Monic) (hsep : f.Separable)
    (h2 : (2 : K) ≠ 0) :
    (∀ σ : f.Gal, rootAction f σ ∈ alternatingGroup (f.rootSet f.SplittingField)) ↔
      IsSquare f.discr := by
  classical
  by_cases hdeg : f.natDegree = 0
  · -- constant case: `f = 1`
    have hf1 : f = 1 := by
      have hcoeff : f.coeff 0 = 1 := by
        rw [← hdeg, Polynomial.coeff_natDegree]
        exact hm.leadingCoeff
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hcoeff, Polynomial.C_1]
    have hdiscr : f.discr = 1 := by
      rw [hf1]
      simpa using Polynomial.discr_C (1 : K)
    have hrootset : f.rootSet f.SplittingField = ∅ := by rw [hf1]; exact Polynomial.rootSet_one _
    haveI : Subsingleton (f.rootSet f.SplittingField) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      exact absurd x.2 (by simp [hrootset])
    constructor
    · intro _
      exact ⟨1, by rw [hdiscr]; ring⟩
    · intro _ σ
      rw [Equiv.Perm.mem_alternatingGroup]
      have h1 : rootAction f σ = 1 := Subsingleton.elim _ _
      rw [h1]
      simp
  · -- positive degree
    have hn : 0 < f.natDegree := Nat.pos_of_ne_zero hdeg
    let L := f.SplittingField
    haveI : IsGalois K L := IsGalois.of_separable_splitting_field hsep
    have hsplit : (f.map (algebraMap K L)).Splits := SplittingField.splits f
    have hcard : Fintype.card (f.rootSet L) = f.natDegree :=
      card_rootSet_eq_natDegree hsep hsplit
    let e : f.rootSet L ≃ Fin f.natDegree := Fintype.equivFinOfCardEq hcard
    let α : Fin f.natDegree → L := fun i => (e.symm i : L)
    have hα_inj : Function.Injective α := fun i j hij => e.symm.injective (Subtype.ext hij)
    have hα_root : ∀ i, α i ∈ f.rootSet L := fun i => (e.symm i).2
    let V : L := vander α
    have hV2 : V ^ 2 = algebraMap K L f.discr := vander_sq_eq_discr hm hn α hα_inj hα_root
    have hV_ne : V ≠ 0 := by
      show vander α ≠ 0
      rw [vander]
      refine Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      exact sub_ne_zero.mpr fun h => ne_of_lt (Finset.mem_Iio.mp hi) (hα_inj h)
    have h2L : (2 : L) ≠ 0 := by
      intro h0
      have h1 : algebraMap K L (2 : K) = algebraMap K L (0 : K) := by
        rw [map_ofNat, h0, map_zero]
      exact h2 ((algebraMap K L).injective h1)
    have hσV : ∀ σ : f.Gal, σ V =
        ((Equiv.Perm.sign (e.permCongr (rootAction f σ)) : ℤˣ) : L) * V := by
      intro σ
      have hτ : ∀ i, α (e.permCongr (rootAction f σ) i) = σ (α i) := by
        intro i
        rw [Equiv.permCongr_apply]
        dsimp only [α]
        rw [Equiv.symm_apply_apply]
        rfl
      calc σ V = ∏ j : Fin f.natDegree, ∏ i ∈ Finset.Iio j, (σ (α i) - σ (α j)) := by
            show σ (vander α) = _
            simp only [vander, map_prod, map_sub]
        _ = ∏ j : Fin f.natDegree, ∏ i ∈ Finset.Iio j,
              (α (e.permCongr (rootAction f σ) i) -
                α (e.permCongr (rootAction f σ) j)) := by
            refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
            rw [hτ i, hτ j]
        _ = ((Equiv.Perm.sign (e.permCongr (rootAction f σ)) : ℤˣ) : L) * V :=
            vander_perm α _
    constructor
    · -- all signs are even: `discr f` is a square
      intro hAll
      have hsign : ∀ σ : f.Gal, Equiv.Perm.sign (e.permCongr (rootAction f σ)) = 1 := by
        intro σ
        rw [Equiv.Perm.sign_permCongr e (rootAction f σ)]
        exact Equiv.Perm.mem_alternatingGroup.mp (hAll σ)
      have hfix : ∀ σ : f.Gal, σ V = V := by
        intro σ
        rw [hσV σ, hsign σ]
        simp
      obtain ⟨q, hq⟩ :=
        (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) V).mpr fun σ => hfix σ
      refine ⟨q, ?_⟩
      apply (algebraMap K L).injective
      rw [map_mul]
      rw [hq]
      simpa [pow_two] using hV2.symm
    · -- `discr f` is a square: all signs are even
      intro hsq
      obtain ⟨q, hq⟩ := hsq
      have hfac : (V - algebraMap K L q) * (V + algebraMap K L q) = 0 := by
        have h1 : V ^ 2 = (algebraMap K L q) ^ 2 := by
          rw [hV2, hq, map_mul, sq]
        linear_combination h1
      have hfix : ∀ σ : f.Gal, σ V = V := by
        intro σ
        rcases mul_eq_zero.mp hfac with h | h
        · rw [sub_eq_zero.mp h]
          exact AlgEquiv.commutes σ q
        · rw [eq_neg_of_add_eq_zero_left h, map_neg]
          exact congrArg Neg.neg (AlgEquiv.commutes σ q)
      intro σ
      rw [Equiv.Perm.mem_alternatingGroup]
      rw [← Equiv.Perm.sign_permCongr e (rootAction f σ)]
      have h1 := hσV σ
      rw [hfix σ] at h1
      have h3 : ((Equiv.Perm.sign (e.permCongr (rootAction f σ)) : ℤˣ) : L) = 1 := by
        have h2 : ((Equiv.Perm.sign (e.permCongr (rootAction f σ)) : ℤˣ) : L) * V = 1 * V := by
          rw [one_mul]
          exact h1.symm
        exact mul_right_cancel₀ hV_ne h2
      rcases Int.units_eq_one_or (Equiv.Perm.sign (e.permCongr (rootAction f σ))) with h | h
      · exact h
      · exfalso
        rw [h] at h3
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h3
        exact h2L (by linear_combination -h3)

/-! ## Section 2: Kernel-checked mod-`p` certificates -/

section ModPCertificates

/-- A Bézout identity `u * f + v * f' = 1` certifies separability of `f`. -/
theorem separable_of_bezout {R : Type*} [CommRing R] {f : R[X]} {u v : R[X]}
    (h : u * f + v * f.derivative = 1) : f.Separable :=
  (Polynomial.separable_def f).mpr ⟨u, v, h⟩

/-- Bézout certificate over `ℤ` for the separability of the reduction mod `p`: if
`U * f + V * f' = C D` with `0 < D < p` and `p` prime, then `f mod p` is separable. -/
theorem separable_map_zmod_of_bezout {f : ℤ[X]} {p : ℕ} [Fact p.Prime] {D : ℕ} (hD : 0 < D)
    (hDp : D < p) (U V : ℤ[X]) (hbez : U * f + V * f.derivative = C (D : ℤ)) :
    (f.map (Int.castRingHom (ZMod p))).Separable := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hmap : (U.map φ) * (f.map φ) + (V.map φ) * (f.map φ).derivative =
      C ((D : ℤ) : ZMod p) := by
    have h := congrArg (Polynomial.map φ) hbez
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h
    exact h
  have hcop : Nat.Coprime D p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hD hDp)).symm
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime D hcop
  have hu : (u : ZMod p) = (D : ZMod p) := ZMod.coe_unitOfCoprime D hcop
  refine separable_of_bezout (u := C ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * U.map φ)
    (v := C ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * V.map φ) ?_
  calc (C ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * U.map φ) * (f.map φ) +
        (C ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * V.map φ) * (f.map φ).derivative
      = C ((u⁻¹ : (ZMod p)ˣ) : ZMod p) *
          ((U.map φ) * (f.map φ) + (V.map φ) * (f.map φ).derivative) := by ring
    _ = C ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * C ((D : ℤ) : ZMod p) := by rw [hmap]
    _ = C (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * ((D : ℤ) : ZMod p)) := by rw [← map_mul]
    _ = C 1 := by rw [Int.cast_natCast, ← hu, Units.inv_mul, map_one]
    _ = 1 := by simp

/-- Exact factorization certificate: if `f = C c * ∏ i ∈ s, g i` with `c ≠ 0` and each `g i`
monic irreducible, then the normalized factorization of `f` is exactly the multiset `g i`. -/
theorem normalizedFactors_eq_of_prod_factorization {R : Type*} [Field R] [NormalizationMonoid R]
    {ι : Type*} (s : Finset ι) {f : R[X]} {c : R} {g : ι → R[X]}
    (hfac : f = C c * ∏ i ∈ s, g i) (hc : c ≠ 0)
    (hmon : ∀ i ∈ s, (g i).Monic) (hirr : ∀ i ∈ s, Irreducible (g i)) :
    UniqueFactorizationMonoid.normalizedFactors f = s.val.map g := by
  have hC : IsUnit (C c : R[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hg_ne : ∀ i ∈ s, g i ≠ 0 := fun i hi => (hirr i hi).ne_zero
  have hprod_ne : (∏ i ∈ s, g i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hg_ne
  rw [hfac, UniqueFactorizationMonoid.normalizedFactors_mul hC.ne_zero hprod_ne,
    UniqueFactorizationMonoid.normalizedFactors_of_isUnit hC, zero_add]
  have h1 : UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ s, g i) =
      (s.val.map g).map normalize := by
    rw [Finset.prod_eq_multiset_prod]
    exact UniqueFactorizationMonoid.normalizedFactors_prod_eq _ (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
      exact hirr i (by simpa using hi))
  rw [h1, Multiset.map_map]
  exact Multiset.map_congr rfl fun i hi =>
    (hmon i (by simpa using hi)).normalize_eq_self

/-- Degree-multiset form of the exact factorization certificate, in the shape consumed by
`Sl2F23Galois.exists_frobenius_cycleType_eq_factorizationType`. -/
theorem normalizedFactors_natDegree_eq_of_prod_factorization {R : Type*} [Field R]
    [NormalizationMonoid R] {ι : Type*} (s : Finset ι) {f : R[X]} {c : R} {g : ι → R[X]}
    (hfac : f = C c * ∏ i ∈ s, g i) (hc : c ≠ 0)
    (hmon : ∀ i ∈ s, (g i).Monic) (hirr : ∀ i ∈ s, Irreducible (g i)) :
    (UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree =
      s.val.map (fun i => (g i).natDegree) := by
  rw [normalizedFactors_eq_of_prod_factorization s hfac hc hmon hirr, Multiset.map_map]
  rfl

/-- **Irreducibility over `ℚ` from irreducibility mod `p`**: a monic integer polynomial whose
reduction mod `p` is irreducible is irreducible over `ℚ`. -/
theorem irreducible_map_rat_of_irreducible_map_zmod {f : ℤ[X]} (hm : f.Monic) {p : ℕ}
    [Fact p.Prime] (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  haveI : (nilradical ℤ).IsPrime := by
    rw [nilradical_eq_zero ℤ, Ideal.zero_eq_bot]
    infer_instance
  have hZ : Irreducible f :=
    Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
      (Int.castRingHom (ZMod p)) f hm hirr
  have h := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hZ
  simpa [Int.castRingHom] using h

end ModPCertificates

/-! ## Section 3: The resolvent orbit bridge -/

section ResolventBridge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]

/-- The action of `Gal(L/K)` on the root set of a polynomial with roots in `L`. -/
private instance instRootSetMulAction (R : K[X]) : MulAction Gal(L/K) (R.rootSet L) where
  smul σ x := ⟨σ x, rootSet_mapsTo σ.toAlgHom x.2⟩
  one_smul x := by ext; rfl
  mul_smul σ τ x := by ext; rfl

private lemma rootSet_smul_coe (R : K[X]) (σ : Gal(L/K)) (x : R.rootSet L) :
    ((σ • x : R.rootSet L) : L) = σ x := rfl

private lemma minpoly_eq_of_mem_orbit {R : K[X]} {r r' : R.rootSet L}
    (h : r' ∈ MulAction.orbit Gal(L/K) r) : minpoly K (r' : L) = minpoly K (r : L) := by
  obtain ⟨σ, hσ⟩ := h
  have hy : (r' : L) = σ (r : L) := by rw [← hσ]; rfl
  rw [hy, minpoly.algEquiv_eq]

private lemma mem_orbit_of_minpoly_eq {R : K[X]} {r r' : R.rootSet L}
    (h : minpoly K (r' : L) = minpoly K (r : L)) : r' ∈ MulAction.orbit Gal(L/K) r := by
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := L)).mp h
  exact ⟨σ, Subtype.ext hσ⟩

/-- The orbit of a root `r` of `R` has the same cardinality as the root set of `minpoly K r`,
namely `(minpoly K r).natDegree`. -/
private lemma orbit_card_eq_natDegree_minpoly {R : K[X]} (hR : R.Monic)
    (hsplit : (R.map (algebraMap K L)).Splits) (r : R.rootSet L) :
    Nat.card (MulAction.orbit Gal(L/K) r) = (minpoly K (r : L)).natDegree := by
  have hroot : Polynomial.aeval (r : L) R = 0 := (Polynomial.mem_rootSet'.mp r.2).2
  have hint : IsIntegral K (r : L) := ⟨R, hR, hroot⟩
  have hmin_mon : (minpoly K (r : L)).Monic := minpoly.monic hint
  have hmin_dvd : minpoly K (r : L) ∣ R := minpoly.dvd K (r : L) hroot
  have hmin_split : ((minpoly K (r : L)).map (algebraMap K L)).Splits :=
    hsplit.of_dvd (hR.map (algebraMap K L)).ne_zero (Polynomial.map_dvd _ hmin_dvd)
  have hcard : Nat.card (MulAction.orbit Gal(L/K) r) =
      Nat.card ((minpoly K (r : L)).rootSet L) := by
    refine Nat.card_congr
      { toFun := fun y =>
          ⟨(y.1 : R.rootSet L).1, by
            obtain ⟨σ, hσ⟩ := y.2
            have hy : ((y.1 : R.rootSet L) : L) = σ (r : L) := by rw [← hσ]; rfl
            refine Polynomial.mem_rootSet'.mpr ⟨?_, ?_⟩
            · exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective K L)).mpr
                hmin_mon.ne_zero
            · rw [hy, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
        invFun := fun y =>
          ⟨⟨y.1, by
              obtain ⟨q, hq⟩ := hmin_dvd
              refine Polynomial.mem_rootSet'.mpr ⟨?_, ?_⟩
              · exact (Polynomial.map_ne_zero_iff
                  (FaithfulSMul.algebraMap_injective K L)).mpr hR.ne_zero
              · have h1 := congrArg (Polynomial.aeval y.1) hq
                simp only [map_mul] at h1
                rw [h1, (Polynomial.mem_rootSet'.mp y.2).2, zero_mul]⟩,
            by
              have hy_int : IsIntegral K y.1 :=
                ⟨minpoly K (r : L), hmin_mon, (Polynomial.mem_rootSet'.mp y.2).2⟩
              have hdvd : minpoly K y.1 ∣ minpoly K (r : L) :=
                minpoly.dvd K y.1 (Polynomial.mem_rootSet'.mp y.2).2
              have heq : minpoly K y.1 = minpoly K (r : L) :=
                (Polynomial.eq_of_monic_of_associated hmin_mon (minpoly.monic hy_int)
                  (((minpoly.irreducible hint).dvd_iff.mp hdvd).resolve_left
                    (minpoly.not_isUnit K y.1))).symm
              exact mem_orbit_of_minpoly_eq heq⟩
        left_inv := fun y => Subtype.ext rfl
        right_inv := fun y => Subtype.ext rfl }
  rw [hcard, Nat.card_eq_fintype_card]
  exact Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K (r : L)) hmin_split

/-- Orbit sizes computed through an equivalence with the orbit quotient. -/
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

/-- **Resolvent orbit bridge.** Let `T` be a finite `Gal(L/K)`-set, `s : T → L` a
`Gal(L/K)`-equivariant injection, and `q : ι → K[X]` monic irreducible pairwise distinct factors
whose product over `L` equals `∏ t, (X - C (s t))`. Then the multiset of orbit sizes of
`Gal(L/K)` on `T` equals the multiset of the degrees of the `q i`. -/
theorem orbitSizes_eq_map_natDegree_of_resolvent
    {T : Type*} [Fintype T] [MulAction Gal(L/K) T] (s : T → L)
    (hs : ∀ (σ : Gal(L/K)) (t : T), s (σ • t) = σ (s t)) (hinj : Function.Injective s)
    {ι : Type*} [Fintype ι] (q : ι → K[X]) (hmon : ∀ i, (q i).Monic)
    (hirr : ∀ i, Irreducible (q i)) (hinjq : Function.Injective q)
    (hmap : ∏ i, (q i).map (algebraMap K L) = ∏ t : T, (X - C (s t))) :
    orbitSizes Gal(L/K) T = Finset.univ.val.map (fun i => (q i).natDegree) := by
  classical
  -- each factor divides the splitting product, hence splits in `L`
  have hfactor_dvd : ∀ i, (q i).map (algebraMap K L) ∣ ∏ t : T, (X - C (s t)) := by
    intro i
    rw [← hmap]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hprod_splits : (∏ t : T, (X - C (s t)) : L[X]).Splits :=
    Finset.prod_induction _ _ (fun _ _ => Polynomial.Splits.mul) Polynomial.Splits.one
      (fun t _ => Polynomial.Splits.X_sub_C (s t))
  have hprod_ne : (∏ t : T, (X - C (s t)) : L[X]) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => Polynomial.X_sub_C_ne_zero (s t)
  have hfactor_splits : ∀ i, ((q i).map (algebraMap K L)).Splits :=
    fun i => hprod_splits.of_dvd hprod_ne (hfactor_dvd i)
  -- the `Gal(L/K)`-stable subsets `Ti i` of `T`
  let Ti : ι → Set T := fun i => {t | s t ∈ (q i).rootSet L}
  have hroot_smul : ∀ (i : ι) (σ : Gal(L/K)) (x : L),
      σ x ∈ (q i).rootSet L ↔ x ∈ (q i).rootSet L := by
    intro i σ x
    have hiff : ∀ (τ : Gal(L/K)) (y : L), y ∈ (q i).rootSet L → τ y ∈ (q i).rootSet L := by
      intro τ y hy
      refine Polynomial.mem_rootSet'.mpr ⟨?_, ?_⟩
      · exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective K L)).mpr
          (hirr i).ne_zero
      · rw [Polynomial.aeval_algHom_apply, (Polynomial.mem_rootSet'.mp hy).2, map_zero]
    exact ⟨fun hx => by
        have h := hiff σ⁻¹ (σ x) hx
        simpa using h,
      fun hx => hiff σ x hx⟩
  have hTi_stable : ∀ (i : ι) (σ : Gal(L/K)) (t : T), σ • t ∈ Ti i ↔ t ∈ Ti i := by
    intro i σ t
    show s (σ • t) ∈ (q i).rootSet L ↔ s t ∈ (q i).rootSet L
    rw [hs σ t]
    exact hroot_smul i σ (s t)
  have hmin_of_mem : ∀ (i : ι) {t : T}, t ∈ Ti i → minpoly K (s t) = q i := by
    intro i t ht
    exact (minpoly.eq_of_irreducible_of_monic (hirr i)
      (Polynomial.mem_rootSet'.mp ht).2 (hmon i)).symm
  -- each `Ti i` is a single orbit
  have hTi_orbit : ∀ (i : ι) (t t' : Ti i), (t' : T) ∈ MulAction.orbit Gal(L/K) (t : T) := by
    intro i t t'
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := L)).mp
      ((hmin_of_mem i t.2).trans (hmin_of_mem i t'.2).symm).symm
    exact ⟨σ, hinj (by rw [hs σ (t : T)]; exact hσ)⟩
  have hTi_nonempty : ∀ i, (Ti i).Nonempty := by
    intro i
    have hdeg : ((q i).map (algebraMap K L)).degree ≠ 0 := by
      have h1 : ((q i).map (algebraMap K L)).natDegree = (q i).natDegree :=
        (hmon i).natDegree_map _
      have h2 : (q i).natDegree ≠ 0 := (hirr i).natDegree_pos.ne'
      rw [Polynomial.degree_eq_natDegree ((hmon i).map _).ne_zero, h1]
      exact_mod_cast h2
    obtain ⟨x, hx⟩ := (hfactor_splits i).exists_eval_eq_zero hdeg
    have hxroot : x ∈ (q i).rootSet L := by
      refine Polynomial.mem_rootSet'.mpr ⟨?_, ?_⟩
      · exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective K L)).mpr
          (hirr i).ne_zero
      · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hx]
    -- `x` is a root of the splitting product, hence of the form `s t`
    have hxprod : (∏ t : T, (X - C (s t)) : L[X]).eval x = 0 := by
      obtain ⟨w, hw⟩ := hfactor_dvd i
      rw [hw, Polynomial.eval_mul, Polynomial.eval_map, ← Polynomial.aeval_def,
        (Polynomial.mem_rootSet'.mp hxroot).2, zero_mul]
    rw [Polynomial.eval_prod] at hxprod
    obtain ⟨t, -, ht⟩ := Finset.prod_eq_zero_iff.mp hxprod
    exact ⟨t, by
      show s t ∈ (q i).rootSet L
      have hxst : x = s t := sub_eq_zero.mp (by simpa using ht)
      rwa [← hxst]⟩
  -- the subsets are pairwise disjoint
  have hTi_disj : ∀ (i j : ι) (t : T), t ∈ Ti i → t ∈ Ti j → i = j := by
    intro i j t ht ht'
    exact hinjq ((hmin_of_mem i ht).symm.trans (hmin_of_mem j ht'))
  -- every `t` lies in some `Ti i`
  have hTi_cover : ∀ t : T, ∃ i, t ∈ Ti i := by
    intro t
    have h1 : (∏ i, (q i).map (algebraMap K L)).eval (s t) = 0 := by
      rw [hmap, Polynomial.eval_prod]
      exact Finset.prod_eq_zero_iff.mpr ⟨t, Finset.mem_univ t, by simp⟩
    rw [Polynomial.eval_prod] at h1
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h1
    exact ⟨i, Polynomial.mem_rootSet'.mpr ⟨
      (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective K L)).mpr (hirr i).ne_zero,
      by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hi⟩⟩
  -- cardinality of each piece
  have hroot_is_s : ∀ (i : ι) (x : L), x ∈ (q i).rootSet L → ∃ t : T, s t = x := by
    intro i x hx
    have hxprod : (∏ t : T, (X - C (s t)) : L[X]).eval x = 0 := by
      obtain ⟨w, hw⟩ := hfactor_dvd i
      rw [hw, Polynomial.eval_mul, Polynomial.eval_map, ← Polynomial.aeval_def,
        (Polynomial.mem_rootSet'.mp hx).2, zero_mul]
    rw [Polynomial.eval_prod] at hxprod
    obtain ⟨t, -, ht⟩ := Finset.prod_eq_zero_iff.mp hxprod
    refine ⟨t, ?_⟩
    exact (sub_eq_zero.mp (by simpa using ht)).symm
  have hTi_card : ∀ i, Nat.card (Ti i) = (q i).natDegree := by
    intro i
    have hbij : Ti i ≃ (q i).rootSet L :=
      { toFun := fun t => ⟨s t, t.2⟩
        invFun := fun x =>
          ⟨(hroot_is_s i x.1 x.2).choose, by
            show s ((hroot_is_s i x.1 x.2).choose) ∈ (q i).rootSet L
            rw [(hroot_is_s i x.1 x.2).choose_spec]
            exact x.2⟩
        left_inv := fun t => Subtype.ext (hinj ((hroot_is_s i (s t) t.2).choose_spec))
        right_inv := fun x => Subtype.ext ((hroot_is_s i x.1 x.2).choose_spec) }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card]
    have hsep_i : (q i).Separable := by
      obtain ⟨t, ht⟩ := hTi_nonempty i
      rw [← hmin_of_mem i ht]
      exact Algebra.IsSeparable.isSeparable K (s t)
    exact Polynomial.card_rootSet_eq_natDegree hsep_i (hfactor_splits i)
  -- build the equivalence with the orbit quotient
  let t₀ : ∀ i, Ti i := fun i => ⟨(hTi_nonempty i).choose, (hTi_nonempty i).choose_spec⟩
  let f : ι → MulAction.orbitRel.Quotient Gal(L/K) T := fun i => Quotient.mk'' ((t₀ i : Ti i) : T)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hij' : Quotient.mk'' ((t₀ i : Ti i) : T) =
        Quotient.mk'' ((t₀ j : Ti j) : T) := hij
    have hmem : ((t₀ i : Ti i) : T) ∈ MulAction.orbit Gal(L/K) ((t₀ j : Ti j) : T) :=
      (Quotient.eq'').mp hij'
    obtain ⟨σ, hσ⟩ := hmem
    exact hTi_disj i j ((t₀ i : Ti i) : T) (t₀ i).2 (by
      rw [← hσ]
      exact (hTi_stable j σ ((t₀ j : Ti j) : T)).mpr (t₀ j).2)
  have hf_surj : Function.Surjective f := by
    intro ω
    obtain ⟨t, rfl⟩ := Quotient.exists_rep ω
    obtain ⟨i, hi⟩ := hTi_cover t
    refine ⟨i, ?_⟩
    change Quotient.mk'' ((t₀ i : Ti i) : T) = Quotient.mk'' t
    exact Quotient.sound' (hTi_orbit i ⟨t, hi⟩ (t₀ i))
  have horbit_eq : ∀ i,
      (MulAction.orbit Gal(L/K) ((t₀ i : Ti i) : T) : Set T) = (Ti i : Set T) := by
    intro i
    ext t
    constructor
    · intro ht
      obtain ⟨σ, hσ⟩ := ht
      rw [← hσ]
      exact (hTi_stable i σ ((t₀ i : Ti i) : T)).mpr (t₀ i).2
    · intro ht
      exact hTi_orbit i (t₀ i) ⟨t, ht⟩
  have he : ∀ i, Nat.card (MulAction.orbitRel.Quotient.orbit (f i)) = (q i).natDegree := by
    intro i
    rw [show f i = Quotient.mk'' ((t₀ i : Ti i) : T) from rfl,
      MulAction.orbitRel.Quotient.orbit_mk, ← hTi_card i]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1, (le_of_eq (horbit_eq i)) x.2⟩
        invFun := fun y => ⟨y.1, (le_of_eq (horbit_eq i).symm) y.2⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => Subtype.ext rfl }
  exact (orbitSizes_eq_map_of_equiv (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    (fun i => (q i).natDegree) (fun i => (he i).symm)).symm

end ResolventBridge

end

end Sl2F23Galois
