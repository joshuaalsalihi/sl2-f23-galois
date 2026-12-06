/-
Fidelity check (`FIDELITY.md` #3): Tau Ceti's `FiniteEmbeddingProblem.obstruction` on explicit
`C₄ → C₂` central embedding problems over `ℝ` and `ℚ`.

For any field `K` (`char K ≠ 2`) and non-square `d ∈ K`, the central embedding problem
`1 → {±1} → C₄ → C₂ = Gal(K(√d)/K) → 1` has textbook obstruction `(d, -1)_K ∈ H²(G_K, μ₂) ↪ Br(K)`,
which vanishes iff `d` is a sum of two squares in `K`:
- Over `ℝ` (`ℂ / ℝ`, i.e., `d = -1`): **obstructed** (`obstruction ≠ 0`), because `G_ℝ ≃ C₂` has
  exponent `2` and cannot lift along `C₄ → C₂`.
- Over `ℚ` with `d = -1` (`ℚ(√(-1)) / ℚ`): **obstructed** (`obstruction ≠ 0` and Brauer class `≠ 0`),
  since restricting along `G_ℝ → G_ℚ` reproduces the real obstruction.
- Over `ℚ` with `d = 5` (`ℚ(√5) / ℚ`): **split** (`obstruction = 0` and Brauer class `= 0`),
  explicitly solved by `CyclotomicField 5 ℚ` (`Gal(ℚ(ζ₅)/ℚ) ≃ (ℤ/5ℤ)ˣ ≃ C₄` containing
  `√5 = 2(ζ₅ + ζ₅⁴) + 1`).

Evaluating the **same** uniform `c4ToC2QuadEmbeddingProblem d hd` at `d = -1` (`≠ 0`) and `d = 5`
(`= 0`) machine-checks that Tau Ceti's `FiniteEmbeddingProblem.obstruction` and its Kummer-Brauer
pipeline (`EmbeddingReduction.lean`) are genuinely non-trivial and agree with textbook Galois
cohomology on both obstructed and unobstructed cases.
-/
import Sl2F23Galois.EmbeddingReduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois.Fidelity

open Polynomial TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open scoped Polynomial IsMulCommutative

/-! ## 1. The finite central extension `1 → {±1} → C₄ → C₂ → 1` -/

/-- Every element of `Multiplicative (ZMod 2)` is `ofAdd 0` or `ofAdd 1`. -/
private theorem mult_zmod2_cases (a : Multiplicative (ZMod 2)) :
    a = Multiplicative.ofAdd (0 : ZMod 2) ∨ a = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h (Multiplicative.toAdd a) with h0 | h1
  · exact Or.inl (by simpa using congrArg Multiplicative.ofAdd h0)
  · exact Or.inr (by simpa using congrArg Multiplicative.ofAdd h1)

/-- Every element of `Multiplicative (ZMod 4)` is one of `ofAdd 0, 1, 2, 3`. -/
private theorem mult_zmod4_cases (a : Multiplicative (ZMod 4)) :
    a = Multiplicative.ofAdd (0 : ZMod 4) ∨ a = Multiplicative.ofAdd (1 : ZMod 4) ∨
      a = Multiplicative.ofAdd (2 : ZMod 4) ∨ a = Multiplicative.ofAdd (3 : ZMod 4) := by
  have h : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases h (Multiplicative.toAdd a) with h0 | h1 | h2 | h3
  · exact Or.inl (by simpa using congrArg Multiplicative.ofAdd h0)
  · exact Or.inr (Or.inl (by simpa using congrArg Multiplicative.ofAdd h1))
  · exact Or.inr (Or.inr (Or.inl (by simpa using congrArg Multiplicative.ofAdd h2)))
  · exact Or.inr (Or.inr (Or.inr (by simpa using congrArg Multiplicative.ofAdd h3)))

/-- Canonical quotient homomorphism `C₄ = Multiplicative (ZMod 4) →* C₂ = Multiplicative (ZMod 2)`. -/
def projC4 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

theorem projC4_surjective : Function.Surjective projC4 := by
  intro y
  rcases mult_zmod2_cases y with rfl | rfl
  · exact ⟨Multiplicative.ofAdd (0 : ZMod 4), rfl⟩
  · exact ⟨Multiplicative.ofAdd (1 : ZMod 4), rfl⟩

/-- Every element of `C₄` of order dividing `2` lies in `ker projC4`. -/
theorem projC4_eq_one_of_sq_eq_one {x : Multiplicative (ZMod 4)} (hx : x ^ 2 = 1) :
    projC4 x = 1 := by
  rcases mult_zmod4_cases x with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (congrArg Multiplicative.toAdd hx) (by decide)
  · rfl
  · exact absurd (congrArg Multiplicative.toAdd hx) (by decide)

theorem projC4_ker_comm :
    ∀ x ∈ projC4.ker, ∀ y ∈ projC4.ker, x * y = y * x :=
  fun x _ y _ => mul_comm x y

/-- Every element of `ker projC4` is `1` or `Multiplicative.ofAdd 2`. -/
private theorem projC4_ker_eq_one_or_two (x : projC4.ker) :
    (x : Multiplicative (ZMod 4)) = 1 ∨
      (x : Multiplicative (ZMod 4)) = Multiplicative.ofAdd (2 : ZMod 4) := by
  have hx : projC4 (x : Multiplicative (ZMod 4)) = 1 := x.2
  rcases mult_zmod4_cases (x : Multiplicative (ZMod 4)) with h | h | h | h
  · left; exact h
  · rw [h] at hx; exact absurd (congrArg Multiplicative.toAdd hx) (by decide)
  · right; exact h
  · rw [h] at hx; exact absurd (congrArg Multiplicative.toAdd hx) (by decide)

/-! ## 2. Test 1: `C₄ → C₂` over `ℝ` (`ℂ / ℝ`) has nonzero obstruction -/

/-- The canonical isomorphism `ℂ ≃ₐ[ℝ] SeparableClosure ℝ`. -/
private noncomputable def complexEquivSepClosureReal : ℂ ≃ₐ[ℝ] SeparableClosure ℝ := by
  let f : ℂ →ₐ[ℝ] SeparableClosure ℝ := IsSepClosed.lift
  refine AlgEquiv.ofBijective f ⟨f.injective, ?_⟩
  intro y
  have hy_alg : IsIntegral ℝ y := Algebra.IsIntegral.isIntegral y
  let P : ℝ[X] := minpoly ℝ y
  have hP_ne : P ≠ 0 := minpoly.ne_zero hy_alg
  have hP_split : (P.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  have hP_map : P.map (algebraMap ℝ (SeparableClosure ℝ)) =
      (P.map (algebraMap ℝ ℂ)).map f.toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    exact f.comp_algebraMap.symm
  have hy_root : (P.map (algebraMap ℝ (SeparableClosure ℝ))).IsRoot y := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℝ y
  rw [hP_map] at hy_root
  have hP_map_ne : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP_ne
  obtain ⟨u, hu_prod⟩ := Polynomial.splits_iff_exists_multiset.mp hP_split
  rw [hu_prod, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod] at hy_root
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C] at hy_root
  have hlc_ne : f (P.map (algebraMap ℝ ℂ)).leadingCoeff ≠ 0 :=
    (map_ne_zero f).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_map_ne)
  have hprod0 : (u.map fun a => Polynomial.eval y (X - C (f a))).prod = 0 :=
    (mul_eq_zero.mp hy_root).resolve_left hlc_ne
  rw [Multiset.prod_eq_zero_iff] at hprod0
  obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp hprod0
  exact ⟨z, (sub_eq_zero.mp (by simpa using hz)).symm⟩

/-- Every element of `AbsoluteGaloisGroup ℝ` has order dividing `2`. -/
theorem absoluteGaloisGroup_real_sq_eq_one (g : AbsoluteGaloisGroup ℝ) : g ^ 2 = 1 := by
  let e := complexEquivSepClosureReal
  let h : ℂ ≃ₐ[ℝ] ℂ := e.trans (g.trans e.symm)
  have hh_sq : h ^ 2 = 1 := by
    have hcard : Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
      rw [IsGalois.card_aut_eq_finrank ℝ ℂ, Complex.finrank_real_complex]
    haveI : Fintype (ℂ ≃ₐ[ℝ] ℂ) := Fintype.ofFinite _
    have hcard' : Fintype.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by rwa [← Nat.card_eq_fintype_card]
    simpa [hcard'] using pow_card_eq_one (x := h)
  have hg_eq : g = e.symm.trans (h.trans e) := by
    ext x
    simp [h]
  rw [hg_eq, pow_two]
  ext x
  have hh2 : h (h (e.symm x)) = e.symm x := by
    rw [pow_two] at hh_sq
    exact congrArg (fun k : ℂ ≃ₐ[ℝ] ℂ => k (e.symm x)) hh_sq
  simp [hh2]

/-- Complex conjugation as an `ℝ`-algebra automorphism of `ℂ`. -/
private noncomputable def realConjAE : ℂ ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofCommutes
    (e :=
      { toFun := starRingEnd ℂ
        invFun := starRingEnd ℂ
        left_inv := Complex.conj_conj
        right_inv := Complex.conj_conj
        map_mul' := map_mul (starRingEnd ℂ)
        map_add' := map_add (starRingEnd ℂ) })
    (fun r => Complex.conj_ofReal r)

/-- Explicit isomorphism `(ℂ ≃ₐ[ℝ] ℂ) ≃* Multiplicative (ZMod 2)` sending `1 ↦ 0` and
`realConjAE ↦ 1`. -/
private noncomputable def complexAutEquivC2 : (ℂ ≃ₐ[ℝ] ℂ) ≃* Multiplicative (ZMod 2) := by
  classical
  have hconj_ne : realConjAE ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := by
    intro h
    have hi : realConjAE Complex.I = Complex.I := by
      simpa using congrArg (fun k : ℂ ≃ₐ[ℝ] ℂ => k Complex.I) h
    have hneg : (-Complex.I : ℂ) = Complex.I := by simpa [realConjAE] using hi
    have h2i : (2 : ℂ) * Complex.I = 0 := by linear_combination -hneg
    have hI0 : Complex.I = 0 := (mul_eq_zero.mp h2i).resolve_left (by norm_num)
    exact Complex.I_ne_zero hI0
  have hcases : ∀ f : ℂ ≃ₐ[ℝ] ℂ, f = 1 ∨ f = realConjAE := by
    intro f
    have hcard : Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
      rw [IsGalois.card_aut_eq_finrank ℝ ℂ, Complex.finrank_real_complex]
    obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.mp hcard
    have h1 : (1 : ℂ ≃ₐ[ℝ] ℂ) ∈ ({a, b} : Set _) := by rw [huniv]; trivial
    have hc : realConjAE ∈ ({a, b} : Set _) := by rw [huniv]; trivial
    have hf : f ∈ ({a, b} : Set _) := by rw [huniv]; trivial
    rcases h1 with rfl | rfl <;> rcases hc with hc | hc
    · exact absurd hc hconj_ne
    · subst hc; exact hf
    · subst hc; exact hf.symm
    · exact absurd hc hconj_ne
  have hconj_sq : realConjAE * realConjAE = 1 := by
    ext z
    change starRingEnd ℂ (starRingEnd ℂ z) = z
    exact Complex.conj_conj z
  refine
    { toFun := fun f => if f = 1 then Multiplicative.ofAdd (0 : ZMod 2) else Multiplicative.ofAdd (1 : ZMod 2)
      invFun := fun a => if a = Multiplicative.ofAdd (0 : ZMod 2) then 1 else realConjAE
      left_inv := fun f => by
        rcases hcases f with rfl | rfl
        · simp
        · simp [hconj_ne]
      right_inv := fun a => by
        rcases mult_zmod2_cases a with rfl | rfl
        · simp
        · simp [hconj_ne]
      map_mul' := fun f g => by
        rcases hcases f with rfl | rfl <;> rcases hcases g with rfl | rfl
        · simp
        · simp [hconj_ne]
        · simp [hconj_ne]
        · rw [hconj_sq]; simp [hconj_ne]; rfl }

/-- Surjective open-kernel homomorphism `G_ℝ ↠ C₂` attached to `ℂ / ℝ`. -/
private noncomputable def piReal : AbsoluteGaloisGroup ℝ →* Multiplicative (ZMod 2) :=
  let σ : ℂ →ₐ[ℝ] SeparableClosure ℝ := IsSepClosed.lift
  complexAutEquivC2.toMonoidHom.comp σ.restrictNormalHom

/-- The `C₄ → C₂` central embedding problem over `ℝ` attached to `ℂ / ℝ`. -/
noncomputable abbrev c4ToC2Real : FiniteEmbeddingProblem.{0, 0, 0} (AbsoluteGaloisGroup ℝ) where
  Q := Multiplicative (ZMod 2)
  E := Multiplicative (ZMod 4)
  π := piReal
  isOpen_ker_π := by
    let σ : ℂ →ₐ[ℝ] SeparableClosure ℝ := IsSepClosed.lift
    have hker : piReal.ker = (galoisSubgroup ℝ ℂ σ).toSubgroup := by
      ext g
      change complexAutEquivC2 (σ.restrictNormalHom g) = 1 ↔ g ∈ (galoisSubgroup ℝ ℂ σ).toSubgroup
      rw [MulEquiv.map_eq_one_iff, σ.restrictNormalHom_eq_iff, galoisSubgroup_toSubgroup,
        IntermediateField.mem_fixingSubgroup_iff]
      exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h (σ x) ⟨x, rfl⟩⟩
    rw [hker]
    exact (galoisSubgroup ℝ ℂ σ).isOpen
  π_surjective := complexAutEquivC2.surjective.comp (AlgHom.restrictNormalHom_surjective _)
  α := projC4
  α_surjective := projC4_surjective

/-- **Fidelity Test 1 (`ℝ`, obstructed):** Tau Ceti's `FiniteEmbeddingProblem.obstruction` for
`1 → {±1} → C₄ → C₂ = Gal(ℂ/ℝ) → 1` is **nonzero**. -/
theorem c4ToC2Real_obstruction_ne_zero :
    letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
    letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
    letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    c4ToC2Real.obstruction projC4_ker_comm ≠ 0 := by
  letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
  letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  intro h0
  obtain ⟨β, hβ⟩ := (c4ToC2Real.exists_isSolution_iff_obstruction_eq_zero projC4_ker_comm).mpr h0
  obtain ⟨g, hg⟩ := c4ToC2Real.π_surjective (Multiplicative.ofAdd (1 : ZMod 2))
  have hsq : (β g) ^ 2 = 1 := by
    rw [← map_pow, absoluteGaloisGroup_real_sq_eq_one g, map_one]
  have h1 : projC4 (β g) = 1 := projC4_eq_one_of_sq_eq_one hsq
  have hcomp : projC4 (β g) = c4ToC2Real.π g := DFunLike.congr_fun hβ.comp_eq g
  rw [hcomp, hg] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-! ## 3. Uniform `C₄ → C₂` quadratic embedding problem over `ℚ` for `ℚ(√d) / ℚ` -/

/-- `X^2 - C d` is irreducible over `ℚ` whenever `d` is not a square in `ℚ`. -/
private theorem irreducible_X_sq_sub_C_rat {d : ℚ} (hd : ¬ IsSquare d) :
    Irreducible (X ^ 2 - C d : ℚ[X]) := by
  let P : ℚ[X] := X ^ 2 - C d
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C d (by decide)
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C d
  have hP_nu : ¬ IsUnit P := fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hP_nu, fun A B hAB => ?_⟩
  by_contra h
  push Not at h
  rcases h with ⟨hAnu, hBnu⟩
  have hA0 : A ≠ 0 := fun h0 => hP_monic.ne_zero (by change X ^ 2 - C d = 0; rw [hAB, h0, zero_mul])
  have hB0 : B ≠ 0 := fun h0 => hP_monic.ne_zero (by change X ^ 2 - C d = 0; rw [hAB, h0, mul_zero])
  have hApos : 0 < A.natDegree :=
    Nat.pos_of_ne_zero fun h0 => hAnu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hA0, h0]; rfl))
  have hBpos : 0 < B.natDegree :=
    Nat.pos_of_ne_zero fun h0 => hBnu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hB0, h0]; rfl))
  have hdeg_sum : A.natDegree + B.natDegree = 2 := by
    have := congrArg Polynomial.natDegree hAB
    change P.natDegree = (A * B).natDegree at this
    rw [hP_deg, Polynomial.natDegree_mul hA0 hB0] at this
    exact this.symm
  have hA1 : A.natDegree = 1 := by omega
  let r : ℚ := -(A.coeff 0) / A.coeff 1
  have hlc : A.coeff 1 ≠ 0 := by rw [← hA1]; exact Polynomial.leadingCoeff_ne_zero.mpr hA0
  have hAeq : A = C (A.coeff 1) * X + C (A.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hAr : A.eval r = 0 := by
    rw [hAeq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
    field_simp [hlc]
    ring
  have hPr : P.eval r = 0 := by
    change (X ^ 2 - C d).eval r = 0
    rw [hAB, Polynomial.eval_mul, hAr, zero_mul]
  have hr2 : r ^ 2 = d := sub_eq_zero.mp (by simpa [P] using hPr)
  exact hd ⟨r, by rw [← pow_two]; exact hr2.symm⟩

/-- In `AdjoinRoot (X^2 - C d : ℚ[X])`, the canonical generator satisfies `root^2 = d` under ANY
`Algebra ℚ` instance (avoiding `AdjoinRoot.instAlgebra` vs `DivisionRing.toRatAlgebra` diamonds). -/
private theorem adjoinRoot_sq_eq {d : ℚ} (hd : ¬ IsSquare d) :
    letI : Fact (Irreducible (X ^ 2 - C d : ℚ[X])) := ⟨irreducible_X_sq_sub_C_rat hd⟩
    (AdjoinRoot.root (X ^ 2 - C d : ℚ[X])) ^ 2 =
      algebraMap ℚ (AdjoinRoot (X ^ 2 - C d : ℚ[X])) d := by
  letI : Fact (Irreducible (X ^ 2 - C d : ℚ[X])) := ⟨irreducible_X_sq_sub_C_rat hd⟩
  have h0 : Polynomial.eval₂ (AdjoinRoot.of (X ^ 2 - C d : ℚ[X]))
      (AdjoinRoot.root (X ^ 2 - C d : ℚ[X])) (X ^ 2 - C d : ℚ[X]) = 0 :=
    AdjoinRoot.eval₂_root _
  have hmap : AdjoinRoot.of (X ^ 2 - C d : ℚ[X]) = algebraMap ℚ (AdjoinRoot (X ^ 2 - C d : ℚ[X])) :=
    Subsingleton.elim _ _
  rw [hmap] at h0
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
  exact sub_eq_zero.mp h0

/-- `AdjoinRoot (X^2 - C d : ℚ[X])` is a quadratic Galois extension of `ℚ` with Galois group `C₂`. -/
private noncomputable def quadRealization {d : ℚ} (hd : ¬ IsSquare d) :
    GaloisRealization ℚ (Multiplicative (ZMod 2)) := by
  classical
  have hIrr : Irreducible (X ^ 2 - C d : ℚ[X]) := irreducible_X_sq_sub_C_rat hd
  haveI : Fact (Irreducible (X ^ 2 - C d : ℚ[X])) := ⟨hIrr⟩
  let L := AdjoinRoot (X ^ 2 - C d : ℚ[X])
  let α : L := AdjoinRoot.root (X ^ 2 - C d : ℚ[X])
  have hα2 : α ^ 2 = algebraMap ℚ L d := adjoinRoot_sq_eq hd
  have hα_aeval : Polynomial.aeval α (X ^ 2 - C d : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, hα2, sub_self]
  have hd_ne0 : d ≠ 0 := fun h0 => hd ⟨0, by simp [h0]⟩
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hα2
    exact hd_ne0 ((algebraMap ℚ L).injective (by simpa using hα2.symm))
  have hfin : Module.finrank ℚ L = 2 := by
    let pb := AdjoinRoot.powerBasis (f := (X ^ 2 - C d : ℚ[X])) hIrr.ne_zero
    rw [pb.finrank]
    dsimp only [pb]
    rw [AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow_sub_C]
  haveI : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by rw [hfin]; decide)
  have hsplit : ((X ^ 2 - C d : ℚ[X]).map (algebraMap ℚ L)).Splits := by
    have hfac : (X ^ 2 - C d : ℚ[X]).map (algebraMap ℚ L) = (X - C α) * (X + C α) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      rw [← hα2, map_pow]
      ring
    rw [hfac]
    exact (Polynomial.Splits.X_sub_C α).mul (by simp)
  have hIsSplit : Polynomial.IsSplittingField ℚ L (X ^ 2 - C d : ℚ[X]) :=
    { splits' := hsplit
      adjoin_rootSet' := by
        rw [eq_top_iff]
        intro x _
        have hmem : α ∈ Algebra.adjoin ℚ ((X ^ 2 - C d : ℚ[X]).rootSet L) := by
          apply Algebra.subset_adjoin
          rw [Polynomial.mem_rootSet]
          exact ⟨hIrr.ne_zero, hα_aeval⟩
        let hpb := AdjoinRoot.powerBasis (f := (X ^ 2 - C d : ℚ[X])) hIrr.ne_zero
        have hgen : hpb.gen = α := AdjoinRoot.powerBasis_gen hIrr.ne_zero
        have hsub : Algebra.adjoin ℚ {α} ≤ Algebra.adjoin ℚ ((X ^ 2 - C d : ℚ[X]).rootSet L) :=
          Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem)
        have htop : Algebra.adjoin ℚ {α} = ⊤ := by
          rw [← hgen]
          exact hpb.adjoin_gen_eq_top
        rw [htop] at hsub
        exact hsub trivial }
  haveI : Normal ℚ L := Normal.of_isSplittingField (X ^ 2 - C d : ℚ[X])
  haveI : IsGalois ℚ L := {}
  -- Explicit non-trivial automorphism `τ : α ↦ -α`.
  have hneg_root : Polynomial.aeval (-α) (X ^ 2 - C d : ℚ[X]) = 0 := by
    simp [map_sub, map_pow, aeval_X, aeval_C, hα2]
  let τHom : L →ₐ[ℚ] L := AdjoinRoot.liftAlgHom (X ^ 2 - C d : ℚ[X]) (Algebra.ofId ℚ L) (-α) hneg_root
  have hτα : τHom α = -α := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hτ_inv : τHom.comp τHom = AlgHom.id ℚ L := by
    apply AdjoinRoot.algHom_ext
    change τHom (τHom α) = α
    rw [hτα, map_neg, hτα, neg_neg]
  let τ : L ≃ₐ[ℚ] L := AlgEquiv.ofAlgHom τHom τHom hτ_inv hτ_inv
  have hτ_ne : τ ≠ 1 := by
    intro h
    have h1 : τ α = α := by simpa using congrArg (fun k : L ≃ₐ[ℚ] L => k α) h
    have h2 : (-α : L) = α := by simpa [τ, hτα] using h1
    have h2α : (2 : L) * α = 0 := by linear_combination -h2
    exact hα_ne0 ((mul_eq_zero.mp h2α).resolve_left (by norm_num))
  have hτ_sq : τ * τ = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact hτ_inv
  have hcases : ∀ f : L ≃ₐ[ℚ] L, f = 1 ∨ f = τ := by
    intro f
    have hcard : Nat.card (L ≃ₐ[ℚ] L) = 2 := by
      rw [IsGalois.card_aut_eq_finrank ℚ L, hfin]
    obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.mp hcard
    have h1 : (1 : L ≃ₐ[ℚ] L) ∈ ({a, b} : Set _) := by rw [huniv]; trivial
    have ht : τ ∈ ({a, b} : Set _) := by rw [huniv]; trivial
    have hf : f ∈ ({a, b} : Set _) := by rw [huniv]; trivial
    rcases h1 with rfl | rfl <;> rcases ht with ht | ht
    · exact absurd ht hτ_ne
    · subst ht; exact hf
    · subst ht; exact hf.symm
    · exact absurd ht hτ_ne
  let iso : Multiplicative (ZMod 2) ≃* (L ≃ₐ[ℚ] L) :=
    { toFun := fun a => if a = Multiplicative.ofAdd (0 : ZMod 2) then 1 else τ
      invFun := fun f => if f = 1 then Multiplicative.ofAdd (0 : ZMod 2) else Multiplicative.ofAdd (1 : ZMod 2)
      left_inv := fun a => by
        rcases mult_zmod2_cases a with rfl | rfl
        · simp
        · simp [hτ_ne]
      right_inv := fun f => by
        rcases hcases f with rfl | rfl
        · simp
        · simp [hτ_ne]
      map_mul' := fun a b => by
        rcases mult_zmod2_cases a with rfl | rfl <;> rcases mult_zmod2_cases b with rfl | rfl
        · simp
        · simp
        · simp
        · have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) =
              Multiplicative.ofAdd (0 : ZMod 2) := rfl
          rw [h11]
          simp [hτ_sq] }
  exact
    { L := L
      to_field := inferInstance
      to_algebra := inferInstance
      to_isGalois := inferInstance
      iso := iso }

/-- Uniform `C₄ → C₂` central embedding problem over `ℚ` attached to `ℚ(√d) / ℚ`. -/
noncomputable abbrev c4ToC2QuadEmbeddingProblem {d : ℚ} (hd : ¬ IsSquare d) :
    FiniteEmbeddingProblem.{0, 0, 0} (AbsoluteGaloisGroup ℚ) where
  Q := Multiplicative (ZMod 2)
  E := Multiplicative (ZMod 4)
  π := (quadRealization hd).toAbsoluteGaloisSurjection.1
  isOpen_ker_π := (quadRealization hd).toAbsoluteGaloisSurjection.2.1
  π_surjective := (quadRealization hd).toAbsoluteGaloisSurjection.2.2
  α := projC4
  α_surjective := projC4_surjective

/-- The Kummer–Brauer class in `Br ℚ` attached to `c4ToC2QuadEmbeddingProblem hd`, built by the
exact same four-step pipeline as `Sl2F23Galois.sl2_23_brauerClass`. -/
noncomputable def c4ToC2QuadBrauerClass {d : ℚ} (hd : ¬ IsSquare d) : Br ℚ := by
  classical
  let P := c4ToC2QuadEmbeddingProblem hd
  letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
  letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  letI := P.isMulCommutative_ker projC4_ker_comm
  letI := P.kernelAction projC4_ker_comm
  letI := P.continuousSMul_kernelAction projC4_ker_comm
  have h2_mem : Multiplicative.ofAdd (2 : ZMod 4) ∈ P.α.ker := rfl
  let k2 : P.α.ker := ⟨Multiplicative.ofAdd (2 : ZMod 4), h2_mem⟩
  have hk2_ne : k2 ≠ 1 := fun h => by
    have h' : (2 : ZMod 4) = 0 := congrArg (fun x : P.α.ker => Multiplicative.toAdd x.1) h
    exact absurd h' (by decide)
  have hk2_mul : k2 * k2 = 1 := by
    apply Subtype.ext
    change Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (2 : ZMod 4) =
      Multiplicative.ofAdd (0 : ZMod 4)
    decide
  have hof_ne : Additive.ofMul k2 ≠ 0 := fun h => hk2_ne (Additive.ofMul.injective h)
  have hof_add : Additive.ofMul k2 + Additive.ofMul k2 = 0 :=
    Additive.toMul.injective (by simpa using hk2_mul)
  have hmu_add : (mu2NegOne : KummerCoeff ℚ 2) + mu2NegOne = 0 :=
    Additive.toMul.injective (Subtype.ext (Units.ext (by simp [toMul_mu2NegOne])))
  have hmu_ne : (mu2NegOne : KummerCoeff ℚ 2) ≠ 0 := mu2NegOne_ne_zero
  let eCoeff : Additive P.α.ker ≃+ KummerCoeff ℚ 2 :=
    { toFun := fun x => if x = 0 then 0 else mu2NegOne
      invFun := fun y => if y = 0 then 0 else Additive.ofMul k2
      left_inv := fun x => by
        rcases projC4_ker_eq_one_or_two (Additive.toMul x) with h1 | h2
        · have hx : x = 0 := Additive.toMul.injective (Subtype.ext h1)
          rw [hx]; simp
        · have hx : x = Additive.ofMul k2 := Additive.toMul.injective (Subtype.ext h2)
          rw [hx]; simp [hof_ne, hmu_ne]
      right_inv := fun y => by
        rcases eq_zero_or_eq_mu2NegOne y with rfl | rfl
        · simp
        · simp [hmu_ne, hof_ne]
      map_add' := fun x y => by
        rcases projC4_ker_eq_one_or_two (Additive.toMul x) with hx1 | hx2 <;>
        rcases projC4_ker_eq_one_or_two (Additive.toMul y) with hy1 | hy2
        · have hx : x = 0 := Additive.toMul.injective (Subtype.ext hx1)
          have hy : y = 0 := Additive.toMul.injective (Subtype.ext hy1)
          rw [hx, hy]; simp
        · have hx : x = 0 := Additive.toMul.injective (Subtype.ext hx1)
          have hy : y = Additive.ofMul k2 := Additive.toMul.injective (Subtype.ext hy2)
          rw [hx, hy]; simp [hof_ne]
        · have hx : x = Additive.ofMul k2 := Additive.toMul.injective (Subtype.ext hx2)
          have hy : y = 0 := Additive.toMul.injective (Subtype.ext hy1)
          rw [hx, hy]; simp [hof_ne]
        · have hx : x = Additive.ofMul k2 := Additive.toMul.injective (Subtype.ext hx2)
          have hy : y = Additive.ofMul k2 := Additive.toMul.injective (Subtype.ext hy2)
          rw [hx, hy, hof_add]; simp [hof_ne, hmu_add] }
  have htriv : ∀ (g : AbsoluteGaloisGroup ℚ) (n : P.α.ker), g • n = n := fun g n => by
    obtain ⟨e, he⟩ := P.α_surjective (P.π g)
    apply Subtype.ext
    rw [P.kernelAction_smul projC4_ker_comm g n, ← he, P.coe_kernelConj projC4_ker_comm e n]
    change (e : Multiplicative (ZMod 4)) * n.1 * e⁻¹ = n.1
    rw [mul_comm e n.1, mul_assoc, mul_inv_cancel, mul_one]
  have hequiv : ∀ (g : AbsoluteGaloisGroup ℚ) (m : Additive P.α.ker),
      eCoeff (g • m) = g • eCoeff m := fun g m => by
    rw [mu2_smul_eq_self]
    congr 1
    exact Additive.toMul.injective (htriv g (Additive.toMul m))
  let c₁ : H2 (AbsoluteGaloisGroup ℚ) (Additive P.α.ker) :=
    (P.pullbackExtension projC4_ker_comm).contCohomologyClass
  let c₂ : H2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) :=
    explicitCoeff2Equiv (AbsoluteGaloisGroup ℚ) (Additive P.α.ker) eCoeff
      continuous_of_discreteTopology continuous_of_discreteTopology hequiv c₁
  let c₃ : H2 (AbsoluteGaloisGroup ℚ) (UnitsCoeff ℚ) :=
    explicitCoeff2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
      (kummerShortExact ℚ 2 (by norm_num : IsUnit (2 : ℚ))).inclDistribMulActionHom
      continuous_of_discreteTopology c₂
  exact unitsRepH2Equiv ℚ c₃

theorem c4ToC2QuadBrauerClass_eq_zero_iff_obstruction_eq_zero {d : ℚ} (hd : ¬ IsSquare d) :
    letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
    letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
    letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    c4ToC2QuadBrauerClass hd = 0 ↔
      (c4ToC2QuadEmbeddingProblem hd).obstruction projC4_ker_comm = 0 := by
  letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
  letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  letI := (c4ToC2QuadEmbeddingProblem hd).isMulCommutative_ker projC4_ker_comm
  letI := (c4ToC2QuadEmbeddingProblem hd).kernelAction projC4_ker_comm
  letI := (c4ToC2QuadEmbeddingProblem hd).continuousSMul_kernelAction projC4_ker_comm
  have h1 : c4ToC2QuadBrauerClass hd = 0 ↔
      ((c4ToC2QuadEmbeddingProblem hd).pullbackExtension projC4_ker_comm).contCohomologyClass = 0 := by
    unfold c4ToC2QuadBrauerClass
    dsimp only
    rw [map_eq_zero_iff (unitsRepH2Equiv ℚ) (unitsRepH2Equiv ℚ).injective,
      map_eq_zero_iff _ explicitH2_mu2_to_units_injective_rat,
      map_eq_zero_iff _ (explicitCoeff2Equiv _ _ _ _ _ _).injective]
  rw [h1, (c4ToC2QuadEmbeddingProblem hd).obstruction_def projC4_ker_comm]
  exact (map_eq_zero_iff _ (explicitH2AddEquivContinuousCohomology _ _).injective).symm

/-! ## 4. Test 2: `ℚ(√(-1)) / ℚ` is obstructed (`obstruction ≠ 0`, `Br ℚ` class `≠ 0`) -/

theorem not_isSquare_neg_one_rat : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  have h0 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  linarith

/-- **Fidelity Test 2 (`ℚ(√(-1)) / ℚ`, obstructed at `∞`):** Tau Ceti's
`FiniteEmbeddingProblem.obstruction` for `C₄ → C₂ = Gal(ℚ(i)/ℚ)` is **nonzero**. -/
theorem c4ToC2Quad_neg_one_obstruction_ne_zero :
    letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
    letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
    letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    (c4ToC2QuadEmbeddingProblem not_isSquare_neg_one_rat).obstruction projC4_ker_comm ≠ 0 := by
  letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
  letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  intro h0
  obtain ⟨β, hβ⟩ :=
    ((c4ToC2QuadEmbeddingProblem not_isSquare_neg_one_rat).exists_isSolution_iff_obstruction_eq_zero
      projC4_ker_comm).mpr h0
  let r := quadRealization not_isSquare_neg_one_rat
  letI : Field r.L := r.to_field
  letI : Algebra ℚ r.L := r.to_algebra
  letI : IsGalois ℚ r.L := r.to_isGalois
  -- Embed `ℚˢ` into `ℝˢ ≃ ℂ` and pull back complex conjugation `g_conj ∈ G_ℝ`.
  let eℝ := complexEquivSepClosureReal
  let g_conj : AbsoluteGaloisGroup ℝ := eℝ.symm.trans (realConjAE.trans eℝ)
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ := IsSepClosed.lift
  let gQ : AbsoluteGaloisGroup ℚ := absoluteGaloisGroupMap τ g_conj
  have hgQ_sq : gQ ^ 2 = 1 := by
    rw [← map_pow, absoluteGaloisGroup_real_sq_eq_one g_conj, map_one]
  have hπ1 : (c4ToC2QuadEmbeddingProblem not_isSquare_neg_one_rat).π gQ = 1 := by
    have hcomp : projC4 (β gQ) = (c4ToC2QuadEmbeddingProblem not_isSquare_neg_one_rat).π gQ :=
      DFunLike.congr_fun hβ.comp_eq gQ
    rw [← hcomp]
    exact projC4_eq_one_of_sq_eq_one (by rw [← map_pow, hgQ_sq, map_one])
  -- On the other hand, `gQ` acts non-trivially on `α = √(-1) ∈ r.L`.
  let σ : r.L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  have hfix : σ.restrictNormalHom gQ = 1 := by
    have h1 : r.iso.symm (σ.restrictNormalHom gQ) = 1 := hπ1
    exact (MulEquiv.map_eq_one_iff r.iso.symm).mp h1
  letI : Fact (Irreducible (X ^ 2 - C (-1 : ℚ) : ℚ[X])) :=
    ⟨irreducible_X_sq_sub_C_rat not_isSquare_neg_one_rat⟩
  let α : r.L := AdjoinRoot.root (X ^ 2 - C (-1 : ℚ) : ℚ[X])
  have hα2 : α ^ 2 = -1 := by
    have h1 := adjoinRoot_sq_eq not_isSquare_neg_one_rat
    have hEq : (algebraMap ℚ (AdjoinRoot (X ^ 2 - C (-1 : ℚ) : ℚ[X])) (-1 : ℚ)) = -1 := by
      simp only [map_neg, map_one]
    exact h1.trans hEq
  have hσα_fix : gQ (σ α) = σ α := by
    have h1 := σ.restrictNormalHom_commutes gQ α
    rw [hfix] at h1
    exact h1.symm
  let z : ℂ := eℝ.symm (τ (σ α))
  have hz2 : z ^ 2 = -1 := by
    have h1 : (τ (σ α)) ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, hα2, map_neg, map_one, map_neg, map_one]
    have h2 := congrArg eℝ.symm h1
    simpa [z] using h2
  have hz_conj : realConjAE z = z := by
    have h1 : g_conj (τ (σ α)) = τ (σ α) := by
      have hc : τ (gQ (σ α)) = g_conj (τ (σ α)) :=
        absoluteGaloisGroupMap_commutes τ g_conj (σ α)
      rw [hσα_fix] at hc
      exact hc.symm
    have h2 := congrArg eℝ.symm h1
    simpa [g_conj, z] using h2
  have hz_re : z = (z.re : ℂ) := by
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hz_conj
      change (starRingEnd ℂ z).im = z.im at him
      simp only [Complex.conj_im] at him
      have h0 : z.im = 0 := by linarith
      simp [h0]
  have hre2 : z.re ^ 2 = -1 := by
    have := congrArg Complex.re hz2
    rw [hz_re] at this
    simpa [pow_two] using this
  have hnonneg : (0 : ℝ) ≤ z.re ^ 2 := sq_nonneg z.re
  linarith

/-- **Fidelity Test 2b:** The corresponding Brauer class in `Br ℚ` for `ℚ(√(-1)) / ℚ` is **nonzero**. -/
theorem c4ToC2Quad_neg_one_brauerClass_ne_zero :
    c4ToC2QuadBrauerClass not_isSquare_neg_one_rat ≠ 0 := by
  intro h0
  exact c4ToC2Quad_neg_one_obstruction_ne_zero
    ((c4ToC2QuadBrauerClass_eq_zero_iff_obstruction_eq_zero not_isSquare_neg_one_rat).mp h0)

/-! ## 5. Test 3: `ℚ(√5) / ℚ` splits via `CyclotomicField 5 ℚ` (`obstruction = 0`, `Br ℚ` class `= 0`) -/

theorem not_isSquare_five_rat : ¬ IsSquare (5 : ℚ) := by
  rintro ⟨r, hr⟩
  have h5 : r ^ 2 = 5 := by rw [pow_two]; exact hr.symm
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum : (r.num : ℚ) = r * (r.den : ℚ) := by
    have := r.num_div_den
    field_simp [hden0] at this ⊢
    linarith
  have hZ : r.num ^ 2 = 5 * (r.den : ℤ) ^ 2 := by
    have hQ : ((r.num ^ 2 : ℤ) : ℚ) = ((5 * (r.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hnum, mul_pow, h5]
    exact_mod_cast hQ
  have h5_dvd_num : (5 : ℤ) ∣ r.num := by
    have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact hp.dvd_of_dvd_pow ⟨(r.den : ℤ) ^ 2, hZ⟩
  obtain ⟨k, hk⟩ := h5_dvd_num
  have h5_dvd_den : (5 : ℤ) ∣ (r.den : ℤ) := by
    have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hZ2 : (r.den : ℤ) ^ 2 = 5 * k ^ 2 := by
      have : 5 * (r.den : ℤ) ^ 2 = 5 * (5 * k ^ 2) := by
        calc 5 * (r.den : ℤ) ^ 2 = r.num ^ 2 := hZ.symm
          _ = (5 * k) ^ 2 := by rw [hk]
          _ = 5 * (5 * k ^ 2) := by ring
      linarith
    exact hp.dvd_of_dvd_pow ⟨k ^ 2, hZ2⟩
  have h5_num_nat : 5 ∣ r.num.natAbs := Int.ofNat_dvd_left.mp ⟨k, hk⟩
  have h5_den_nat : 5 ∣ r.den := Int.ofNat_dvd.mp h5_dvd_den
  have h5_gcd : 5 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h5_num_nat h5_den_nat
  rw [r.reduced] at h5_gcd
  exact (by decide : ¬ 5 ∣ 1) h5_gcd

/-- **Fidelity Test 3 (`ℚ(√5) / ℚ`, split by `ℚ(ζ₅) / ℚ`):** Tau Ceti's
`FiniteEmbeddingProblem.obstruction` for `C₄ → C₂ = Gal(ℚ(√5)/ℚ)` is **zero**. -/
theorem c4ToC2Quad_five_obstruction_eq_zero :
    letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
    letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
    letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    (c4ToC2QuadEmbeddingProblem not_isSquare_five_rat).obstruction projC4_ker_comm = 0 := by
  classical
  letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
  letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  rw [← (c4ToC2QuadEmbeddingProblem not_isSquare_five_rat).exists_isSolution_iff_obstruction_eq_zero
    projC4_ker_comm]
  -- Pick a root `ζ ∈ ℚˢ` of `Φ₅(X) = X^4 + X^3 + X^2 + X + 1`.
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Φ5 : ℚ[X] := Polynomial.cyclotomic 5 ℚ
  have hΦ5_eq : Φ5 = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    dsimp only [Φ5]
    rw [Polynomial.cyclotomic_prime ℚ 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hIrr5 : Irreducible Φ5 := Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5)
  have hΦ5_monic : Φ5.Monic := Polynomial.cyclotomic.monic 5 ℚ
  have hΦ5_split : (Φ5.map (algebraMap ℚ (SeparableClosure ℚ))).Splits :=
    IsSepClosed.splits_of_separable _ hIrr5.separable.map
  obtain ⟨ζ, hζ_eval⟩ := hΦ5_split.exists_eval_eq_zero (by
    rw [hΦ5_monic.degree_map, Polynomial.degree_eq_natDegree hΦ5_monic.ne_zero,
      Polynomial.natDegree_cyclotomic]
    decide)
  have hζ_sum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have h0 : Polynomial.eval₂ (algebraMap ℚ (SeparableClosure ℚ)) ζ (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) = 0 := by
      rw [← hΦ5_eq, ← Polynomial.eval_map]; exact hζ_eval
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at h0
    linear_combination h0
  have hζ5 : ζ ^ 5 = 1 := by
    have h : ζ ^ 5 - 1 = (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by ring
    rw [hζ_sum, mul_zero] at h
    exact sub_eq_zero.mp h
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hζ_sum
    have h50 : (5 : SeparableClosure ℚ) = 0 := by linear_combination hζ_sum
    exact (by norm_num : (5 : SeparableClosure ℚ) ≠ 0) h50
  -- Any `g ∈ G_ℚ` maps `ζ` to one of the four distinct roots `{ζ, ζ^2, ζ^3, ζ^4}` of `Φ₅`.
  have hζ_pow_ne : ∀ a b : Fin 5, a ≠ b → ζ ^ a.val ≠ ζ ^ b.val := by
    have hζ_ne0 : ζ ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by decide)] at hζ5
      exact zero_ne_one hζ5
    have hpow_ne1 : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ζ ^ k ≠ 1 := by
      intro k hk1 hk4 hk
      have h1 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases h1 with rfl | rfl | rfl | rfl
      · exact hζ_ne1 (by simpa using hk)
      · have h3 : ζ = ζ ^ 5 := by
          calc ζ = ζ * 1 := (mul_one _).symm
            _ = ζ * (ζ ^ 2) ^ 2 := by rw [hk, one_pow]
            _ = ζ ^ 5 := by ring
        rw [hζ5] at h3; exact hζ_ne1 h3
      · have h3 : ζ = (ζ ^ 3) ^ 2 := by
          rw [← pow_mul, show 3 * 2 = 5 + 1 by rfl, pow_add, hζ5, one_mul, pow_one]
        rw [hk, one_pow] at h3; exact hζ_ne1 h3
      · have h3 : ζ = ζ ^ 5 / ζ ^ 4 := by
          have h40 : ζ ^ 4 ≠ 0 := pow_ne_zero 4 hζ_ne0
          rw [show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one, mul_div_cancel_right₀ _ h40]
        rw [hζ5, hk, div_one] at h3; exact hζ_ne1 h3
    intro a b hab heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hmul : ζ ^ a.val * ζ ^ (b.val - a.val) = ζ ^ a.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one]; exact heq.symm
      exact hpow_ne1 (b.val - a.val) (by omega) (by omega)
        (mul_left_cancel₀ (pow_ne_zero a.val hζ_ne0) hmul)
    · have hmul : ζ ^ b.val * ζ ^ (a.val - b.val) = ζ ^ b.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one]; exact heq
      exact hpow_ne1 (a.val - b.val) (by omega) (by omega)
        (mul_left_cancel₀ (pow_ne_zero b.val hζ_ne0) hmul)
  have hg_cases : ∀ g : AbsoluteGaloisGroup ℚ,
      g ζ = ζ ∨ g ζ = ζ ^ 2 ∨ g ζ = ζ ^ 3 ∨ g ζ = ζ ^ 4 := by
    intro g
    let P5 : Polynomial (SeparableClosure ℚ) := X ^ 5 - 1
    have hP5_ne : P5 ≠ 0 := (Polynomial.monic_X_pow_sub_C (1 : SeparableClosure ℚ) (by decide)).ne_zero
    have hP5_deg : P5.natDegree = 5 := Polynomial.natDegree_X_pow_sub_C _
    let S : Finset (SeparableClosure ℚ) := Finset.univ.image (fun i : Fin 5 => ζ ^ i.val)
    have hS_card : S.card = 5 := by
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        by_contra hne; exact hζ_pow_ne a b hne hab)]
      simp
    have hS_sub : S ⊆ P5.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP5_ne]
      simp only [P5, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [← pow_mul, mul_comm i.val 5, pow_mul, hζ5, one_pow, sub_self]
    have hSeq : S = P5.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by
        rw [hS_card]
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P5).trans (le_of_eq hP5_deg)))
    have hg_mem : g ζ ∈ P5.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP5_ne]
      simp only [P5, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [← map_pow, hζ5, map_one, sub_self]
    rw [← hSeq, Finset.mem_image] at hg_mem
    obtain ⟨i, _, hi⟩ := hg_mem
    have hg_ne1 : g ζ ≠ 1 := fun h1 => hζ_ne1 (g.injective (by simpa using h1))
    fin_cases i
    · simp at hi; exact absurd hi.symm hg_ne1
    · exact Or.inl (by simpa using hi.symm)
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr (Or.inl hi.symm))
    · exact Or.inr (Or.inr (Or.inr hi.symm))
  -- Define `β : G_ℚ →* C₄` directly via `g ζ = ζ ^ k`!
  let βFun : AbsoluteGaloisGroup ℚ → Multiplicative (ZMod 4) := fun g =>
    if g ζ = ζ then Multiplicative.ofAdd 0
    else if g ζ = ζ ^ 2 then Multiplicative.ofAdd 1
    else if g ζ = ζ ^ 4 then Multiplicative.ofAdd 2
    else Multiplicative.ofAdd 3
  have hpow_mod : ∀ k : ℕ, ζ ^ k = ζ ^ (k % 5) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, hζ5, one_pow, one_mul]
  let β : AbsoluteGaloisGroup ℚ →* Multiplicative (ZMod 4) :=
    { toFun := βFun
      map_one' := by simp [βFun]
      map_mul' := fun g h => by
        have h12 : ζ ≠ ζ ^ 2 := by simpa using hζ_pow_ne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
        have h13 : ζ ≠ ζ ^ 3 := by simpa using hζ_pow_ne ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
        have h14 : ζ ≠ ζ ^ 4 := by simpa using hζ_pow_ne ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
        have h23 : ζ ^ 2 ≠ ζ ^ 3 := by simpa using hζ_pow_ne ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
        have h24 : ζ ^ 2 ≠ ζ ^ 4 := by simpa using hζ_pow_ne ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
        have h34 : ζ ^ 3 ≠ ζ ^ 4 := by simpa using hζ_pow_ne ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
        rcases hg_cases g with hg | hg | hg | hg <;>
          rcases hg_cases h with hh | hh | hh | hh <;>
          simp only [βFun, AlgEquiv.mul_apply, hh, map_pow, hg, ← pow_mul]
        all_goals
          rw [hpow_mod]
          simp [h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34]
        all_goals decide }
  have hopen_β : IsOpen (β.ker : Set (AbsoluteGaloisGroup ℚ)) := by
    let K5 : IntermediateField ℚ (SeparableClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
    have hζ_int : IsIntegral ℚ ζ :=
      ⟨Φ5, hΦ5_monic, by rw [Polynomial.eval₂_eq_eval_map]; exact hζ_eval⟩
    have hfinK5 : FiniteDimensional ℚ K5 := IntermediateField.adjoin.finiteDimensional hζ_int
    have hle : K5.fixingSubgroup ≤ β.ker := by
      intro g hg
      rw [MonoidHom.mem_ker]
      have hfix : g ζ = ζ := hg ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
      change βFun g = 1
      simp [βFun, hfix]
    exact Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen K5)
  -- `s = 2(ζ + ζ^4) + 1 ∈ ℚˢ` satisfies `s^2 = 5`.
  let s : SeparableClosure ℚ := 2 * (ζ + ζ ^ 4) + 1
  have hs2 : s ^ 2 = 5 := by
    have hcalc : s ^ 2 - 5 = 4 * (ζ ^ 5 - 1) * (ζ ^ 3 + 2) + 4 * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by
      dsimp only [s]; ring
    have h0 : s ^ 2 - 5 = 0 := by rw [hcalc, hζ5, hζ_sum]; ring
    exact sub_eq_zero.mp h0
  have hs_ne0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hs2
    exact (by norm_num : (5 : SeparableClosure ℚ) ≠ 0) hs2.symm
  -- Action of `g ∈ G_ℚ` on `s`: `g s = s` iff `projC4 (β g) = 1`, else `g s = -s`.
  have haction_s : ∀ g : AbsoluteGaloisGroup ℚ,
      (projC4 (β g) = 1 → g s = s) ∧ (projC4 (β g) ≠ 1 → g s = -s) := by
    intro g
    have h12 : ζ ≠ ζ ^ 2 := by simpa using hζ_pow_ne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h13 : ζ ≠ ζ ^ 3 := by simpa using hζ_pow_ne ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h14 : ζ ≠ ζ ^ 4 := by simpa using hζ_pow_ne ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h23 : ζ ^ 2 ≠ ζ ^ 3 := by simpa using hζ_pow_ne ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h24 : ζ ^ 2 ≠ ζ ^ 4 := by simpa using hζ_pow_ne ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h34 : ζ ^ 3 ≠ ζ ^ 4 := by simpa using hζ_pow_ne ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
    rcases hg_cases g with hg | hg | hg | hg
    · have hp : projC4 (β g) = 1 := by
        change projC4 (βFun g) = 1; simp [βFun, hg]
      refine ⟨fun _ => ?_, fun hne => absurd hp hne⟩
      dsimp only [s]; rw [map_add, map_mul, map_add, map_pow, hg, map_ofNat, map_one]
    · have hp : projC4 (β g) ≠ 1 := by
        change projC4 (βFun g) ≠ 1
        simp [βFun, hg, h12.symm]
        intro hc; exact absurd (congrArg Multiplicative.toAdd hc) (by decide)
      refine ⟨fun h1 => absurd h1 hp, fun _ => ?_⟩
      have hg4 : g (ζ ^ 4) = ζ ^ 3 := by rw [map_pow, hg, ← pow_mul, hpow_mod]
      have hgs : g s = 2 * (ζ ^ 2 + ζ ^ 3) + 1 := by
        dsimp only [s]; rw [map_add, map_mul, map_add, hg, hg4, map_ofNat, map_one]
      rw [hgs]; dsimp only [s]; linear_combination 2 * hζ_sum
    · have hp : projC4 (β g) ≠ 1 := by
        change projC4 (βFun g) ≠ 1
        simp [βFun, hg, h13.symm, h23.symm, h34]
        intro hc; exact absurd (congrArg Multiplicative.toAdd hc) (by decide)
      refine ⟨fun h1 => absurd h1 hp, fun _ => ?_⟩
      have hg4 : g (ζ ^ 4) = ζ ^ 2 := by rw [map_pow, hg, ← pow_mul, hpow_mod]
      have hgs : g s = 2 * (ζ ^ 3 + ζ ^ 2) + 1 := by
        dsimp only [s]; rw [map_add, map_mul, map_add, hg, hg4, map_ofNat, map_one]
      rw [hgs]; dsimp only [s]; linear_combination 2 * hζ_sum
    · have hp : projC4 (β g) = 1 := by
        change projC4 (βFun g) = 1
        simp [βFun, hg, h14.symm, h24.symm]; rfl
      refine ⟨fun _ => ?_, fun hne => absurd hp hne⟩
      have hg4 : g (ζ ^ 4) = ζ := by rw [map_pow, hg, ← pow_mul, hpow_mod]; simp
      dsimp only [s]; rw [map_add, map_mul, map_add, hg, hg4, map_ofNat, map_one]; ring
  -- Compare `σL α` and `s`: both square to `5` in `ℚˢ`, so `σL α = ± s`.
  let r := quadRealization not_isSquare_five_rat
  letI : Field r.L := r.to_field
  letI : Algebra ℚ r.L := r.to_algebra
  letI : IsGalois ℚ r.L := r.to_isGalois
  letI : Fact (Irreducible (X ^ 2 - C (5 : ℚ) : ℚ[X])) :=
    ⟨irreducible_X_sq_sub_C_rat not_isSquare_five_rat⟩
  let α : r.L := AdjoinRoot.root (X ^ 2 - C (5 : ℚ) : ℚ[X])
  let σL : r.L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  have hσ_pm : σL α = s ∨ σL α = -s := by
    have hα2 : α ^ 2 = algebraMap ℚ r.L 5 := adjoinRoot_sq_eq not_isSquare_five_rat
    have h1 : (σL α) ^ 2 = s ^ 2 := by
      rw [← map_pow, hα2, AlgHom.commutes, hs2]
      simp
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
  refine ⟨β, ⟨hopen_β, ?_⟩⟩
  intro g
  change projC4 (β g) = r.iso.symm (σL.restrictNormalHom g)
  have hcommL : σL (σL.restrictNormalHom g α) = g (σL α) :=
    σL.restrictNormalHom_commutes g α
  have hσL_ne : σL α ≠ 0 := by
    intro h0
    rcases hσ_pm with h | h
    · exact hs_ne0 (h.symm.trans h0)
    · exact hs_ne0 (neg_eq_zero.mp (h.symm.trans h0))
  by_cases hp : projC4 (β g) = 1
  · rw [hp]
    have hg_fix_s : g s = s := (haction_s g).1 hp
    have hg_fix_α : g (σL α) = σL α := by
      rcases hσ_pm with h | h
      · rw [h, hg_fix_s]
      · rw [h, map_neg, hg_fix_s]
    have hfixL : σL.restrictNormalHom g = 1 := by
      apply AlgEquiv.coe_toAlgHom_injective
      apply AdjoinRoot.algHom_ext
      apply σL.injective
      change σL (σL.restrictNormalHom g α) = σL α
      rw [hcommL, hg_fix_α]
    rw [hfixL, map_one]
  · have hg_neg_s : g s = -s := (haction_s g).2 hp
    have hg_neg_α : g (σL α) = -σL α := by
      rcases hσ_pm with h | h
      · rw [h, hg_neg_s]
      · rw [h, map_neg, hg_neg_s]
    have hne1 : σL.restrictNormalHom g ≠ 1 := by
      intro h1
      rw [h1, AlgEquiv.one_apply] at hcommL
      have h2 : (2 : SeparableClosure ℚ) * σL α = 0 := by
        linear_combination hcommL.trans hg_neg_α
      exact hσL_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    have hres_ne : r.iso.symm (σL.restrictNormalHom g) ≠ 1 := fun h =>
      hne1 ((MulEquiv.map_eq_one_iff r.iso.symm).mp h)
    have hc2_eq : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a = b := by
      intro a b ha hb
      rcases mult_zmod2_cases a with rfl | rfl
      · exact absurd rfl ha
      · rcases mult_zmod2_cases b with rfl | rfl
        · exact absurd rfl hb
        · rfl
    exact hc2_eq _ _ hp hres_ne

/-- **Fidelity Test 3b:** The corresponding Brauer class in `Br ℚ` for `ℚ(√5) / ℚ` is **zero**. -/
theorem c4ToC2Quad_five_brauerClass_eq_zero :
    c4ToC2QuadBrauerClass not_isSquare_five_rat = 0 :=
  (c4ToC2QuadBrauerClass_eq_zero_iff_obstruction_eq_zero not_isSquare_five_rat).mpr
    c4ToC2Quad_five_obstruction_eq_zero

end Sl2F23Galois.Fidelity
