/-
# Local Brauer-invariant vanishing at `q = 23` and `q = 47` (`T2c-1`)

This module proves `Sl2F23Galois.finiteInvAt_sl2_23_at_23_47` (discharging
`Targets.finiteInvAt_f23_at_23_47`), with zero `sorry`, zero `native_decide`, and axioms
⊆ `[propext, Classical.choice, Quot.sound]`.

## Method (wild-ramification-free Hensel + odd-stabilizer shortcut)

1. **Hensel root lifting (`exists_root_adicCompletion_of_simple_mod`):**
   For any finite place `v : HeightOneSpectrum (𝓞 ℚ)` with `(q : 𝓞 ℚ) ∈ v.asIdeal` and any monic
   `f : ℤ[X]`, if `a₀ : ℤ` satisfies `(q : ℤ) ∣ f.eval a₀` and `IsCoprime (f.derivative.eval a₀) q`,
   then `q` lies in the maximal ideal of the Henselian local ring `𝒪[v.adicCompletion ℚ]`
   (`TauCeti.henselianLocalRing_integer`), so `HenselianLocalRing.is_henselian` lifts `a₀` to an
   exact root `α ∈ v.adicCompletion ℚ` of `f.map (Int.castRingHom ℚ)`.
2. **Odd-stabilizer Brauer vanishing (`finiteInvAt_sl2_23_eq_zero_of_exists_local_root`):**
   For any `PSL₂(𝔽₂₃)`-realization `r : GaloisRealization ℚ (PSL2 23)` and any monic irreducible
   degree-`24` polynomial `f : ℚ[X]` splitting in `r.L`, if `f` has a root `α ∈ v.adicCompletion ℚ`,
   then along any embedding `τ : ℚˢ →ₐ[ℚ] (v.adicCompletion ℚ)ˢ` some root `r₀ ∈ r.L` of `f` maps
   to `α`. Every element of `G_{ℚ_v}` fixes `α` and hence maps into the stabilizer
   `H := (IntermediateField.adjoin ℚ {r₀}).fixingSubgroup ≤ Gal(r.L/ℚ)`. Since
   `[ℚ(r₀) : ℚ] = deg f = 24` and `|Gal(r.L/ℚ)| = |PSL₂(𝔽₂₃)| = 6072`, we get
   `Nat.card H = 6072 / 24 = 253` (odd). Thus the local image of `G_{ℚ_v}` in `PSL₂(𝔽₂₃)` has odd
   order dividing `253`, and `finiteInvAt_sl2_23_eq_zero_of_odd_local_image`
   (`Sl2F23Galois/LocalBrauerBridge.lean`, via Schur–Zassenhaus) yields
   `finiteInvAt ℚ v (sl2_23_brauerClass r) = 0`.
3. **Simple mod-`q` roots of `f₂₃` at `q = 23` and `q = 47`:**
   Pure kernel `decide` via exact integer Horner evaluation (`RealRootCert.f23Coeffs`) certifies:
   - `q = 23`, `a₀ = 3`: `23 ∣ f23.eval 3` and `(-6) * f23.derivative.eval 3 + w₂₃ * 23 = 1`;
   - `q = 47`, `a₀ = -1`: `47 ∣ f23.eval (-1)` and `1 * f23.derivative.eval (-1) + w₄₇ * 47 = 1`.
   Notice this bypasses wild ramification at `q = 23` completely.
-/
import Sl2F23Galois.LocalBrauerBridge
import Sl2F23Galois.Psl23Irreducible
import Sl2F23Galois.Psl23TotallyReal
import TauCeti.NumberTheory.LocalField.Henselian

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois

open IsDedekindDomain NumberField Polynomial ValuativeRel TauCeti TauCeti.ClassFieldTheory
open scoped NumberField Polynomial

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ## Section 1: Hensel root lifting on `v.adicCompletion ℚ` -/

/-- If `q` lies in a finite place `v` of `ℚ` and `f : ℤ[X]` is monic with a simple root `a₀`
modulo `q` (`q ∣ f(a₀)` and `IsCoprime (f'(a₀)) q`), then `f` has a root in `v.adicCompletion ℚ`. -/
theorem exists_root_adicCompletion_of_simple_mod
    (v : HeightOneSpectrum (𝓞 ℚ)) {q : ℕ} (hq : (q : 𝓞 ℚ) ∈ v.asIdeal)
    (f : ℤ[X]) (hf : f.Monic) (a₀ : ℤ)
    (hroot : (q : ℤ) ∣ f.eval a₀)
    (hcop : IsCoprime (f.derivative.eval a₀) (q : ℤ)) :
    ∃ α : v.adicCompletion ℚ,
      Polynomial.aeval (R := ℚ) α (f.map (Int.castRingHom ℚ)) = 0 := by
  let K := v.adicCompletion ℚ
  let R := 𝒪[K]
  have hq_not_unit : ¬ IsUnit (q : R) := by
    rw [v.isUnit_natCast_integer_adicCompletion_iff (K := ℚ) q]
    exact not_not.mpr hq
  have hq_mem : ((q : ℤ) : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [Int.cast_natCast, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hq_not_unit
  let fR : R[X] := f.map (Int.castRingHom R)
  have hfR_monic : fR.Monic := hf.map _
  have heval_eq : ∀ g : ℤ[X], (g.map (Int.castRingHom R)).eval (a₀ : R) = ((g.eval a₀ : ℤ) : R) := by
    intro g
    simp [Polynomial.eval_map]
  have hrootR : fR.eval (a₀ : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [heval_eq f]
    obtain ⟨k, hk⟩ := hroot
    rw [hk, Int.cast_mul]
    exact Ideal.mul_mem_right _ _ hq_mem
  have hderivR : IsUnit (fR.derivative.eval (a₀ : R)) := by
    have hd : fR.derivative = f.derivative.map (Int.castRingHom R) :=
      Polynomial.derivative_map f (Int.castRingHom R)
    rw [hd, heval_eq f.derivative]
    by_contra hnu
    have hd_mem : ((f.derivative.eval a₀ : ℤ) : R) ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    obtain ⟨u, w, huw⟩ := hcop
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have hcast : ((u * f.derivative.eval a₀ + w * (q : ℤ) : ℤ) : R) = 1 := by
        rw [huw]; simp
      rw [← hcast, Int.cast_add, Int.cast_mul, Int.cast_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hd_mem) (Ideal.mul_mem_left _ _ hq_mem)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨a, ha_root, -⟩ := HenselianLocalRing.is_henselian fR hfR_monic (a₀ : R) hrootR hderivR
  refine ⟨(a : K), ?_⟩
  have hhom : (algebraMap ℚ K).comp (Int.castRingHom ℚ) =
      R.subtype.comp (Int.castRingHom R) := Subsingleton.elim _ _
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hhom]
  change Polynomial.eval₂ (R.subtype.comp (Int.castRingHom R)) (R.subtype a) f = 0
  rw [← Polynomial.hom_eval₂]
  have ha0 : Polynomial.eval₂ (Int.castRingHom R) a f = 0 := by
    simpa [fR, Polynomial.IsRoot, Polynomial.eval_map] using ha_root
  rw [ha0, map_zero]

/-! ## Section 2: Odd-stabilizer local Brauer vanishing for degree-24 `PSL₂(𝔽₂₃)`-realizations -/

/-- If `r : GaloisRealization ℚ (PSL2 23)` splits a monic irreducible degree-`24` polynomial
`f : ℚ[X]` that has a root in `v.adicCompletion ℚ`, then the local decomposition image at `v`
lies inside a point stabilizer of odd order `6072 / 24 = 253`, so
`finiteInvAt ℚ v (sl2_23_brauerClass r) = 0`. -/
theorem finiteInvAt_sl2_23_eq_zero_of_exists_local_root
    (r : GaloisRealization ℚ (PSL2 23))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (f : ℚ[X]) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 24)
    (hsplit : letI := r.to_field; letI := r.to_algebra; (f.map (algebraMap ℚ r.L)).Splits)
    (hroot : ∃ α : v.adicCompletion ℚ, Polynomial.aeval (R := ℚ) α f = 0) :
    finiteInvAt ℚ v (sl2_23_brauerClass r) = 0 := by
  letI : Field r.L := r.to_field
  letI : Algebra ℚ r.L := r.to_algebra
  letI : IsGalois ℚ r.L := r.to_isGalois
  haveI : FiniteDimensional ℚ r.L := finiteDimensional_of_realization r.iso
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) := IsSepClosed.lift
  refine finiteInvAt_sl2_23_eq_zero_of_odd_local_image r v τ ?_
  let σ : r.L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let φLoc : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* PSL2 23 :=
    (sl2_23_embeddingProblem r).π.comp (absoluteGaloisGroupMap τ).toMonoidHom
  -- Step 1: Obtain a root `r₀ : r.L` of `f` whose image under `τ ∘ σ` is the local root `α`.
  obtain ⟨α, hα⟩ := hroot
  let α' : SeparableClosure (v.adicCompletion ℚ) := algebraMap (v.adicCompletion ℚ) _ α
  have hα' : Polynomial.aeval (R := ℚ) α' f = 0 := by
    have hcomp : algebraMap ℚ (SeparableClosure (v.adicCompletion ℚ)) =
        (algebraMap (v.adicCompletion ℚ) (SeparableClosure (v.adicCompletion ℚ))).comp
          (algebraMap ℚ (v.adicCompletion ℚ)) := Subsingleton.elim _ _
    rw [Polynomial.aeval_def, hcomp, ← Polynomial.hom_eval₂]
    have hα0 : Polynomial.eval₂ (algebraMap ℚ (v.adicCompletion ℚ)) α f = 0 := by
      simpa [Polynomial.aeval_def] using hα
    rw [hα0, map_zero]
  have hfacL : f.map (algebraMap ℚ r.L) =
      ((f.map (algebraMap ℚ r.L)).roots.map (fun a => X - C a)).prod := by
    have h := hsplit.eq_prod_roots
    have hlc : (f.map (algebraMap ℚ r.L)).leadingCoeff = 1 := (hf_monic.map _).leadingCoeff
    simpa [hlc] using h
  let ι : r.L →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) := τ.comp σ
  have hfacS : f.map (algebraMap ℚ (SeparableClosure (v.adicCompletion ℚ))) =
      ((f.map (algebraMap ℚ r.L)).roots.map (fun a => X - C (ι a))).prod := by
    have hmap : f.map (algebraMap ℚ (SeparableClosure (v.adicCompletion ℚ))) =
        (f.map (algebraMap ℚ r.L)).map ι.toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact Subsingleton.elim _ _
    rw [hmap]
    nth_rw 1 [hfacL]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  have hevalS : (f.map (algebraMap ℚ (SeparableClosure (v.adicCompletion ℚ)))).eval α' = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hα'
  rw [hfacS, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hevalS
  rw [Multiset.mem_map] at hevalS
  obtain ⟨p, hp_mem, hp_eval⟩ := hevalS
  rw [Multiset.mem_map] at hp_mem
  obtain ⟨r₀, hr₀_mem, rfl⟩ := hp_mem
  have hr₀_map : ι r₀ = α' := by
    have hsub : α' - ι r₀ = 0 := by simpa using hp_eval
    exact (sub_eq_zero.mp hsub).symm
  have hr₀_root : Polynomial.aeval r₀ f = 0 := by
    have hfL0 : f.map (algebraMap ℚ r.L) ≠ 0 := (hf_monic.map _).ne_zero
    have := (Polynomial.mem_roots hfL0).mp hr₀_mem
    simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using this
  -- Step 2: Every element of the local Galois group fixes `r₀`, so `φLoc.range` maps into `H`.
  let E : IntermediateField ℚ r.L := IntermediateField.adjoin ℚ ({r₀} : Set r.L)
  let H : Subgroup (r.L ≃ₐ[ℚ] r.L) := E.fixingSubgroup
  have hle : φLoc.range.map r.iso.toMonoidHom ≤ H := by
    rintro γ ⟨x, ⟨g, rfl⟩, rfl⟩
    have hγ_eq : r.iso (φLoc g) = σ.restrictNormalHom (absoluteGaloisGroupMap τ g) := by
      change r.iso (r.iso.symm (σ.restrictNormalHom (absoluteGaloisGroupMap τ g))) = _
      exact r.iso.apply_symm_apply _
    change r.iso (φLoc g) ∈ H
    rw [hγ_eq]
    have hfix_r₀ : σ.restrictNormalHom (absoluteGaloisGroupMap τ g) r₀ = r₀ := by
      apply σ.injective
      apply τ.injective
      have h1 : σ (σ.restrictNormalHom (absoluteGaloisGroupMap τ g) r₀) =
          (absoluteGaloisGroupMap τ g) (σ r₀) :=
        σ.restrictNormalHom_commutes (absoluteGaloisGroupMap τ g) r₀
      have h2 : τ ((absoluteGaloisGroupMap τ g) (σ r₀)) = τ (σ r₀) :=
        (absoluteGaloisGroupMap_commutes τ g (σ r₀)).trans <|
          (congrArg g hr₀_map).trans <| (g.commutes α).trans hr₀_map.symm
      exact (congrArg τ h1).trans h2
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    let γ : r.L ≃ₐ[ℚ] r.L := σ.restrictNormalHom (absoluteGaloisGroupMap τ g)
    have hstab : Subgroup.zpowers γ ≤ MulAction.stabilizer (r.L ≃ₐ[ℚ] r.L) r₀ :=
      Subgroup.zpowers_le.mpr hfix_r₀
    have hle_fix : E ≤ IntermediateField.fixedField (Subgroup.zpowers γ) := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      rintro ⟨τ', hτ'⟩
      exact hstab hτ'
    exact hle_fix hy ⟨γ, Subgroup.mem_zpowers γ⟩
  -- Step 3: Compute `Nat.card H = 253` and conclude `Odd (Nat.card φLoc.range)`.
  have hmin : minpoly ℚ r₀ = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irr hr₀_root hf_monic).symm
  have hint : IsIntegral ℚ r₀ := ⟨f, hf_monic, hr₀_root⟩
  have hfinE : Module.finrank ℚ E = 24 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, hf_deg]
  have hcardGal : Nat.card (r.L ≃ₐ[ℚ] r.L) = 6072 := by
    rw [← Nat.card_congr r.iso.toEquiv, SL2.card_PSL2 (p := 23) (by decide)]
    decide
  have hcardH_mul : 24 * Nat.card H = 6072 := by
    have hcardH : Nat.card H = Module.finrank E r.L := by
      rw [Nat.card_congr (IntermediateField.fixingSubgroupEquiv E).toEquiv,
        IsGalois.card_aut_eq_finrank]
    have htower := Module.finrank_mul_finrank ℚ E r.L
    rw [hfinE, ← hcardH, ← IsGalois.card_aut_eq_finrank, hcardGal] at htower
    exact htower
  have hcardH : Nat.card H = 253 := by omega
  have hdvd : Nat.card φLoc.range ∣ Nat.card H := by
    have heq : Nat.card (φLoc.range.map r.iso.toMonoidHom) = Nat.card φLoc.range :=
      Nat.card_congr (Subgroup.equivMapOfInjective φLoc.range r.iso.toMonoidHom r.iso.injective).toEquiv.symm
    rw [← heq]
    exact Subgroup.card_dvd_of_le hle
  rw [hcardH] at hdvd
  exact (by decide : Odd 253).of_dvd_nat hdvd

/-! ## Section 3: Kernel-checked simple mod-`23` and mod-`47` roots of `f₂₃` -/

/-- Computable exact integer Horner evaluation of the derivative of an ascending coefficient list. -/
def evalDerivListInt (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | _ :: cs => RealRootCert.evalListInt x cs + x * evalDerivListInt x cs

theorem eval_derivative_polyOfListInt (x : ℤ) : ∀ cs : List ℤ,
    (RealRootCert.polyOfListInt cs).derivative.eval x = evalDerivListInt x cs
  | [] => by simp [RealRootCert.polyOfListInt, evalDerivListInt]
  | c :: cs => by
    simp only [RealRootCert.polyOfListInt, evalDerivListInt, Polynomial.derivative_add,
      Polynomial.derivative_C, zero_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      RealRootCert.eval_polyOfListInt x cs, eval_derivative_polyOfListInt x cs]

theorem f23_eval_3_dvd : (23 : ℤ) ∣ f23.eval 3 := by
  rw [RealRootCert.f23_eq_polyOfListInt, RealRootCert.eval_polyOfListInt, Int.dvd_iff_emod_eq_zero]
  decide

theorem f23_deriv_eval_3_coprime : IsCoprime (f23.derivative.eval 3) (23 : ℤ) := by
  refine ⟨-6, 29046607910352215797056397602899395904000761091780431013395585933193, ?_⟩
  rw [RealRootCert.f23_eq_polyOfListInt, eval_derivative_polyOfListInt]
  decide

theorem f23_eval_neg1_dvd : (47 : ℤ) ∣ f23.eval (-1) := by
  rw [RealRootCert.f23_eq_polyOfListInt, RealRootCert.eval_polyOfListInt, Int.dvd_iff_emod_eq_zero]
  decide

theorem f23_deriv_eval_neg1_coprime : IsCoprime (f23.derivative.eval (-1)) (47 : ℤ) := by
  refine ⟨1, -2603936547481179168769317518119531086910266221294732797299066940492, ?_⟩
  rw [RealRootCert.f23_eq_polyOfListInt, eval_derivative_polyOfListInt]
  decide

/-! ## Section 4: Target `T2c-1` (`q = 23` and `q = 47`) -/

/-- **Target `T2c-1`.** For any `PSL₂(𝔽₂₃)`-realization `r` over `ℚ` in which `f23Q` splits and
any finite place `v` of `ℚ` above `23` or `47`, the local Brauer invariant
`finiteInvAt ℚ v (sl2_23_brauerClass r)` vanishes. -/
theorem finiteInvAt_sl2_23_at_23_47
    (r : GaloisRealization ℚ (PSL2 23))
    (hsplit : letI := r.to_field; letI := r.to_algebra; (f23Q.map (algebraMap ℚ r.L)).Splits)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hq : (23 : 𝓞 ℚ) ∈ v.asIdeal ∨ (47 : 𝓞 ℚ) ∈ v.asIdeal) :
    finiteInvAt ℚ v (sl2_23_brauerClass r) = 0 := by
  refine finiteInvAt_sl2_23_eq_zero_of_exists_local_root r v f23Q
    f23Q_monic f23Q_irreducible f23Q_natDegree hsplit ?_
  rcases hq with h23 | h47
  · exact exists_root_adicCompletion_of_simple_mod v h23 f23 f23_monic 3
      f23_eval_3_dvd f23_deriv_eval_3_coprime
  · exact exists_root_adicCompletion_of_simple_mod v h47 f23 f23_monic (-1)
      f23_eval_neg1_dvd f23_deriv_eval_neg1_coprime

end Sl2F23Galois
