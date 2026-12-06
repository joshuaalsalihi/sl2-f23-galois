/-
# Unramified local Brauer vanishing and splitting-field compositum (`T2b` bridge)

This module establishes the general local-global unramified vanishing machinery for
`sl2_23_brauerClass r` (`Sl2F23Galois/EmbeddingReduction.lean`), with zero `sorry` and zero
`native_decide`:

1. `finiteInvAt_sl2_23_eq_zero_of_isUnramified`:
   For any `r : GaloisRealization ℚ (PSL2 23)` and any finite place `v : HeightOneSpectrum (𝓞 ℚ)`
   admitting a place `w` of `r.L` above `v` whose completion `w.adicCompletion r.L` is unramified
   over `v.adicCompletion ℚ`, the local Brauer invariant `finiteInvAt ℚ v (sl2_23_brauerClass r)`
   vanishes.
   Proof: choose a discrete normalized section `sQ : PSL₂(𝔽₂₃) → SL₂(𝔽₂₃)` so the pullback
   extension's factor set factors through `P.π`, choose `τ : ℚˢ →ₐ[ℚ] (ℚ_v)ˢ` intertwining `r.L`
   with `L_w`, so the pulled-back `2`-cocycle on `G_{ℚ_v}` takes values in `{±1} ⊆ U(L_w, 0)`
   and factors through `Gal(L_w / ℚ_v)`, and apply Tau Ceti's
   `mk_eq_zero_of_forall_mem_unitFiltration_zero`.
2. `isUnramified_splittingField_completion_of_not_dvd_discr_adjoinRoot`:
   If `f : ℚ[X]` is monic and irreducible and a prime `p` does not divide
   `NumberField.discr (AdjoinRoot f)`, then for every finite place `v` of `ℚ` above `p` and every
   place `w` of `f.SplittingField` above `v`, the completed extension `L_w / ℚ_v` is unramified.
   Proof: Galois correspondence shows `L_w` is generated over `ℚ_v` by the roots of `f`, each
   root lies in a copy of `AdjoinRoot f` which is unramified at `v`, hence embeds into
   `maximalUnramifiedExtension ℚ_v (SeparableClosure ℚ_v)`, so all of `L_w` is unramified.
3. `finiteInvAt_sl2_23_eq_zero_of_not_dvd_discr_adjoinRoot`:
   Combines (1) and (2) for any `PSL₂(𝔽₂₃)`-realization supported on `f.SplittingField`.
-/
import Sl2F23Galois.EmbeddingReduction
import Sl2F23Galois.LocalBrauerBridge
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.AdjoinRoot

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open scoped NumberField IsMulCommutative AdicCompletionExtension ValuativeRel Polynomial Pointwise

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ## 1. Helper lemmas for `±1 ∈ unitFiltration L 0` and unramified cocycle vanishing -/

/-- Both `1` and `-1` lie in the depth-zero unit filtration `U(L, 0)` of any nonarchimedean
local field `L`. -/
private theorem one_or_neg_one_mem_unitFiltration_zero
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {u : Lˣ} (hu : u = 1 ∨ u = -1) :
    u ∈ unitFiltration L 0 := by
  rcases hu with rfl | rfl
  · exact (unitFiltration L 0).one_mem
  · rw [mem_unitFiltration_iff_exists]
    refine ⟨-1, ?_, by simp⟩
    rw [pow_zero, Ideal.one_eq_top]
    trivial

/-- Helper: transporting a `Z2 G M` cocycle across the chain
`explicitCoeff2Equiv → explicitCoeff2 (kummerIncl) → explicitMap2 (φ, unitsCoeffBaseChange τ)`
and showing its class vanishes via `mk_eq_zero_of_forall_mem_unitFiltration_zero` whenever it
factors through `σ_loc.restrictNormalHom` for an unramified extension `L / K`. -/
private theorem explicitMap2_kummer_chain_eq_zero_of_unramified
    {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [IsGalois K L] [IsUnramified K L]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup ℚ) M] [ContinuousSMul (AbsoluteGaloisGroup ℚ) M]
    (e : M ≃+ KummerCoeff ℚ 2) (he : Continuous e) (he' : Continuous e.symm)
    (hequiv : ∀ (g : AbsoluteGaloisGroup ℚ) (m : M), e (g • m) = g • e m)
    (h2 : IsUnit (2 : ℚ))
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (σ_loc : L →ₐ[K] SeparableClosure K)
    (z : Z2 (AbsoluteGaloisGroup ℚ) M)
    (fM : Gal(L/K) × Gal(L/K) → M)
    (hz_factor : ∀ g h : AbsoluteGaloisGroup K,
      (z : AbsoluteGaloisGroup ℚ × AbsoluteGaloisGroup ℚ → M)
        (absoluteGaloisGroupMap τ g, absoluteGaloisGroupMap τ h) =
        fM (σ_loc.restrictNormalHom g, σ_loc.restrictNormalHom h)) :
    explicitMap2 (AbsoluteGaloisGroup ℚ) (UnitsCoeff ℚ)
      (AbsoluteGaloisGroup K) (UnitsCoeff K) (absoluteGaloisGroupMap τ)
      (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
      (explicitCoeff2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
        (kummerShortExact ℚ 2 h2).inclDistribMulActionHom continuous_of_discreteTopology
        (explicitCoeff2Equiv (AbsoluteGaloisGroup ℚ) M e he he' hequiv
          (z : H2 (AbsoluteGaloisGroup ℚ) M))) = 0 := by
  classical
  have h1 : explicitCoeff2Equiv (AbsoluteGaloisGroup ℚ) M e he he' hequiv
      (z : H2 (AbsoluteGaloisGroup ℚ) M) =
      (cocyclesMap2 (AbsoluteGaloisGroup ℚ) M (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
        (ContinuousMonoidHom.id _) e.toAddMonoidHom he hequiv z :
        H2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)) :=
    explicitMap2_mk (AbsoluteGaloisGroup ℚ) M (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
      (ContinuousMonoidHom.id _) e.toAddMonoidHom he hequiv z
  let incl := (kummerShortExact ℚ 2 h2).inclDistribMulActionHom
  have h2_eq : explicitCoeff2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) incl
      continuous_of_discreteTopology
      (cocyclesMap2 (AbsoluteGaloisGroup ℚ) M (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
        (ContinuousMonoidHom.id _) e.toAddMonoidHom he hequiv z :
        H2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)) =
      (cocyclesMap2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) (AbsoluteGaloisGroup ℚ)
        (UnitsCoeff ℚ) (ContinuousMonoidHom.id _) incl.toAddMonoidHom
        continuous_of_discreteTopology (fun g n => incl.map_smul g n)
        (cocyclesMap2 (AbsoluteGaloisGroup ℚ) M (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
          (ContinuousMonoidHom.id _) e.toAddMonoidHom he hequiv z) :
        H2 (AbsoluteGaloisGroup ℚ) (UnitsCoeff ℚ)) :=
    explicitCoeff2_mk (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) incl
      continuous_of_discreteTopology _
  rw [h1, h2_eq, explicitMap2_mk]
  let zLoc : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K) :=
    cocyclesMap2 (AbsoluteGaloisGroup ℚ) (UnitsCoeff ℚ) (AbsoluteGaloisGroup K) (UnitsCoeff K)
      (absoluteGaloisGroupMap τ) (unitsCoeffBaseChange τ) continuous_of_discreteTopology
      (unitsCoeffBaseChange_smul τ)
      (cocyclesMap2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) (AbsoluteGaloisGroup ℚ)
        (UnitsCoeff ℚ) (ContinuousMonoidHom.id _) incl.toAddMonoidHom
        continuous_of_discreteTopology (fun g n => incl.map_smul g n)
        (cocyclesMap2 (AbsoluteGaloisGroup ℚ) M (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
          (ContinuousMonoidHom.id _) e.toAddMonoidHom he hequiv z))
  let u : Gal(L/K) × Gal(L/K) → Lˣ := fun p =>
    if e (fM p) = 0 then 1 else -1
  have hu : ∀ p, u p ∈ unitFiltration L 0 := fun p => by
    apply one_or_neg_one_mem_unitFiltration_zero
    dsimp only [u]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine mk_eq_zero_of_forall_mem_unitFiltration_zero K L σ_loc zLoc u hu fun g h => ?_
  have hval : (zLoc.val (g, h) : UnitsCoeff K) =
      unitsCoeffBaseChange τ (kummerCoeffIncl ℚ 2
        (e (fM (σ_loc.restrictNormalHom g, σ_loc.restrictNormalHom h)))) := by
    change unitsCoeffBaseChange τ (kummerCoeffIncl ℚ 2
      (e ((z : _ → M) (absoluteGaloisGroupMap τ g, absoluteGaloisGroupMap τ h)))) = _
    rw [hz_factor g h]
  rw [hval]
  apply Additive.toMul.injective
  rw [toMul_unitsCoeffBaseChange, toMul_kummerCoeffIncl, embeddedUnitsEquivInvariants_apply,
    toMul_coe_embeddedUnitsInvariants]
  rcases eq_zero_or_eq_mu2NegOne (e (fM (σ_loc.restrictNormalHom g, σ_loc.restrictNormalHom h))) with
    h0 | hneg
  · have hu1 : u (σ_loc.restrictNormalHom g, σ_loc.restrictNormalHom h) = 1 := by
      dsimp only [u]
      rw [h0]
      simp
    rw [h0, hu1]
    simp
  · have hu_neg : u (σ_loc.restrictNormalHom g, σ_loc.restrictNormalHom h) = -1 := by
      dsimp only [u]
      rw [hneg]
      simp [mu2NegOne_ne_zero]
    rw [hneg, hu_neg, toMul_mu2NegOne]
    apply Units.ext
    simp

private theorem brBaseChange_algebra_congr_unram {F : Type} [Field F]
    (inst1 inst2 : Algebra ℚ F) (x : Br ℚ) :
    @brBaseChange ℚ _ F _ inst1 x = @brBaseChange ℚ _ F _ inst2 x := by
  have h : inst1 = inst2 := Subsingleton.elim _ _
  subst h
  rfl

/-! ## 2. General unramified Brauer vanishing for `sl2_23_brauerClass` -/

/-- **General unramified local vanishing for `sl2_23_brauerClass`.**
If `E / ℚ` is a finite Galois number field realizing `PSL₂(𝔽₂₃)` via `iso` and
`v : HeightOneSpectrum (𝓞 ℚ)` admits a place `w` of `E` above `v` whose completion
`w.adicCompletion E` is unramified over `v.adicCompletion ℚ`, then the local Brauer invariant
`finiteInvAt ℚ v (sl2_23_brauerClass r)` vanishes. -/
theorem finiteInvAt_sl2_23_eq_zero_of_isUnramified
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (iso : PSL2 23 ≃* (E ≃ₐ[ℚ] E))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal]
    [IsUnramified (v.adicCompletion ℚ) (w.adicCompletion E)] :
    finiteInvAt ℚ v (sl2_23_brauerClass
      { L := E
        to_field := inferInstance
        to_algebra := inferInstance
        to_isGalois := inferInstance
        iso := iso }) = 0 := by
  classical
  let r : GaloisRealization ℚ (PSL2 23) :=
    { L := E, to_field := inferInstance, to_algebra := inferInstance, to_isGalois := inferInstance,
      iso := iso }
  let K := v.adicCompletion ℚ
  let L := w.adicCompletion E
  haveI : IsGalois K L := HeightOneSpectrum.isGalois_adicCompletion v w
  -- Choose a discrete normalized section `sQ : PSL₂(𝔽₂₃) → SL₂(𝔽₂₃)` and lift it to `X`.
  let P := sl2_23_embeddingProblem r
  let hcomm := sl2_23_ker_comm r
  letI : TopologicalSpace (SL2 23) := ⊥
  letI : DiscreteTopology (SL2 23) := ⟨rfl⟩
  letI : TopologicalSpace (PSL2 23) := ⊥
  letI : DiscreteTopology (PSL2 23) := ⟨rfl⟩
  letI := P.isMulCommutative_ker hcomm
  letI : MulDistribMulAction (AbsoluteGaloisGroup ℚ) P.α.ker := P.kernelAction hcomm
  letI : ContinuousSMul (AbsoluteGaloisGroup ℚ) P.α.ker := P.continuousSMul_kernelAction hcomm
  let X := P.pullbackExtension hcomm
  haveI : CompactSpace X.E := X.instCompactSpace
  haveI : TotallyDisconnectedSpace X.E := X.instTotallyDisconnectedSpace
  let sQ : PSL2 23 → SL2 23 := fun q => if q = 1 then 1 else (projSL2_23_surjective q).choose
  have hsQ_one : sQ 1 = 1 := by simp [sQ]
  have hsQ_proj : ∀ q : PSL2 23, projSL2_23 (sQ q) = q := by
    intro q
    dsimp only [sQ]
    split_ifs with hq
    · rw [hq, map_one]
    · exact (projSL2_23_surjective q).choose_spec
  let σX : X.toGroupExtension.Section :=
    { toFun := fun g => ⟨(g, sQ (P.π g)), (hsQ_proj (P.π g)).symm⟩
      rightInverse_rightHom := fun _ => rfl }
  have hσX_one : σX 1 = 1 := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change sQ (P.π 1) = 1
      rw [map_one, hsQ_one]
  have hσX_cont : Continuous ⇑σX :=
    (continuous_id.prodMk
      ((continuous_of_discreteTopology : Continuous sQ).comp P.continuous_π)).subtype_mk _
  let α : FactorSet (AbsoluteGaloisGroup ℚ) P.α.ker :=
    GroupExtension.factorSet σX hσX_one X.inducesAction
  have hα_cont : Continuous ⇑α :=
    GroupExtension.continuous_factorSet
      (X.continuous_inl.isClosedEmbedding X.toGroupExtension.inl_injective).isEmbedding
      hσX_cont hσX_one X.inducesAction
  have hc₁ : X.contCohomologyClass =
      (α.toZ2 hα_cont : H2 (AbsoluteGaloisGroup ℚ) (Additive P.α.ker)) := by
    rw [ProfiniteGroupExtension.contCohomologyClass_def,
      X.toGroupExtension.contCohomologyClass_eq X.continuous_inl X.continuous_rightHom
        X.inducesAction hσX_cont hσX_one,
      FactorSet.contCohomologyClass_def]
    rfl
  let αQ : PSL2 23 × PSL2 23 → P.α.ker := fun p =>
    ⟨sQ p.1 * sQ p.2 * (sQ (p.1 * p.2))⁻¹, by
      change projSL2_23 (sQ p.1 * sQ p.2 * (sQ (p.1 * p.2))⁻¹) = 1
      rw [map_mul, map_mul, map_inv, hsQ_proj, hsQ_proj, hsQ_proj, mul_inv_cancel]⟩
  have hσX_snd : ∀ g : AbsoluteGaloisGroup ℚ, P.pullbackSnd (σX g) = sQ (P.π g) := fun _ => rfl
  have hα_eq : ∀ g h : AbsoluteGaloisGroup ℚ, α (g, h) = αQ (P.π g, P.π h) := by
    intro g h
    apply Subtype.ext
    have hinl := GroupExtension.inl_factorSet σX hσX_one X.inducesAction g h
    have h2 := congrArg P.pullbackSnd hinl
    change P.pullbackSnd (P.pullbackGroupExtension.inl (α (g, h))) =
      P.pullbackSnd (σX g * σX h * (σX (g * h))⁻¹) at h2
    rw [P.pullbackSnd_apply, P.pullbackGroupExtension_inl, map_mul, map_mul, map_inv,
      hσX_snd, hσX_snd, hσX_snd, map_mul] at h2
    exact h2
  -- Choose `σ_loc : L →ₐ[K] Kˢ` and `τ : ℚˢ →ₐ[ℚ] Kˢ` intertwining `σ_r : E →ₐ[ℚ] ℚˢ` with `L`.
  let σ_r : E →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let σ_loc : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let f₂ : E →ₐ[ℚ] SeparableClosure K :=
    { toRingHom := σ_loc.toRingHom.comp (algebraMap E L)
      commutes' := fun q => by
        exact map_ratCast (σ_loc.toRingHom.comp (algebraMap E L)) q }
  have hτ_exists : ∃ τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K,
      ∀ x : E, τ (σ_r x) = σ_loc (algebraMap E L x) := by
    letI : Algebra E (SeparableClosure ℚ) := σ_r.toRingHom.toAlgebra
    letI : Algebra E (SeparableClosure K) := f₂.toRingHom.toAlgebra
    haveI : IsScalarTower ℚ E (SeparableClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq fun q => (σ_r.commutes q).symm
    haveI : IsScalarTower ℚ E (SeparableClosure K) :=
      IsScalarTower.of_algebraMap_eq fun q => (f₂.commutes q).symm
    haveI : Algebra.IsSeparable E (SeparableClosure ℚ) :=
      Algebra.isSeparable_tower_top_of_isSeparable ℚ E (SeparableClosure ℚ)
    let τE : SeparableClosure ℚ →ₐ[E] SeparableClosure K := IsSepClosed.lift
    exact ⟨τE.restrictScalars ℚ, fun x => τE.commutes x⟩
  obtain ⟨τ, hτ_σr⟩ := hτ_exists
  -- Show `P.π (absoluteGaloisGroupMap τ g)` factors through `σ_loc.restrictNormalHom g`.
  let ψ_loc : Gal(L/K) → PSL2 23 := fun γ =>
    r.iso.symm ((HeightOneSpectrum.decompositionEquiv v w).symm γ).val
  have hπ_factor : ∀ g : AbsoluteGaloisGroup K,
      P.π (absoluteGaloisGroupMap τ g) = ψ_loc (σ_loc.restrictNormalHom g) := by
    intro g
    let γ : Gal(L/K) := σ_loc.restrictNormalHom g
    let δ : MulAction.stabilizer (E ≃ₐ[ℚ] E) w.asIdeal :=
      (HeightOneSpectrum.decompositionEquiv v w).symm γ
    have hδ_eq : σ_r.restrictNormalHom (absoluteGaloisGroupMap τ g) = δ.val := by
      rw [σ_r.restrictNormalHom_eq_iff]
      intro x
      have h1 : τ (absoluteGaloisGroupMap τ g (σ_r x)) = g (τ (σ_r x)) :=
        absoluteGaloisGroupMap_commutes τ g (σ_r x)
      have h2 : g (τ (σ_r x)) = g (σ_loc (algebraMap E L x)) := congrArg g (hτ_σr x)
      have h3 : g (σ_loc (algebraMap E L x)) = σ_loc (γ (algebraMap E L x)) :=
        (σ_loc.restrictNormalHom_commutes g (algebraMap E L x)).symm
      have h4 : γ (algebraMap E L x) = algebraMap E L (δ.val x) := by
        have hγδ : HeightOneSpectrum.decompositionHom v w δ = γ :=
          (HeightOneSpectrum.decompositionEquiv v w).apply_symm_apply γ
        rw [← hγδ]
        exact HeightOneSpectrum.decompositionHom_algebraMap (v := v) δ x
      have h5 : σ_loc (γ (algebraMap E L x)) = τ (σ_r (δ.val x)) :=
        (congrArg σ_loc h4).trans (hτ_σr (δ.val x)).symm
      exact τ.injective (h1.trans (h2.trans (h3.trans h5)))
    change r.iso.symm (σ_r.restrictNormalHom (absoluteGaloisGroupMap τ g)) = r.iso.symm δ.val
    rw [hδ_eq]
  -- Finish via `finiteInvAt_eq_zero_iff`, `brBaseChange_apply`, and our unramified chain lemma.
  rw [finiteInvAt_eq_zero_iff,
    brBaseChange_algebra_congr_unram _ DivisionRing.toRatAlgebra,
    @brBaseChange_apply ℚ _ K _ DivisionRing.toRatAlgebra τ]
  unfold sl2_23_brauerClass
  dsimp only
  rw [AddEquiv.symm_apply_apply]
  change unitsRepH2Equiv K
    (explicitMap2 (AbsoluteGaloisGroup ℚ) (UnitsCoeff ℚ)
      (AbsoluteGaloisGroup K) (UnitsCoeff K) (absoluteGaloisGroupMap τ)
      (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
      (explicitCoeff2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) _ _
        (explicitCoeff2Equiv (AbsoluteGaloisGroup ℚ) (Additive P.α.ker) _ _ _ _
          X.contCohomologyClass))) = 0
  rw [hc₁]
  have hz_factor : ∀ g h : AbsoluteGaloisGroup K,
      (α.toZ2 hα_cont : _ → Additive P.α.ker)
        (absoluteGaloisGroupMap τ g, absoluteGaloisGroupMap τ h) =
      Additive.ofMul (αQ (ψ_loc (σ_loc.restrictNormalHom g), ψ_loc (σ_loc.restrictNormalHom h))) := by
    intro g h
    change Additive.ofMul (α (absoluteGaloisGroupMap τ g, absoluteGaloisGroupMap τ h)) = _
    rw [hα_eq, hπ_factor g, hπ_factor h]
  rw [explicitMap2_kummer_chain_eq_zero_of_unramified _ _ _ _ _ τ σ_loc (α.toZ2 hα_cont)
    (fun p => Additive.ofMul (αQ (ψ_loc p.1, ψ_loc p.2))) hz_factor, map_zero]

/-! ## 3. Splitting field of an unramified irreducible polynomial is locally unramified -/

/-- If `f : ℚ[X]` is monic and irreducible, `p` is a rational prime not dividing
`NumberField.discr (AdjoinRoot f)`, `v` is the finite place of `ℚ` above `p`, and `w` is any
finite place of `f.SplittingField` above `v`, then the completed extension
`w.adicCompletion f.SplittingField / v.adicCompletion ℚ` is unramified. -/
theorem isUnramified_splittingField_completion_of_not_dvd_discr_adjoinRoot
    {f : ℚ[X]} [hf_irr : Fact (Irreducible f)] [NumberField (AdjoinRoot f)]
    [NumberField f.SplittingField]
    {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ NumberField.discr (AdjoinRoot f))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    (w : HeightOneSpectrum (𝓞 f.SplittingField)) [w.asIdeal.LiesOver v.asIdeal] :
    IsUnramified (v.adicCompletion ℚ) (w.adicCompletion f.SplittingField) := by
  let L := f.SplittingField
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hf_irr.out.separable
  let K := v.adicCompletion ℚ
  let Lw := w.adicCompletion L
  haveI : IsGalois K Lw := HeightOneSpectrum.isGalois_adicCompletion v w
  -- Embed `Lw` into `Ω = SeparableClosure K`.
  let Ω := SeparableClosure K
  let σ_loc : Lw →ₐ[K] Ω := IsSepClosed.lift
  let M : IntermediateField K Ω := σ_loc.fieldRange
  let eM : Lw ≃ₐ[K] M := AlgEquiv.ofBijective
    ({ toFun := fun x => ⟨σ_loc x, ⟨x, rfl⟩⟩
       map_one' := Subtype.ext (map_one σ_loc)
       map_mul' := fun x y => Subtype.ext (map_mul σ_loc x y)
       map_zero' := Subtype.ext (map_zero σ_loc)
       map_add' := fun x y => Subtype.ext (map_add σ_loc x y)
       commutes' := fun x => Subtype.ext (σ_loc.commutes x) } : Lw →ₐ[K] M)
    ⟨fun x y h => σ_loc.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  haveI : Module.Finite K M := Module.Finite.equiv eM.toLinearEquiv
  letI := finiteIntermediateFieldValuativeRel K Ω M
  letI := finiteIntermediateFieldTopology K Ω M
  haveI := finiteIntermediateField_isNonarchimedeanLocalField K Ω M
  haveI := finiteIntermediateField_valuativeExtension K Ω M
  -- It suffices to show `M ≤ maximalUnramifiedExtension K Ω`.
  suffices hM_le : M ≤ maximalUnramifiedExtension K Ω by
    haveI : IsUnramified K M :=
      (IntermediateField.le_maximalUnramifiedExtension_iff M).mp hM_le
    exact IsUnramified.of_algEquiv eM.symm
  -- First show `Lw` is generated over `K` by `algebraMap L Lw '' f.rootSet L` via Galois theory.
  let F : IntermediateField K Lw :=
    IntermediateField.adjoin K (algebraMap L Lw '' f.rootSet L)
  have hF_top : F = ⊤ := by
    rw [← IntermediateField.fixedField_fixingSubgroup F]
    have hfix : F.fixingSubgroup = ⊥ := by
      rw [eq_bot_iff]
      intro γ hγ
      rw [Subgroup.mem_bot]
      obtain ⟨τ, rfl⟩ := HeightOneSpectrum.decompositionHom_surjective v w γ
      have hτ_one : τ.val = 1 := by
        apply Polynomial.Gal.ext
        intro α hα
        have hαF : algebraMap L Lw α ∈ F :=
          IntermediateField.subset_adjoin K _ ⟨α, hα, rfl⟩
        have hfix_α : HeightOneSpectrum.decompositionHom v w τ (algebraMap L Lw α) =
            algebraMap L Lw α :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).mp hγ _ hαF
        rw [HeightOneSpectrum.decompositionHom_algebraMap] at hfix_α
        exact (algebraMap L Lw).injective hfix_α
      have hτ1 : τ = 1 := Subtype.ext hτ_one
      rw [hτ1, map_one]
    rw [hfix, IntermediateField.fixedField_bot]
  -- Hence `M = σ_loc.fieldRange` is generated over `K` by `σ_loc (algebraMap L Lw α)` for roots `α`.
  have hM_gen : M = IntermediateField.adjoin K ((σ_loc ∘ algebraMap L Lw) '' f.rootSet L) := by
    have h1 := congrArg (IntermediateField.map σ_loc) hF_top
    rw [IntermediateField.map_top, IntermediateField.adjoin_map, Set.image_image] at h1
    exact h1.symm
  rw [hM_gen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨α, hα, rfl⟩
  -- For each root `α` of `f`, `E = ℚ(α)` is isomorphic to `AdjoinRoot f`, hence unramified at `p`.
  let E : IntermediateField ℚ L := IntermediateField.adjoin ℚ {α}
  haveI : NumberField E := NumberField.of_module_finite ℚ E
  have hα_eval : Polynomial.eval₂ (Algebra.ofId ℚ E).toRingHom
      (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : E) f = 0 := by
    apply Subtype.ext
    have h0 : Polynomial.aeval α f = 0 := (Polynomial.mem_rootSet.mp hα).2
    change E.val (Polynomial.aeval (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : E) f) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact h0
  let eα : AdjoinRoot f →ₐ[ℚ] E :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ E) ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ hα_eval
  have heα_root : eα (AdjoinRoot.root f) = ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ :=
    AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ E) _ hα_eval
  have heα_surj : Function.Surjective eα := by
    have hrange : eα.fieldRange = ⊤ := by
      rw [eq_top_iff]
      intro ⟨y, hy⟩ _
      have hle : E ≤ (E.val.comp eα).fieldRange := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨AdjoinRoot.root f, congrArg E.val heα_root⟩
      obtain ⟨z, hz⟩ := hle hy
      exact ⟨z, Subtype.ext hz⟩
    intro y
    have hy : y ∈ eα.fieldRange := by rw [hrange]; trivial
    exact hy
  let eαEquiv : AdjoinRoot f ≃ₐ[ℚ] E := AlgEquiv.ofBijective eα ⟨eα.injective, heα_surj⟩
  have hdiscrE : NumberField.discr E = NumberField.discr (AdjoinRoot f) :=
    (NumberField.discr_eq_discr_of_algEquiv (AdjoinRoot f) eαEquiv).symm
  have hndvdE : ¬ (p : ℤ) ∣ NumberField.discr E := by rwa [hdiscrE]
  -- Let `u = w.under (𝓞 E)`; it lies over `v`, hence over `(p : ℤ)`, so `E` is unramified at `u`.
  let u : HeightOneSpectrum (𝓞 E) := w.under (𝓞 E)
  haveI : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  haveI : u.asIdeal.LiesOver v.asIdeal := by
    have h1 : v.asIdeal = Ideal.under (𝓞 ℚ) w.asIdeal :=
      Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)
    have h2 : u.asIdeal = Ideal.under (𝓞 E) w.asIdeal := rfl
    refine ⟨?_⟩
    rw [h2, Ideal.under_def, Ideal.under_def, Ideal.comap_comap,
      ← IsScalarTower.algebraMap_eq (𝓞 ℚ) (𝓞 E) (𝓞 L), ← Ideal.under_def]
    exact h1
  -- Show `u.asIdeal` lies over `Ideal.span {(p : ℤ)}` in `ℤ`.
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hv_span : Ideal.comap (algebraMap ℤ (𝓞 ℚ)) v.asIdeal = Ideal.span {(p : ℤ)} := by
    have hle : Ideal.span {(p : ℤ)} ≤ Ideal.comap (algebraMap ℤ (𝓞 ℚ)) v.asIdeal := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      simpa using hpv
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
    have hne : Ideal.comap (algebraMap ℤ (𝓞 ℚ)) v.asIdeal ≠ ⊤ := by
      intro htop
      have h1 : (1 : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 ℚ)) v.asIdeal := by rw [htop]; trivial
      rw [Ideal.mem_comap, map_one] at h1
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    exact (hmax.eq_of_le hne hle).symm
  have hu_lies_Z : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    have h1 : v.asIdeal = Ideal.under (𝓞 ℚ) u.asIdeal :=
      Ideal.LiesOver.over (P := u.asIdeal) (p := v.asIdeal)
    rw [← hv_span, h1, Ideal.under_def, Ideal.under_def, Ideal.comap_comap,
      ← IsScalarTower.algebraMap_eq ℤ (𝓞 ℚ) (𝓞 E)]
  haveI : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hu_lies_Z
  haveI : Algebra.IsUnramifiedAt ℤ u.asIdeal := by
    have hall := (NumberField.not_dvd_discr_iff_forall_liesOver E (𝓞 E) hpZ).mp hndvdE
    exact hall u.asIdeal u.isMaximal hu_lies_Z
  -- Transfer `ramificationIdx = 1` from `ℤ` to `𝓞 ℚ` via `ℤ ≃+* 𝓞 ℚ`.
  have hu_ram_Z : u.asIdeal.ramificationIdx ℤ = 1 :=
    Ideal.ramificationIdx_eq_one u.asIdeal ℤ
  have hu_ram_OQ : u.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
    have heq_map : v.asIdeal.map (algebraMap (𝓞 ℚ) (Localization.AtPrime u.asIdeal)) =
        (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (Localization.AtPrime u.asIdeal)) := by
      have hv_eq : v.asIdeal = Ideal.map (algebraMap ℤ (𝓞 ℚ)) (Ideal.span {(p : ℤ)}) := by
        have hring : algebraMap ℤ (𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm.toRingHom :=
          RingHom.ext_int _ _
        have hsurj : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
          rw [hring]; exact Rat.ringOfIntegersEquiv.symm.surjective
        rw [← hv_span, Ideal.map_comap_of_surjective _ hsurj]
      rw [hv_eq, Ideal.map_map, ← IsScalarTower.algebraMap_eq ℤ (𝓞 ℚ) (Localization.AtPrime u.asIdeal)]
    rw [Ideal.ramificationIdx_eq v.asIdeal u.asIdeal, heq_map,
      ← Ideal.ramificationIdx_eq (Ideal.span {(p : ℤ)}) u.asIdeal]
    exact hu_ram_Z
  haveI : IsUnramified K (u.adicCompletion E) :=
    (HeightOneSpectrum.isUnramified_adicCompletion_iff v u).mpr hu_ram_OQ
  -- Embed `u.adicCompletion E` into `Ω` via `σ_loc ∘ u.adicCompletionExtension E L w`.
  have hcomp_ring : (u.adicCompletionExtension E L w).comp (v.adicCompletionExtension ℚ E u) =
      v.adicCompletionExtension ℚ L w := by
    apply v.eq_adicCompletionExtension_of_continuous ℚ L w
    · exact (u.continuous_adicCompletionExtension E L w).comp
        (v.continuous_adicCompletionExtension ℚ E u)
    · intro x
      simp only [RingHom.comp_apply]
      rw [v.adicCompletionExtension_coe ℚ E u x,
        u.adicCompletionExtension_coe E L w (algebraMap ℚ E x),
        IsScalarTower.algebraMap_apply ℚ E L]
  let ιE : u.adicCompletion E →ₐ[K] Ω :=
    { toRingHom := σ_loc.toRingHom.comp (u.adicCompletionExtension E L w)
      commutes' := fun x => by
        change σ_loc (u.adicCompletionExtension E L w (algebraMap K (u.adicCompletion E) x)) =
          algebraMap K Ω x
        rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra ℚ E v u]
        have hx := RingHom.congr_fun hcomp_ring x
        simp only [RingHom.comp_apply] at hx
        rw [hx, ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra ℚ L v w]
        exact σ_loc.commutes x }
  let ME : IntermediateField K Ω := ιE.fieldRange
  let eME : u.adicCompletion E ≃ₐ[K] ME := AlgEquiv.ofBijective
    ({ toFun := fun x => ⟨ιE x, ⟨x, rfl⟩⟩
       map_one' := Subtype.ext (map_one ιE)
       map_mul' := fun x y => Subtype.ext (map_mul ιE x y)
       map_zero' := Subtype.ext (map_zero ιE)
       map_add' := fun x y => Subtype.ext (map_add ιE x y)
       commutes' := fun x => Subtype.ext (ιE.commutes x) } : u.adicCompletion E →ₐ[K] ME)
    ⟨fun x y h => ιE.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  haveI : Module.Finite K ME := Module.Finite.equiv eME.toLinearEquiv
  letI := finiteIntermediateFieldValuativeRel K Ω ME
  letI := finiteIntermediateFieldTopology K Ω ME
  haveI := finiteIntermediateField_isNonarchimedeanLocalField K Ω ME
  haveI := finiteIntermediateField_valuativeExtension K Ω ME
  haveI : IsUnramified K ME := IsUnramified.of_algEquiv eME
  have hME_le : ME ≤ maximalUnramifiedExtension K Ω :=
    ME.le_maximalUnramifiedExtension
  have hα_mem : σ_loc (algebraMap L Lw α) ∈ ME := by
    refine ⟨algebraMap E (u.adicCompletion E) ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩, ?_⟩
    change σ_loc (u.adicCompletionExtension E L w
      (algebraMap E (u.adicCompletion E) ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩)) =
      σ_loc (algebraMap L Lw α)
    congr 1
    exact u.adicCompletionExtension_coe E L w ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  exact hME_le hα_mem

/-- **Combined unramified vanishing for a `PSL₂(𝔽₂₃)`-realization on `f.SplittingField`.**
If `r : GaloisRealization ℚ (PSL2 23)` has `r.L = f.SplittingField` (for a monic irreducible
`f : ℚ[X]`) and `p` is a prime not dividing `NumberField.discr (AdjoinRoot f)`, then for any
finite place `v` of `ℚ` above `p`, `finiteInvAt ℚ v (sl2_23_brauerClass r) = 0`. -/
theorem finiteInvAt_sl2_23_eq_zero_of_not_dvd_discr_adjoinRoot
    {f : ℚ[X]} [hf_irr : Fact (Irreducible f)] [NumberField (AdjoinRoot f)]
    (iso : PSL2 23 ≃* (f.SplittingField ≃ₐ[ℚ] f.SplittingField))
    {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ NumberField.discr (AdjoinRoot f))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    finiteInvAt ℚ v (sl2_23_brauerClass
      { L := f.SplittingField
        to_field := inferInstance
        to_algebra := inferInstance
        to_isGalois := IsGalois.of_separable_splitting_field hf_irr.out.separable
        iso := iso }) = 0 := by
  haveI : NumberField f.SplittingField := {}
  haveI : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field hf_irr.out.separable
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 f.SplittingField) v
  haveI : w.asIdeal.LiesOver v.asIdeal := by
    subst hw
    exact ⟨rfl⟩
  haveI : IsUnramified (v.adicCompletion ℚ) (w.adicCompletion f.SplittingField) :=
    isUnramified_splittingField_completion_of_not_dvd_discr_adjoinRoot hp hndvd v hpv w
  exact finiteInvAt_sl2_23_eq_zero_of_isUnramified iso v w

end Sl2F23Galois
