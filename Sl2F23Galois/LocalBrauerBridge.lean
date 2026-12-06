/-
# Local Brauer-invariant bridge and archimedean vanishing (`T2a`)

This module connects the global embedding-problem Brauer class
`sl2_23_brauerClass r : Br ℚ` (`Sl2F23Galois/EmbeddingReduction.lean`) to local lifting over an
arbitrary field extension `F / ℚ` (in particular completions `ℚ_v` and `ℝ`):

1. `brBaseChange_sl2_23_brauerClass_eq_zero_of_exists_local_lift`:
   If the local Galois homomorphism `π ∘ absoluteGaloisGroupMap τ : G_F →* PSL₂(𝔽₂₃)` lifts to an
   open-kernel homomorphism `β : G_F →* SL₂(𝔽₂₃)`, then `brBaseChange ℚ F (sl2_23_brauerClass r) = 0`.
2. `finiteInvAt_sl2_23_eq_zero_of_exists_local_lift`:
   Specialization to any finite place `v` of `ℚ`: existence of an open-kernel lift
   `G_{ℚ_v} →* SL₂(𝔽₂₃)` forces `finiteInvAt ℚ v (sl2_23_brauerClass r) = 0`.
3. `finiteInvAt_sl2_23_eq_zero_of_odd_local_image`:
   Combined with Schur–Zassenhaus (`exists_lift_SL2_of_odd_card`), if the local decomposition image
   in `PSL₂(𝔽₂₃)` has odd order, then `finiteInvAt ℚ v (sl2_23_brauerClass r) = 0`.
4. `infiniteInvAt_sl2_23_eq_zero_of_isTotallyReal` (**Target `T2a`**):
   If `r.L` is totally real, then every embedding of `r.L` into `ℂ` lands in `ℝ`, so the local
   Galois group `G_{ℚ_w}` acts trivially on `r.L`; the trivial lift `β = 1` therefore splits the
   local embedding problem, proving `infiniteInvAt ℚ w (sl2_23_brauerClass r) = 0` for all
   `w : InfinitePlace ℚ`.
-/
import Sl2F23Galois.EmbeddingReduction
import Sl2F23Galois.LocalLiftingTame
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open scoped NumberField IsMulCommutative

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ## 1. Master local bridge from local lifts `G_F →* SL₂(𝔽₂₃)` to `brBaseChange = 0` -/

/-- Auxiliary cohomology vanishing lemma: if a `2`-cocycle `z : Z2 G M` over a trivial `G`-module
`M` becomes a continuous `2`-coboundary after pulling back along `φ : H →ₜ* G`, then its image
under any chain of compatible coefficient maps `(id, e)`, `(id, incl)`, `(φ, f)` vanishes in
`H2 H Q`. -/
private theorem explicitMap2_chain_eq_zero_of_trivial_coboundary
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {H : Type*} [Group H] [TopologicalSpace H] [ContinuousMul H]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction G P] [ContinuousSMul G P]
    {Q : Type*} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [DistribMulAction H Q] [ContinuousSMul H Q]
    (htriv : ∀ (g : G) (m : M), g • m = m)
    (e : M ≃+ N) (he : Continuous e) (he' : Continuous e.symm)
    (hequiv : ∀ (g : G) (m : M), e (g • m) = g • e m)
    (incl : N →+[G] P) (hincl : Continuous incl)
    (φ : H →ₜ* G) (f : P →+ Q) (hf : Continuous f)
    (hfequiv : ∀ (h : H) (p : P), f (φ h • p) = h • f p)
    (z : Z2 G M)
    (hcob : ∃ c₀ : H → M, Continuous c₀ ∧
      ∀ g h : H, c₀ h - c₀ (g * h) + c₀ g = (z : G × G → M) (φ g, φ h)) :
    explicitMap2 G P H Q φ f hf hfequiv
      (explicitCoeff2 G N incl hincl
        (explicitCoeff2Equiv G M e he he' hequiv (z : H2 G M))) = 0 := by
  obtain ⟨c₀, hc₀_cont, hc₀_eq⟩ := hcob
  have h1 : explicitCoeff2Equiv G M e he he' hequiv (z : H2 G M) =
      (cocyclesMap2 G M G N (ContinuousMonoidHom.id G) e.toAddMonoidHom he hequiv z : H2 G N) :=
    explicitMap2_mk G M G N (ContinuousMonoidHom.id G) e.toAddMonoidHom he hequiv z
  have h2 : explicitCoeff2 G N incl hincl
      (cocyclesMap2 G M G N (ContinuousMonoidHom.id G) e.toAddMonoidHom he hequiv z : H2 G N) =
      (cocyclesMap2 G N G P (ContinuousMonoidHom.id G) incl.toAddMonoidHom hincl
        (fun g n => incl.map_smul g n)
        (cocyclesMap2 G M G N (ContinuousMonoidHom.id G) e.toAddMonoidHom he hequiv z) : H2 G P) :=
    explicitCoeff2_mk G N incl hincl _
  rw [h1, h2, explicitMap2_mk, H2pi_eq_zero_iff, mem_B2_iff']
  refine ⟨fun h => f (incl (e (c₀ h))), hf.comp (hincl.comp (he.comp hc₀_cont)), fun g h => ?_⟩
  have hsmul : g • f (incl (e (c₀ h))) = f (incl (e (c₀ h))) := by
    rw [← hfequiv g (incl (e (c₀ h))), ← map_smul incl (φ g) (e (c₀ h)),
      ← hequiv (φ g) (c₀ h), htriv (φ g) (c₀ h)]
  rw [hsmul, ← map_sub f, ← map_add f, ← map_sub incl, ← map_add incl,
    ← map_sub e, ← map_add e, hc₀_eq g h]
  rfl

/-- **Master Local Brauer Bridge.**
For any `PSL₂(𝔽₂₃)`-realization `r`, any field extension `F / ℚ`, any embedding of separable
closures `τ : ℚˢ →ₐ[ℚ] Fˢ`, and any open-kernel homomorphism `β : G_F →* SL₂(𝔽₂₃)` lifting
`(sl2_23_embeddingProblem r).π ∘ absoluteGaloisGroupMap τ`, the base change
`brBaseChange ℚ F (sl2_23_brauerClass r)` vanishes in `Br F`. -/
theorem brBaseChange_sl2_23_brauerClass_eq_zero_of_exists_local_lift
    (r : GaloisRealization ℚ (PSL2 23))
    (F : Type) [Field F] [Algebra ℚ F]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F)
    (β : AbsoluteGaloisGroup F →* SL2 23)
    (hopen : IsOpen (β.ker : Set (AbsoluteGaloisGroup F)))
    (hcomp : projSL2_23.comp β =
      (sl2_23_embeddingProblem r).π.comp (absoluteGaloisGroupMap τ).toMonoidHom) :
    brBaseChange ℚ F (sl2_23_brauerClass r) = 0 := by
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
  let σ : X.toGroupExtension.Section := X.continuousSection
  have hσ_cont : Continuous ⇑σ := X.continuous_continuousSection
  have hσ_one : σ 1 = 1 := X.continuousSection_one
  let α : FactorSet (AbsoluteGaloisGroup ℚ) P.α.ker :=
    GroupExtension.factorSet σ hσ_one X.inducesAction
  have hα_cont : Continuous ⇑α :=
    GroupExtension.continuous_factorSet
      (X.continuous_inl.isClosedEmbedding X.toGroupExtension.inl_injective).isEmbedding
      hσ_cont hσ_one X.inducesAction
  have hc₁ : X.contCohomologyClass = (α.toZ2 hα_cont : H2 (AbsoluteGaloisGroup ℚ) (Additive P.α.ker)) := by
    rw [ProfiniteGroupExtension.contCohomologyClass_def,
      X.toGroupExtension.contCohomologyClass_eq X.continuous_inl X.continuous_rightHom
        X.inducesAction hσ_cont hσ_one,
      FactorSet.contCohomologyClass_def]
    rfl
  -- Triviality of the Galois action on `Additive P.α.ker` (kernel is central in `SL₂(𝔽₂₃)`).
  have hker_center : ∀ k : P.α.ker, (k : SL2 23) ∈ Subgroup.center (SL2 23) := by
    intro k
    have hk : (k : SL2 23) ∈ projSL2_23.ker := k.2
    rw [projSL2_23, QuotientGroup.ker_mk'] at hk
    exact hk
  have htriv : ∀ (g : AbsoluteGaloisGroup ℚ) (m : Additive P.α.ker), g • m = m := by
    intro g m
    apply Additive.toMul.injective
    obtain ⟨e, he⟩ := P.α_surjective (P.π g)
    let k : P.α.ker := Additive.toMul m
    apply Subtype.ext
    change ((g • k : P.α.ker) : SL2 23) = (k : SL2 23)
    rw [P.kernelAction_smul hcomm g k, ← he, P.coe_kernelConj hcomm e k]
    have hcomm_em : (e : SL2 23) * (k : SL2 23) = (k : SL2 23) * (e : SL2 23) :=
      Subgroup.mem_center_iff.mp (hker_center k) e
    rw [hcomm_em, mul_assoc, mul_inv_cancel, mul_one]
  -- Construct the continuous 1-cochain `c₀ : G_F → Additive P.α.ker` trivializing the pulled-back factor set.
  let φ : AbsoluteGaloisGroup F →ₜ* AbsoluteGaloisGroup ℚ := absoluteGaloisGroupMap τ
  let eSec : AbsoluteGaloisGroup F → SL2 23 := fun g => (σ (φ g)).val.2
  have heSec_cont : Continuous eSec :=
    P.continuous_pullbackSnd.comp (hσ_cont.comp φ.continuous)
  have hβ_cont : Continuous β := β.continuous_of_isOpen_ker hopen
  have heSec_proj : ∀ g : AbsoluteGaloisGroup F, projSL2_23 (eSec g) = projSL2_23 (β g) := by
    intro g
    have hmem : (σ (φ g)).val ∈ P.pullback := (σ (φ g)).property
    have hfst : (σ (φ g)).val.1 = φ g := σ.rightHom_section (φ g)
    have h1 : P.π (φ g) = projSL2_23 (eSec g) := by
      have := (P.mem_pullback (σ (φ g)).val).mp hmem
      rwa [hfst] at this
    have h2 : projSL2_23 (β g) = P.π (φ g) := by
      simpa [MonoidHom.comp_apply, φ] using DFunLike.congr_fun hcomp g
    rw [← h1, h2]
  let x : AbsoluteGaloisGroup F → P.α.ker := fun g =>
    ⟨eSec g * (β g)⁻¹, by
      change projSL2_23 (eSec g * (β g)⁻¹) = 1
      rw [map_mul, map_inv, heSec_proj g, mul_inv_cancel]⟩
  have hx_cont : Continuous x :=
    (heSec_cont.mul hβ_cont.inv).subtype_mk _
  have hcob : ∃ c₀ : AbsoluteGaloisGroup F → Additive P.α.ker, Continuous c₀ ∧
      ∀ g h : AbsoluteGaloisGroup F,
        c₀ h - c₀ (g * h) + c₀ g = (α.toZ2 hα_cont : _ → Additive P.α.ker) (φ g, φ h) := by
    refine ⟨fun g => Additive.ofMul (x g), continuous_ofMul.comp hx_cont, fun g h => ?_⟩
    change Additive.ofMul (x h) - Additive.ofMul (x (g * h)) + Additive.ofMul (x g) =
      Additive.ofMul (α (φ g, φ h))
    rw [sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul, ← ofMul_mul]
    congr 1
    apply Subtype.ext
    -- Compute `(α (φ g, φ h) : SL2 23)` via `inl_factorSet`.
    have hα_val : (α (φ g, φ h) : SL2 23) = eSec g * eSec h * (eSec (g * h))⁻¹ := by
      have hinl := GroupExtension.inl_factorSet σ hσ_one X.inducesAction (φ g) (φ h)
      have h2 := congrArg P.pullbackSnd hinl
      have hφmul : φ g * φ h = φ (g * h) := (map_mul φ g h).symm
      rw [hφmul] at h2
      change P.pullbackSnd (P.pullbackGroupExtension.inl (α (φ g, φ h))) =
        P.pullbackSnd (σ (φ g) * σ (φ h) * (σ (φ (g * h)))⁻¹) at h2
      rw [map_mul, map_mul, map_inv] at h2
      simpa only [P.pullbackSnd_apply, P.pullbackGroupExtension_inl] using h2
    rw [hα_val]
    have heg : eSec g = (x g : SL2 23) * β g := by
      simp [x, mul_assoc]
    have heh : eSec h = (x h : SL2 23) * β h := by
      simp [x, mul_assoc]
    have hegh : eSec (g * h) = (x (g * h) : SL2 23) * (β g * β h) := by
      simp [x, map_mul, mul_assoc]
    have hxh_comm : ∀ w : SL2 23, w * (x h : SL2 23) = (x h : SL2 23) * w :=
      fun w => Subgroup.mem_center_iff.mp (hker_center (x h)) w
    have hxg_comm : ∀ w : SL2 23, w * (x g : SL2 23) = (x g : SL2 23) * w :=
      fun w => Subgroup.mem_center_iff.mp (hker_center (x g)) w
    have hxgh_comm : ∀ w : SL2 23, w * (x (g * h) : SL2 23)⁻¹ = (x (g * h) : SL2 23)⁻¹ * w := by
      intro w
      exact Subgroup.mem_center_iff.mp ((Subgroup.center (SL2 23)).inv_mem (hker_center (x (g * h)))) w
    rw [heg, heh, hegh, mul_inv_rev, mul_inv_rev]
    calc ((x h * (x (g * h))⁻¹ * x g : P.α.ker) : SL2 23)
        = (x h : SL2 23) * (x (g * h) : SL2 23)⁻¹ * (x g : SL2 23) := by rfl
      _ = (x g : SL2 23) * (x h : SL2 23) * (x (g * h) : SL2 23)⁻¹ := by
          rw [mul_assoc, hxg_comm ((x (g * h) : SL2 23)⁻¹), ← mul_assoc, hxg_comm (x h)]
      _ = (x g : SL2 23) * (x h : SL2 23) * (β g * (β h * (β h)⁻¹) * (β g)⁻¹) *
            (x (g * h) : SL2 23)⁻¹ := by
          simp
      _ = (x g : SL2 23) * ((x h : SL2 23) * β g) * β h * ((β h)⁻¹ * (β g)⁻¹ *
            (x (g * h) : SL2 23)⁻¹) := by
          group
      _ = (x g : SL2 23) * (β g * (x h : SL2 23)) * β h * ((β h)⁻¹ * (β g)⁻¹ *
            (x (g * h) : SL2 23)⁻¹) := by
          rw [hxh_comm (β g)]
      _ = (x g : SL2 23) * β g * ((x h : SL2 23) * β h) *
            ((β h)⁻¹ * (β g)⁻¹ * (x (g * h) : SL2 23)⁻¹) := by
          group
  -- Now unfold `sl2_23_brauerClass`, apply `brBaseChange_apply`, and conclude by our chain lemma.
  rw [brBaseChange_apply ℚ F τ]
  unfold sl2_23_brauerClass
  dsimp only
  rw [AddEquiv.symm_apply_apply]
  change unitsRepH2Equiv F
    (explicitMap2 (AbsoluteGaloisGroup ℚ) (UnitsCoeff ℚ)
      (AbsoluteGaloisGroup F) (UnitsCoeff F) φ
      (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
      (explicitCoeff2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) _ _
        (explicitCoeff2Equiv (AbsoluteGaloisGroup ℚ) (Additive P.α.ker) _ _ _ _
          X.contCohomologyClass))) = 0
  rw [hc₁, explicitMap2_chain_eq_zero_of_trivial_coboundary htriv _ _ _ _ _ _ φ _ _ _
    (α.toZ2 hα_cont) hcob, map_zero]

/-! ## 2. Specializations to finite places and odd-order decomposition groups -/

private theorem brBaseChange_algebra_congr {F : Type} [Field F]
    (inst1 inst2 : Algebra ℚ F) (x : Br ℚ) :
    @brBaseChange ℚ _ F _ inst1 x = @brBaseChange ℚ _ F _ inst2 x := by
  have h : inst1 = inst2 := Subsingleton.elim _ _
  subst h
  rfl

/-- At any finite place `v` of `ℚ`, if the local Galois homomorphism `G_{ℚ_v} →* PSL₂(𝔽₂₃)`
lifts to an open-kernel homomorphism `β : G_{ℚ_v} →* SL₂(𝔽₂₃)`, then the local Brauer invariant
`finiteInvAt ℚ v (sl2_23_brauerClass r)` vanishes. -/
theorem finiteInvAt_sl2_23_eq_zero_of_exists_local_lift
    (r : GaloisRealization ℚ (PSL2 23))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (β : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* SL2 23)
    (hopen : IsOpen (β.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))))
    (hcomp : projSL2_23.comp β =
      (sl2_23_embeddingProblem r).π.comp (absoluteGaloisGroupMap τ).toMonoidHom) :
    finiteInvAt ℚ v (sl2_23_brauerClass r) = 0 := by
  rw [finiteInvAt_eq_zero_iff,
    brBaseChange_algebra_congr _ DivisionRing.toRatAlgebra (sl2_23_brauerClass r)]
  exact brBaseChange_sl2_23_brauerClass_eq_zero_of_exists_local_lift r (v.adicCompletion ℚ)
    τ β hopen hcomp

/-- **Odd-order decomposition group corollary (`T2c-1` bridge).**
At any finite place `v` of `ℚ`, if the image of the local Galois group `G_{ℚ_v}` in `PSL₂(𝔽₂₃)`
has odd cardinality, then Schur–Zassenhaus lifts it to `SL₂(𝔽₂₃)` and the local Brauer invariant
`finiteInvAt ℚ v (sl2_23_brauerClass r)` vanishes. -/
theorem finiteInvAt_sl2_23_eq_zero_of_odd_local_image
    (r : GaloisRealization ℚ (PSL2 23))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (hodd : Odd (Nat.card
      ((sl2_23_embeddingProblem r).π.comp (absoluteGaloisGroupMap τ).toMonoidHom).range)) :
    finiteInvAt ℚ v (sl2_23_brauerClass r) = 0 := by
  let φLoc : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* PSL2 23 :=
    (sl2_23_embeddingProblem r).π.comp (absoluteGaloisGroupMap τ).toMonoidHom
  obtain ⟨ψ, hψ⟩ := exists_lift_SL2_of_odd_card (p := 23) (by decide) hodd φLoc.range.subtype
  let β : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* SL2 23 := ψ.comp φLoc.rangeRestrict
  have hcomp : projSL2_23.comp β = φLoc := by
    ext g
    have hg := DFunLike.congr_fun hψ (φLoc.rangeRestrict g)
    simpa [β, projSL2_23] using hg
  have hopen_φ : IsOpen (φLoc.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))) := by
    have hpre : (φLoc.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))) =
        (absoluteGaloisGroupMap τ) ⁻¹'
          ((sl2_23_embeddingProblem r).π.ker : Set (AbsoluteGaloisGroup ℚ)) := by
      ext g
      simp [φLoc]
    rw [hpre]
    exact (sl2_23_embeddingProblem r).isOpen_ker_π.preimage (absoluteGaloisGroupMap τ).continuous
  have hle : φLoc.ker ≤ β.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    change ψ (φLoc.rangeRestrict g) = 1
    have hrg : φLoc.rangeRestrict g = 1 := Subtype.ext hg
    rw [hrg, map_one]
  have hopen_β : IsOpen (β.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))) :=
    Subgroup.isOpen_mono hle hopen_φ
  exact finiteInvAt_sl2_23_eq_zero_of_exists_local_lift r v τ β hopen_β hcomp

/-! ## 3. Archimedean vanishing for totally real `PSL₂(𝔽₂₃)`-realizations (`T2a`) -/

/-- **Target `T2a`: Archimedean local Brauer-invariant vanishing for totally real realizations.**
For any `PSL₂(𝔽₂₃)`-realization `r` over `ℚ` whose field `r.L` is totally real, the local Brauer
invariant `infiniteInvAt ℚ w (sl2_23_brauerClass r)` vanishes at every infinite place `w` of `ℚ`. -/
theorem infiniteInvAt_sl2_23_eq_zero_of_isTotallyReal
    (r : GaloisRealization ℚ (PSL2 23))
    (hreal : letI := r.to_field; NumberField.IsTotallyReal r.L) :
    ∀ w : InfinitePlace ℚ, infiniteInvAt ℚ w (sl2_23_brauerClass r) = 0 := by
  intro w
  rcases w.isReal_or_isComplex with hw | hw
  · rw [infiniteInvAt_eq_zero_iff]
    let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure w.Completion := IsSepClosed.lift
    have hbr : @brBaseChange ℚ _ w.Completion _ DivisionRing.toRatAlgebra (sl2_23_brauerClass r) = 0 := by
      refine brBaseChange_sl2_23_brauerClass_eq_zero_of_exists_local_lift r w.Completion τ 1
        (by simp) ?_
      ext g
      simp only [MonoidHom.comp_apply, MonoidHom.one_apply, map_one]
      -- Show `(sl2_23_embeddingProblem r).π (absoluteGaloisGroupMap τ g) = 1`.
      symm
      letI : Field r.L := r.to_field
      letI : Algebra ℚ r.L := r.to_algebra
      letI : IsGalois ℚ r.L := r.to_isGalois
      haveI : NumberField.IsTotallyReal r.L := hreal
      let σ : r.L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
      change r.iso.symm (σ.restrictNormalHom (absoluteGaloisGroupMap τ g)) = 1
      rw [MulEquiv.map_eq_one_iff, σ.restrictNormalHom_eq_iff]
      intro x
      -- Identify `w.Completion ≃+* ℝ` and embed `SeparableClosure w.Completion` into `ℂ`.
      let eR : w.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      letI : Algebra w.Completion ℂ := (Complex.ofRealHom.comp eR.toRingHom).toAlgebra
      let ψ : SeparableClosure w.Completion →ₐ[w.Completion] ℂ := IsAlgClosed.lift
      let φ : r.L →+* ℂ := ψ.toRingHom.comp (τ.toRingHom.comp σ.toRingHom)
      have hφ_real : ComplexEmbedding.IsReal φ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
      have hconj : star (φ x) = φ x := by
        have h := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hφ_real) x
        simpa [ComplexEmbedding.conjugate] using h
      have him : (φ x).im = 0 := by
        have h := congrArg Complex.im hconj
        simp at h
        linarith
      have hφx_eq : φ x = ((φ x).re : ℂ) := by
        apply Complex.ext
        · simp
        · simp [him]
      let a : w.Completion := eR.symm (φ x).re
      have hψ_eq : ψ (τ (σ x)) = ψ (algebraMap w.Completion (SeparableClosure w.Completion) a) := by
        rw [ψ.commutes a]
        change φ x = (eR (eR.symm (φ x).re) : ℂ)
        rw [eR.apply_symm_apply]
        exact hφx_eq
      have hτ_eq : τ (σ x) = algebraMap w.Completion (SeparableClosure w.Completion) a :=
        ψ.injective hψ_eq
      change (absoluteGaloisGroupMap τ g) (σ x) = σ x
      exact τ.injective <| (absoluteGaloisGroupMap_commutes τ g (σ x)).trans <|
        (congrArg g hτ_eq).trans <| (g.commutes a).trans hτ_eq.symm
    rw [brBaseChange_algebra_congr _ DivisionRing.toRatAlgebra (sl2_23_brauerClass r)]
    exact hbr
  · exact infiniteInvAt_eq_zero_of_isComplex ℚ w hw _

end Sl2F23Galois
