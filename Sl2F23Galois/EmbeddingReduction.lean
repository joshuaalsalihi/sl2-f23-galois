/-
# Machine-checked reduction of `IsRealizable ℚ (SL₂(𝔽₂₃))` to local Brauer invariants

This module establishes the complete global-to-local reduction (zero `sorry`, standard axioms
only) from a finite Galois realization `r : GaloisRealization ℚ (PSL₂(𝔽₂₃))` to
`IsRealizable ℚ (SL₂(𝔽₂₃))`:

1. `isRealizable_of_open_surjection`: any surjective homomorphism `β : G_ℚ →* G` onto a finite
   group `G` with open kernel cuts out a finite Galois subextension of `ℚˢ/ℚ` realizing `G`.
2. `GaloisRealization.toAbsoluteGaloisSurjection`: conversely, any finite `GaloisRealization ℚ G`
   induces an open-kernel surjection `G_ℚ ↠ G`.
3. `sl2_23_embeddingProblem`: given `r : GaloisRealization ℚ (PSL₂(𝔽₂₃))`, forms the central
   embedding problem `1 → {±1} → SL₂(𝔽₂₃) → PSL₂(𝔽₂₃) → 1` over `G_ℚ`.
4. `sl2_23_brauerClass`: maps the cohomological obstruction in `H²(G_ℚ, {±1})` injectively into
   the global Brauer group `Br(ℚ)` via the Kummer injection `H²(G_ℚ, μ₂) ↪ Br(ℚ)`.
5. `sl2_f23_isRealizable_of_local_vanishing`: **the master reduction theorem.** If the Brauer
   class `sl2_23_brauerClass r` has vanishing local invariant at `∞` and at every odd prime
   (every finite place `v` with `2 ∉ v.asIdeal`), then reciprocity forces the invariant at `2` to
   vanish, Albert–Brauer–Hasse–Noether kills the global class, the embedding problem has a
   continuous solution, automatic properness (`SL2.surjective_of_proj_surjective`) forces it to be
   surjective, and `isRealizable_of_open_surjection` produces `IsRealizable ℚ (SL₂(𝔽₂₃))`.
-/
import Sl2F23Galois.Basic
import Sl2F23Galois.CentralLifting
import Sl2F23Galois.TauCetiInputs
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic

set_option autoImplicit false

namespace Sl2F23Galois

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open scoped NumberField IsMulCommutative

private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ## 1. Dictionary between `GaloisRealization ℚ G` and open-kernel surjections `G_ℚ ↠ G` -/

/-- Any surjective homomorphism `β : G_ℚ →* G` with open kernel onto a finite group `G`
realizes `G` as a Galois group over `ℚ`. -/
theorem isRealizable_of_open_surjection {G : Type} [Group G] [Finite G]
    (β : AbsoluteGaloisGroup ℚ →* G)
    (hopen : IsOpen (β.ker : Set (AbsoluteGaloisGroup ℚ)))
    (hsurj : Function.Surjective β) :
    IsRealizable ℚ G := by
  let U : OpenNormalSubgroup (AbsoluteGaloisGroup ℚ) :=
    { toSubgroup := β.ker
      isOpen' := hopen
      isNormal' := β.normal_ker }
  obtain ⟨E, hfin, hGal, hU⟩ := exists_galoisOpenNormalSubgroup_eq U
  have : FiniteDimensional ℚ E := hfin
  have : IsGalois ℚ E := hGal
  have hsub : (galoisSubgroup ℚ E E.val).toSubgroup = β.ker := by
    have h1 : (galoisOpenNormalSubgroup ℚ E E.val).toSubgroup = U.toSubgroup :=
      congrArg (fun V => V.toSubgroup) hU
    rw [galoisSubgroup_toSubgroup]
    simpa [galoisOpenNormalSubgroup_toSubgroup, U] using h1
  let e₁ : G ≃* (AbsoluteGaloisGroup ℚ ⧸ β.ker) :=
    (QuotientGroup.quotientKerEquivOfSurjective β hsurj).symm
  let e₂ : (AbsoluteGaloisGroup ℚ ⧸ β.ker) ≃*
      (AbsoluteGaloisGroup ℚ ⧸ (galoisSubgroup ℚ E E.val).toSubgroup) :=
    QuotientGroup.quotientMulEquivOfEq hsub.symm
  let e₃ : (AbsoluteGaloisGroup ℚ ⧸ (galoisSubgroup ℚ E E.val).toSubgroup) ≃* (E ≃ₐ[ℚ] E) :=
    (quotientGaloisSubgroupEquiv ℚ E E.val).toMulEquiv
  exact ⟨⟨{
    L := E
    to_field := inferInstance
    to_algebra := inferInstance
    to_isGalois := inferInstance
    iso := (e₁.trans e₂).trans e₃
  }⟩⟩

/-- Any finite `GaloisRealization ℚ G` determines an embedding into `ℚˢ` and hence a surjective
homomorphism `G_ℚ ↠ G` with open kernel. -/
noncomputable def GaloisRealization.toAbsoluteGaloisSurjection {G : Type} [Group G] [Finite G]
    (r : GaloisRealization ℚ G) :
    { π : AbsoluteGaloisGroup ℚ →* G //
      IsOpen (π.ker : Set (AbsoluteGaloisGroup ℚ)) ∧ Function.Surjective π } := by
  letI : Field r.L := r.to_field
  letI : Algebra ℚ r.L := r.to_algebra
  letI : IsGalois ℚ r.L := r.to_isGalois
  haveI : FiniteDimensional ℚ r.L := finiteDimensional_of_realization r.iso
  let σ : r.L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let π : AbsoluteGaloisGroup ℚ →* G := r.iso.symm.toMonoidHom.comp σ.restrictNormalHom
  refine ⟨π, ?_, ?_⟩
  · have hker : π.ker = (galoisSubgroup ℚ r.L σ).toSubgroup := by
      ext g
      change r.iso.symm (σ.restrictNormalHom g) = 1 ↔ g ∈ (galoisSubgroup ℚ r.L σ).toSubgroup
      rw [MulEquiv.map_eq_one_iff, σ.restrictNormalHom_eq_iff, galoisSubgroup_toSubgroup,
        IntermediateField.mem_fixingSubgroup_iff]
      exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h (σ x) ⟨x, rfl⟩⟩
    rw [hker]
    exact (galoisSubgroup ℚ r.L σ).isOpen
  · exact r.iso.symm.surjective.comp (AlgHom.restrictNormalHom_surjective σ)

/-! ## 2. The central embedding problem `SL₂(𝔽₂₃) → PSL₂(𝔽₂₃)` and its Brauer class -/

/-- Canonical quotient map `SL₂(𝔽₂₃) ↠ PSL₂(𝔽₂₃)`. -/
def projSL2_23 : SL2 23 →* PSL2 23 :=
  QuotientGroup.mk' (Subgroup.center (SL2 23))

theorem projSL2_23_surjective : Function.Surjective projSL2_23 :=
  QuotientGroup.mk'_surjective (Subgroup.center (SL2 23))

/-- The finite embedding problem over `G_ℚ` attached to a `PSL₂(𝔽₂₃)`-realization `r`. -/
noncomputable abbrev sl2_23_embeddingProblem (r : GaloisRealization ℚ (PSL2 23)) :
    FiniteEmbeddingProblem.{0, 0, 0} (AbsoluteGaloisGroup ℚ) where
  Q := PSL2 23
  E := SL2 23
  π := r.toAbsoluteGaloisSurjection.1
  isOpen_ker_π := r.toAbsoluteGaloisSurjection.2.1
  π_surjective := r.toAbsoluteGaloisSurjection.2.2
  α := projSL2_23
  α_surjective := projSL2_23_surjective

/-- The kernel of `projSL2_23` is central, hence commutative. -/
theorem sl2_23_ker_comm (r : GaloisRealization ℚ (PSL2 23)) :
    ∀ x ∈ (sl2_23_embeddingProblem r).α.ker,
    ∀ y ∈ (sl2_23_embeddingProblem r).α.ker, x * y = y * x := by
  intro x hx y _
  have hxc : x ∈ Subgroup.center (SL2 23) := by
    change x ∈ (QuotientGroup.mk' (Subgroup.center (SL2 23))).ker at hx
    rwa [QuotientGroup.ker_mk'] at hx
  exact (Subgroup.mem_center_iff.mp hxc y).symm

/-- Every element of `(sl2_23_embeddingProblem r).α.ker` is `1` or `-1`. -/
private theorem sl2_23_ker_eq_one_or_neg_one (r : GaloisRealization ℚ (PSL2 23))
    (x : (sl2_23_embeddingProblem r).α.ker) : (x : SL2 23) = 1 ∨ (x : SL2 23) = -1 := by
  have hxc : (x : SL2 23) ∈ Subgroup.center (SL2 23) := by
    have hx := x.2
    change (x : SL2 23) ∈ (QuotientGroup.mk' (Subgroup.center (SL2 23))).ker at hx
    rwa [QuotientGroup.ker_mk'] at hx
  exact (SL2.mem_center_iff (x : SL2 23)).mp hxc

/-- The conjugation action of `G_ℚ` on `ker(SL₂(𝔽₂₃) → PSL₂(𝔽₂₃))` is trivial because the
kernel is central. -/
private theorem sl2_23_kernelAction_trivial (r : GaloisRealization ℚ (PSL2 23))
    (g : AbsoluteGaloisGroup ℚ) (n : (sl2_23_embeddingProblem r).α.ker) :
    letI := (sl2_23_embeddingProblem r).kernelAction (sl2_23_ker_comm r)
    g • n = n := by
  let hcomm := sl2_23_ker_comm r
  let _ := (sl2_23_embeddingProblem r).kernelAction hcomm
  obtain ⟨e, he⟩ := (sl2_23_embeddingProblem r).α_surjective ((sl2_23_embeddingProblem r).π g)
  apply Subtype.ext
  rw [(sl2_23_embeddingProblem r).kernelAction_smul hcomm g n, ← he,
    (sl2_23_embeddingProblem r).coe_kernelConj hcomm e n]
  have hnc : (n : SL2 23) ∈ Subgroup.center (SL2 23) := by
    have hn := n.2
    change (n : SL2 23) ∈ (QuotientGroup.mk' (Subgroup.center (SL2 23))).ker at hn
    rwa [QuotientGroup.ker_mk'] at hn
  have hcomm_en : (e : SL2 23) * (n : SL2 23) = (n : SL2 23) * (e : SL2 23) :=
    Subgroup.mem_center_iff.mp hnc e
  change (e : SL2 23) * (n : SL2 23) * (e : SL2 23)⁻¹ = (n : SL2 23)
  rw [hcomm_en, mul_assoc, mul_inv_cancel, mul_one]

/-- Canonical additive isomorphism between the additive kernel `Additive (ker projSL2_23)` and
`KummerCoeff ℚ 2` (`μ₂`), sending `1 ↦ 0` and `-1 ↦ mu2NegOne`. -/
private noncomputable def sl2_23_kerEquivMu2 (r : GaloisRealization ℚ (PSL2 23)) :
    letI := (sl2_23_embeddingProblem r).isMulCommutative_ker (sl2_23_ker_comm r)
    Additive (sl2_23_embeddingProblem r).α.ker ≃+ KummerCoeff ℚ 2 := by
  classical
  let hcomm := sl2_23_ker_comm r
  letI := (sl2_23_embeddingProblem r).isMulCommutative_ker hcomm
  have hneg_mem : (-1 : SL2 23) ∈ (sl2_23_embeddingProblem r).α.ker := by
    change (-1 : SL2 23) ∈ projSL2_23.ker
    rw [projSL2_23, QuotientGroup.ker_mk', SL2.mem_center_iff]
    exact Or.inr rfl
  let negKer : (sl2_23_embeddingProblem r).α.ker := ⟨-1, hneg_mem⟩
  have hneg_ne : negKer ≠ 1 := by
    intro h
    exact SL2.neg_one_ne_one (p := 23) (by decide) (congrArg Subtype.val h)
  have hneg_mul : negKer * negKer = 1 := by
    apply Subtype.ext
    change (-1 : SL2 23) * (-1 : SL2 23) = 1
    simp
  have hof_ne : Additive.ofMul negKer ≠ 0 := by
    intro h
    exact hneg_ne (Additive.ofMul.injective h)
  have hof_add : Additive.ofMul negKer + Additive.ofMul negKer = 0 := by
    apply Additive.toMul.injective
    simpa using hneg_mul
  have hmu_add : (mu2NegOne : KummerCoeff ℚ 2) + mu2NegOne = 0 := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp [toMul_mu2NegOne]
  have hmu_ne : (mu2NegOne : KummerCoeff ℚ 2) ≠ 0 := mu2NegOne_ne_zero
  let toF : Additive (sl2_23_embeddingProblem r).α.ker → KummerCoeff ℚ 2 :=
    fun x => if x = 0 then 0 else mu2NegOne
  let invF : KummerCoeff ℚ 2 → Additive (sl2_23_embeddingProblem r).α.ker :=
    fun y => if y = 0 then 0 else Additive.ofMul negKer
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        rcases sl2_23_ker_eq_one_or_neg_one r (Additive.toMul x) with h1 | hneg
        · have hx : x = 0 := Additive.toMul.injective (Subtype.ext h1)
          rw [hx]; simp [toF, invF]
        · have hx : x = Additive.ofMul negKer := Additive.toMul.injective (Subtype.ext hneg)
          rw [hx]; simp [toF, invF, hof_ne, hmu_ne]
      right_inv := fun y => by
        rcases eq_zero_or_eq_mu2NegOne y with rfl | rfl
        · simp [toF, invF]
        · simp [toF, invF, hmu_ne, hof_ne]
      map_add' := fun x y => by
        rcases sl2_23_ker_eq_one_or_neg_one r (Additive.toMul x) with hx1 | hxneg <;>
        rcases sl2_23_ker_eq_one_or_neg_one r (Additive.toMul y) with hy1 | hyneg
        · have hx : x = 0 := Additive.toMul.injective (Subtype.ext hx1)
          have hy : y = 0 := Additive.toMul.injective (Subtype.ext hy1)
          rw [hx, hy]; simp [toF]
        · have hx : x = 0 := Additive.toMul.injective (Subtype.ext hx1)
          have hy : y = Additive.ofMul negKer := Additive.toMul.injective (Subtype.ext hyneg)
          rw [hx, hy]; simp [toF, hof_ne]
        · have hx : x = Additive.ofMul negKer := Additive.toMul.injective (Subtype.ext hxneg)
          have hy : y = 0 := Additive.toMul.injective (Subtype.ext hy1)
          rw [hx, hy]; simp [toF, hof_ne]
        · have hx : x = Additive.ofMul negKer := Additive.toMul.injective (Subtype.ext hxneg)
          have hy : y = Additive.ofMul negKer := Additive.toMul.injective (Subtype.ext hyneg)
          rw [hx, hy, hof_add]; simp [toF, hof_ne, hmu_add] }

/-- **The global Brauer class obstructing the `SL₂(𝔽₂₃)` embedding problem** for a given
`PSL₂(𝔽₂₃)`-realization `r : GaloisRealization ℚ (PSL2 23)`. -/
noncomputable def sl2_23_brauerClass (r : GaloisRealization ℚ (PSL2 23)) : Br ℚ :=
  let hcomm := sl2_23_ker_comm r
  letI : TopologicalSpace (SL2 23) := ⊥
  letI : DiscreteTopology (SL2 23) := ⟨rfl⟩
  letI : TopologicalSpace (PSL2 23) := ⊥
  letI : DiscreteTopology (PSL2 23) := ⟨rfl⟩
  letI := (sl2_23_embeddingProblem r).isMulCommutative_ker hcomm
  letI := (sl2_23_embeddingProblem r).kernelAction hcomm
  letI := (sl2_23_embeddingProblem r).continuousSMul_kernelAction hcomm
  let eCoeff := sl2_23_kerEquivMu2 r
  let hequiv : ∀ (g : AbsoluteGaloisGroup ℚ) (m : Additive (sl2_23_embeddingProblem r).α.ker),
      eCoeff (g • m) = g • eCoeff m := fun g m => by
    rw [mu2_smul_eq_self]
    congr 1
    exact Additive.toMul.injective (sl2_23_kernelAction_trivial r g (Additive.toMul m))
  let c₁ : H2 (AbsoluteGaloisGroup ℚ) (Additive (sl2_23_embeddingProblem r).α.ker) :=
    ((sl2_23_embeddingProblem r).pullbackExtension hcomm).contCohomologyClass
  let c₂ : H2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) :=
    explicitCoeff2Equiv (AbsoluteGaloisGroup ℚ) (Additive (sl2_23_embeddingProblem r).α.ker) eCoeff
      continuous_of_discreteTopology continuous_of_discreteTopology hequiv c₁
  let c₃ : H2 (AbsoluteGaloisGroup ℚ) (UnitsCoeff ℚ) :=
    explicitCoeff2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
      (kummerShortExact ℚ 2 (by norm_num : IsUnit (2 : ℚ))).inclDistribMulActionHom
      continuous_of_discreteTopology c₂
  unitsRepH2Equiv ℚ c₃

/-- The embedding problem for `r` has a continuous solution if and only if
`sl2_23_brauerClass r = 0`. -/
theorem sl2_23_brauerClass_eq_zero_iff_solvable (r : GaloisRealization ℚ (PSL2 23)) :
    sl2_23_brauerClass r = 0 ↔
      ∃ β : AbsoluteGaloisGroup ℚ →* SL2 23, (sl2_23_embeddingProblem r).IsSolution β := by
  let hcomm := sl2_23_ker_comm r
  let _ : TopologicalSpace (SL2 23) := ⊥
  let _ : DiscreteTopology (SL2 23) := ⟨rfl⟩
  let _ : TopologicalSpace (PSL2 23) := ⊥
  let _ : DiscreteTopology (PSL2 23) := ⟨rfl⟩
  let _ := (sl2_23_embeddingProblem r).isMulCommutative_ker hcomm
  let _ := (sl2_23_embeddingProblem r).kernelAction hcomm
  let _ := (sl2_23_embeddingProblem r).continuousSMul_kernelAction hcomm
  have h1 : sl2_23_brauerClass r = 0 ↔
      ((sl2_23_embeddingProblem r).pullbackExtension hcomm).contCohomologyClass = 0 := by
    unfold sl2_23_brauerClass
    dsimp only
    rw [map_eq_zero_iff (unitsRepH2Equiv ℚ) (unitsRepH2Equiv ℚ).injective,
      map_eq_zero_iff _ explicitH2_mu2_to_units_injective_rat,
      map_eq_zero_iff _ (explicitCoeff2Equiv _ _ _ _ _ _).injective]
  have h2 : ((sl2_23_embeddingProblem r).pullbackExtension hcomm).contCohomologyClass = 0 ↔
      (sl2_23_embeddingProblem r).obstruction hcomm = 0 := by
    rw [(sl2_23_embeddingProblem r).obstruction_def hcomm]
    exact (map_eq_zero_iff _ (explicitH2AddEquivContinuousCohomology _ _).injective).symm
  exact h1.trans (h2.trans ((sl2_23_embeddingProblem r).exists_isSolution_iff_obstruction_eq_zero hcomm).symm)

/-! ## 3. Master Reduction Theorem -/

/-- **Master Reduction Theorem for `SL₂(𝔽₂₃)` over `ℚ`.**
Given any `PSL₂(𝔽₂₃)`-realization `r` over `ℚ` whose embedding Brauer class
`sl2_23_brauerClass r ∈ Br(ℚ)` has vanishing local invariant at the real place `∞` and at every
odd finite place (`2 ∉ v.asIdeal`), the group `SL₂(𝔽₂₃)` is realizable as a Galois group over `ℚ`.

The prime `2` requires no hypothesis: Brauer reciprocity forces its local invariant to vanish,
Albert–Brauer–Hasse–Noether kills the global class, the embedding problem has a solution,
perfection of `SL₂(𝔽₂₃)` forces the solution to be surjective, and the fixed field of its open
kernel realizes `SL₂(𝔽₂₃)` over `ℚ`. -/
theorem sl2_f23_isRealizable_of_local_vanishing
    (r : GaloisRealization ℚ (PSL2 23))
    (h_inf : ∀ w : InfinitePlace ℚ, infiniteInvAt ℚ w (sl2_23_brauerClass r) = 0)
    (h_odd : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∉ v.asIdeal →
      finiteInvAt ℚ v (sl2_23_brauerClass r) = 0) :
    IsRealizable ℚ (SL2 23) := by
  have hbr : sl2_23_brauerClass r = 0 :=
    brauer_eq_zero_of_infinite_and_odd_vanish (sl2_23_brauerClass r) h_inf h_odd
  obtain ⟨β, hβ⟩ := (sl2_23_brauerClass_eq_zero_iff_solvable r).mp hbr
  have hproj_surj : Function.Surjective (projSL2_23.comp β) := by
    have hcomp : projSL2_23.comp β = (sl2_23_embeddingProblem r).π := hβ.comp_eq
    rw [hcomp]
    exact (sl2_23_embeddingProblem r).π_surjective
  have hβ_surj : Function.Surjective β :=
    SL2.surjective_of_proj_surjective (p := 23) (by decide) β hproj_surj
  exact isRealizable_of_open_surjection β hβ.isOpen_ker hβ_surj

end Sl2F23Galois
