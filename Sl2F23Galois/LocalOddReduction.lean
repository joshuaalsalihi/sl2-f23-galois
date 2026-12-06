/-
# Odd-degree local reduction for the `SL₂(𝔽₂₃)` Brauer class

Every subgroup of `SL₂(𝔽₂₃)` of even order contains the unique involution `-1`, so a local Galois
image in `PSL₂(𝔽₂₃)` of even order never lifts by group theory alone (the Hensel + odd-stabilizer
argument of `Psl23Local23_47.lean` only covers odd local images). The standard first reduction for
the even cases (`q = 7, 13, 61, 113`) is to pass to an odd-degree extension `E / ℚ_v`, for example
the fixed field of a `2`-Sylow subgroup of the local image. This module proves that such a passage
loses nothing:

1. `two_nsmul_sl2_23_brauerClass`: `2 • sl2_23_brauerClass r = 0` (the class comes from
   `H²(G_ℚ, μ₂)`).
2. `finiteInvAt_eq_zero_of_brBaseChange_odd`: for a `2`-torsion class `x ∈ Br ℚ`, if `x` dies in
   `Br E` for some finite extension `E / ℚ_v` of odd degree, then `finiteInvAt ℚ v x = 0`
   (because `inv_E ∘ res = [E : ℚ_v] · inv_{ℚ_v}`, Tau Ceti `invMap_brRes`).
3. `finiteInvAt_sl2_23_eq_zero_of_odd_degree_local_lift`: combined with the master local bridge
   (`LocalBrauerBridge.lean`), if `G_E → G_ℚ → PSL₂(𝔽₂₃)` lifts to an open-kernel homomorphism
   `G_E →* SL₂(𝔽₂₃)` for some finite extension `E / ℚ_v` of odd degree, then
   `finiteInvAt ℚ v (sl2_23_brauerClass r) = 0`.
-/
import Sl2F23Galois.LocalBrauerBridge
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open scoped NumberField

/-- The embedding-problem Brauer class of a `PSL₂(𝔽₂₃)`-realization is `2`-torsion: it is the
image of a class in `H²(G_ℚ, μ₂)`. -/
theorem two_nsmul_sl2_23_brauerClass (r : GaloisRealization ℚ (PSL2 23)) :
    2 • sl2_23_brauerClass r = 0 := by
  unfold sl2_23_brauerClass
  dsimp only
  rw [← map_nsmul, ← map_nsmul]
  rw [nsmul_H2_eq_zero (n := 2) (fun m => ?_), map_zero, map_zero]
  apply Additive.toMul.injective
  apply Subtype.ext
  simp

/-- An element of an additive group killed by `2` and by an odd number is `0`. -/
theorem eq_zero_of_two_nsmul_of_odd_nsmul {A : Type*} [AddCommGroup A] {a : A} {n : ℕ}
    (hn : Odd n) (h2 : 2 • a = 0) (hna : n • a = 0) : a = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [add_nsmul, one_nsmul, mul_comm, mul_nsmul, smul_comm 2 k a, h2, smul_zero, zero_add] at hna
  exact hna

/-- Base change along two `ℚ`-algebra structures on the same field agrees (they are equal). -/
private theorem brBaseChange_ratAlgebra_congr {F : Type} [Field F]
    (inst1 inst2 : Algebra ℚ F) (x : Br ℚ) :
    @brBaseChange ℚ _ F _ inst1 x = @brBaseChange ℚ _ F _ inst2 x := by
  have h : inst1 = inst2 := Subsingleton.elim _ _
  subst h
  rfl

/-- **Odd-degree local reduction.** Let `x ∈ Br ℚ` be `2`-torsion and `v` a finite place of `ℚ`.
If the localization of `x` at `v` dies in `Br E` for some finite extension `E / ℚ_v` of odd
degree, then the local invariant `finiteInvAt ℚ v x` vanishes. -/
theorem finiteInvAt_eq_zero_of_brBaseChange_odd
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : Br ℚ) (hx : 2 • x = 0)
    (E : Type) [Field E] [Algebra (v.adicCompletion ℚ) E]
    [FiniteDimensional (v.adicCompletion ℚ) E]
    (hodd : Odd (Module.finrank (v.adicCompletion ℚ) E))
    (hE : brBaseChange (v.adicCompletion ℚ) E (brBaseChange ℚ (v.adicCompletion ℚ) x) = 0) :
    finiteInvAt ℚ v x = 0 := by
  let K := v.adicCompletion ℚ
  let _ := algebraicExtensionValuativeRel K E
  let _ := algebraicExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := algebraicExtension_valuativeExtension K E
  let σ : E →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [finiteInvAt_apply]
  refine eq_zero_of_two_nsmul_of_odd_nsmul hodd ?_ ?_
  · rw [← map_nsmul, ← map_nsmul, hx, map_zero, map_zero]
  · have h := congrArg (invMap E) hE
    rw [map_zero, brBaseChange_ratAlgebra_congr _
      (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) x] at h
    rw [← invMap_brRes K E σ, ← brBaseChange_eq_brRes K E σ]
    exact h

/-- **Odd-degree local lifting criterion.** Let `v` be a finite place of `ℚ` and `E / ℚ_v` a finite
extension of odd degree. If the local Galois homomorphism `G_E → G_ℚ → PSL₂(𝔽₂₃)` (along any
embedding of separable closures `τ`) lifts to an open-kernel homomorphism `β : G_E →* SL₂(𝔽₂₃)`,
then `finiteInvAt ℚ v (sl2_23_brauerClass r) = 0`. -/
theorem finiteInvAt_sl2_23_eq_zero_of_odd_degree_local_lift
    (r : GaloisRealization ℚ (PSL2 23))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (E : Type) [Field E] [Algebra (v.adicCompletion ℚ) E]
    [FiniteDimensional (v.adicCompletion ℚ) E] [Algebra ℚ E]
    [IsScalarTower ℚ (v.adicCompletion ℚ) E]
    (hodd : Odd (Module.finrank (v.adicCompletion ℚ) E))
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure E)
    (β : AbsoluteGaloisGroup E →* SL2 23)
    (hopen : IsOpen (β.ker : Set (AbsoluteGaloisGroup E)))
    (hcomp : projSL2_23.comp β =
      (sl2_23_embeddingProblem r).π.comp (absoluteGaloisGroupMap τ).toMonoidHom) :
    finiteInvAt ℚ v (sl2_23_brauerClass r) = 0 := by
  refine finiteInvAt_eq_zero_of_brBaseChange_odd v _ (two_nsmul_sl2_23_brauerClass r) E hodd ?_
  rw [brBaseChange_brBaseChange]
  exact brBaseChange_sl2_23_brauerClass_eq_zero_of_exists_local_lift r E τ β hopen hcomp

end Sl2F23Galois
