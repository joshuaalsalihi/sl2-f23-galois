/-
Core Galois-realization utilities and polynomial root-action helpers, ported from
`inverse-galois-lean` (Apache 2.0) so `Sl2F23Galois.lean` remains verbatim identical to the
trusted `Challenge.lean` definitions.
-/
import Sl2F23Galois
import Mathlib.FieldTheory.PolynomialGaloisGroup

set_option autoImplicit false

namespace Sl2F23Galois

open Polynomial

/-- A realization of a finite group necessarily has finite degree. -/
theorem finiteDimensional_of_realization {K L G : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] [Group G] [Finite G] (e : G ≃* (L ≃ₐ[K] L)) :
    FiniteDimensional K L := by
  let : Finite (L ≃ₐ[K] L) := Finite.of_equiv G e.toEquiv
  exact IsGalois.finiteDimensional_of_finite K L

/-- The action of the Galois group of `p` on the roots of `p` in its splitting field.
This is the same permutation action as `Polynomial.Gal.galActionHom p p.SplittingField`,
defined so that the coercion of `σ • x` to the splitting field is definitionally `σ ↑x`. -/
noncomputable def rootAction {K : Type*} [Field K] (p : K[X]) :
    p.Gal →* Equiv.Perm (p.rootSet p.SplittingField) where
  toFun σ :=
    { toFun := fun x => ⟨σ x, rootSet_mapsTo σ.toAlgHom x.2⟩
      invFun := fun x => ⟨σ.symm x, rootSet_mapsTo σ.symm.toAlgHom x.2⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) }
  map_one' := by ext x; rfl
  map_mul' := by intro σ τ; ext x; rfl

/-- The Galois group of a polynomial acts faithfully on its roots. -/
theorem rootAction_injective {K : Type*} [Field K] (p : K[X]) :
    Function.Injective (rootAction p) := by
  intro σ τ h
  apply Polynomial.Gal.ext
  intro r hr
  exact congrArg
    (fun e : Equiv.Perm (p.rootSet p.SplittingField) => (e ⟨r, hr⟩ : p.SplittingField)) h

end Sl2F23Galois
