/-
Quotient closure and isomorphism transport for Galois realizability, ported from
`inverse-galois-lean` (`InverseGalois/QuotientClosure.lean`, Apache 2.0).
-/
import Sl2F23Galois.Basic

set_option autoImplicit false

namespace Sl2F23Galois

universe u v w

/-- Transport a Galois realization of `G` over `K` along a group isomorphism `G ≃* H`. -/
def GaloisRealization.ofMulEquiv {K : Type u} {G : Type v} {H : Type w}
    [Field K] [Group G] [Group H]
    (r : GaloisRealization K G) (e : G ≃* H) : GaloisRealization K H where
  L := r.L
  to_field := r.to_field
  to_algebra := r.to_algebra
  to_isGalois := r.to_isGalois
  iso := e.symm.trans r.iso

/-- Given a Galois realization of a finite group `G` over `K` and a normal subgroup `N` of `G`,
the fixed field of the image of `N` in `Gal(r.L / K)` realizes the quotient `G ⧸ N`. -/
noncomputable def GaloisRealization.quotient {K : Type u} {G : Type v}
    [Field K] [Group G] [Finite G]
    (r : GaloisRealization K G) (N : Subgroup G) [hN : N.Normal] :
    GaloisRealization K (G ⧸ N) :=
  letI : Field r.L := r.to_field
  letI : Algebra K r.L := r.to_algebra
  letI : IsGalois K r.L := r.to_isGalois
  letI : FiniteDimensional K r.L := finiteDimensional_of_realization r.iso
  let N' : Subgroup (r.L ≃ₐ[K] r.L) := N.map r.iso.toMonoidHom
  letI : N'.Normal := hN.map r.iso.toMonoidHom r.iso.surjective
  { L := IntermediateField.fixedField N'
    to_field := inferInstance
    to_algebra := inferInstance
    to_isGalois := inferInstance
    iso := (QuotientGroup.congr N N' r.iso rfl).trans (IsGalois.normalAutEquivQuotient N') }

/-- Given a Galois realization of a finite group `G` over `K` and a surjective group homomorphism
`f : G →* H`, construct a Galois realization of `H` over `K`. -/
noncomputable def GaloisRealization.ofSurjective {K : Type u} {G : Type v} {H : Type w}
    [Field K] [Group G] [Group H] [Finite G]
    (r : GaloisRealization K G) (f : G →* H) (hf : Function.Surjective f) :
    GaloisRealization K H :=
  (r.quotient f.ker).ofMulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)

/-- Realizability over `K` transfers across a group isomorphism `G ≃* H`. -/
theorem isRealizable_of_mulEquiv {K : Type u} {G : Type v} {H : Type w}
    [Field K] [Group G] [Group H]
    (e : G ≃* H) (hG : IsRealizable K G) : IsRealizable K H :=
  ⟨hG.exists_realization.map fun r => r.ofMulEquiv e⟩

/-- Isomorphic groups have the same realizability over `K`. -/
theorem isRealizable_congr {K : Type u} {G : Type v} {H : Type w}
    [Field K] [Group G] [Group H]
    (e : G ≃* H) : IsRealizable K G ↔ IsRealizable K H :=
  ⟨isRealizable_of_mulEquiv e, isRealizable_of_mulEquiv e.symm⟩

/-- If a finite group `G` is realizable over `K`, then so is its quotient `G ⧸ N` by any normal
subgroup `N`. -/
theorem isRealizable_quotient {K : Type u} {G : Type v}
    [Field K] [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hG : IsRealizable K G) : IsRealizable K (G ⧸ N) :=
  ⟨hG.exists_realization.map fun r => r.quotient N⟩

/-- If a finite group `G` is realizable over `K` and `f : G →* H` is a surjective group
homomorphism, then `H` is realizable over `K`. -/
theorem isRealizable_of_surjective {K : Type u} {G : Type v} {H : Type w}
    [Field K] [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) (hG : IsRealizable K G) : IsRealizable K H :=
  ⟨hG.exists_realization.map fun r => r.ofSurjective f hf⟩

end Sl2F23Galois
