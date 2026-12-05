/-
The definitions of a Galois realization, adapted from Google DeepMind's Formal Conjectures,
`FormalConjectures/Wikipedia/InverseGalois.lean` at revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Apache 2.0), as in the inverse-galois-lean project.
`Challenge.lean` reproduces them verbatim.
-/
import Mathlib.FieldTheory.Galois.Basic

set_option autoImplicit false

namespace Sl2F23Galois

/-- A Galois extension of K together with an isomorphism from G to its Galois group. -/
structure GaloisRealization.{u, v} (K : Type u) (G : Type v) [Field K] [Group G] where
  L : Type u
  to_field : Field L
  to_algebra : Algebra K L
  to_isGalois : IsGalois K L
  iso : G ≃* (L ≃ₐ[K] L)

/-- There exists a Galois realization of G over K. -/
class IsRealizable (K G : Type*) [Field K] [Group G] where
  exists_realization : Nonempty (GaloisRealization K G)

end Sl2F23Galois
