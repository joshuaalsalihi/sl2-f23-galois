/-
TRUSTED CHALLENGE FILE -- SL₂(𝔽₂₃) is a Galois group over ℚ, without proof.

Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The definitions are taken verbatim from `Sl2F23Galois.lean`, which is adapted from Google
DeepMind's Formal Conjectures, `FormalConjectures/Wikipedia/InverseGalois.lean` at revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53 (modified: imports Mathlib directly; only the
definitions `GaloisRealization` and `IsRealizable` are kept). Pinned to Lean v4.37.0-rc1 and the
Mathlib commit of Tau Ceti tag `main-2026-12-03`.

This file imports only Mathlib. Comparator (github.com/leanprover/comparator) checks that the
declaration of the same name in `Solution.lean` proves EXACTLY this statement, over these same
definitions, using no axioms beyond `propext`, `Quot.sound`, `Classical.choice`.

The single `sorry` below is deliberate: there is no `Solution.lean` yet.
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic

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

/-- **SL₂(𝔽₂₃) over ℚ.** The group `SL(2, ℤ/23ℤ)` of `2 × 2` matrices of determinant `1` over
the field with `23` elements is the Galois group of a finite Galois extension of `ℚ`. -/
theorem sl2_f23_isRealizable :
    IsRealizable ℚ (Matrix.SpecialLinearGroup (Fin 2) (ZMod 23)) := by
  sorry

end Sl2F23Galois
