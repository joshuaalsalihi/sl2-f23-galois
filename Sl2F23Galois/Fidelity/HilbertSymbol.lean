/-
Fidelity check: Tau Ceti's Hilbert symbol against the human-written one of HassePrinciple.

`hpHilbertSym` below is copied verbatim (renamed only) from HassePrinciple,
https://github.com/mariainesdff/HassePrinciple at commit
0f4b4633b5bd6d785108986a77e8c032c606ac4e, file `HassePrinciple/HilbertSymbol/Basic.lean`,
`hilbertSym` (Apache 2.0; authors: the Women in Numbers 7 Hasse–Minkowski project). It is the
textbook definition (Serre, *A Course in Arithmetic*, III.1): `1` if `z² - a x² - b y²` has a
nontrivial zero, `-1` otherwise (and `0` if `a` or `b` is `0`).

Tau Ceti's `TauCeti.hilbertSymbol a b` is `1` iff `b` is a norm `x² - a y²` from `K(√a)`.

The theorem below proves the two agree on all nonzero arguments over every field in which
`2 ≠ 0`.
-/
import TauCeti.NumberTheory.HilbertSymbol.Basic

set_option autoImplicit false

namespace Sl2F23Galois.Fidelity

/-- HassePrinciple's `hilbertSym`, verbatim. -/
noncomputable def hpHilbertSym {k : Type*} [Field k] (a b : k) : ℤ := by
  classical exact if a = 0 ∨ b = 0 then 0
    else if ∃ z x y : k, (z, x, y) ≠ (0, 0, 0) ∧ z ^ 2 - a * x ^ 2 - b * y ^ 2 = 0 then 1
    else -1

variable {K : Type*} [Field K]

/-- The ternary form `z² - a x² - b y²` has a nontrivial zero exactly when `b` is a norm
`x² - a y²`, for `a, b ≠ 0` and `2 ≠ 0`. -/
theorem exists_ternary_zero_iff_exists_norm (h2 : (2 : K) ≠ 0) {a b : K} (ha : a ≠ 0) :
    (∃ z x y : K, (z, x, y) ≠ (0, 0, 0) ∧ z ^ 2 - a * x ^ 2 - b * y ^ 2 = 0) ↔
      ∃ x y : K, b = x ^ 2 - a * y ^ 2 := by
  constructor
  · rintro ⟨z, x, y, hne, heq⟩
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by
        rintro rfl
        apply hne
        have : z ^ 2 = 0 := by linear_combination heq
        simp [pow_eq_zero_iff two_ne_zero |>.mp this]
      -- `a = c²` with `c = z / x`, and then `x² - c² y²` represents every element.
      set c := z / x with hc
      have hac : a = c ^ 2 := by
        rw [hc, div_pow]
        field_simp
        linear_combination -heq
      have hc0 : c ≠ 0 := by
        rintro h0
        exact ha (by rw [hac, h0]; ring)
      refine ⟨(b + 1) / 2, (b - 1) / (2 * c), ?_⟩
      rw [hac]
      field_simp
      ring
    · refine ⟨z / y, x / y, ?_⟩
      field_simp
      linear_combination -heq
  · rintro ⟨x, y, hb⟩
    refine ⟨x, y, 1, by simp, ?_⟩
    rw [hb]
    ring

/-- **Fidelity.** HassePrinciple's Hilbert symbol and Tau Ceti's agree on nonzero arguments over
any field in which `2 ≠ 0`. -/
theorem hpHilbertSym_eq_hilbertSymbol (h2 : (2 : K) ≠ 0) (a b : Kˣ) :
    hpHilbertSym (a : K) (b : K) = ((TauCeti.hilbertSymbol a b : ℤˣ) : ℤ) := by
  classical
  have hab : ¬ ((a : K) = 0 ∨ (b : K) = 0) := by simp
  unfold hpHilbertSym
  rw [ite_eq_right hab]
  by_cases hn : ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2
  · rw [ite_eq_left ((exists_ternary_zero_iff_exists_norm h2 a.ne_zero).2 hn),
      (TauCeti.hilbertSymbol_eq_one_iff a b).2 hn]
    rfl
  · rw [ite_eq_right (fun h ↦ hn ((exists_ternary_zero_iff_exists_norm h2 a.ne_zero).1 h)),
      TauCeti.hilbertSymbol_def, ite_eq_right hn]
    rfl

end Sl2F23Galois.Fidelity
