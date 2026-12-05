
import Sl2F23Galois.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.NumberTheory.LegendreSymbol.Basic


set_option linter.style.haveILetI false

open scoped LinearAlgebra.Projectivization

namespace Sl2F23Galois

/-- `SL₂(𝔽ₚ)`, the special linear group of `2 × 2` matrices over `ZMod p` with determinant `1`. -/
abbrev SL2 (p : ℕ) : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

/-- `PSL₂(𝔽ₚ) = SL₂(𝔽ₚ) / {±1}`, the projective special linear group over `ZMod p`. -/
abbrev PSL2 (p : ℕ) : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)

namespace SL2

variable {p : ℕ}

/-- Cayley–Hamilton for `2 × 2` matrices over a field: `A² - tr(A) • A + det(A) • 1 = 0`. -/
theorem cayleyHamilton_two {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_fin_two] <;> ring

/-- For an odd prime `p`, the element `2` is nonzero in `ZMod p`. -/
theorem two_ne_zero [Fact p.Prime] (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hp := (Fact.out : p.Prime)
  exact h2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hdiv).symm

/-- For a prime `p ≥ 5`, we have `2² ≠ 1` in `ZMod p`. -/
theorem two_sq_ne_one [Fact p.Prime] (h5 : 5 ≤ p) : (2 : ZMod p) ^ 2 ≠ 1 := by
  intro h
  have h4 : ((4 : ℕ) : ZMod p) = 1 := by
    rw [show ((4 : ℕ) : ZMod p) = (2 : ZMod p) ^ 2 from by norm_num]
    exact h
  have h3 : ((3 : ℕ) : ZMod p) = 0 := by
    have h31 : ((3 : ℕ) : ZMod p) = ((4 : ℕ) : ZMod p) - 1 := by norm_num
    rw [h31, h4, sub_self]
  have hdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
  have hp := (Fact.out : p.Prime)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h1 | h3
  · exact hp.ne_one h1
  · omega

/-- The center of `SL₂(𝔽ₚ)` is `{1, -1}` for every odd prime `p`. -/
theorem mem_center_iff [Fact p.Prime] (A : SL2 p) :
    A ∈ Subgroup.center (SL2 p) ↔ A = 1 ∨ A = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, hA⟩
    rw [Fintype.card_fin] at hr
    rcases sq_eq_one_iff.mp hr with rfl | rfl
    · refine Or.inl (Subtype.ext ?_)
      rw [← hA, map_one, Matrix.SpecialLinearGroup.coe_one]
    · refine Or.inr (Subtype.ext ?_)
      rw [← hA, map_neg, map_one, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_one]
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by rw [map_one, Matrix.SpecialLinearGroup.coe_one]⟩
    · exact ⟨-1, by simp, by
        rw [map_neg, map_one, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_one]⟩

/-- `-1 ≠ 1` in `SL₂(𝔽ₚ)` for odd primes `p`. -/
theorem neg_one_ne_one [Fact p.Prime] (h2 : p ≠ 2) : (-1 : SL2 p) ≠ 1 := by
  intro h
  have hmat : (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
    have := congrArg (fun B : SL2 p => (B : Matrix (Fin 2) (Fin 2) (ZMod p))) h
    simpa using this
  have h00 : (-1 : ZMod p) = 1 := by
    have := congrFun (congrFun hmat 0) 0
    simpa using this
  rcases (ZMod.neg_one_eq_one_iff.mp h00) with h1 | h2'
  · exact (Fact.out : p.Prime).ne_one h1
  · exact h2 h2'

/-- The center of `SL₂(𝔽ₚ)` has order `2` for odd primes `p`. -/
theorem card_center [Fact p.Prime] (h2 : p ≠ 2) :
    Nat.card (Subgroup.center (SL2 p)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨1, Subgroup.one_mem _⟩, ⟨-1, (mem_center_iff (-1)).mpr (Or.inr rfl)⟩, ?_, ?_⟩
  · intro h
    exact neg_one_ne_one h2 (Subtype.ext_iff.mp h).symm
  · ext A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases (mem_center_iff A.1).mp A.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- `-1` is the unique involution of `SL₂(𝔽ₚ)` for odd primes `p`. -/
theorem mul_self_eq_one_iff [Fact p.Prime] (h2 : p ≠ 2) {A : SL2 p} (hA : A * A = 1) :
    A = 1 ∨ A = -1 := by
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := ↑A with hM
  have hM2 : M * M = 1 := by
    have := congrArg (fun B : SL2 p => (B : Matrix (Fin 2) (Fin 2) (ZMod p))) hA
    simpa [hM] using this
  have hdet : M.det = 1 := A.property
  have hCH := cayleyHamilton_two M
  rw [pow_two, hM2, hdet, one_smul] at hCH
  have htrace : M.trace • M = (2 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    have htwo : (2 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 + 1 := by
      rw [show (2 : ZMod p) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [htwo]
    have h' : 1 + 1 - M.trace • M = 0 := by
      rw [← hCH]; abel
    exact (sub_eq_zero.mp h').symm
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero h2
  have h2M : (2 : ZMod p) • M = M.trace • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod p) => N * M) htrace
    rw [Matrix.smul_mul, hM2, Matrix.smul_mul, Matrix.one_mul] at h
    exact h.symm
  have hMs : M = ((2 : ZMod p)⁻¹ * M.trace) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    calc M = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • M) := by
          rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
      _ = (2 : ZMod p)⁻¹ • (M.trace • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
            rw [h2M]
      _ = ((2 : ZMod p)⁻¹ * M.trace) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
            rw [smul_smul]
  have hcenter : A ∈ Subgroup.center (SL2 p) := by
    rw [Subgroup.mem_center_iff]
    intro B
    apply Subtype.ext
    have hcoe : ((B * A : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p))
        = (B : Matrix (Fin 2) (Fin 2) (ZMod p)) * M := by
      simp [hM]
    have hcoe' : ((A * B : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p))
        = M * (B : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      simp [hM]
    rw [hcoe, hcoe', hMs]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  exact (mem_center_iff A).mp hcenter

/-- `SL₂(𝔽ₚ)` has cardinality `p(p² - 1)` for every prime `p`. -/
theorem card_SL2 [Fact p.Prime] : Nat.card (SL2 p) = p * (p ^ 2 - 1) := by
  have h := Matrix.card_SL_field (𝔽 := ZMod p) 2
  rw [h, ZMod.card p, Fin.prod_univ_two]
  norm_num
  have hp := (Fact.out : p.Prime)
  have hpm : p ^ 2 - p = p * (p - 1) := by
    rw [pow_two, Nat.mul_sub_left_distrib p p 1, mul_one]
  rw [hpm, ← mul_assoc, Nat.mul_div_cancel _ (by have := hp.two_le; omega : 0 < p - 1),
    mul_comm]

/-- `SL₂(𝔽ₚ)` is perfect for every prime `p ≥ 5`. -/
theorem commutator_eq_top [Fact p.Prime] (h5 : 5 ≤ p) : commutator (SL2 p) = ⊤ :=
  Matrix.SL2.commutator_eq_top (a := (2 : ZMod p)) (two_ne_zero (by omega)) (two_sq_ne_one h5)

/-- `SL₂(𝔽ₚ)` is perfect for every prime `p ≥ 5`. -/
theorem isPerfect [Fact p.Prime] (h5 : 5 ≤ p) : Group.IsPerfect (SL2 p) :=
  ⟨commutator_eq_top h5⟩

/-- `PSL₂(𝔽ₚ)` has cardinality `p(p² - 1)/2` for odd primes `p`. -/
theorem card_PSL2 [Fact p.Prime] (h2 : p ≠ 2) : Nat.card (PSL2 p) = p * (p ^ 2 - 1) / 2 := by
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL2 p))
  rw [card_SL2, card_center h2] at hcard
  exact Nat.eq_div_of_mul_eq_right (by norm_num) ((mul_comm 2 _).trans hcard.symm)

/-! ## The `ℙ¹(𝔽ₚ)` involution transposition-count parity lemma (bonus for target A3) -/

/-- The standard order-`4` element `!![0, -1; 1, 0]` of `SL₂(𝔽ₚ)`; its square is `-1`, so its
image in `PSL₂(𝔽ₚ)` is an involution. -/
def stdRot (p : ℕ) : SL2 p :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem stdRot_mul_self (p : ℕ) : stdRot p * stdRot p = -1 := by
  apply Subtype.ext
  change (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![0, -1; 1, 0]
    = -(1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.neg_apply, Matrix.one_fin_two]

/-- The involution `stdRot` acts on vectors by `(x, y) ↦ (-y, x)`. -/
theorem stdRot_smul_eq (p : ℕ) (v : Fin 2 → ZMod p) :
    stdRot p • v = ![-v 1, v 0] := by
  change (stdRot p).1 • v = ![-v 1, v 0]
  ext i
  fin_cases i <;>
    simp [Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdRot]

/-- A point of `ℙ¹(𝔽ₚ)` is fixed by the involution `stdRot` iff it is `⟦(t, 1)⟧` for a square
root `t` of `-1`. -/
theorem stdRot_fixed_iff [Fact p.Prime] (x : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    (stdRot p : PSL2 p) • x = x ↔
      ∃ t : ZMod p, t ^ 2 = -1 ∧ x = Projectivization.mk (ZMod p) ![t, 1] (by simp) := by
  constructor
  · intro hx
    induction x using Projectivization.ind with
    | _ v hv =>
      rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, Projectivization.smul_mk,
        Projectivization.mk_eq_mk_iff'] at hx
      obtain ⟨a, ha⟩ := hx
      have h0 : a * v 0 = -(v 1) := by
        have := congrFun ha 0
        rw [stdRot_smul_eq] at this
        simpa [Pi.smul_apply, smul_eq_mul] using this
      have h1 : a * v 1 = v 0 := by
        have := congrFun ha 1
        rw [stdRot_smul_eq] at this
        simpa [Pi.smul_apply, smul_eq_mul] using this
      have hv1 : v 1 ≠ 0 := by
        intro hv1'
        have hv0 : v 0 ≠ 0 := by
          intro hv0
          exact hv (funext fun i => by fin_cases i <;> assumption)
        rw [hv1', neg_zero] at h0
        have ha0 : a = 0 := (mul_eq_zero.mp h0).resolve_right hv0
        rw [ha0, zero_mul] at h1
        exact hv0 h1.symm
      refine ⟨v 0 / v 1, ?_, ?_⟩
      · have ha_eq : a = v 0 / v 1 := (eq_div_iff hv1).mpr h1
        rw [← ha_eq]
        have hzero : (a ^ 2 + 1) * v 1 = 0 := by
          calc (a ^ 2 + 1) * v 1 = a * (a * v 1) + v 1 := by ring
            _ = a * v 0 + v 1 := by rw [h1]
            _ = -v 1 + v 1 := by rw [h0]
            _ = 0 := by ring
        have : a ^ 2 + 1 = 0 := (mul_eq_zero.mp hzero).resolve_right hv1
        linear_combination this
      · refine (Projectivization.mk_eq_mk_iff' (ZMod p) v ![v 0 / v 1, 1] hv (by simp)).mpr ⟨v 1, ?_⟩
        ext i
        fin_cases i
        · show v 1 * (v 0 / v 1) = v 0
          rw [mul_comm, div_mul_cancel₀ _ hv1]
        · show v 1 * 1 = v 1
          rw [mul_one]
  · rintro ⟨t, ht, rfl⟩
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, Projectivization.smul_mk]
    refine (Projectivization.mk_eq_mk_iff' (ZMod p) (stdRot p • ![t, 1]) ![t, 1]
      (by simp [stdRot_smul_eq]) (by simp)).mpr ⟨t, ?_⟩
    rw [stdRot_smul_eq]
    ext i
    fin_cases i
    · show t * t = -1
      rw [← pow_two]
      exact ht
    · show t * 1 = t
      rw [mul_one]

theorem mk_pair_injective [Fact p.Prime] {t s : ZMod p} :
    Projectivization.mk (ZMod p) ![t, 1] (by simp) =
      Projectivization.mk (ZMod p) ![s, 1] (by simp) → t = s := by
  intro h
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' (ZMod p) ![t, 1] ![s, 1] (by simp) (by simp)).mp h
  have h1 : a = 1 := by
    have := congrFun ha 1
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have h0 : a * s = t := by
    have := congrFun ha 0
    simpa [Pi.smul_apply, smul_eq_mul] using this
  rw [← h0, h1, one_mul]

/-- The fixed points of the involution `stdRot` on `ℙ¹(𝔽ₚ)` are in bijection with the square
roots of `-1` in `𝔽ₚ`. -/
theorem stdRot_fixedPoints_card [Fact p.Prime] :
    Nat.card {x : ℙ (ZMod p) (Fin 2 → ZMod p) // (stdRot p : PSL2 p) • x = x}
      = Nat.card {t : ZMod p // t ^ 2 = -1} := by
  refine Nat.card_congr
    { toFun := fun x => ⟨(stdRot_fixed_iff x.1).mp x.2 |>.choose,
        ((stdRot_fixed_iff x.1).mp x.2).choose_spec.1⟩
      invFun := fun t => ⟨Projectivization.mk (ZMod p) ![t.1, 1] (by simp),
        (stdRot_fixed_iff _).mpr ⟨t.1, t.2, rfl⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact (((stdRot_fixed_iff x.1).mp x.2).choose_spec.2).symm
      right_inv := fun t => by
        apply Subtype.ext
        apply mk_pair_injective
        exact (((stdRot_fixed_iff _).mp
          ((stdRot_fixed_iff _).mpr ⟨t.1, t.2, rfl⟩)).choose_spec.2).symm }

/-- The number of square roots of `-1` in `𝔽ₚ` is `2` if `-1` is a square and `0` otherwise. -/
theorem card_roots_neg_one [Fact p.Prime] (h2 : p ≠ 2) :
    Nat.card {t : ZMod p // t ^ 2 = -1} = if IsSquare (-1 : ZMod p) then 2 else 0 := by
  by_cases h : IsSquare (-1 : ZMod p)
  · rw [ite_eq_left h]
    obtain ⟨t, ht⟩ := h
    have ht' : t ^ 2 = -1 := by rw [pow_two]; exact ht.symm
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨t, ht'⟩, ⟨-t, by rw [neg_sq, ht']⟩, ?_, ?_⟩
    · intro heq
      have h1 : t = -t := Subtype.ext_iff.mp heq
      have h2' : (2 : ZMod p) * t = 0 := by linear_combination h1
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [ht0, pow_two, mul_zero] at ht'
        exact (neg_ne_zero.mpr one_ne_zero) ht'.symm
      rcases mul_eq_zero.mp h2' with h2z | htz
      · exact SL2.two_ne_zero h2 h2z
      · exact ht0 htz
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      have hx : x.1 ^ 2 = t ^ 2 := by rw [x.2, ht']
      have hfac : (x.1 - t) * (x.1 + t) = 0 := by
        linear_combination hx
      rcases mul_eq_zero.mp hfac with h' | h'
      · exact Or.inl (Subtype.ext (sub_eq_zero.mp h'))
      · exact Or.inr (Subtype.ext (by linear_combination h'))
  · rw [ite_eq_right h]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun x => ?_⟩)
    exact h ⟨x.1, by rw [← pow_two]; exact x.2.symm⟩

/-- `ℙ¹(𝔽ₚ)` has `p + 1` points. -/
theorem card_projectiveLine [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) = p + 1 := by
  have h := Projectivization.card' (ZMod p) (Fin 2 → ZMod p)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card p] at h
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmul : Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) * (p - 1) = (p + 1) * (p - 1) := by
    have h' : Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) * (p - 1) = p ^ 2 - 1 := by omega
    rw [h']
    exact Nat.sq_sub_sq p 1
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) hmul

/-- The number of transpositions of the involution `stdRot` acting on `ℙ¹(𝔽ₚ)`: half of the
non-fixed points of the `(p+1)`-point set. -/
noncomputable def n2 (p : ℕ) [Fact p.Prime] : ℕ :=
  (p + 1 - Nat.card {x : ℙ (ZMod p) (Fin 2 → ZMod p) // (stdRot p : PSL2 p) • x = x}) / 2

/-- For an odd prime `p`, the involution `stdRot` of `PSL₂(𝔽ₚ)` has `(p-1)/2` transpositions on
`ℙ¹(𝔽ₚ)` when `-1` is a square in `𝔽ₚ`, and `(p+1)/2` otherwise. -/
theorem n2_eq [Fact p.Prime] (h2 : p ≠ 2) :
    n2 p = if IsSquare (-1 : ZMod p) then (p - 1) / 2 else (p + 1) / 2 := by
  unfold n2
  rw [stdRot_fixedPoints_card, card_roots_neg_one h2]
  by_cases h : IsSquare (-1 : ZMod p)
  · rw [ite_eq_left h, ite_eq_left h, show p + 1 - 2 = p - 1 by omega]
  · rw [ite_eq_right h, ite_eq_right h, Nat.sub_zero]

/-- **The `ℙ¹(𝔽ₚ)` involution transposition-count parity lemma**: the involution `stdRot` of
`PSL₂(𝔽ₚ)` acts on `ℙ¹(𝔽ₚ)` with `n₂ ≡ 2 (mod 4)` transpositions iff `p ≡ 3` or `5 (mod 8)`. -/
theorem n2_parity [Fact p.Prime] (h2 : p ≠ 2) :
    n2 p % 4 = 2 ↔ p % 8 = 3 ∨ p % 8 = 5 := by
  rw [n2_eq h2]
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left h2
    omega
  by_cases h : IsSquare (-1 : ZMod p)
  · rw [ite_eq_left h]
    have hp4 : p % 4 = 1 := by
      have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp h
      omega
    rcases hp8 with h8 | h8 | h8 | h8
    · obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 1 := ⟨p / 8, by omega⟩
      omega
    · obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 3 := ⟨p / 8, by omega⟩
      omega
    · obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 5 := ⟨p / 8, by omega⟩
      omega
    · obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 7 := ⟨p / 8, by omega⟩
      omega
  · rw [ite_eq_right h]
    have hp4 : p % 4 = 3 := by
      have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).not.mp h
      omega
    rcases hp8 with h8 | h8 | h8 | h8
    · obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 1 := ⟨p / 8, by omega⟩
      omega
    · obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 3 := ⟨p / 8, by omega⟩
      omega
    · obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 5 := ⟨p / 8, by omega⟩
      omega
    · obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 7 := ⟨p / 8, by omega⟩
      omega


/-- The diagonal element `!![u, 0; 0, u⁻¹]` of `SL₂(𝔽ₚ)`. -/
def dSL (u : (ZMod p)ˣ) : SL2 p :=
  ⟨(!![(u : ZMod p), 0; 0, (((u⁻¹ : (ZMod p)ˣ)) : ZMod p)] :
      Matrix (Fin 2) (Fin 2) (ZMod p)), by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero]
    exact Units.mul_inv u⟩

theorem dSL_coe (u : (ZMod p)ˣ) :
    ((dSL u : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![(u : ZMod p), 0; 0, (((u⁻¹ : (ZMod p)ˣ)) : ZMod p)] := rfl

theorem dSL_mul (u v : (ZMod p)ˣ) : dSL u * dSL v = dSL (u * v) := by
  apply Subtype.ext
  show ((dSL u : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      ((dSL v : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      ((dSL (u * v) : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p))
  simp only [dSL_coe, Units.val_mul]
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-Units.val_inv_eq_inv_val, mul_comm]

theorem dSL_one : dSL (1 : (ZMod p)ˣ) = 1 := by
  apply Subtype.ext
  show ((dSL 1 : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1
  simp only [dSL_coe, Units.val_one, inv_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem dSL_inv (u : (ZMod p)ˣ) : (dSL u)⁻¹ = dSL u⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [dSL_mul, mul_inv_cancel, dSL_one]

open scoped commutatorElement in
/-- **Automatic properness of lifts to `SL₂(𝔽ₚ)` (`p ≥ 5`).**
If `β : G →* SL₂(𝔽ₚ)` projects surjectively onto `PSL₂(𝔽ₚ) = SL₂(𝔽ₚ) / {±1}`, then `β` is
automatically surjective. Proof: every `x ∈ SL₂(𝔽ₚ)` has the form `β g * z` with `z` central,
so every commutator `⁅x, y⁆` lies in `β.range`; since `SL₂(𝔽ₚ)` is perfect, `β.range = ⊤`. -/
theorem surjective_of_proj_surjective [Fact p.Prime] (h5 : 5 ≤ p)
    {G : Type*} [Group G] (β : G →* SL2 p)
    (hsurj : Function.Surjective ((QuotientGroup.mk' (Subgroup.center (SL2 p))).comp β)) :
    Function.Surjective β := by
  rw [← MonoidHom.range_eq_top]
  have hcover : ∀ x : SL2 p, ∃ h ∈ β.range, ∃ z ∈ Subgroup.center (SL2 p), x = h * z := by
    intro x
    obtain ⟨g, hg⟩ := hsurj (QuotientGroup.mk' (Subgroup.center (SL2 p)) x)
    rw [MonoidHom.comp_apply] at hg
    have hmem : (β g)⁻¹ * x ∈ Subgroup.center (SL2 p) := by
      rw [← QuotientGroup.ker_mk' (Subgroup.center (SL2 p)), MonoidHom.mem_ker, map_mul, map_inv]
      rw [hg, inv_mul_cancel]
    exact ⟨β g, ⟨g, rfl⟩, (β g)⁻¹ * x, hmem, by group⟩
  have hcomm : ∀ x y : SL2 p, ⁅x, y⁆ ∈ β.range := by
    intro x y
    obtain ⟨hx, hhx, zx, hzx, rfl⟩ := hcover x
    obtain ⟨hy, hhy, zy, hzy, rfl⟩ := hcover y
    have hzx_comm : ∀ w, zx * w = w * zx := fun w => (Subgroup.mem_center_iff.mp hzx w).symm
    have hzy_comm : ∀ w, zy * w = w * zy := fun w => (Subgroup.mem_center_iff.mp hzy w).symm
    have hceq : ⁅hx * zx, hy * zy⁆ = ⁅hx, hy⁆ := by
      simp only [commutatorElement_def, mul_inv_rev]
      calc hx * zx * (hy * zy) * (zx⁻¹ * hx⁻¹) * (zy⁻¹ * hy⁻¹)
          = hx * (zx * hy) * zy * zx⁻¹ * hx⁻¹ * zy⁻¹ * hy⁻¹ := by group
        _ = hx * (hy * zx) * zy * zx⁻¹ * hx⁻¹ * zy⁻¹ * hy⁻¹ := by rw [hzx_comm]
        _ = hx * hy * (zx * zy) * zx⁻¹ * hx⁻¹ * zy⁻¹ * hy⁻¹ := by group
        _ = hx * hy * (zy * zx) * zx⁻¹ * hx⁻¹ * zy⁻¹ * hy⁻¹ := by rw [hzx_comm]
        _ = hx * hy * zy * (zx * zx⁻¹) * hx⁻¹ * zy⁻¹ * hy⁻¹ := by group
        _ = hx * hy * (zy * hx⁻¹) * zy⁻¹ * hy⁻¹ := by rw [mul_inv_cancel, mul_one]; group
        _ = hx * hy * (hx⁻¹ * zy) * zy⁻¹ * hy⁻¹ := by rw [hzy_comm]
        _ = hx * hy * hx⁻¹ * (zy * zy⁻¹) * hy⁻¹ := by group
        _ = hx * hy * hx⁻¹ * hy⁻¹ := by rw [mul_inv_cancel, mul_one]
    rw [hceq, commutatorElement_def]
    exact β.range.mul_mem (β.range.mul_mem (β.range.mul_mem hhx hhy) (β.range.inv_mem hhx))
      (β.range.inv_mem hhy)
  have hle : commutator (SL2 p) ≤ β.range := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    exact hcomm x y
  rw [commutator_eq_top h5] at hle
  exact top_le_iff.mp hle

end SL2

/-- **Archimedean obstruction, abstract form.** If `M/ℚ` is a finite Galois extension whose
Galois group is identified with a group `G` in which every involution lies in a subgroup `Z`,
then the fixed field of `Z` is totally real.

Indeed, for `x` in the fixed field and any `φ : M →+* ℂ`, complex conjugation composed with `φ`
is another embedding of the Galois extension `M`, hence equals `φ ∘ g` for some `g ∈ Gal(M/ℚ)`;
`g² = 1` forces `g ∈ Z`, so `g` fixes `x` and `star (φ x) = φ (g x) = φ x`. -/
theorem isTotallyReal_fixedField_of_involution_mem
    {M : Type*} [Field M] [CharZero M] [IsGalois ℚ M]
    {G : Type*} [Group G] (e : G ≃* (M ≃ₐ[ℚ] M)) (Z : Subgroup G)
    (hinv : ∀ g : G, g * g = 1 → g ∈ Z) :
    NumberField.IsTotallyReal (IntermediateField.fixedField (Z.map e.toMonoidHom)) := by
  have haa : Algebra.IsAlgebraic ℚ M := inferInstance
  change NumberField.IsTotallyReal
    (IntermediateField.fixedField (Z.map e.toMonoidHom)).toSubfield
  rw [@NumberField.isTotallyReal_iff_le_maximalRealSubfield M _ ‹CharZero M› haa
    (IntermediateField.fixedField (Z.map e.toMonoidHom)).toSubfield]
  intro x hx
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro φ
  letI : Algebra M ℂ := φ.toAlgebra
  haveI : IsScalarTower ℚ M ℂ := by
    refine IsScalarTower.of_algebraMap_eq fun q => ?_
    show (q : ℂ) = φ (q : M)
    exact (map_ratCast φ q).symm
  let χ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let g : M ≃ₐ[ℚ] M := χ.restrictNormal M
  have hg : ∀ y : M, φ (g y) = star (φ y) := by
    intro y
    have h1 : φ (g y) = χ (φ y) := AlgEquiv.restrictNormal_commutes χ M y
    rw [h1]
    rfl
  have hg2 : g * g = 1 := by
    ext y
    apply φ.injective
    rw [AlgEquiv.mul_apply, hg, hg, star_star, AlgEquiv.one_apply]
  let a : G := e.symm g
  have ha : a * a = 1 := by
    apply e.injective
    rw [map_mul, MulEquiv.apply_symm_apply, hg2, map_one]
  have hgZ : g ∈ Z.map e.toMonoidHom := by
    rw [Subgroup.mem_map]
    exact ⟨a, hinv a ha, e.apply_symm_apply g⟩
  have hxfix : g x = x := (IntermediateField.mem_fixedField_iff _ x).mp hx g hgZ
  rw [← hg x, hxfix]

/-- **Archimedean totally-real obstruction.** For an odd prime `p`, in any Galois realization of
`SL₂(𝔽ₚ)` over `ℚ`, the fixed field of the center `{±1}` is totally real. Equivalently: if a
realization of `PSL₂(𝔽ₚ)` lifts compatibly to one of `SL₂(𝔽ₚ)` (so that the projective field is
the fixed field of `{±1}`), then the projective field is totally real. -/
theorem fixedField_center_isTotallyReal [Fact p.Prime] (h2 : p ≠ 2)
    (r : GaloisRealization ℚ (SL2 p)) :
    letI := r.to_field
    letI := r.to_algebra
    letI := r.to_isGalois
    NumberField.IsTotallyReal
      (IntermediateField.fixedField
        (Subgroup.map r.iso.toMonoidHom (Subgroup.center (SL2 p)))) := by
  obtain ⟨L, hF, hA, hGal, iso⟩ := r
  letI := hF
  letI := hA
  letI := hGal
  haveI : CharZero L := by
    letI := hA
    exact charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hAeq : hA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst hAeq
  refine isTotallyReal_fixedField_of_involution_mem iso (Subgroup.center (SL2 p)) ?_
  intro g hg
  rcases SL2.mul_self_eq_one_iff h2 hg with h | h
  · subst h
    exact Subgroup.one_mem _
  · subst h
    exact (SL2.mem_center_iff (-1)).mpr (Or.inr rfl)

/-- **Milestone 2, packaged form.** If a `PSL₂(𝔽ₚ)`-realization `proj` lifts compatibly to an
`SL₂(𝔽ₚ)`-realization `spec` — meaning the projective field is isomorphic to the fixed field of
the center of `SL₂(𝔽ₚ)` — then the projective field is totally real: every embedding of it into
`ℂ` lands in `ℝ`. -/
theorem isTotallyReal_of_centralLift [Fact p.Prime] (h2 : p ≠ 2)
    (proj : GaloisRealization ℚ (PSL2 p)) (spec : GaloisRealization ℚ (SL2 p))
    (e : letI := proj.to_field
         letI := proj.to_algebra
         letI := spec.to_field
         letI := spec.to_algebra
         letI := spec.to_isGalois
         proj.L ≃ₐ[ℚ] IntermediateField.fixedField
           (Subgroup.map spec.iso.toMonoidHom (Subgroup.center (SL2 p)))) :
    letI := proj.to_field
    letI := proj.to_algebra
    NumberField.IsTotallyReal proj.L := by
  letI := proj.to_field
  letI := proj.to_algebra
  have hfix := fixedField_center_isTotallyReal (p := p) h2 spec
  exact (NumberField.isTotallyReal_iff_ofRingEquiv e.toRingEquiv).mpr hfix

end Sl2F23Galois
