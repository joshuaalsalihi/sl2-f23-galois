
import Sl2F23Galois.Basic
import Sl2F23Galois.CentralLifting
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Complement
import Mathlib.Tactic

/-!
# The x₁-independent endgame package for `sl2-snap-together`

This module builds the group-theoretic endgame of the snap-together realization of
`SL₂(𝔽₂₃)` over `ℚ` that does **not** depend on the Kummer element `x₁` (which is
still being searched for by the class-field computation). It provides:

* the index-48 subgroup `S = U ⋊ C₁₁` (order 253) of `SL₂(𝔽₂₃)`, with `Z ∩ S = 1`;
* the faithful degree-48 coset model `H'' ≤ Equiv.Perm (SL₂(𝔽₂₃) ⧸ S)`, with
  `H'' ≅* SL₂(𝔽₂₃)` and `|H''| = 12144`;
* the endgame arithmetic `12144 = 2⁴·3·11·23`, `6072 = 12144/2`, and the pinning
  lemma `48 ∣ n → 6072 ∣ n → 12144 ∣ n`.

These are the ingredients of the Lean-phase plan in writeup 01
(`writeups/sl2-snap-together/01-discovery-and-certificate`): once `x₁` supplies the
degree-48 lift polynomial `g₄₈`, the Galois group `E` satisfies `E ≤ W`, `E ↠ PSL₂`,
`48 ∣ |E|`, and the two-resolvent upper bound pins `E = H''`; the pinning lemma then
gives `12144 ∣ |E|`, and the explicit isomorphism `SL₂(𝔽₂₃) ≅* H''` transports the
realization. The certificate-dependent steps (`E ≤` conjugate of `H''`, `g₄₈`,
`K ⊆ M`) are deliberately **not** attempted here; they wait for `x₁`.

All proofs are kernel-checked with axioms exactly `propext`, `Classical.choice`,
`Quot.sound` (no `sorry`, no `native_decide`).
-/


set_option linter.unusedSectionVars false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

namespace Sl2F23Galois

open scoped Pointwise

/-- 23 is prime, the standing fact for `ZMod 23`. -/
instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ### Endgame arithmetic (part c) -/

/-- The order of `SL₂(𝔽₂₃)` factors as `2⁴ · 3 · 11 · 23`. -/
theorem endgame_factorization : 12144 = 2 ^ 4 * 3 * 11 * 23 := by norm_num

/-- `6072 = |PSL₂(𝔽₂₃)|` is half of `12144`. -/
theorem endgame_6072 : 6072 = 12144 / 2 := by norm_num

/-- The pinning lemma: a natural number divisible by both `48` (the coset degree)
and `6072` (the order of `PSL₂(𝔽₂₃)`) is divisible by `12144 = lcm(48, 6072)`.
Combined with `|E| ≤ 12144` this forces `|E| = 12144`. -/
theorem endgame_pinning (n : ℕ) (h48 : 48 ∣ n) (h6072 : 6072 ∣ n) : 12144 ∣ n := by
  have h : Nat.lcm 48 6072 = 12144 := by norm_num
  rw [← h]
  exact Nat.lcm_dvd h48 h6072

/-! ### Cardinalities of `SL₂(𝔽₂₃)`, its center, and `PSL₂(𝔽₂₃)` -/

/-- `|SL₂(𝔽₂₃)| = 23 · (23² − 1) = 12144`. -/
theorem card_SL2_23 : Nat.card (SL2 23) = 12144 := by
  have h := Matrix.card_SL_field (𝔽 := ZMod 23) 2
  simp only [ZMod.card] at h
  have ha : (∏ i : Fin 2, (23 ^ 2 - 23 ^ (i : ℕ))) / (23 - 1) = 12144 := by
    rw [Fin.prod_univ_two]; norm_num
  rw [ha] at h
  exact h

/-- The center of `SL₂(𝔽₂₃)` is `{±1}`, of order `2`. -/
theorem card_center_SL2_23 : Nat.card (Subgroup.center (SL2 23)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨1, Subgroup.one_mem _⟩, ⟨-1, ?_⟩, ?_, ?_⟩
  · rw [SL2.mem_center_iff]; exact Or.inr rfl
  · intro h
    have hv : (1 : SL2 23) = -1 := by simpa using congrArg Subtype.val h
    exact SL2.neg_one_ne_one (p := 23) (by decide : 23 ≠ 2) hv.symm
  · apply Set.eq_univ_of_forall
    intro z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases z with ⟨A, hA⟩
    rw [SL2.mem_center_iff] at hA
    rcases hA with (rfl | rfl)
    · left; rfl
    · right; rfl

/-- `|PSL₂(𝔽₂₃)| = |SL₂(𝔽₂₃)| / |Z| = 12144 / 2 = 6072`. -/
theorem card_PSL2_23 : Nat.card (PSL2 23) = 6072 := by
  have hidx : (Subgroup.center (SL2 23)).index = 12144 / 2 := by
    rw [Subgroup.index_eq_card_div, card_SL2_23, card_center_SL2_23]
  have hcard : Nat.card (PSL2 23) = (Subgroup.center (SL2 23)).index := by
    rw [← Subgroup.index_eq_card]
  rw [hcard, hidx]

/-! ### The index-48 subgroup `S = U ⋊ C₁₁` (part a)

`U` is the upper-unitriangular subgroup (order 23); the order-11 diagonal element
`d = diag(2, 2⁻¹)` (2 has order 11 in `𝔽₂₃ˣ`) normalizes `U`, and `S = U ⊔ ⟨d⟩`
has order 253 and index 48. -/

/-- The upper-unitriangular element `!![1, u; 0, 1]` of `SL₂(𝔽₂₃)`. -/
def uMat (u : ZMod 23) : SL2 23 :=
  ⟨!![1, u; 0, 1], by rw [Matrix.det_fin_two]; simp⟩

theorem uMat_coe (u : ZMod 23) :
    ((uMat u : SL2 23) : Matrix (Fin 2) (Fin 2) (ZMod 23)) = !![1, u; 0, 1] := rfl

theorem uMat_mul (u v : ZMod 23) : uMat u * uMat v = uMat (u + v) := by
  apply Subtype.ext
  show ((uMat u : SL2 23) : Matrix (Fin 2) (Fin 2) (ZMod 23)) *
      ((uMat v : SL2 23) : Matrix (Fin 2) (Fin 2) (ZMod 23)) =
      ((uMat (u + v) : SL2 23) : Matrix (Fin 2) (Fin 2) (ZMod 23))
  simp only [uMat_coe]
  rw [Matrix.mul_fin_two]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> ring

theorem uMat_zero : uMat 0 = 1 := by
  apply Subtype.ext
  simp only [uMat_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The injective homomorphism `u ↦ !![1,u;0,1]` from the additive group `𝔽₂₃`. -/
def uHom : Multiplicative (ZMod 23) →* SL2 23 where
  toFun u := uMat (Multiplicative.toAdd u)
  map_one' := by
    change uMat 0 = 1
    exact uMat_zero
  map_mul' := by
    intro u v
    change uMat (Multiplicative.toAdd u + Multiplicative.toAdd v) =
      uMat (Multiplicative.toAdd u) * uMat (Multiplicative.toAdd v)
    rw [← uMat_mul]

theorem uHom_injective : Function.Injective uHom := by
  intro u v huv
  apply Multiplicative.toAdd.injective
  have := congrArg (fun M : SL2 23 => (M : Matrix (Fin 2) (Fin 2) (ZMod 23)) 0 1) huv
  simpa [uHom, uMat_coe] using this

/-- The upper-unitriangular subgroup `U` of `SL₂(𝔽₂₃)`. -/
def U23 : Subgroup (SL2 23) := uHom.range

theorem card_U23 : Nat.card U23 = 23 := by
  change Nat.card uHom.range = 23
  have he : Nat.card uHom.range = Nat.card (Multiplicative (ZMod 23)) :=
    (Nat.card_congr (MonoidHom.ofInjective uHom_injective).toEquiv).symm
  have hm : Nat.card (Multiplicative (ZMod 23)) = Nat.card (ZMod 23) :=
    Nat.card_congr Multiplicative.toAdd
  rw [he, hm, Nat.card_zmod]

/-- `2` as a unit of `𝔽₂₃`; it has order `11` in `𝔽₂₃ˣ`. -/
def two23 : (ZMod 23)ˣ := ZMod.unitOfCoprime 2 (by decide)

theorem dSL_pow (u : (ZMod 23)ˣ) (n : ℕ) : (SL2.dSL u) ^ n = SL2.dSL (u ^ n) := by
  induction n with
  | zero => simp [SL2.dSL_one]
  | succ n ihn => simp only [pow_succ, ihn, SL2.dSL_mul]

/-- The diagonal element `diag(2, 2⁻¹)` has order `11` in `SL₂(𝔽₂₃)`. -/
theorem orderOf_dSL_two23 : orderOf (SL2.dSL two23) = 11 := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply orderOf_eq_prime (p := 11)
  · rw [dSL_pow]
    have h : two23 ^ 11 = 1 := by decide
    rw [h, SL2.dSL_one]
  · intro h
    have h00 := congrArg (fun M : SL2 23 => (M : Matrix (Fin 2) (Fin 2) (ZMod 23)) 0 0) h
    change (two23 : ZMod 23) = 1 at h00
    have hv : (two23 : ZMod 23) = 2 := rfl
    rw [hv] at h00
    exact (by decide : (2 : ZMod 23) ≠ 1) h00

/-- The order-11 diagonal subgroup `T = ⟨diag(2, 2⁻¹)⟩`. -/
def T23 : Subgroup (SL2 23) := Subgroup.zpowers (SL2.dSL two23)

theorem card_T23 : Nat.card T23 = 11 := by
  change Nat.card (Subgroup.zpowers (SL2.dSL two23)) = 11
  rw [Nat.card_zpowers, orderOf_dSL_two23]

/-- Conjugation by `diag(a, a⁻¹)` scales the unitriangular parameter by `a²`. -/
theorem dSL_conj_uMat (a : (ZMod 23)ˣ) (u : ZMod 23) :
    SL2.dSL a * uMat u * (SL2.dSL a)⁻¹ = uMat ((a : ZMod 23) ^ 2 * u) := by
  rw [SL2.dSL_inv]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, SL2.dSL_coe, uMat_coe]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Units.val_inv, Units.mul_inv, Units.inv_mul, inv_inv, pow_two, mul_zero,
      zero_mul, add_zero, zero_add, mul_one, one_mul] <;> ring

/-- The index-48 subgroup `S = U ⋊ C₁₁` of `SL₂(𝔽₂₃)`. -/
def S23 : Subgroup (SL2 23) := U23 ⊔ T23

/-- `T` normalizes `U` (conjugation by `diag(2,2⁻¹)` scales the parameter by 4). -/
theorem T23_le_normalizer_U23 : T23 ≤ Subgroup.normalizer U23 := by
  change Subgroup.zpowers (SL2.dSL two23) ≤ Subgroup.normalizer U23
  rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
  intro u
  constructor
  · intro hu
    change u ∈ uHom.range at hu
    obtain ⟨w, rfl⟩ := hu
    change SL2.dSL two23 * uMat (Multiplicative.toAdd w) * (SL2.dSL two23)⁻¹ ∈ U23
    rw [dSL_conj_uMat]
    exact MonoidHom.mem_range.mpr
      ⟨Multiplicative.ofAdd ((two23 : ZMod 23) ^ 2 * Multiplicative.toAdd w), rfl⟩
  · intro hconj
    change _ ∈ uHom.range at hconj
    obtain ⟨w, hw⟩ := hconj
    have hu : u = SL2.dSL two23⁻¹ * uHom w * SL2.dSL two23 := by
      have hinv : SL2.dSL two23⁻¹ = (SL2.dSL two23)⁻¹ := (SL2.dSL_inv two23).symm
      rw [hw, hinv]; group
    have hkey : SL2.dSL two23⁻¹ * uHom w * SL2.dSL two23 =
        uMat (((two23⁻¹ : (ZMod 23)ˣ) : ZMod 23) ^ 2 * Multiplicative.toAdd w) := by
      change SL2.dSL two23⁻¹ * uMat (Multiplicative.toAdd w) * SL2.dSL two23 = _
      have hinv : SL2.dSL two23 = (SL2.dSL two23⁻¹)⁻¹ := by rw [SL2.dSL_inv, inv_inv]
      rw [hinv, dSL_conj_uMat]
    rw [hu, hkey]
    exact MonoidHom.mem_range.mpr
      ⟨Multiplicative.ofAdd (((two23⁻¹ : (ZMod 23)ˣ) : ZMod 23) ^ 2 * Multiplicative.toAdd w), rfl⟩

/-- `U` and `T` have coprime orders, hence trivial intersection. -/
theorem U23_disjoint_T23 : Disjoint U23 T23 := by
  apply Subgroup.disjoint_of_coprime_natCard
  rw [card_U23, card_T23]
  decide

/-- `|S| = |U| · |T| = 23 · 11 = 253`. -/
theorem card_S23 : Nat.card S23 = 253 := by
  have hcarrier : (↑S23 : Set (SL2 23)) = (U23 : Set (SL2 23)) * (T23 : Set (SL2 23)) := by
    change (↑(U23 ⊔ T23) : Set (SL2 23)) = _
    exact Subgroup.coe_mul_of_right_le_normalizer_left U23 T23 T23_le_normalizer_U23
  let f : U23 × T23 → S23 := fun x =>
    ⟨x.1.1 * x.2.1,
      Subgroup.mul_mem _ ((le_sup_left : U23 ≤ U23 ⊔ T23) x.1.2)
        ((le_sup_right : T23 ≤ U23 ⊔ T23) x.2.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have := congrArg Subtype.val hxy
      have hinj := Subgroup.mul_injective_of_disjoint U23_disjoint_T23
      exact hinj this
    · intro s
      have hs : (s : SL2 23) ∈ (U23 : Set (SL2 23)) * (T23 : Set (SL2 23)) := by
        rw [← hcarrier]; exact s.2
      obtain ⟨u, hu, t, ht, hut⟩ := hs
      exact ⟨(⟨u, hu⟩, ⟨t, ht⟩), Subtype.ext hut⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  rw [← hc, Nat.card_prod, card_U23, card_T23]

/-- `S` has odd order, so it contains no involution; in particular `-1 ∉ S`. -/
theorem neg_one_not_mem_S23 : (-1 : SL2 23) ∉ S23 := by
  intro hmem
  have hz : Subgroup.zpowers (-1 : SL2 23) ≤ S23 := Subgroup.zpowers_le.mpr hmem
  have hdvd : orderOf (-1 : SL2 23) ∣ Nat.card S23 := by
    rw [← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hz
  rw [card_S23] at hdvd
  have h2 : orderOf (-1 : SL2 23) ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    simp
  have h1 : orderOf (-1 : SL2 23) ∣ 1 := by
    have hg : Nat.gcd 253 2 = 1 := by norm_num
    have := Nat.dvd_gcd hdvd h2
    rw [hg] at this
    exact this
  have ho : orderOf (-1 : SL2 23) = 1 := Nat.dvd_one.mp h1
  exact SL2.neg_one_ne_one (p := 23) (by decide) (orderOf_eq_one_iff.mp ho)

/-- The center meets `S` trivially: `Z ∩ S = 1` (the coset action is on 48 points). -/
theorem center_inf_S23 : Subgroup.center (SL2 23) ⊓ S23 = ⊥ := by
  ext A
  simp only [Subgroup.mem_inf, Subgroup.mem_bot]
  constructor
  · rintro ⟨hAc, hAs⟩
    rw [SL2.mem_center_iff] at hAc
    rcases hAc with (rfl | rfl)
    · rfl
    · exact (neg_one_not_mem_S23 hAs).elim
  · intro h
    rw [h]
    exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩

/-- The index of `S` is `48`: the coset space `SL₂(𝔽₂₃) ⧸ S` has 48 points. -/
theorem index_S23 : S23.index = 48 := by
  rw [Subgroup.index_eq_card_div, card_SL2_23, card_S23]

/-! ### The faithful degree-48 coset model `H''` (parts b, d) -/

/-- The coset permutation representation of `SL₂(𝔽₂₃)` on the 48 cosets of `S`. -/
def cosetAction23 : SL2 23 →* Equiv.Perm (SL2 23 ⧸ S23) :=
  MulAction.toPermHom (SL2 23) (SL2 23 ⧸ S23)

/-- `H''`, the image of the coset action, a subgroup of `Equiv.Perm (SL₂(𝔽₂₃) ⧸ S)`. -/
def Hpp : Subgroup (Equiv.Perm (SL2 23 ⧸ S23)) := cosetAction23.range

/-- The normal core of `S` is trivial. Proof: `N = core(S)` is normal and contained in
`S` (odd order ≤ 253), so `N ∩ Z = 1`. Its image in the simple group `PSL₂(𝔽₂₃)` is
normal, hence `⊥` or `⊤`. The `⊥` case forces `N ≤ Z`, so `N = 1`; the `⊤` case forces
`6072 = |PSL₂| ∣ |N| ≤ 253`, impossible. -/
theorem normalCore_S23_eq_bot : S23.normalCore = ⊥ := by
  have hNle : S23.normalCore ≤ S23 := Subgroup.normalCore_le S23
  have hNcard : Nat.card S23.normalCore ≤ 253 := by
    have := Subgroup.card_le_of_le hNle
    rwa [card_S23] at this
  let π : SL2 23 →* PSL2 23 := QuotientGroup.mk' (Subgroup.center (SL2 23))
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : π.ker = Subgroup.center (SL2 23) := QuotientGroup.ker_mk' _
  haveI hNmapN : (S23.normalCore.map π).Normal :=
    Subgroup.Normal.map (Subgroup.normalCore_normal S23) π hπsurj
  haveI hsimp : IsSimpleGroup (PSL2 23) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; decide)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (S23.normalCore.map π) with hbot | htop
  · have hNker : S23.normalCore ≤ π.ker := (Subgroup.map_eq_bot_iff S23.normalCore).mp hbot
    rw [hker] at hNker
    have hNinf : S23.normalCore ≤ Subgroup.center (SL2 23) ⊓ S23 :=
      le_inf hNker hNle
    rwa [center_inf_S23, le_bot_iff] at hNinf
  · have hdvd : Nat.card (S23.normalCore.map π) ∣ Nat.card S23.normalCore :=
      Subgroup.card_map_dvd S23.normalCore π
    rw [htop, Subgroup.card_top, card_PSL2_23] at hdvd
    have hpos : 0 < Nat.card S23.normalCore := Nat.card_pos
    have hle : 6072 ≤ Nat.card S23.normalCore := Nat.le_of_dvd hpos hdvd
    linarith [hNcard]

/-- The coset action is faithful: its kernel is the normal core of `S`, which is trivial. -/
theorem cosetAction23_injective : Function.Injective cosetAction23 := by
  rw [← MonoidHom.ker_eq_bot_iff cosetAction23]
  dsimp only [cosetAction23]
  rw [← Subgroup.normalCore_eq_ker]
  exact normalCore_S23_eq_bot

/-- The explicit isomorphism `SL₂(𝔽₂₃) ≅* H''` — the core of the final transport in the
Lean-phase plan of writeup 01. -/
noncomputable def HppIsoSL2 : SL2 23 ≃* Hpp := MonoidHom.ofInjective cosetAction23_injective

/-- `|H''| = |SL₂(𝔽₂₃)| = 12144`. -/
theorem card_Hpp : Nat.card Hpp = 12144 := by
  have h := Nat.card_congr HppIsoSL2.toEquiv
  rw [card_SL2_23] at h
  exact h.symm

end Sl2F23Galois
