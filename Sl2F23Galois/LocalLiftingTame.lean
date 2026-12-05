/-
The odd-order splitting lemma for central extensions (Schur–Zassenhaus), adapted from
`inverse-galois` (`InverseGalois/LocalLiftingTame.lean`, Apache 2.0).

For any odd prime `p` and any finite group `D` of odd order, every homomorphism
`φ : D →* PSL₂(𝔽ₚ)` lifts to `ψ : D →* SL₂(𝔽ₚ)` with `π ∘ ψ = φ`. This handles odd-order
decomposition groups directly (for `f₂₃`: the ramified primes `q = 23, 47` where `D_q ≅ C₂₃`).
-/
import Sl2F23Galois.CentralLifting
import Mathlib.GroupTheory.SchurZassenhaus

set_option autoImplicit false

namespace Sl2F23Galois

/-- **A section over a group of coprime order to the kernel.** Let `q : E →* D` be a
surjective homomorphism of finite groups whose kernel has order coprime to `|D|`. Then `q`
has a section `s : D →* E`. -/
theorem exists_section_of_coprime_ker {E : Type*} {D : Type*} [Group E] [Group D]
    [Finite E] [Finite D]
    (q : E →* D) (hq : Function.Surjective q)
    (hcop : Nat.Coprime (Nat.card (MonoidHom.ker q)) (Nat.card D)) :
    ∃ s : D →* E, q.comp s = MonoidHom.id D := by
  have hidx : (MonoidHom.ker q).index = Nat.card D := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective q hq, Subgroup.card_top]
  have hcop' : Nat.Coprime (Nat.card (MonoidHom.ker q)) (MonoidHom.ker q).index := by
    rw [hidx]; exact hcop
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop'
  have hinj : Function.Injective (q.comp H.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro x hx
    have hmem : ((x : H) : E) ∈ MonoidHom.ker q ⊓ H := ⟨hx, x.2⟩
    rw [eq_bot_iff.mpr (Disjoint.le_bot hH.disjoint), Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  have hcardH : Nat.card H = Nat.card D := by
    have h1 : Nat.card (MonoidHom.ker q) * Nat.card H = Nat.card E := hH.card_mul_card
    have h2 : Nat.card E = Nat.card D * Nat.card (MonoidHom.ker q) := by
      rw [← Subgroup.card_ker_mul_card_range q,
        MonoidHom.range_eq_top_of_surjective q hq, Subgroup.card_top, mul_comm]
    rw [h2, mul_comm (Nat.card D) (Nat.card (MonoidHom.ker q))] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have hbij : Function.Bijective (q.comp H.subtype) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardH⟩
  let e : H ≃* D := MulEquiv.ofBijective (q.comp H.subtype) hbij
  refine ⟨H.subtype.comp (e.symm : D →* H), ?_⟩
  ext d
  exact e.apply_symm_apply d

/-- **A section over a group of odd order** when `ker q` has order `2`. -/
theorem section_of_odd_card {E : Type*} {D : Type*} [Group E] [Group D]
    [Finite E] [Finite D]
    (q : E →* D) (hq : Function.Surjective q) (hker : Nat.card (MonoidHom.ker q) = 2)
    (hodd : Odd (Nat.card D)) :
    ∃ s : D →* E, q.comp s = MonoidHom.id D :=
  exists_section_of_coprime_ker q hq (by rw [hker, Nat.coprime_two_left]; exact hodd)

/-- **Every odd-order homomorphism into `PSL₂(𝔽ₚ)` lifts to `SL₂(𝔽ₚ)`** (`p` odd prime). -/
theorem exists_lift_SL2_of_odd_card {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2)
    {D : Type*} [Group D] [Finite D] (hodd : Odd (Nat.card D))
    (φ : D →* PSL2 p) :
    ∃ ψ : D →* SL2 p, (QuotientGroup.mk' (Subgroup.center (SL2 p))).comp ψ = φ := by
  let π : SL2 p →* PSL2 p := QuotientGroup.mk' (Subgroup.center (SL2 p))
  let H : Subgroup (PSL2 p) := φ.range
  let P : Subgroup (SL2 p) := H.comap π
  have hoddH : Odd (Nat.card H) := by
    have hdvd : Nat.card H ∣ Nat.card D := by
      have he : H ≃* D ⧸ φ.ker := (QuotientGroup.quotientKerEquivRange φ).symm
      rw [Nat.card_congr he.toEquiv]
      exact Subgroup.card_quotient_dvd_card φ.ker
    exact hodd.of_dvd_nat hdvd
  let q : P →* H :=
    { toFun := fun x => ⟨π x.1, x.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
  have hq : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 p)) y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hker : Nat.card q.ker = 2 := by
    have he : q.ker ≃ Subgroup.center (SL2 p) :=
      { toFun := fun x => ⟨x.1.1, by
          have hx : π x.1.1 = 1 := congrArg Subtype.val x.2
          exact (QuotientGroup.eq_one_iff x.1.1).mp hx⟩
        invFun := fun z => ⟨⟨z.1, by
          show π z.1 ∈ H
          have hz : π z.1 = 1 := (QuotientGroup.eq_one_iff z.1).mpr z.2
          rw [hz]; exact H.one_mem⟩, Subtype.ext ((QuotientGroup.eq_one_iff z.1).mpr z.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr he, SL2.card_center h2]
  obtain ⟨s, hs⟩ := section_of_odd_card q hq hker hoddH
  refine ⟨P.subtype.comp (s.comp φ.rangeRestrict), ?_⟩
  ext d
  have hd := congrArg Subtype.val (DFunLike.congr_fun hs (φ.rangeRestrict d))
  exact hd

end Sl2F23Galois
