import Sl2F23Galois.BurnsidePrimeDegree
import Sl2F23Galois.Psl23Identification
import Sl2F23Galois.Psl23Factor11
import Sl2F23Galois.Psl23Frobenius
import Sl2F23Galois.Psl23Discr
import Sl2F23Galois.GaloisCertVerifier
import Mathlib.FieldTheory.Normal.Basic

/-!
# Classification-free proof that `Gal(f₂₃/ℚ) ≃* PSL₂(𝔽₂₃)` (Target `T1c`)

This module proves:

* `Sl2F23Galois.f23_splittingField_galoisGroup_proved`:
  `Nonempty (PSL2 23 ≃* (f23Q.SplittingField ≃ₐ[ℚ] f23Q.SplittingField))`

with **zero CFSG**, zero `sorry`, zero `native_decide`, and standard axioms only, by composing:

1. `f23Q_irreducible` (`T1a`) ⇒ `G := (rootAction f23Q).range ≤ Perm (f23Q.rootSet L)` acts
   transitively on the `24` roots.
2. `f23Q_discr_isSquare` (`T1b`) + `rootAction_mem_alternatingGroup_iff_isSquare_discr` ⇒
   `G ≤ A₂₄`.
3. `exists_cycleType_23` (`T1c-lower`) ⇒ conjugating a `23`-cycle to fix a chosen root `α₁` shows
   the point stabilizer `G_{α₁}` acts transitively on the `23` remaining roots (inside `A₂₃`).
4. `f23_gal_stabilizer_not_two_transitive` (`Psl23Factor11`) ⇒ `G_{α₁}` is **not** 2-transitive on
   the `23` remaining roots.
5. `burnside_prime_degree_card_dvd_of_le_alternating` (`BurnsidePrimeDegree`, `p = 23`) ⇒
   `|G_{α₁}| ∣ 23 · 11 = 253`, hence `|G| = 24 · |G_{α₁}| ∣ 6072`.
6. `card_gal_f23Q_dvd` (`T1c-lower`: `6072 ∣ |Gal(f₂₃/ℚ)|`) ⇒ `|G| = 6072`.
7. `nonempty_psl2_23_mulEquiv_of_card_eq_6072` (`Psl23Identification`) ⇒ `Nonempty (PSL2 23 ≃* G)`,
   and faithful `rootAction f23Q : f23Q.Gal ≃* G` transfers the isomorphism to `f23Q.Gal`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois

open Polynomial IntermediateField

private lemma f23Q_rootSet_card :
    letI := Classical.decEq f23Q.SplittingField
    Fintype.card (f23Q.rootSet f23Q.SplittingField) = 24 := by
  classical
  let L := f23Q.SplittingField
  have hsplits : (f23Q.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits f23Q
  have hsep : (f23Q.map (algebraMap ℚ L)).Separable := f23Q_irreducible.separable.map
  have hnd : (f23Q.map (algebraMap ℚ L)).roots.toFinset.card = 24 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        ← Polynomial.Splits.natDegree_eq_card_roots hsplits,
        Polynomial.natDegree_map, f23Q_natDegree]
  have hcard : Fintype.card (f23Q.rootSet L) = (f23Q.map (algebraMap ℚ L)).roots.toFinset.card := by
    simp [Polynomial.rootSet, Fintype.card_coe]
  rw [hcard, hnd]

private lemma f23Q_gal_transitive_on_roots (x y : f23Q.rootSet f23Q.SplittingField) :
    ∃ σ : f23Q.Gal, rootAction f23Q σ x = y := by
  let L := f23Q.SplittingField
  have hx : Polynomial.aeval x.1 f23Q = 0 := (Polynomial.mem_rootSet.mp x.2).2
  have hy : Polynomial.aeval y.1 f23Q = 0 := (Polynomial.mem_rootSet.mp y.2).2
  have hmin_x : minpoly ℚ x.1 = f23Q :=
    (minpoly.eq_of_irreducible_of_monic f23Q_irreducible hx f23Q_monic).symm
  have hmin_y : minpoly ℚ y.1 = f23Q :=
    (minpoly.eq_of_irreducible_of_monic f23Q_irreducible hy f23Q_monic).symm
  have hint_x : IsIntegral ℚ x.1 := Algebra.IsIntegral.isIntegral x.1
  have hint_y : IsIntegral ℚ y.1 := Algebra.IsIntegral.isIntegral y.1
  let pbx := IntermediateField.adjoin.powerBasis hint_x
  let pby := IntermediateField.adjoin.powerBasis hint_y
  have hmin_pb : minpoly ℚ pbx.gen = minpoly ℚ pby.gen := by
    have hgx : minpoly ℚ pbx.gen = minpoly ℚ x.1 := by
      rw [IntermediateField.adjoin.powerBasis_gen hint_x]
      exact (minpoly.algHom_eq ℚ⟮x.1⟯.val Subtype.val_injective (AdjoinSimple.gen ℚ x.1)).symm
    have hgy : minpoly ℚ pby.gen = minpoly ℚ y.1 := by
      rw [IntermediateField.adjoin.powerBasis_gen hint_y]
      exact (minpoly.algHom_eq ℚ⟮y.1⟯.val Subtype.val_injective (AdjoinSimple.gen ℚ y.1)).symm
    rw [hgx, hgy, hmin_x, hmin_y]
  let e : ℚ⟮x.1⟯ ≃ₐ[ℚ] ℚ⟮y.1⟯ := pbx.equivOfMinpoly pby hmin_pb
  have he_gen : e (AdjoinSimple.gen ℚ x.1) = AdjoinSimple.gen ℚ y.1 := by
    have := pbx.equivOfMinpoly_gen pby hmin_pb
    simpa [e, pbx, pby, IntermediateField.adjoin.powerBasis_gen] using this
  let σ : f23Q.Gal := e.liftNormal L
  refine ⟨σ, Subtype.ext ?_⟩
  change σ x.1 = y.1
  have hcomm := AlgEquiv.liftNormal_commutes e L (AdjoinSimple.gen ℚ x.1)
  have hval : (algebraMap ℚ⟮x.1⟯ L) (AdjoinSimple.gen ℚ x.1) = x.1 := rfl
  have hval' : (algebraMap ℚ⟮y.1⟯ L) (AdjoinSimple.gen ℚ y.1) = y.1 := rfl
  rw [← hval]
  calc
    σ ((algebraMap ℚ⟮x.1⟯ L) (AdjoinSimple.gen ℚ x.1))
        = (algebraMap ℚ⟮y.1⟯ L) (e (AdjoinSimple.gen ℚ x.1)) := hcomm
    _ = y.1 := by rw [he_gen, hval']

/-- **Target `T1c` (classification-free):** `Gal(f₂₃/ℚ) ≃* PSL₂(𝔽₂₃)`. -/
theorem f23_splittingField_galoisGroup_proved :
    Nonempty (PSL2 23 ≃* (f23Q.SplittingField ≃ₐ[ℚ] f23Q.SplittingField)) := by
  classical
  let α := f23Q.rootSet f23Q.SplittingField
  have hcard_α : Fintype.card α = 24 := f23Q_rootSet_card
  let G : Subgroup (Equiv.Perm α) := (rootAction f23Q).range
  -- Faithful root action gives `f23Q.Gal ≃* G`
  let galEquivG : f23Q.Gal ≃* G :=
    MulEquiv.ofBijective (rootAction f23Q).rangeRestrict
      ⟨fun a b h => rootAction_injective f23Q (congrArg Subtype.val h),
       (rootAction f23Q).rangeRestrict_surjective⟩
  have hcard_gal_eq : Nat.card f23Q.Gal = Nat.card G := Nat.card_congr galEquivG.toEquiv
  -- Step 1: `G ≤ A₂₄` from `f23Q_discr_isSquare`
  have hAlt_G : G ≤ alternatingGroup α := by
    rintro _ ⟨σ, rfl⟩
    exact (rootAction_mem_alternatingGroup_iff_isSquare_discr f23Q f23Q_monic
      f23Q_irreducible.separable (by norm_num)).mpr f23Q_discr_isSquare σ
  -- Step 2: `G` acts transitively on the `24` roots
  have htrans_G : MulAction.IsPretransitive G α :=
    ⟨fun x y => by
      obtain ⟨σ, hσ⟩ := f23Q_gal_transitive_on_roots x y
      exact ⟨⟨rootAction f23Q σ, σ, rfl⟩, hσ⟩⟩
  -- Step 3: Pick a base root `α₁` and analyze the stabilizer `S = stab_G(α₁)` on `β = {r // r ≠ α₁}`
  let α₁ : α := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  let β := {r : α // r ≠ α₁}
  have hcard_β : Fintype.card β = 23 := by
    rw [Fintype.card_subtype_compl, hcard_α]
    simp
  let S : Subgroup G := MulAction.stabilizer G α₁
  have hcard_G_eq : Nat.card G = 24 * Nat.card S := by
    haveI : Fintype G := Fintype.ofFinite G
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) α₁
    have horb : Fintype.card (MulAction.orbit G α₁) = 24 := by
      rw [← Nat.card_eq_fintype_card, MulAction.orbit_eq_univ G α₁, Nat.card_coe_set_eq,
          Set.ncard_univ, Nat.card_eq_fintype_card, hcard_α]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← h, horb]
  -- Restriction homomorphism `restrictS : S →* Equiv.Perm β`
  let restrictS : S →* Equiv.Perm β :=
    { toFun := fun g =>
        g.1.1.subtypePerm fun x => by
          have hfix : g.1.1 α₁ = α₁ := g.2
          constructor
          · intro hx heq; exact hx (by rw [heq, hfix])
          · intro hx heq; exact hx (g.1.1.injective (heq.trans hfix.symm))
      map_one' := by ext x : 1; rfl
      map_mul' := fun g h => by ext x : 1; rfl }
  have hrestrict_inj : Function.Injective restrictS := by
    intro g h hgh
    apply Subtype.ext; apply Subtype.ext; ext x : 1
    by_cases hx : x = α₁
    · subst hx
      have hg : g.1.1 α₁ = α₁ := g.2
      have hh : h.1.1 α₁ = α₁ := h.2
      exact hg.trans hh.symm
    · exact congrArg Subtype.val (Equiv.Perm.congr_fun hgh ⟨x, hx⟩)
  let H : Subgroup (Equiv.Perm β) := restrictS.range
  have hcard_S_eq_H : Nat.card S = Nat.card H :=
    Nat.card_congr (Equiv.ofBijective restrictS.rangeRestrict
      ⟨fun a b h => hrestrict_inj (congrArg Subtype.val h), restrictS.rangeRestrict_surjective⟩)
  -- Step 4: `H ≤ A₂₃` (because `ofSubtype (restrictS g) = g.1.1` preserves sign)
  have hAlt_H : H ≤ alternatingGroup β := by
    rintro _ ⟨g, rfl⟩
    rw [Equiv.Perm.mem_alternatingGroup]
    have hof : Equiv.Perm.ofSubtype (restrictS g) = g.1.1 := by
      ext x : 1
      by_cases hx : x = α₁
      · subst hx
        have hfix : g.1.1 α₁ = α₁ := g.2
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), hfix]
      · exact Equiv.Perm.ofSubtype_apply_of_mem (restrictS g) (show x ≠ α₁ from hx)
    rw [← Equiv.Perm.sign_ofSubtype (restrictS g), hof]
    exact Equiv.Perm.mem_alternatingGroup.mp (hAlt_G g.1.2)
  -- Step 5: `H` is transitive on `β` (from the 23-cycle `exists_cycleType_23` conjugated to fix `α₁`)
  have htrans_H : MulAction.IsPretransitive H β := by
    obtain ⟨φ23, h23⟩ := exists_cycleType_23
    let c : Equiv.Perm α := rootAction f23Q φ23
    have hcG : c ∈ G := ⟨φ23, rfl⟩
    have hcsupp_card : c.support.card = 23 := by
      rw [← Equiv.Perm.sum_cycleType, h23]; simp
    have hfix_exists : ∃ x₀ : α, c x₀ = x₀ := by
      have hne : (Finset.univ \ c.support).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : Finset.univ ⊆ c.support := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle : (Finset.univ : Finset α).card ≤ c.support.card := Finset.card_le_card hsub
        rw [Finset.card_univ, hcard_α, hcsupp_card] at hle
        omega
      obtain ⟨x₀, hx₀⟩ := hne
      rw [Finset.mem_sdiff, Equiv.Perm.mem_support, not_not] at hx₀
      exact ⟨x₀, hx₀.2⟩
    obtain ⟨x₀, hx₀⟩ := hfix_exists
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ α₁
    let c' : G := g * ⟨c, hcG⟩ * g⁻¹
    have hc'_fix : c' ∈ S := by
      show c'.1 α₁ = α₁
      have hg_eq : g.1 x₀ = α₁ := hg
      have hginv : g.1⁻¹ α₁ = x₀ := by rw [← hg_eq]; exact g.1.symm_apply_apply x₀
      change g.1 (c (g.1⁻¹ α₁)) = α₁
      rw [hginv, hx₀, hg_eq]
    have hc'_cycle : c'.1.cycleType = {23} := by
      have hconj : c'.1 = g.1 * c * g.1⁻¹ := rfl
      have hct : (g.1 * c * g.1⁻¹).cycleType = c.cycleType := by
        simp [Equiv.Perm.cycleType_conj]
      rw [hconj, hct, h23]
    have hc'_isCycle : c'.1.IsCycle :=
      Equiv.Perm.card_cycleType_eq_one.mp (by rw [hc'_cycle]; simp)
    have hc'_supp_card : c'.1.support.card = 23 := by
      rw [← Equiv.Perm.sum_cycleType, hc'_cycle]; simp
    have hc'_supp_all : ∀ r : α, r ≠ α₁ → r ∈ c'.1.support := by
      have hsub : c'.1.support ⊆ Finset.univ.erase α₁ := by
        intro r hr
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ r⟩
        rintro rfl
        exact (Equiv.Perm.mem_support.mp hr) hc'_fix
      have hcard_eq : c'.1.support.card = (Finset.univ.erase α₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ α₁), Finset.card_univ, hcard_α, hc'_supp_card]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      intro r hr
      rw [heq, Finset.mem_erase]
      exact ⟨hr, Finset.mem_univ r⟩
    let h23_el : H := ⟨restrictS ⟨c', hc'_fix⟩, ⟨c', hc'_fix⟩, rfl⟩
    refine ⟨fun x y => ?_⟩
    have hx_mem : x.1 ∈ c'.1.support := hc'_supp_all x.1 x.2
    have hy_mem : y.1 ∈ c'.1.support := hc'_supp_all y.1 y.2
    have hsame : c'.1.SameCycle x.1 y.1 :=
      hc'_isCycle.sameCycle (Equiv.Perm.mem_support.mp hx_mem) (Equiv.Perm.mem_support.mp hy_mem)
    obtain ⟨k, hk⟩ := hsame
    refine ⟨h23_el ^ k, Subtype.ext ?_⟩
    have hpow : ∀ n : ℤ, ((h23_el ^ n).1 x).1 = (c'.1 ^ n) x.1 := by
      intro n
      have hmap : (h23_el ^ n).1 = restrictS (⟨c', hc'_fix⟩ ^ n) := by
        rw [map_zpow]; rfl
      rw [hmap]
      have hval : ((⟨c', hc'_fix⟩ ^ n : S).1.1) = c'.1 ^ n := by
        simp
      change ((⟨c', hc'_fix⟩ ^ n : S).1.1) x.1 = (c'.1 ^ n) x.1
      rw [hval]
    change ((h23_el ^ k).1 x).1 = y.1
    rw [hpow k, hk]
  -- Step 6: `H` is NOT 2-transitive on `β` (from `f23_gal_stabilizer_not_two_transitive`)
  have hnot2_H : ∃ x₀ : β, ¬ ∀ y z : β, y ≠ x₀ → z ≠ x₀ → ∃ h ∈ H, h x₀ = x₀ ∧ h y = z := by
    obtain ⟨α₂, hnot⟩ := f23_gal_stabilizer_not_two_transitive α₁
    refine ⟨α₂, fun h2 => hnot fun y z hy hz => ?_⟩
    obtain ⟨h, ⟨⟨⟨g, σ, rfl⟩, hfix⟩, rfl⟩, hα₂, hyz⟩ := h2 y z hy hz
    refine ⟨σ, ?_, ?_, ?_⟩
    · exact congrArg Subtype.val hfix
    · exact congrArg (fun u : β => u.1.1) hα₂
    · exact congrArg (fun u : β => u.1.1) hyz
  -- Step 7: Burnside's Prime-Degree Theorem (`p = 23`) gives `|H| ∣ 253`, hence `|G| ∣ 6072`
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hH_dvd : Nat.card H ∣ 253 := by
    simpa using burnside_prime_degree_card_dvd_of_le_alternating (p := 23) (by decide)
      hcard_β hAlt_H htrans_H hnot2_H
  have hG_dvd : Nat.card G ∣ 6072 := by
    rw [hcard_G_eq, hcard_S_eq_H]
    exact mul_dvd_mul_left 24 hH_dvd
  -- Step 8: Lower bound `6072 ∣ |G|` (`Psl23Frobenius`) forces `|G| = 6072`
  have hdvd_G : 6072 ∣ Nat.card G := by
    rw [← hcard_gal_eq]; exact card_gal_f23Q_dvd
  have hG_card : Nat.card G = 6072 := Nat.dvd_antisymm hG_dvd hdvd_G
  -- Step 9: Classification-free identification gives `PSL₂(𝔽₂₃) ≃* G ≃* Gal(f₂₃/ℚ)`
  obtain ⟨e⟩ := nonempty_psl2_23_mulEquiv_of_card_eq_6072 hcard_α hAlt_G htrans_G hG_card
  exact ⟨e.trans galEquivG.symm⟩

end Sl2F23Galois
