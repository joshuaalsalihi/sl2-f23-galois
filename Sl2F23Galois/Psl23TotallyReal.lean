/-
# Kernel-checked total reality of `f₂₃`'s splitting field (Target `T1d`)

This module proves
`Sl2F23Galois.f23Q_splittingField_isTotallyReal : NumberField.IsTotallyReal f23Q.SplittingField`
with zero `sorry`, zero `native_decide`, and axioms ⊆ `[propext, Classical.choice, Quot.sound]`.

## Method

1. **General sign-change total-reality criterion (`isTotallyReal_splittingField_of_signChanges`):**
   Given a monic polynomial `f : ℤ[X]` of degree `n` and `n + 1` strictly increasing integer points
   `t₀ < t₁ < … < tₙ` at which `f(tᵢ)` strictly alternates sign (`(-1)^i · f(tᵢ) > 0`), the
   intermediate value theorem (`intermediate_value_Ioo` / `intermediate_value_Ioo'`) produces a
   root `rᵢ ∈ (tᵢ, tᵢ₊₁) ⊆ ℝ` for each `i < n`. These `n` real roots are strictly increasing,
   hence pairwise distinct, so `f` splits completely into linear factors over `ℝ` and hence over
   `ℂ` with all roots in `ℝ`. Consequently, every ring embedding `φ : fQ.SplittingField →+* ℂ`
   satisfies `star (φ α) = φ α` on every root `α ∈ fQ.rootSet fQ.SplittingField`; since those
   roots generate `fQ.SplittingField` as a `ℚ`-algebra (`SplittingField.adjoin_rootSet`),
   `ComplexEmbedding.conjugate φ = φ`, proving `NumberField.IsTotallyReal fQ.SplittingField`.
2. **Exact integer evaluation certificate for `f₂₃`:**
   Using computable ascending-list Horner evaluation `evalListInt`, we verify by pure kernel `rfl`
   that the 25 strictly increasing integers
   `[-3500, -3000, -2300, -1880, -1600, -1300, -1000, -850, -670, -470, -300, -100, 60, 150, 210, 290, 370, 700, 1300, 1570, 1670, 2000, 2400, 3000, 3300]`
   strictly alternate the sign of `f23.eval`.
-/
import Sl2F23Galois.Psl23Poly
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Sl2F23Galois

open Polynomial NumberField
open scoped Polynomial

/-! ## Section 1: General sign-change total-reality criterion -/

/-- If a monic polynomial `f : ℤ[X]` of degree `n` has `n` distinct real roots, then `f` mapped to
`ℝ[X]` factors as the product of the corresponding linear factors `X - C (r i)`. -/
theorem map_real_eq_prod_X_sub_C {f : ℤ[X]} (hf : f.Monic) {n : ℕ} (hdeg : f.natDegree = n)
    (r : Fin n → ℝ) (hr_inj : Function.Injective r)
    (hr_root : ∀ i, (f.map (Int.castRingHom ℝ)).eval (r i) = 0) :
    f.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (r i)) := by
  let pR : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hpR_mon : pR.Monic := hf.map _
  have hpR_deg : pR.natDegree = n := by rw [hf.natDegree_map]; exact hdeg
  have hprod_mon : (∏ i : Fin n, (X - C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ i : Fin n, (X - C (r i))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have hdvd : (∏ i : Fin n, (X - C (r i))) ∣ pR := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C hr_inj hij
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (hr_root i)
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_mon hpR_mon hdvd
    (by rw [hpR_deg, hprod_deg])

/-- If a monic integer polynomial `f` splits into linear factors over `ℝ` (i.e. has `n = deg f`
distinct real roots), then the splitting field of `f` over `ℚ` is totally real. -/
theorem isTotallyReal_splittingField_of_real_roots {f : ℤ[X]} (hf : f.Monic) {n : ℕ}
    (hdeg : f.natDegree = n) (r : Fin n → ℝ) (hr_inj : Function.Injective r)
    (hr_root : ∀ i, (f.map (Int.castRingHom ℝ)).eval (r i) = 0) :
    NumberField.IsTotallyReal (f.map (Int.castRingHom ℚ)).SplittingField := by
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let L := fQ.SplittingField
  have hfacR : f.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (r i)) :=
    map_real_eq_prod_X_sub_C hf hdeg r hr_inj hr_root
  have hfacC : fQ.map (algebraMap ℚ ℂ) = ∏ i : Fin n, (X - C (r i : ℂ)) := by
    have hmap_comp : fQ.map (algebraMap ℚ ℂ) =
        (f.map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
      dsimp only [fQ]
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
    rw [hmap_comp, hfacR, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  refine ⟨fun w => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  let φ : L →+* ℂ := w.embedding
  let φAlg : L →ₐ[ℚ] ℂ := φ.toRatAlgHom
  let conjφAlg : L →ₐ[ℚ] ℂ := (ComplexEmbedding.conjugate φ).toRatAlgHom
  have hroot_eq : ∀ α ∈ fQ.rootSet L, conjφAlg α = φAlg α := by
    intro α hα
    have haeval : Polynomial.aeval α fQ = 0 := (Polynomial.mem_rootSet.mp hα).2
    have hevalC : (fQ.map (algebraMap ℚ ℂ)).eval (φ α) = 0 := by
      have h1 := congrArg φAlg haeval
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at h1
      simpa [Polynomial.aeval_def, Polynomial.eval_map, φAlg] using h1
    rw [hfacC, Polynomial.eval_prod] at hevalC
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hevalC
    have hφα : φ α = (r i : ℂ) := sub_eq_zero.mp (by simpa using hi)
    change (starRingEnd ℂ) (φ α) = φ α
    rw [hφα, Complex.conj_ofReal]
  have hle : Algebra.adjoin ℚ (fQ.rootSet L) ≤ AlgHom.equalizer conjφAlg φAlg := by
    rw [Algebra.adjoin_le_iff]
    intro α hα
    exact hroot_eq α hα
  rw [Polynomial.SplittingField.adjoin_rootSet] at hle
  ext x
  exact hle (Algebra.mem_top (x := x))

/-- **Sign-change total-reality criterion:** if `f : ℤ[X]` is monic of degree `n` and strictly
alternates sign on `n + 1` strictly increasing integers, then the splitting field of `f` over `ℚ`
is totally real. -/
theorem isTotallyReal_splittingField_of_signChanges {f : ℤ[X]} (hf : f.Monic) {n : ℕ}
    (hdeg : f.natDegree = n) (pts : Fin (n + 1) → ℤ)
    (hmono : ∀ i : Fin n, pts i.castSucc < pts i.succ)
    (hsign : ∀ i : Fin (n + 1),
      if (i : ℕ) % 2 = 0 then 0 < f.eval (pts i) else f.eval (pts i) < 0) :
    NumberField.IsTotallyReal (f.map (Int.castRingHom ℚ)).SplittingField := by
  let pR : ℝ[X] := f.map (Int.castRingHom ℝ)
  have heval_int : ∀ m : ℤ, pR.eval (m : ℝ) = ((f.eval m : ℤ) : ℝ) := by
    intro m
    dsimp only [pR]
    rw [Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom ℝ) m).symm
  have hpts_mono : StrictMono pts := by
    intro a b hab
    have aux : ∀ k : ℕ, ∀ (a b : Fin (n + 1)), (b : ℕ) - (a : ℕ) = k → a < b → pts a < pts b := by
      intro k
      induction k with
      | zero => intro a b hsub hlt; omega
      | succ k ih =>
        intro a b hsub hlt
        by_cases hk : k = 0
        · have hb : (b : ℕ) = (a : ℕ) + 1 := by omega
          have ha_lt : (a : ℕ) < n := by omega
          let i : Fin n := ⟨a, ha_lt⟩
          have ha_eq : a = i.castSucc := Fin.ext rfl
          have hb_eq : b = i.succ := Fin.ext hb
          rw [ha_eq, hb_eq]
          exact hmono i
        · have ha_lt : (a : ℕ) < n := by omega
          let i : Fin n := ⟨a, ha_lt⟩
          have h1 : pts a < pts i.succ := by
            have ha_eq : a = i.castSucc := Fin.ext rfl
            rw [ha_eq]
            exact hmono i
          have h2 : pts i.succ < pts b :=
            ih i.succ b (by simp [i]; omega) (by simp [Fin.lt_def, i]; omega)
          exact lt_trans h1 h2
    exact aux ((b : ℕ) - (a : ℕ)) a b rfl hab
  have hex_root : ∀ i : Fin n,
      ∃ x ∈ Set.Ioo (pts i.castSucc : ℝ) (pts i.succ : ℝ), pR.eval x = 0 := by
    intro i
    have hlt : (pts i.castSucc : ℝ) < (pts i.succ : ℝ) := Int.cast_lt.mpr (hmono i)
    have hcont : ContinuousOn (fun x : ℝ => pR.eval x)
        (Set.Icc (pts i.castSucc : ℝ) (pts i.succ : ℝ)) := pR.continuous.continuousOn
    have hs1 := hsign i.castSucc
    have hs2 := hsign i.succ
    by_cases heven : (i : ℕ) % 2 = 0
    · have hpos : (0 : ℝ) < pR.eval (pts i.castSucc : ℝ) := by
        rw [heval_int]
        have h' : 0 < f.eval (pts i.castSucc) := by simpa [heven] using hs1
        exact_mod_cast h'
      have hneg : pR.eval (pts i.succ : ℝ) < (0 : ℝ) := by
        rw [heval_int]
        have hodd : ((i : ℕ) + 1) % 2 ≠ 0 := by omega
        have h' : f.eval (pts i.succ) < 0 := by
          simp only [Fin.val_succ, hodd, ↓reduceIte] at hs2
          exact hs2
        exact_mod_cast h'
      exact intermediate_value_Ioo' (le_of_lt hlt) hcont ⟨hneg, hpos⟩
    · have hneg : pR.eval (pts i.castSucc : ℝ) < (0 : ℝ) := by
        rw [heval_int]
        have h' : f.eval (pts i.castSucc) < 0 := by simpa [heven] using hs1
        exact_mod_cast h'
      have hpos : (0 : ℝ) < pR.eval (pts i.succ : ℝ) := by
        rw [heval_int]
        have heven2 : ((i : ℕ) + 1) % 2 = 0 := by omega
        have h' : 0 < f.eval (pts i.succ) := by
          simp only [Fin.val_succ, heven2, ↓reduceIte] at hs2
          exact hs2
        exact_mod_cast h'
      exact intermediate_value_Ioo (le_of_lt hlt) hcont ⟨hneg, hpos⟩
  let r : Fin n → ℝ := fun i => (hex_root i).choose
  have hr_mem : ∀ i, r i ∈ Set.Ioo (pts i.castSucc : ℝ) (pts i.succ : ℝ) :=
    fun i => (hex_root i).choose_spec.1
  have hr_root : ∀ i, pR.eval (r i) = 0 := fun i => (hex_root i).choose_spec.2
  have hr_mono : StrictMono r := by
    intro i j hij
    have h1 : r i < (pts i.succ : ℝ) := (hr_mem i).2
    have h2 : (pts i.succ : ℝ) ≤ (pts j.castSucc : ℝ) := by
      have hle : i.succ ≤ j.castSucc := by
        rw [Fin.le_def]
        exact hij
      exact Int.cast_le.mpr (hpts_mono.monotone hle)
    have h3 : (pts j.castSucc : ℝ) < r j := (hr_mem j).1
    exact lt_of_lt_of_le h1 (le_trans h2 (le_of_lt h3))
  exact isTotallyReal_splittingField_of_real_roots hf hdeg r hr_mono.injective hr_root

/-! ## Section 2: Computable integer Horner evaluator and `f₂₃` sign-change certificate -/

namespace RealRootCert

/-- Convert an ascending list of integer coefficients to a polynomial in `ℤ[X]`. -/
noncomputable def polyOfListInt : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * polyOfListInt cs

/-- Computable integer Horner evaluation of an ascending coefficient list. -/
def evalListInt (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + x * evalListInt x cs

lemma eval_polyOfListInt (x : ℤ) : ∀ cs : List ℤ,
    (polyOfListInt cs).eval x = evalListInt x cs
  | [] => by simp [polyOfListInt, evalListInt]
  | c :: cs => by
    simp only [polyOfListInt, evalListInt, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, eval_polyOfListInt x cs]

/-- Ascending coefficient list of `f₂₃` (degrees `0` to `24`). -/
def f23Coeffs : List ℤ := [
  -1004854847578073077040514069862155780231571628782661459360175650444200,
  119637890944300107302785419223439270020163993364235792284838875354040,
  -1376061532465821834582120829507451852743664659993622369884616469216,
  -1583762691583196572616100936718848899247377998673590848492387840,
  61147748026948165027990234826662216065665438288953733873093000,
  -80645596480030396143868404523621785015141210431088050067848,
  -778443170015202904490542420810692251677970498768803908952,
  1126989691927223119068999150551751904735368204640521880,
  4770276793686236930134991338547402792833215311116220,
  -4792874537779029906965398727081898649453829343364,
  -15363765038032982180292909169739661946854828740,
  7130079085153405316850773471693745326879740,
  23983599687677260618277819709400953465084,
  -4777139427694499928985662670279284712,
  -19887739265602643898735549371605760,
  1581961293959318386547524941312,
  9374462732627321011564454618,
  -251942006168606045041056,
  -2565536329766517720794,
  15575077276599214,
  397334588156280,
  -93193240,
  -31736918,
  -3,
  1
]

/-- 25 strictly increasing integer sample points separating all 24 real roots of `f₂₃`. -/
def f23SamplePtsList : List ℤ := [
  -3500, -3000, -2300, -1880, -1600, -1300, -1000, -850, -670, -470, -300, -100,
  60, 150, 210, 290, 370, 700, 1300, 1570, 1670, 2000, 2400, 3000, 3300
]

def f23SamplePts (i : Fin 25) : ℤ :=
  f23SamplePtsList[i.val]'(by have := i.isLt; exact this)

lemma f23_eq_polyOfListInt : f23 = polyOfListInt f23Coeffs := by
  unfold f23 f23Coeffs
  simp only [polyOfListInt, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_ofNat]
  ring

lemma f23_eval_eq (x : ℤ) : f23.eval x = evalListInt x f23Coeffs := by
  rw [f23_eq_polyOfListInt, eval_polyOfListInt]

def checkMono : Fin 24 → Bool :=
  fun i => decide (f23SamplePts i.castSucc < f23SamplePts i.succ)

def checkSign : Fin 25 → Bool :=
  fun i =>
    if (i : ℕ) % 2 == 0 then decide (0 < evalListInt (f23SamplePts i) f23Coeffs)
    else decide (evalListInt (f23SamplePts i) f23Coeffs < 0)

end RealRootCert

open RealRootCert

/-- **Target `T1d`: the splitting field of `f₂₃` over `ℚ` is totally real.** -/
theorem f23Q_splittingField_isTotallyReal :
    NumberField.IsTotallyReal f23Q.SplittingField := by
  change NumberField.IsTotallyReal (f23.map (Int.castRingHom ℚ)).SplittingField
  refine isTotallyReal_splittingField_of_signChanges f23_monic f23_natDegree f23SamplePts ?_ ?_
  · intro i
    have h : (List.finRange 24).all checkMono = true := rfl
    have hi : checkMono i = true := (List.all_eq_true.mp h) i (List.mem_finRange i)
    exact of_decide_eq_true hi
  · intro i
    have h : (List.finRange 25).all checkSign = true := rfl
    have hi : checkSign i = true := (List.all_eq_true.mp h) i (List.mem_finRange i)
    rw [f23_eval_eq]
    unfold checkSign at hi
    by_cases heven : (i : ℕ) % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hi' : decide (0 < evalListInt (f23SamplePts i) f23Coeffs) = true := by
        simpa [heven] using hi
      exact of_decide_eq_true hi'
    · simp only [heven, ↓reduceIte]
      have hi' : decide (evalListInt (f23SamplePts i) f23Coeffs < 0) = true := by
        simpa [heven] using hi
      exact of_decide_eq_true hi'

end Sl2F23Galois
