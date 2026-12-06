/-
# Maximal-order matrix-commutant certificate and unramified vanishing for `f₂₃` (Target `T2b`)

This module proves `Sl2F23Galois.finiteInvAt_f23_unramified_odd_of_iso`, discharging
`Targets.finiteInvAt_f23_unramified_odd` with zero `sorry`, zero `native_decide`, and axioms
⊆ `[propext, Classical.choice, Quot.sound]`.

## Method: Kronecker-packed matrix-commutant maximal-order certificate

For `K = AdjoinRoot f₂₃^ℚ` (degree `n = 24`), instead of expressing an integral basis of `𝓞 K`
as rational polynomials in `x` (which would carry the 777-digit index denominator `[𝓞 K : ℤ[x]]`),
we certify the maximal order directly in its own LLL-reduced `ℤ`-basis `b₀, …, b₂₃`:
- `X ∈ M₂₄(ℤ)` (max entry `2,645,456`): multiplication by `x` in `{bᵢ}`;
- `B₀, …, B₂₃ ∈ M₂₄(ℤ)` (max entry `5,247,151`): multiplication by `bᵢ` in `{bⱼ}`;
- `trVec ∈ ℤ²⁴` (max entry `24`): `trVec[i] = Tr(Bᵢ)`;
- `T ∈ M₂₄(ℤ)` (max entry `125,885,536`): trace Gram matrix `T_{i,j} = ∑_k trVec[k] · (Bᵢ)_{k,j}`;
- `A ∈ M₂₄(ℤ)` (max entry `1,299,642,222`): `T · A = d · I` with
  `d = 31191279938 = 2 · 7 · 13 · 23² · 47 · 61 · 113`.

The matrix identities `Bᵢ X = X Bᵢ`, `T A = d I`, and `T_{i,j} = ∑_k trVec[k] (Bᵢ)_{k,j}` are
verified in the Lean kernel (`decide +kernel`) via exact Kronecker packing with base `W = 2⁶⁸`
and `W₂ = W²⁵`, reducing ~850,000 scalar multiplications to ~2,300 GMP integer operations while
remaining 100% kernel-checked via balanced base-`W` uniqueness (`OrderCert.pack2D_inj`).

Soundness (`OrderCert.discr_dvd_pow_of_cert`) proves:
1. `aeval X f = 0` from `f(X) e₀ = 0`, `Bᵢ X = X Bᵢ`, and `Bᵢ e₀ = eᵢ`.
2. `ρ : K →ₐ[ℚ] Mₙ(ℚ)` (`root f ↦ X`) makes `Φ(z) = (ρ z) e₀ : K ≃ₗ[ℚ] ℚⁿ` an isomorphism,
   forcing `ρ(bᵢ) = Bᵢ` for `bᵢ = Φ⁻¹(eᵢ)`.
3. By Cayley–Hamilton (`Matrix.aeval_self_charpoly`), every `bᵢ` is integral over `ℤ` (`bᵢ ∈ 𝓞 K`).
4. `Tr_{K/ℚ}(bᵢ bⱼ) = ∑_k (Bᵢ)_{k,j} Tr(B_k) = T_{i,j}`, so change of basis to
   `NumberField.RingOfIntegers.basis K` yields `NumberField.discr K ∣ T.det ∣ d^n`.

Thus no prime `p ∉ {2, 7, 13, 23, 47, 61, 113}` divides `NumberField.discr (AdjoinRoot f23Q)`,
and `LocalBrauerUnramified.finiteInvAt_sl2_23_eq_zero_of_not_dvd_discr_adjoinRoot` kills
`finiteInvAt ℚ v (sl2_23_brauerClass r)` at every unramified odd place `v`.
-/
import Sl2F23Galois.Psl23Poly
import Sl2F23Galois.Psl23Irreducible
import Sl2F23Galois.LocalBrauerUnramified
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Discriminant
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois

open Polynomial Matrix NumberField IsDedekindDomain TauCeti.ClassFieldTheory
open scoped NumberField Polynomial

namespace OrderCert

/-! ## 1. Executable list-based certificate checkers -/

def toVec (n : ℕ) (v : List ℤ) : Fin n → ℤ :=
  fun i => v.getD i.val 0

def toMatrix (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (M.getD i.val []).getD j.val 0

def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def matVec (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  M.map fun row => dot row v

def addScaledE0 (v : List ℤ) (c : ℤ) : List ℤ :=
  match v with
  | [] => []
  | x :: xs => (x + c) :: xs

def hornerVec (coeffsRev : List ℤ) (X : List (List ℤ)) (n : ℕ) : List ℤ :=
  coeffsRev.foldl (fun v c => addScaledE0 (matVec X v) c) (List.replicate n 0)

noncomputable def evalRev (coeffsRev : List ℤ) : ℤ[X] :=
  coeffsRev.foldl (fun q c => q * X + C c) 0

def packVec (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + base * packVec base xs

def packRows (base : ℤ) (M : List (List ℤ)) : List ℤ :=
  M.map (packVec base)

def packCols (n : ℕ) (base : ℤ) : List (List ℤ) → List ℤ
  | [] => List.replicate n 0
  | r :: rs => List.zipWith (fun a b => a + base * b) r (packCols n base rs)

def diagSum : List (List ℤ) → ℕ → ℤ → ℤ
  | [], _, acc => acc
  | r :: rs, k, acc => diagSum rs (k + 1) (acc + r.getD k 0)

def packDiagUnitAux (W W2 : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, _, acc => acc
  | k + 1, cur, acc => packDiagUnitAux W W2 k (cur * W * W2) (acc + cur)

def packDiagUnit (n : ℕ) (W W2 : ℤ) : ℤ :=
  packDiagUnitAux W W2 n 1 0

def checkVecBound (n : ℕ) (bnd : ℤ) (v : List ℤ) : Bool :=
  v.length == n && v.all fun x => decide (-bnd ≤ x ∧ x ≤ bnd)

def checkBound (n : ℕ) (bnd : ℤ) (M : List (List ℤ)) : Bool :=
  M.length == n && M.all fun r => r.length == n && r.all fun x => decide (-bnd ≤ x ∧ x ≤ bnd)

def checkCol0 (n i : ℕ) (B : List (List ℤ)) : Bool :=
  (B.map fun r => r.headD 0) == (List.range n).map fun j => if j == i then (1 : ℤ) else 0

def checkTraceRows (W : ℤ) (trVec : List ℤ) : List (List (List ℤ)) → List (List ℤ) → Bool
  | [], [] => true
  | B :: Bs, trow :: trows =>
      (dot trVec (packRows W B) == packVec W trow) && checkTraceRows W trVec Bs trows
  | _, _ => false

def checkCommList (n : ℕ) (W W2 bndB : ℤ) (X : List (List ℤ)) :
    ℕ → List (List (List ℤ)) → Bool
  | _, [] => true
  | i, B :: Bs =>
      checkBound n bndB B && checkCol0 n i B &&
      (dot (packCols n W B) (packRows W2 X) == dot (packCols n W X) (packRows W2 B)) &&
      checkCommList n W W2 bndB X (i + 1) Bs

def checkCert (n : ℕ) (W W2 bndB bndTA bndTr d : ℤ)
    (coeffsRev trVec : List ℤ) (X T A : List (List ℤ)) (Bs : List (List (List ℤ))) : Bool :=
  decide (0 < W) &&
  (W2 == W ^ (n + 1)) &&
  decide (0 ≤ bndB ∧ 0 ≤ bndTA ∧ 0 ≤ bndTr) &&
  decide (2 * (n : ℤ) * bndB * bndB < W) &&
  decide (|d| + (n : ℤ) * bndTA * bndTA < W) &&
  decide (bndTA + (n : ℤ) * bndTr * bndB < W) &&
  checkBound n bndB X &&
  checkBound n bndTA T &&
  checkBound n bndTA A &&
  checkVecBound n bndTr trVec &&
  (Bs.length == n) &&
  (hornerVec coeffsRev X n == List.replicate n 0) &&
  (dot (packCols n W T) (packRows W2 A) == d * packDiagUnit n W W2) &&
  ((Bs.map fun B => diagSum B 0 0) == trVec) &&
  checkTraceRows W trVec Bs T &&
  checkCommList n W W2 bndB X 0 Bs

/-! ## 2. List-to-matrix bridge lemmas -/

private lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma checkVecBound_length {n : ℕ} {bnd : ℤ} {v : List ℤ}
    (h : checkVecBound n bnd v = true) : v.length = n := by
  simp [checkVecBound] at h
  exact h.1

private lemma checkVecBound_abs {n : ℕ} {bnd : ℤ} {v : List ℤ}
    (h : checkVecBound n bnd v = true) (i : Fin n) : |v.getD i.val 0| ≤ bnd := by
  simp [checkVecBound, List.all_eq_true] at h
  have hi : i.val < v.length := by rw [h.1]; exact i.isLt
  rw [getD_eq_getElem_of_lt v 0 hi]
  have hmem := h.2 v[i.val] (List.getElem_mem hi)
  exact abs_le.mpr hmem

private lemma checkBound_length {n : ℕ} {bnd : ℤ} {M : List (List ℤ)}
    (h : checkBound n bnd M = true) : M.length = n := by
  simp [checkBound] at h
  exact h.1

private lemma checkBound_row_length {n : ℕ} {bnd : ℤ} {M : List (List ℤ)}
    (h : checkBound n bnd M = true) {r : List ℤ} (hr : r ∈ M) : r.length = n := by
  simp [checkBound, List.all_eq_true] at h
  exact (h.2 r hr).1

private lemma checkBound_abs {n : ℕ} {bnd : ℤ} {M : List (List ℤ)}
    (h : checkBound n bnd M = true) (i j : Fin n) : |toMatrix n M i j| ≤ bnd := by
  simp [checkBound, List.all_eq_true] at h
  have hi : i.val < M.length := by rw [h.1]; exact i.isLt
  have hr := h.2 M[i.val] (List.getElem_mem hi)
  have hj : j.val < M[i.val].length := by rw [hr.1]; exact j.isLt
  unfold toMatrix
  rw [getD_eq_getElem_of_lt M [] hi, getD_eq_getElem_of_lt M[i.val] 0 hj]
  exact abs_le.mpr (hr.2 M[i.val][j.val] (List.getElem_mem hj))

private lemma dot_eq_sum : ∀ {n : ℕ} (u v : List ℤ),
    u.length = n → v.length = n →
    dot u v = ∑ k : Fin n, u.getD k.val 0 * v.getD k.val 0
  | 0, [], [], _, _ => by simp [dot]
  | n + 1, a :: as, b :: bs, hu, hv => by
      simp only [List.length_cons, Nat.succ.injEq] at hu hv
      rw [dot, Fin.sum_univ_succ, dot_eq_sum as bs hu hv]
      simp [List.getD]
  | 0, _ :: _, _, hu, _ => by simp at hu
  | 0, _, _ :: _, _, hv => by simp at hv
  | _ + 1, [], _, hu, _ => by simp at hu
  | _ + 1, _, [], _, hv => by simp at hv

private lemma packVec_eq_sum : ∀ {n : ℕ} (base : ℤ) (v : List ℤ),
    v.length = n →
    packVec base v = ∑ i : Fin n, v.getD i.val 0 * base ^ i.val
  | 0, _, [], _ => by simp [packVec]
  | n + 1, base, x :: xs, hv => by
      simp only [List.length_cons, Nat.succ.injEq] at hv
      rw [packVec, Fin.sum_univ_succ, packVec_eq_sum base xs hv, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, List.getD_cons_zero,
        List.getD_cons_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
  | 0, _, _ :: _, hv => by simp at hv
  | _ + 1, _, [], hv => by simp at hv

private lemma packRows_length (base : ℤ) (M : List (List ℤ)) :
    (packRows base M).length = M.length :=
  List.length_map _

private lemma packRows_getD {n : ℕ} (base : ℤ) {M : List (List ℤ)}
    (hlen : M.length = n) (hrows : ∀ r ∈ M, r.length = n) (k : Fin n) :
    (packRows base M).getD k.val 0 = ∑ c : Fin n, toMatrix n M k c * base ^ c.val := by
  have hk : k.val < M.length := by rw [hlen]; exact k.isLt
  have hk' : k.val < (packRows base M).length := by rw [packRows_length]; exact hk
  rw [getD_eq_getElem_of_lt _ 0 hk']
  simp only [packRows, List.getElem_map]
  rw [packVec_eq_sum base M[k.val] (hrows M[k.val] (List.getElem_mem hk))]
  apply Finset.sum_congr rfl
  intro c _
  unfold toMatrix
  rw [getD_eq_getElem_of_lt M [] hk]

private lemma packCols_length (n : ℕ) (base : ℤ) :
    ∀ (M : List (List ℤ)), (∀ r ∈ M, r.length = n) → (packCols n base M).length = n
  | [], _ => by simp [packCols]
  | r :: rs, hrows => by
      have hr : r.length = n := hrows r (List.mem_cons_self ..)
      have hrs : (packCols n base rs).length = n :=
        packCols_length n base rs (fun x hx => hrows x (List.mem_cons_of_mem r hx))
      simp [packCols, hr, hrs]

private lemma packCols_getD (n : ℕ) (base : ℤ) :
    ∀ {m : ℕ} (M : List (List ℤ)), M.length = m → (∀ r ∈ M, r.length = n) →
    ∀ k : Fin n,
      (packCols n base M).getD k.val 0 =
        ∑ r : Fin m, (M.getD r.val []).getD k.val 0 * base ^ r.val
  | 0, [], _, _, k => by
      simp [packCols, List.getD_eq_getElem?_getD, k.isLt]
  | m + 1, r :: rs, hm, hrows, k => by
      simp only [List.length_cons, Nat.succ.injEq] at hm
      have hr : r.length = n := hrows r (List.mem_cons_self ..)
      have hrows_rs : ∀ x ∈ rs, x.length = n := fun x hx => hrows x (List.mem_cons_of_mem r hx)
      have hrs_len : (packCols n base rs).length = n := packCols_length n base rs hrows_rs
      have hk_zip : k.val < (packCols n base (r :: rs)).length := by
        rw [packCols_length n base (r :: rs) hrows]; exact k.isLt
      rw [getD_eq_getElem_of_lt _ 0 hk_zip]
      simp only [packCols, List.getElem_zipWith]
      have hkr : k.val < r.length := by rw [hr]; exact k.isLt
      have hkrs : k.val < (packCols n base rs).length := by rw [hrs_len]; exact k.isLt
      rw [← getD_eq_getElem_of_lt r 0 hkr, ← getD_eq_getElem_of_lt (packCols n base rs) 0 hkrs,
        packCols_getD n base rs hm hrows_rs k, Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, List.getD_cons_zero,
        List.getD_cons_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
  | 0, _ :: _, hm, _, _ => by simp at hm
  | _ + 1, [], hm, _, _ => by simp at hm

private lemma dot_packCols_packRows {n : ℕ} {W W2 : ℤ}
    {A B : List (List ℤ)}
    (hAlen : A.length = n) (hArows : ∀ r ∈ A, r.length = n)
    (hBlen : B.length = n) (hBrows : ∀ r ∈ B, r.length = n) :
    dot (packCols n W A) (packRows W2 B) =
      ∑ r : Fin n, ∑ c : Fin n,
        (toMatrix n A * toMatrix n B) r c * W ^ r.val * W2 ^ c.val := by
  rw [dot_eq_sum _ _ (packCols_length n W A hArows) (by rw [packRows_length, hBlen])]
  have h1 : ∀ k : Fin n,
      (packCols n W A).getD k.val 0 * (packRows W2 B).getD k.val 0 =
        ∑ r : Fin n, ∑ c : Fin n,
          toMatrix n A r k * toMatrix n B k c * W ^ r.val * W2 ^ c.val := by
    intro k
    rw [packCols_getD n W A hAlen hArows k, packRows_getD W2 hBlen hBrows k,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    unfold toMatrix
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]

private lemma packDiagUnitAux_eq (W W2 : ℤ) :
    ∀ (k : ℕ) (cur acc : ℤ),
      packDiagUnitAux W W2 k cur acc =
        acc + cur * ∑ i : Fin k, W ^ i.val * W2 ^ i.val
  | 0, cur, acc => by simp [packDiagUnitAux]
  | k + 1, cur, acc => by
      rw [packDiagUnitAux, packDiagUnitAux_eq W W2 k, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
      have hsum : ∑ x : Fin k, cur * W * W2 * (W ^ x.val * W2 ^ x.val) =
          ∑ x : Fin k, cur * (W ^ x.val * W * (W2 ^ x.val * W2)) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      linarith

private lemma packDiagUnit_eq (n : ℕ) (W W2 : ℤ) :
    packDiagUnit n W W2 = ∑ i : Fin n, W ^ i.val * W2 ^ i.val := by
  unfold packDiagUnit
  rw [packDiagUnitAux_eq]
  ring

private lemma pack2D_scalar_one (n : ℕ) (W W2 d : ℤ) :
    ∑ r : Fin n, ∑ c : Fin n, (d • (1 : Matrix (Fin n) (Fin n) ℤ)) r c * W ^ r.val * W2 ^ c.val =
      d * packDiagUnit n W W2 := by
  rw [packDiagUnit_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single r]
  · simp [Matrix.one_apply_eq]; ring
  · intro c _ hcr
    simp [Matrix.one_apply_ne (Ne.symm hcr)]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

/-! ## 3. Balanced base-`W` uniqueness (`pack1D_inj` and `pack2D_inj`) -/

private lemma sum_geom_bound {W : ℤ} (hW : 0 < W) :
    ∀ m : ℕ, ∑ i : Fin m, (W - 1) * W ^ i.val = W ^ m - 1
  | 0 => by simp
  | m + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      rw [sum_geom_bound hW m]
      ring

private lemma pack1D_inj {W : ℤ} (hW : 0 < W) :
    ∀ {m : ℕ} (a : Fin m → ℤ),
      (∀ i, |a i| < W) → (∑ i : Fin m, a i * W ^ i.val = 0) → ∀ i, a i = 0
  | 0, _, _, _ => fun i => Fin.elim0 i
  | m + 1, a, hbnd, hsum => by
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hsum
      have hsum' : a 0 + W * (∑ i : Fin m, a i.succ * W ^ i.val) = 0 := by
        rw [Finset.mul_sum]
        have hrew : ∑ i : Fin m, W * (a i.succ * W ^ i.val) =
            ∑ i : Fin m, a i.succ * (W ^ i.val * W) := by
          apply Finset.sum_congr rfl
          intro i _; ring
        linarith
      have hdvd : W ∣ a 0 := by
        refine ⟨-(∑ i : Fin m, a i.succ * W ^ i.val), ?_⟩
        linarith
      have ha0 : a 0 = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := hdvd
        have hk0 : k ≠ 0 := fun h => hne (by rw [hk, h, mul_zero])
        have habs : |a 0| = W * |k| := by rw [hk, abs_mul, abs_of_pos hW]
        have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
        have hle : W ≤ |a 0| := by nlinarith
        exact absurd (hbnd 0) (not_lt.mpr hle)
      have hrest : ∑ i : Fin m, a i.succ * W ^ i.val = 0 := by
        rw [ha0, zero_add] at hsum'
        exact (mul_eq_zero.mp hsum').resolve_left (ne_of_gt hW)
      have hsucc := pack1D_inj hW (fun i : Fin m => a i.succ) (fun i => hbnd i.succ) hrest
      intro i
      refine Fin.cases ha0 (fun j => hsucc j) i

private lemma pack2D_inj {n : ℕ} {W W2 : ℤ} (hW : 0 < W) (hW2 : W2 = W ^ (n + 1))
    {M N : Matrix (Fin n) (Fin n) ℤ}
    (hbnd : ∀ r c, |M r c - N r c| < W)
    (heq : ∑ r : Fin n, ∑ c : Fin n, M r c * W ^ r.val * W2 ^ c.val =
      ∑ r : Fin n, ∑ c : Fin n, N r c * W ^ r.val * W2 ^ c.val) :
    M = N := by
  let S : Fin n → ℤ := fun c => ∑ r : Fin n, (M r c - N r c) * W ^ r.val
  have hS_sum : ∑ c : Fin n, S c * W2 ^ c.val = 0 := by
    have h1 : ∑ c : Fin n, S c * W2 ^ c.val =
        (∑ r : Fin n, ∑ c : Fin n, M r c * W ^ r.val * W2 ^ c.val) -
        (∑ r : Fin n, ∑ c : Fin n, N r c * W ^ r.val * W2 ^ c.val) := by
      simp_rw [← Finset.sum_sub_distrib]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      simp only [S, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    linarith
  have hS_bnd : ∀ c : Fin n, |S c| < W2 := by
    intro c
    have hle1 : |S c| ≤ ∑ r : Fin n, |(M r c - N r c) * W ^ r.val| :=
      Finset.abs_sum_le_sum_abs _ _
    have hle2 : ∑ r : Fin n, |(M r c - N r c) * W ^ r.val| ≤
        ∑ r : Fin n, (W - 1) * W ^ r.val := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul, abs_pow, abs_of_pos hW]
      have h1 : |M r c - N r c| ≤ W - 1 := Int.le_sub_one_of_lt (hbnd r c)
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hW) _)
    rw [sum_geom_bound hW n] at hle2
    have hlt : W ^ n - 1 < W ^ (n + 1) := by
      have h1 : W ^ n ≤ W ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg (le_of_lt hW) _) (by omega)
      omega
    rw [hW2]
    exact lt_of_le_of_lt (hle1.trans hle2) hlt
  have hW2_pos : 0 < W2 := by rw [hW2]; exact pow_pos hW _
  have hS_zero : ∀ c : Fin n, S c = 0 := pack1D_inj hW2_pos S hS_bnd hS_sum
  ext r c
  have hrc : M r c - N r c = 0 :=
    pack1D_inj hW (fun r' => M r' c - N r' c) (fun r' => hbnd r' c) (hS_zero c) r
  omega

/-! ## 4. Soundness of `diagSum`, `checkCol0`, `hornerVec`, and matrix checks -/

private lemma diagSum_eq : ∀ (M : List (List ℤ)) (k : ℕ) (acc : ℤ),
    diagSum M k acc = acc + ∑ i : Fin M.length, (M.getD i.val []).getD (k + i.val) 0
  | [], _, acc => by simp [diagSum]
  | r :: rs, k, acc => by
      rw [diagSum, diagSum_eq rs (k + 1) (acc + r.getD k 0)]
      conv_rhs => rw [List.length_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
      have hsum : ∑ i : Fin rs.length, (rs.getD i.val []).getD (k + 1 + i.val) 0 =
          ∑ i : Fin rs.length, (rs.getD i.val []).getD (k + (i.val + 1)) 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have hidx : k + 1 + i.val = k + (i.val + 1) := by omega
        rw [hidx]
      linarith

private lemma diagSum_eq_trace {n : ℕ} {M : List (List ℤ)} (hlen : M.length = n) :
    diagSum M 0 0 = (toMatrix n M).trace := by
  rw [diagSum_eq M 0 0, zero_add, Matrix.trace]
  subst hlen
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diag, toMatrix]

private lemma checkCol0_sound {n : ℕ} [NeZero n] {i : Fin n} {B : List (List ℤ)}
    (hlen : B.length = n) (hcol : checkCol0 n i.val B = true) :
    (toMatrix n B).mulVec (Pi.single 0 1) = Pi.single i 1 := by
  simp only [checkCol0, beq_iff_eq] at hcol
  ext r
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  have hr : r.val < B.length := by rw [hlen]; exact r.isLt
  have hr_lhs : r.val < (B.map fun row => row.headD 0).length := by simp [hr]
  have hr_rhs : r.val < ((List.range n).map fun j => if j = i.val then (1 : ℤ) else 0).length := by
    simp [r.isLt]
  have hget := congrArg (fun l : List ℤ => l.getD r.val 0) hcol
  rw [getD_eq_getElem_of_lt _ 0 hr_lhs, getD_eq_getElem_of_lt _ 0 hr_rhs] at hget
  simp only [List.getElem_map, List.getElem_range] at hget
  have hhead : B[r.val].headD 0 = (B.getD r.val []).getD 0 0 := by
    rw [getD_eq_getElem_of_lt B [] hr]
    cases B[r.val] <;> rfl
  unfold toMatrix
  rw [Fin.val_zero, ← hhead, hget]
  by_cases hri : r = i
  · subst hri; simp
  · have hne : r.val ≠ i.val := fun h => hri (Fin.ext h)
    simp [hne, Pi.single_eq_of_ne hri]

private lemma matVec_length (M : List (List ℤ)) (v : List ℤ) :
    (matVec M v).length = M.length :=
  List.length_map _

private lemma toVec_matVec {n : ℕ} {M : List (List ℤ)} {v : List ℤ}
    (hMlen : M.length = n) (hMrows : ∀ r ∈ M, r.length = n) (hvlen : v.length = n) :
    toVec n (matVec M v) = (toMatrix n M).mulVec (toVec n v) := by
  ext r
  unfold toVec matVec Matrix.mulVec dotProduct
  have hr : r.val < M.length := by rw [hMlen]; exact r.isLt
  have hr' : r.val < (M.map fun row => dot row v).length := by simp [hr]
  rw [getD_eq_getElem_of_lt _ 0 hr', List.getElem_map,
    dot_eq_sum M[r.val] v (hMrows M[r.val] (List.getElem_mem hr)) hvlen]
  apply Finset.sum_congr rfl
  intro c _
  unfold toMatrix
  rw [getD_eq_getElem_of_lt M [] hr]

private lemma addScaledE0_length {n : ℕ} [NeZero n] {v : List ℤ} (hv : v.length = n) (c : ℤ) :
    (addScaledE0 v c).length = n := by
  cases v with
  | nil => exact absurd hv.symm (NeZero.ne n)
  | cons x xs => simpa [addScaledE0] using hv

private lemma toVec_addScaledE0 {n : ℕ} [NeZero n] {v : List ℤ} (hv : v.length = n) (c : ℤ) :
    toVec n (addScaledE0 v c) = toVec n v + c • (Pi.single 0 1 : Fin n → ℤ) := by
  cases v with
  | nil => exact absurd hv.symm (NeZero.ne n)
  | cons x xs =>
      ext ⟨r, hr⟩
      cases r with
      | zero =>
          have h0 : (⟨0, hr⟩ : Fin n) = 0 := Fin.ext rfl
          simp [toVec, addScaledE0, h0]
      | succ j =>
          simp [toVec, addScaledE0]

private lemma commute_aeval_self {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (x : A) (p : R[X]) : Commute (aeval x p) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add]
      exact hp.add_left hq
  | monomial k r =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_left r x).mul_left ((Commute.refl x).pow_left k)

private lemma hornerVec_foldl_sound {n : ℕ} [NeZero n] {X : List (List ℤ)}
    (hXlen : X.length = n) (hXrows : ∀ r ∈ X, r.length = n) :
    ∀ (cs : List ℤ) (v : List ℤ) (q : ℤ[X]),
      v.length = n →
      toVec n v = (aeval (toMatrix n X) q).mulVec (Pi.single 0 1) →
      (cs.foldl (fun w c => addScaledE0 (matVec X w) c) v).length = n ∧
      toVec n (cs.foldl (fun w c => addScaledE0 (matVec X w) c) v) =
        (aeval (toMatrix n X) (cs.foldl (fun p c => p * Polynomial.X + C c) q)).mulVec
          (Pi.single 0 1)
  | [], v, q, hvlen, hv => ⟨hvlen, hv⟩
  | c :: cs, v, q, hvlen, hv => by
      simp only [List.foldl_cons]
      have hstep_len : (addScaledE0 (matVec X v) c).length = n :=
        addScaledE0_length (by rw [matVec_length, hXlen]) c
      have hstep_eq : toVec n (addScaledE0 (matVec X v) c) =
          (aeval (toMatrix n X) (q * Polynomial.X + C c)).mulVec (Pi.single 0 1) := by
        rw [toVec_addScaledE0 (by rw [matVec_length, hXlen]) c,
          toVec_matVec hXlen hXrows hvlen, hv, map_add, map_mul, aeval_X, aeval_C,
          Matrix.add_mulVec, Matrix.mulVec_mulVec, (commute_aeval_self (toMatrix n X) q).eq]
        congr 1
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact hornerVec_foldl_sound hXlen hXrows cs _ _ hstep_len hstep_eq

private lemma hornerVec_sound {n : ℕ} [NeZero n] {X : List (List ℤ)} {coeffsRev : List ℤ}
    (hXlen : X.length = n) (hXrows : ∀ r ∈ X, r.length = n)
    (hhor : hornerVec coeffsRev X n = List.replicate n 0) :
    (aeval (toMatrix n X) (evalRev coeffsRev)).mulVec (Pi.single 0 1) = 0 := by
  have h0 : toVec n (List.replicate n 0) =
      (aeval (toMatrix n X) (0 : ℤ[X])).mulVec (Pi.single 0 1) := by
    ext r
    simp [toVec, List.getD_eq_getElem?_getD, r.isLt]
  have hfold := (hornerVec_foldl_sound hXlen hXrows coeffsRev (List.replicate n 0) 0
    (List.length_replicate) h0).2
  change toVec n (hornerVec coeffsRev X n) =
    (aeval (toMatrix n X) (evalRev coeffsRev)).mulVec (Pi.single 0 1) at hfold
  rw [← hfold, hhor]
  ext r
  simp [toVec, List.getD_eq_getElem?_getD, r.isLt]

private lemma abs_mul_entry_le {n : ℕ} {bnd : ℤ} (hbnd : 0 ≤ bnd)
    {M N : Matrix (Fin n) (Fin n) ℤ}
    (hM : ∀ i j, |M i j| ≤ bnd) (hN : ∀ i j, |N i j| ≤ bnd) (r c : Fin n) :
    |(M * N) r c| ≤ (n : ℤ) * bnd * bnd := by
  rw [Matrix.mul_apply]
  calc |∑ k : Fin n, M r k * N k c|
      ≤ ∑ k : Fin n, |M r k * N k c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, (bnd * bnd) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hM r k) (hN k c) (abs_nonneg _) hbnd
    _ = (n : ℤ) * bnd * bnd := by simp [mul_assoc]

/-! ## 5. Commutation with polynomial evaluation and `AdjoinRoot` algebra -/

private lemma commute_aeval_right {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    {a b : A} (h : Commute a b) (p : R[X]) : Commute a (aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add]
      exact hp.add_right hq
  | monomial k r =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right r a).mul_right (h.pow_right k)

private lemma map_aeval_int_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (p : ℤ[X]) :
    (aeval M p).map (Int.castRingHom ℚ) =
      aeval (M.map (Int.castRingHom ℚ)) (p.map (Int.castRingHom ℚ)) := by
  let φ : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
    RingHom.mapMatrix (Int.castRingHom ℚ)
  change φ (aeval M p) = aeval (φ M) (p.map (Int.castRingHom ℚ))
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial k r =>
      rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, map_mul, map_pow]
      congr 1
      ext i j
      simp [φ]

/-! ## 6. Master Soundness Theorem: `NumberField.discr (AdjoinRoot fQ) ∣ d ^ n` -/

/-- **Master soundness theorem for `OrderCert`.**
If `f : ℤ[X]` is monic of degree `n > 0` with `fQ = f.map (Int.castRingHom ℚ)` irreducible and
`checkCert` accepts `(X, T, A, Bs, trVec, d)`, then
`NumberField.discr (AdjoinRoot fQ) ∣ d ^ n`. -/
theorem discr_dvd_pow_of_cert
    {n : ℕ} [NeZero n]
    {W W2 bndB bndTA bndTr d : ℤ}
    {coeffsRev trVec : List ℤ}
    {X T A : List (List ℤ)}
    {Bs : List (List (List ℤ))}
    (hcert : checkCert n W W2 bndB bndTA bndTr d coeffsRev trVec X T A Bs = true)
    {f : ℤ[X]} (hf_eq : evalRev coeffsRev = f) (hf_deg : f.natDegree = n)
    (hf_monic : f.Monic)
    [hf_irr : Fact (Irreducible (f.map (Int.castRingHom ℚ)))]
    [NumberField (AdjoinRoot (f.map (Int.castRingHom ℚ)))] :
    NumberField.discr (AdjoinRoot (f.map (Int.castRingHom ℚ))) ∣ d ^ n := by
  -- Unpack all checked Boolean conjuncts from `hcert`.
  unfold checkCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
  rcases hcert with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW, hW2⟩, ⟨hbndB0, hbndTA0, hbndTr0⟩⟩, hW_B⟩, hW_TA⟩, hW_tr⟩,
      hX_bnd⟩, hT_bnd⟩, hA_bnd⟩, htr_bnd⟩, hBs_len⟩, hhor⟩, hinv_pack⟩, htr_diag⟩, htrace_rows⟩, hcomm_list⟩
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hfQ_ne : fQ ≠ 0 := hf_irr.out.ne_zero
  have hfQ_deg : fQ.natDegree = n := by
    rw [← hf_deg]
    exact hf_monic.natDegree_map (Int.castRingHom ℚ)
  let K := AdjoinRoot fQ
  have hfinrankK : Module.finrank ℚ K = n := by
    rw [(AdjoinRoot.powerBasis hfQ_ne).finrank, AdjoinRoot.powerBasis_dim, hfQ_deg]
  -- Extract the matrices `Xmat, Tmat, Amat, Bmat i`.
  let Xmat : Matrix (Fin n) (Fin n) ℤ := toMatrix n X
  let Tmat : Matrix (Fin n) (Fin n) ℤ := toMatrix n T
  let Amat : Matrix (Fin n) (Fin n) ℤ := toMatrix n A
  let Blist : Fin n → List (List ℤ) := fun i => Bs.getD i.val []
  let Bmat : Fin n → Matrix (Fin n) (Fin n) ℤ := fun i => toMatrix n (Blist i)
  have hXlen : X.length = n := checkBound_length hX_bnd
  have hXrows : ∀ r ∈ X, r.length = n := fun r hr => checkBound_row_length hX_bnd hr
  have hTlen : T.length = n := checkBound_length hT_bnd
  have hTrows : ∀ r ∈ T, r.length = n := fun r hr => checkBound_row_length hT_bnd hr
  have hAlen : A.length = n := checkBound_length hA_bnd
  have hArows : ∀ r ∈ A, r.length = n := fun r hr => checkBound_row_length hA_bnd hr
  have htrLen : trVec.length = n := checkVecBound_length htr_bnd
  -- Extract per-`i` facts from `hcomm_list`.
  have hcomm_extract : ∀ (start : ℕ) (L : List (List (List ℤ))),
      checkCommList n W W2 bndB X start L = true →
      ∀ (j : ℕ) (hj : j < L.length),
        checkBound n bndB L[j] = true ∧
        checkCol0 n (start + j) L[j] = true ∧
        dot (packCols n W L[j]) (packRows W2 X) = dot (packCols n W X) (packRows W2 L[j]) := by
    intro start L
    induction L generalizing start with
    | nil => intro _ j hj; simp at hj
    | cons B rest ih =>
        intro hc j hj
        simp only [checkCommList, Bool.and_eq_true, beq_iff_eq] at hc
        cases j with
        | zero => exact ⟨hc.1.1.1, by simpa using hc.1.1.2, hc.1.2⟩
        | succ j' =>
            have h := ih (start + 1) hc.2 j' (Nat.lt_of_succ_lt_succ hj)
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h
  have hBi_bnd : ∀ i : Fin n, checkBound n bndB (Blist i) = true := fun i => by
    have hi : i.val < Bs.length := by rw [hBs_len]; exact i.isLt
    dsimp only [Blist]
    rw [getD_eq_getElem_of_lt Bs [] hi]
    exact (hcomm_extract 0 Bs hcomm_list i.val hi).1
  have hBi_col0 : ∀ i : Fin n, (Bmat i).mulVec (Pi.single 0 1) = Pi.single i 1 := fun i => by
    have hi : i.val < Bs.length := by rw [hBs_len]; exact i.isLt
    have hc0 := (hcomm_extract 0 Bs hcomm_list i.val hi).2.1
    rw [zero_add] at hc0
    have hBi_eq : Blist i = Bs[i.val] := getD_eq_getElem_of_lt Bs [] hi
    exact checkCol0_sound (checkBound_length (hBi_bnd i)) (by rwa [hBi_eq])
  have hBi_comm : ∀ i : Fin n, Bmat i * Xmat = Xmat * Bmat i := fun i => by
    have hi : i.val < Bs.length := by rw [hBs_len]; exact i.isLt
    have hpack := (hcomm_extract 0 Bs hcomm_list i.val hi).2.2
    have hBi_eq : Blist i = Bs[i.val] := getD_eq_getElem_of_lt Bs [] hi
    rw [← hBi_eq] at hpack
    rw [dot_packCols_packRows (checkBound_length (hBi_bnd i))
          (fun r hr => checkBound_row_length (hBi_bnd i) hr) hXlen hXrows,
        dot_packCols_packRows hXlen hXrows (checkBound_length (hBi_bnd i))
          (fun r hr => checkBound_row_length (hBi_bnd i) hr)] at hpack
    refine pack2D_inj hW hW2 (fun r c => ?_) hpack
    have h1 := abs_mul_entry_le hbndB0 (checkBound_abs (hBi_bnd i)) (checkBound_abs hX_bnd) r c
    have h2 := abs_mul_entry_le hbndB0 (checkBound_abs hX_bnd) (checkBound_abs (hBi_bnd i)) r c
    have htri := abs_sub ((Bmat i * Xmat) r c) ((Xmat * Bmat i) r c)
    linarith
  -- Step A: `aeval Xmat f = 0`.
  have hhor_vec : (aeval Xmat f).mulVec (Pi.single 0 1) = 0 := by
    rw [← hf_eq]
    exact hornerVec_sound hXlen hXrows hhor
  have haeval_Xmat : aeval Xmat f = 0 := by
    ext r i
    have hcol : (aeval Xmat f).mulVec (Pi.single i 1) = 0 := by
      rw [← hBi_col0 i, Matrix.mulVec_mulVec,
        (commute_aeval_right (hBi_comm i) f).eq.symm, ← Matrix.mulVec_mulVec, hhor_vec,
        Matrix.mulVec_zero]
    have hri := congrFun hcol r
    simpa [Matrix.mulVec_single] using hri
  -- Step B: Algebra hom `ρ : K →ₐ[ℚ] Mₙ(ℚ)` and linear equiv `Φe : K ≃ₗ[ℚ] (Fin n → ℚ)`.
  let XQ : Matrix (Fin n) (Fin n) ℚ := Xmat.map (Int.castRingHom ℚ)
  have haeval_XQ : aeval XQ fQ = 0 := by
    rw [← map_aeval_int_matrix Xmat f, haeval_Xmat]
    ext i j; simp
  let ρ : K →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ :=
    Ideal.Quotient.liftₐ (Ideal.span {fQ}) (Polynomial.aeval XQ) (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul, haeval_XQ, zero_mul])
  let e0Q : Fin n → ℚ := Pi.single 0 1
  let Φ : K →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun z => (ρ z).mulVec e0Q
      map_add' := fun x y => by simp [map_add, Matrix.add_mulVec]
      map_smul' := fun c x => by simp [map_smul, Matrix.smul_mulVec] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    have h1 : (ρ z⁻¹ * ρ z).mulVec e0Q = e0Q := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at h1
    have hz' : (ρ z).mulVec e0Q = 0 := hz
    rw [hz', Matrix.mulVec_zero] at h1
    have h0 := congrFun h1 0
    simp [e0Q] at h0
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨hΦ_inj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfinrankK, Module.finrank_fin_fun])).mp hΦ_inj
  let Φe : K ≃ₗ[ℚ] (Fin n → ℚ) := LinearEquiv.ofBijective Φ hΦ_bij
  -- Step C: `ρ (b i) = (Bmat i).map Int.cast` for `b i := Φe.symm (Pi.single i 1)`.
  let BQ : Fin n → Matrix (Fin n) (Fin n) ℚ := fun i => (Bmat i).map (Int.castRingHom ℚ)
  have hBQ_comm_ρ : ∀ (i : Fin n) (z : K), Commute (BQ i) (ρ z) := by
    intro i z
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    have hρmk : ρ (AdjoinRoot.mk fQ p) = aeval XQ p := rfl
    rw [hρmk]
    have hcomm_Q : Commute (BQ i) XQ := by
      change BQ i * XQ = XQ * BQ i
      let φ := RingHom.mapMatrix (Int.castRingHom ℚ) (m := Fin n)
      change φ (Bmat i) * φ Xmat = φ Xmat * φ (Bmat i)
      rw [← map_mul, ← map_mul, hBi_comm i]
    exact commute_aeval_right hcomm_Q p
  let b : Fin n → K := fun i => Φe.symm (Pi.single i 1)
  have hΦ_b : ∀ i : Fin n, (ρ (b i)).mulVec e0Q = Pi.single i 1 := fun i =>
    Φe.apply_symm_apply (Pi.single i 1)
  have hBQ_col0 : ∀ i : Fin n, (BQ i).mulVec e0Q = Pi.single i 1 := fun i => by
    ext r
    have h := congrFun (hBi_col0 i) r
    dsimp only [e0Q]
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at h ⊢
    change ((Bmat i r 0 : ℤ) : ℚ) = (Pi.single i (1 : ℚ) : Fin n → ℚ) r
    rw [h]
    by_cases hri : r = i
    · subst hri; simp
    · simp [Pi.single_eq_of_ne hri]
  have hρ_b : ∀ i : Fin n, ρ (b i) = BQ i := by
    intro i
    ext r c
    have hmul : (ρ (b i)).mulVec (Pi.single c 1) = (BQ i).mulVec (Pi.single c 1) := by
      have hc : (Pi.single c 1 : Fin n → ℚ) = Φe (b c) := (Φe.apply_symm_apply _).symm
      rw [hc]
      change (ρ (b i)).mulVec ((ρ (b c)).mulVec e0Q) = (BQ i).mulVec ((ρ (b c)).mulVec e0Q)
      rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm (b i) (b c), map_mul, ← Matrix.mulVec_mulVec,
        hΦ_b i, ← hBQ_col0 i, Matrix.mulVec_mulVec, (hBQ_comm_ρ i (b c)).eq.symm,
        ← Matrix.mulVec_mulVec]
    have hr := congrFun hmul r
    simpa [Matrix.mulVec_single] using hr
  -- Step D: Integrality of `b i` (Cayley–Hamilton) and trace Gram matrix `Tmat`.
  have hρ_inj : Function.Injective ρ := by
    haveI : Nontrivial (Matrix (Fin n) (Fin n) ℚ) := by
      refine ⟨⟨1, 0, fun h => ?_⟩⟩
      have h00 := congrFun (congrFun h 0) 0
      simp at h00
    exact ρ.toRingHom.injective
  have hb_int : ∀ i : Fin n, IsIntegral ℤ (b i) := by
    intro i
    refine ⟨(Bmat i).charpoly, Matrix.charpoly_monic (Bmat i), ?_⟩
    apply hρ_inj
    rw [map_zero]
    have hch : aeval (Bmat i) (Bmat i).charpoly = 0 := Matrix.aeval_self_charpoly (Bmat i)
    have hchQ : aeval (BQ i) ((Bmat i).charpoly.map (Int.castRingHom ℚ)) = 0 := by
      rw [← map_aeval_int_matrix (Bmat i) (Bmat i).charpoly, hch]
      ext r c; simp
    have hcomp : ρ (eval₂ (algebraMap ℤ K) (b i) (Bmat i).charpoly) =
        aeval (ρ (b i)) ((Bmat i).charpoly.map (Int.castRingHom ℚ)) := by
      change ρ (aeval (b i) (Bmat i).charpoly) = _
      rw [← Polynomial.aeval_map_algebraMap ℚ (b i) (Bmat i).charpoly]
      change ρ (aeval (b i) ((Bmat i).charpoly.map (Int.castRingHom ℚ))) = _
      exact (Polynomial.aeval_algHom_apply ρ (b i) _).symm
    rw [hcomp, hρ_b i]
    exact hchQ
  have htrace_ρ : ∀ z : K, Algebra.trace ℚ K z = (ρ z).trace := by
    intro z
    have hconj : Φe.conj (Algebra.lmul ℚ K z) = (ρ z).mulVecLin := by
      apply LinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := Φe.surjective v
      change Φe (z * Φe.symm (Φe w)) = (ρ z).mulVec (Φe w)
      rw [Φe.symm_apply_apply]
      change (ρ (z * w)).mulVec e0Q = (ρ z).mulVec ((ρ w).mulVec e0Q)
      rw [map_mul, Matrix.mulVec_mulVec]
    rw [Algebra.trace_apply, ← LinearMap.trace_conj' (Algebra.lmul ℚ K z) Φe, hconj,
      Matrix.trace_mulVecLin_eq]
  -- Extract `trVec[i] = (Bmat i).trace`.
  have htrVec_eq : ∀ i : Fin n, trVec.getD i.val 0 = (Bmat i).trace := by
    intro i
    have hi : i.val < Bs.length := by rw [hBs_len]; exact i.isLt
    have hi_map : i.val < (Bs.map fun B => diagSum B 0 0).length := by simp [hi]
    have hi_tr : i.val < trVec.length := by rw [htrLen]; exact i.isLt
    have hget := congrArg (fun l : List ℤ => l.getD i.val 0) htr_diag
    rw [getD_eq_getElem_of_lt _ 0 hi_map, List.getElem_map] at hget
    rw [← hget]
    have hBi_eq : Blist i = Bs[i.val] := getD_eq_getElem_of_lt Bs [] hi
    rw [← hBi_eq]
    exact diagSum_eq_trace (checkBound_length (hBi_bnd i))
  -- Extract `Tmat i j = ∑ k, trVec[k] * Bmat i k j` from `htrace_rows`.
  have htrace_extract : ∀ (L : List (List (List ℤ))) (Trows : List (List ℤ)),
      checkTraceRows W trVec L Trows = true →
      ∀ (i : ℕ) (hi : i < L.length) (hiT : i < Trows.length),
        dot trVec (packRows W L[i]) = packVec W Trows[i] := by
    intro L Trows
    induction L generalizing Trows with
    | nil => intro _ i hi; simp at hi
    | cons B rest ih =>
        intro hc i hi hiT
        cases Trows with
        | nil => simp at hiT
        | cons trow trows =>
            simp only [checkTraceRows, Bool.and_eq_true, beq_iff_eq] at hc
            cases i with
            | zero => exact hc.1
            | succ i' =>
                exact ih trows hc.2 i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hiT)
  have hT_eq : ∀ i j : Fin n, Tmat i j = ∑ k : Fin n, (Bmat i k j) * (Bmat k).trace := by
    intro i j
    have hiB : i.val < Bs.length := by rw [hBs_len]; exact i.isLt
    have hiT : i.val < T.length := by rw [hTlen]; exact i.isLt
    have hrow_eq := htrace_extract Bs T htrace_rows i.val hiB hiT
    have hBi_eq : Blist i = Bs[i.val] := getD_eq_getElem_of_lt Bs [] hiB
    rw [← hBi_eq] at hrow_eq
    have hBi_len := checkBound_length (hBi_bnd i)
    have hBi_rows : ∀ r ∈ Blist i, r.length = n := fun r hr => checkBound_row_length (hBi_bnd i) hr
    rw [dot_eq_sum trVec (packRows W (Blist i)) htrLen (by rw [packRows_length, hBi_len]),
      packVec_eq_sum W T[i.val] (hTrows T[i.val] (List.getElem_mem hiT))] at hrow_eq
    have h1 : ∑ k : Fin n, trVec.getD k.val 0 * (packRows W (Blist i)).getD k.val 0 =
        ∑ c : Fin n, (∑ k : Fin n, trVec.getD k.val 0 * Bmat i k c) * W ^ c.val := by
      have hsub : ∀ k : Fin n, trVec.getD k.val 0 * (packRows W (Blist i)).getD k.val 0 =
          ∑ c : Fin n, trVec.getD k.val 0 * Bmat i k c * W ^ c.val := by
        intro k
        rw [packRows_getD W hBi_len hBi_rows k, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _; ring
      simp_rw [hsub]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
    rw [h1] at hrow_eq
    have hdiff : ∑ c : Fin n,
        ((∑ k : Fin n, trVec.getD k.val 0 * Bmat i k c) - Tmat i c) * W ^ c.val = 0 := by
      have hTget : ∀ c : Fin n, T[i.val].getD c.val 0 = Tmat i c := fun c => by
        unfold Tmat toMatrix
        rw [getD_eq_getElem_of_lt T [] hiT]
      simp_rw [hTget] at hrow_eq
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
    have hdiff_bnd : ∀ c : Fin n,
        |(∑ k : Fin n, trVec.getD k.val 0 * Bmat i k c) - Tmat i c| < W := by
      intro c
      have hs : |∑ k : Fin n, trVec.getD k.val 0 * Bmat i k c| ≤ (n : ℤ) * bndTr * bndB := by
        calc |∑ k : Fin n, trVec.getD k.val 0 * Bmat i k c|
            ≤ ∑ k : Fin n, |trVec.getD k.val 0 * Bmat i k c| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin n, (bndTr * bndB) := by
              apply Finset.sum_le_sum
              intro k _
              rw [abs_mul]
              exact mul_le_mul (checkVecBound_abs htr_bnd k) (checkBound_abs (hBi_bnd i) k c)
                (abs_nonneg _) hbndTr0
          _ = (n : ℤ) * bndTr * bndB := by simp [mul_assoc]
      have hTc : |Tmat i c| ≤ bndTA := checkBound_abs hT_bnd i c
      have htri := abs_sub (∑ k : Fin n, trVec.getD k.val 0 * Bmat i k c) (Tmat i c)
      linarith
    have hzero := pack1D_inj hW _ hdiff_bnd hdiff j
    have hEq : Tmat i j = ∑ k : Fin n, trVec.getD k.val 0 * Bmat i k j := by omega
    rw [hEq]
    apply Finset.sum_congr rfl
    intro k _
    rw [htrVec_eq k, mul_comm]
  -- Show `b i * b j = ∑ k, (Bmat i k j : ℚ) • b k` and hence `Algebra.trace ℚ K (b i * b j) = Tmat i j`.
  have hmul_b : ∀ i j : Fin n, b i * b j = ∑ k : Fin n, (Bmat i k j : ℚ) • b k := by
    intro i j
    apply Φe.injective
    rw [map_sum]
    ext r
    have h1 : Φe (b i * b j) r = (Bmat i r j : ℚ) := by
      change ((ρ (b i * b j)).mulVec e0Q) r = _
      rw [map_mul, ← Matrix.mulVec_mulVec, hΦ_b j, hρ_b i]
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
      rfl
    have h2 : (∑ k : Fin n, Φe ((Bmat i k j : ℚ) • b k)) r = (Bmat i r j : ℚ) := by
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · have hr : Φe (b r) r = 1 := by simp [b]
        rw [hr, mul_one]
      · intro k _ hkr
        have hk : Φe (b k) r = 0 := by
          simp [b, Pi.single_eq_of_ne (Ne.symm hkr)]
        rw [hk, mul_zero]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    rw [h1, h2]
  have htrace_mat : Algebra.traceMatrix ℚ b = Tmat.map (Int.castRingHom ℚ) := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hmul_b i j, map_sum]
    have hterm : ∀ k : Fin n,
        Algebra.trace ℚ K ((Bmat i k j : ℚ) • b k) = (Bmat i k j : ℚ) * ((Bmat k).trace : ℚ) := by
      intro k
      rw [map_smul, smul_eq_mul, htrace_ρ, hρ_b]
      simp [BQ, Matrix.trace, Matrix.diag]
    simp_rw [hterm]
    change ∑ k : Fin n, (Bmat i k j : ℚ) * ((Bmat k).trace : ℚ) = (Tmat i j : ℚ)
    rw [hT_eq i j]
    push_cast
    rfl
  -- Step E: `NumberField.discr K ∣ Tmat.det` and `Tmat.det ∣ d ^ n`.
  have hTA_eq : Tmat * Amat = d • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [dot_packCols_packRows hTlen hTrows hAlen hArows, ← pack2D_scalar_one n W W2 d] at hinv_pack
    refine pack2D_inj hW hW2 (fun r c => ?_) hinv_pack
    have h1 := abs_mul_entry_le hbndTA0 (checkBound_abs hT_bnd) (checkBound_abs hA_bnd) r c
    have h2 : |(d • (1 : Matrix (Fin n) (Fin n) ℤ)) r c| ≤ |d| := by
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [Matrix.one_apply_ne hrc]
    have htri := abs_sub ((Tmat * Amat) r c) ((d • (1 : Matrix (Fin n) (Fin n) ℤ)) r c)
    linarith
  have hdvd_T_dn : Tmat.det ∣ d ^ n := by
    refine ⟨Amat.det, ?_⟩
    have hdet := congrArg Matrix.det hTA_eq
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
    exact hdet.symm
  have hdvd_discr_T : NumberField.discr K ∣ Tmat.det := by
    let ω0 := NumberField.RingOfIntegers.basis K
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      have h1 := Module.finrank_eq_card_basis (NumberField.integralBasis K)
      rw [hfinrankK] at h1
      exact h1.symm
    let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n := Fintype.equivOfCardEq hcard
    let ω : Module.Basis (Fin n) ℤ (𝓞 K) := ω0.reindex e
    let ωQ : Fin n → K := fun k => (ω k : K)
    let bO : Fin n → 𝓞 K := fun i => ⟨b i, hb_int i⟩
    let C : Matrix (Fin n) (Fin n) ℤ := fun i k => ω.repr (bO i) k
    have hb_eq_mulVec : b = (C.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) *ᵥ ωQ := by
      ext i
      have hrepr : bO i = ∑ k : Fin n, C i k • ω k := (ω.sum_repr (bO i)).symm
      have hval := congrArg (algebraMap (𝓞 K) K) hrepr
      rw [map_sum] at hval
      change b i = ∑ k : Fin n, algebraMap (𝓞 K) K (C i k • ω k) at hval
      rw [hval]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      apply Finset.sum_congr rfl
      intro k _
      change ((C i k • ω k : 𝓞 K) : K) = algebraMap ℚ K (C i k : ℚ) * (ω k : K)
      simp [zsmul_eq_mul]
    have hdiscr_ωQ : Algebra.discr ℚ ωQ = (NumberField.discr K : ℚ) := by
      rw [NumberField.coe_discr K]
      have hωQ_eq : ωQ = (NumberField.integralBasis K) ∘ e.symm := by
        ext k
        simp [ωQ, ω, ω0, NumberField.integralBasis_apply, Module.Basis.reindex_apply]
      rw [hωQ_eq, Algebra.discr_reindex ℚ (NumberField.integralBasis K) e]
    have hdiscr_b : Algebra.discr ℚ b = (Tmat.det : ℚ) := by
      rw [Algebra.discr_def, htrace_mat]
      exact (RingHom.map_det (Int.castRingHom ℚ) Tmat).symm
    have hchange := Algebra.discr_of_matrix_mulVec ωQ (C.map (Int.castRingHom ℚ))
    rw [← hb_eq_mulVec, hdiscr_b, hdiscr_ωQ] at hchange
    have hdetC : (C.map (Int.castRingHom ℚ)).det = (C.det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) C).symm
    rw [hdetC] at hchange
    have hint : Tmat.det = C.det ^ 2 * NumberField.discr K := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, Int.cast_pow]
      exact hchange
    exact ⟨C.det ^ 2, by linarith⟩
  exact dvd_trans hdvd_discr_T hdvd_T_dn

end OrderCert

/-! ## 7. Maximal-order certificate data for `f₂₃`

Pasted verbatim from `compute/psl23-maximal-order/01-maximal-order.out.txt`. -/

namespace MaximalOrderData

def W : ℤ := 295147905179352825856
def W2 : ℤ := 56362808934785782620655415167470525914030964411108314940402423418609289689068355355971379591897745173403010078263747529856646401949852539644969848434700186501722593132609102394906926373262117075563330306831364144677433787178189964179613588058505555939250641616528896329618001580624087604790707070002646363767810376024580461947390375276158858357529962546338406854636102805723631292609311399696875316557143945391102311532165688506692261634047197324706752950818927815472385992693228752306187618995383028460736741376

-- Generated by compute/psl23-maximal-order/01-maximal-order.gp.txt
def dCert : ℤ := 31191279938
def trVec : List ℤ := [24,3,10,-5,-6,-6,6,-4,-8,5,5,7,1,-3,-8,-8,7,2,8,8,6,11,-8,6]
def f23CoeffsRev : List ℤ := [1,-3,-31736918,-93193240,397334588156280,15575077276599214,-2565536329766517720794,-251942006168606045041056,9374462732627321011564454618,1581961293959318386547524941312,-19887739265602643898735549371605760,-4777139427694499928985662670279284712,23983599687677260618277819709400953465084,7130079085153405316850773471693745326879740,-15363765038032982180292909169739661946854828740,-4792874537779029906965398727081898649453829343364,4770276793686236930134991338547402792833215311116220,1126989691927223119068999150551751904735368204640521880,-778443170015202904490542420810692251677970498768803908952,-80645596480030396143868404523621785015141210431088050067848,61147748026948165027990234826662216065665438288953733873093000,-1583762691583196572616100936718848899247377998673590848492387840,-1376061532465821834582120829507451852743664659993622369884616469216,119637890944300107302785419223439270020163993364235792284838875354040,-1004854847578073077040514069862155780231571628782661459360175650444200]
def xMat : List (List ℤ) := [
  [0,2645456,739017,-1181195,629518,1049817,895171,1215004,293807,103738,608807,362207,-222162,1321160,-1314875,624131,390854,-566346,106205,-590244,342458,1162743,1274636,64144],
  [1,-874,-195,-660,-463,-2362,1147,-1924,-2054,1467,-1278,-3827,-263,-2902,2321,-669,165,2706,-1346,1897,-2004,164,784,-2595],
  [0,-1632,-2275,490,-298,-322,-1699,38,1532,39,11,893,-1251,589,1605,1854,988,663,-1395,173,757,-322,5,1154],
  [0,144,1838,240,188,-678,742,-1136,-1534,1081,-787,-2386,-57,-1241,243,-1836,-343,726,-278,1041,-596,158,442,-1740],
  [0,-659,147,374,-646,-811,-275,-231,-744,445,-615,-961,637,-837,360,-820,-800,823,640,407,-692,-866,-1239,-516],
  [0,630,675,1112,-395,372,234,2178,701,74,977,2121,-424,1700,-1963,253,497,-2896,213,-620,255,58,-823,913],
  [0,1448,865,-1087,1303,-432,1810,790,-52,-326,981,268,-94,1705,-2280,-1080,521,-1836,375,-248,-195,-94,398,-913],
  [0,379,-1786,-71,-567,2946,-1330,-339,1174,-1169,1946,2375,259,-1064,-662,-194,-111,-541,285,-741,1302,230,-1476,2561],
  [0,-1071,-709,-814,837,-2597,1069,-1005,-41,155,-476,-2185,-1878,213,546,-815,1098,84,-1020,2369,-828,-514,-84,-1235],
  [0,2102,1809,346,92,1203,480,2684,243,-321,310,2238,1163,3080,-2457,849,-469,-3538,1402,-1631,55,126,401,-21],
  [0,-137,29,655,-1295,556,-537,812,-26,-415,-773,426,-291,-36,749,1770,-434,-452,-543,-220,171,287,395,799],
  [0,519,-400,279,-58,1906,-809,377,200,-1105,280,2175,-89,884,-526,958,18,-406,78,-536,1831,343,139,1939],
  [0,-473,-554,-1133,198,-2185,528,-615,-1005,639,-747,-2470,-456,-547,1077,-1007,51,1188,-277,2013,-1304,-699,-1025,-1541],
  [0,822,3256,954,344,-196,1148,1179,-751,800,-343,421,1028,1498,-1585,-643,-361,-1947,421,-1297,58,362,1277,-1184],
  [0,-714,73,192,-464,-677,-409,-815,-885,806,-805,-1283,227,-1332,1508,-353,-164,1894,-277,178,-107,-199,53,-552],
  [0,154,-460,-166,-1060,5,-305,576,-490,80,-31,-383,-296,-369,914,1126,-1150,262,483,-122,-244,-511,-609,-429],
  [0,-1256,-1830,420,-1124,357,-1407,-970,574,-245,-274,-679,-1185,-1830,1463,241,234,934,-1019,1657,-382,147,-963,1211],
  [0,63,216,224,-397,1429,-492,-619,-630,-998,-615,696,-144,-368,132,165,-27,-32,-16,-291,1218,449,477,1134],
  [0,-1024,-2089,-149,-1018,453,-918,-508,813,-327,363,351,-880,-1548,1660,1404,-124,816,-776,-234,209,-114,-540,927],
  [0,-826,-1839,240,-214,1353,-1914,-630,1261,-657,285,1790,337,-632,416,-37,1247,356,-411,-333,546,343,-760,1945],
  [0,-740,-845,-375,622,68,-659,-1181,407,-265,-75,-145,497,-779,385,-758,394,1684,14,123,-261,279,-37,260],
  [0,126,604,-354,673,331,-233,-1150,-728,99,-562,-696,1158,-254,186,-895,-85,1559,492,-561,434,24,959,-755],
  [0,-183,-922,76,-403,1259,-570,-727,762,-390,834,783,-602,-1219,511,334,-30,758,-36,-553,980,518,-383,1332],
  [0,-549,274,-397,-146,-1710,508,229,-734,260,-754,-1407,-166,-63,563,-149,-327,509,-82,196,-1015,-896,-142,-1474]
]
def bMat0 : List (List ℤ) := [
  [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
]
def bMat1 : List (List ℤ) := [
  [0,2645456,739017,-1181195,629518,1049817,895171,1215004,293807,103738,608807,362207,-222162,1321160,-1314875,624131,390854,-566346,106205,-590244,342458,1162743,1274636,64144],
  [1,-874,-195,-660,-463,-2362,1147,-1924,-2054,1467,-1278,-3827,-263,-2902,2321,-669,165,2706,-1346,1897,-2004,164,784,-2595],
  [0,-1632,-2275,490,-298,-322,-1699,38,1532,39,11,893,-1251,589,1605,1854,988,663,-1395,173,757,-322,5,1154],
  [0,144,1838,240,188,-678,742,-1136,-1534,1081,-787,-2386,-57,-1241,243,-1836,-343,726,-278,1041,-596,158,442,-1740],
  [0,-659,147,374,-646,-811,-275,-231,-744,445,-615,-961,637,-837,360,-820,-800,823,640,407,-692,-866,-1239,-516],
  [0,630,675,1112,-395,372,234,2178,701,74,977,2121,-424,1700,-1963,253,497,-2896,213,-620,255,58,-823,913],
  [0,1448,865,-1087,1303,-432,1810,790,-52,-326,981,268,-94,1705,-2280,-1080,521,-1836,375,-248,-195,-94,398,-913],
  [0,379,-1786,-71,-567,2946,-1330,-339,1174,-1169,1946,2375,259,-1064,-662,-194,-111,-541,285,-741,1302,230,-1476,2561],
  [0,-1071,-709,-814,837,-2597,1069,-1005,-41,155,-476,-2185,-1878,213,546,-815,1098,84,-1020,2369,-828,-514,-84,-1235],
  [0,2102,1809,346,92,1203,480,2684,243,-321,310,2238,1163,3080,-2457,849,-469,-3538,1402,-1631,55,126,401,-21],
  [0,-137,29,655,-1295,556,-537,812,-26,-415,-773,426,-291,-36,749,1770,-434,-452,-543,-220,171,287,395,799],
  [0,519,-400,279,-58,1906,-809,377,200,-1105,280,2175,-89,884,-526,958,18,-406,78,-536,1831,343,139,1939],
  [0,-473,-554,-1133,198,-2185,528,-615,-1005,639,-747,-2470,-456,-547,1077,-1007,51,1188,-277,2013,-1304,-699,-1025,-1541],
  [0,822,3256,954,344,-196,1148,1179,-751,800,-343,421,1028,1498,-1585,-643,-361,-1947,421,-1297,58,362,1277,-1184],
  [0,-714,73,192,-464,-677,-409,-815,-885,806,-805,-1283,227,-1332,1508,-353,-164,1894,-277,178,-107,-199,53,-552],
  [0,154,-460,-166,-1060,5,-305,576,-490,80,-31,-383,-296,-369,914,1126,-1150,262,483,-122,-244,-511,-609,-429],
  [0,-1256,-1830,420,-1124,357,-1407,-970,574,-245,-274,-679,-1185,-1830,1463,241,234,934,-1019,1657,-382,147,-963,1211],
  [0,63,216,224,-397,1429,-492,-619,-630,-998,-615,696,-144,-368,132,165,-27,-32,-16,-291,1218,449,477,1134],
  [0,-1024,-2089,-149,-1018,453,-918,-508,813,-327,363,351,-880,-1548,1660,1404,-124,816,-776,-234,209,-114,-540,927],
  [0,-826,-1839,240,-214,1353,-1914,-630,1261,-657,285,1790,337,-632,416,-37,1247,356,-411,-333,546,343,-760,1945],
  [0,-740,-845,-375,622,68,-659,-1181,407,-265,-75,-145,497,-779,385,-758,394,1684,14,123,-261,279,-37,260],
  [0,126,604,-354,673,331,-233,-1150,-728,99,-562,-696,1158,-254,186,-895,-85,1559,492,-561,434,24,959,-755],
  [0,-183,-922,76,-403,1259,-570,-727,762,-390,834,783,-602,-1219,511,334,-30,758,-36,-553,980,518,-383,1332],
  [0,-549,274,-397,-146,-1710,508,229,-734,260,-754,-1407,-166,-63,563,-149,-327,509,-82,196,-1015,-896,-142,-1474]
]
def bMat2 : List (List ℤ) := [
  [0,739017,3185717,938345,1305428,-637701,737714,55887,-803309,1092597,-1066259,-1137985,1053151,1109135,-1142994,-909876,-91783,1145179,367976,-634221,138393,117349,1673023,-641610],
  [0,-195,2481,731,1891,-1871,-367,-2145,-800,2752,-2669,-1468,156,2201,-267,-937,540,2046,-156,570,1249,-90,2982,-2742],
  [1,-2275,-2020,1449,-1072,-172,82,-1698,408,-101,1555,-847,-1388,-4751,1818,-151,-764,326,-1373,424,-1226,-1438,-2095,-39],
  [0,1838,2571,-832,1333,-899,603,-171,-507,1748,-2411,-1299,831,3784,-855,274,870,379,804,492,844,1374,3690,-2197],
  [0,147,-46,-158,291,-282,143,1302,-133,-866,786,458,33,802,-1084,607,135,-11,-557,649,-200,75,-492,1225],
  [0,675,-1634,-1398,-1265,223,185,2541,899,-184,1626,101,-172,-171,1508,512,344,-899,216,139,-681,-38,-2240,694],
  [0,865,1004,-1651,576,29,256,791,-207,430,-920,493,1326,2497,819,-381,479,270,1512,-1658,1150,351,1138,-1338],
  [0,-1786,-2896,373,-2521,1762,-2156,820,-76,-2200,-293,2814,1552,-1368,1382,1063,-53,-1638,-272,343,-861,-290,-3421,3636],
  [0,-709,1005,366,-446,-767,263,-1018,-1409,42,-2013,-1326,-819,-112,1520,549,-734,1017,114,-194,509,-803,764,-1668],
  [0,1809,-698,-1679,-77,1082,686,1779,763,-1339,2135,543,-778,393,-927,-225,418,-1835,14,-521,-676,454,-694,547],
  [0,29,-617,650,48,298,324,-521,457,56,978,-752,-1383,-1391,-190,-134,-526,-433,-80,1327,-275,-215,-751,460],
  [0,-400,-1211,133,-421,227,-62,-903,-468,-342,-542,1222,1074,-1022,635,-367,-535,-1184,564,1043,-431,-881,-1366,264],
  [0,-554,552,350,-48,-399,-504,461,-1402,-829,-1783,511,141,902,-110,122,-280,387,542,392,85,-310,-1013,18],
  [0,3256,2024,-2024,2085,-383,2074,464,324,2006,321,-1791,61,2654,-1407,-806,775,922,900,-804,1232,1001,3552,-2277],
  [0,73,821,252,915,-846,488,-653,34,1880,-710,-488,442,645,308,-811,764,893,437,234,458,2,1341,-829],
  [0,-460,-784,735,-289,-251,459,1020,731,-1776,1470,-390,-2257,-1014,-696,865,-365,-1545,-1074,1138,-1088,-739,-1732,410],
  [0,-1830,-1663,1447,-2023,418,-1447,228,227,-490,-306,29,-1000,-2182,2547,1146,-705,-619,-631,1255,-501,-634,-2756,1488],
  [0,216,112,-462,51,322,-252,-639,-375,-14,-1247,-488,498,591,779,-257,-357,-352,477,560,520,-418,83,-524],
  [0,-2089,-2226,1398,-1677,387,-473,-376,1045,-899,1586,368,-1447,-2721,1404,779,-409,-1093,-1181,849,-729,-506,-1829,1715],
  [0,-1839,-2536,938,-938,841,-1671,-656,-25,-749,409,2044,907,-2521,1796,-128,-426,-127,415,205,-822,-1049,-3541,1232],
  [0,-845,-139,-75,573,-233,-548,-832,-416,-239,-595,884,946,52,17,-409,490,904,323,-836,-384,323,-749,-365],
  [0,604,1921,-197,1588,105,301,-1498,-822,1093,-590,-588,2075,1242,-1644,-1275,396,1225,457,-1120,859,830,3026,-1773],
  [0,-922,-639,868,-414,-172,-95,-455,810,52,-369,699,-428,-512,810,429,492,-1004,10,268,-943,808,-120,1030],
  [0,274,554,-601,671,-783,237,739,-215,42,475,-981,-743,360,-491,-913,162,808,-237,-467,-232,-596,367,-246]
]
def bMat3 : List (List ℤ) := [
  [0,-1181195,938345,3548226,-542098,-158847,-274820,-248810,-95701,698862,9323,-11996,-149041,-1376103,177469,52709,-1343031,-359430,786717,976207,469375,-589864,-497684,625403],
  [0,-660,731,1745,-2082,1133,-4705,1043,835,2175,-2092,-443,45,1371,1680,-436,199,1000,33,-1185,2887,-1999,-878,1275],
  [0,490,1449,207,1770,-631,3220,-2321,-3329,-319,-4,-578,768,-3229,-2134,-2775,336,838,141,-473,-2595,-211,-44,-1336],
  [1,240,-832,-100,-2267,796,-3251,1839,2001,1230,-972,25,973,2837,1117,1498,629,-690,390,486,1401,224,609,1046],
  [0,374,-158,-153,1583,-148,469,1274,2139,354,2027,1211,-620,1576,194,1562,283,-1761,-628,760,846,1671,1200,498],
  [0,1112,-1398,-2322,535,197,1439,-761,627,-660,1430,-192,750,191,-293,816,35,-747,-505,2323,-2377,2335,1464,-1147],
  [0,-1087,-1651,-1152,-1773,1031,-1660,-599,959,-1160,-310,635,428,535,1678,1569,-462,-624,-169,-75,57,364,1116,-136],
  [0,-71,373,790,632,-516,442,1721,1494,89,211,1169,-347,654,448,1215,-181,-1650,356,212,-944,1798,243,-296],
  [0,-814,366,674,-1589,1695,-2045,-286,-1219,-703,-1521,141,764,-1505,1184,-185,-2057,1750,256,-2355,941,-1414,-139,17],
  [0,346,-1679,-2428,1175,-458,1342,-1356,223,-1053,1551,-476,-568,-514,249,-331,728,-464,-1007,1171,-1380,610,-19,-1403],
  [0,655,650,278,2276,-859,2070,-1594,-1576,574,617,-408,456,-406,-2169,-2183,691,1096,1368,947,-726,-152,-465,-378],
  [0,279,133,-560,-673,-296,571,20,-381,520,-322,-1958,-482,-2194,360,-1279,515,531,-1187,-274,-2254,-379,156,-269],
  [0,-1133,350,1642,-1031,836,-1590,54,-263,-350,-1381,864,-109,-131,787,630,-154,-340,401,-990,369,-80,-279,719],
  [0,954,-2024,-1578,-729,294,237,-1386,108,-186,621,-1855,-42,-35,-512,439,-134,1049,168,2118,-285,-826,737,-517],
  [0,192,252,960,142,204,-204,-206,466,1354,-89,-38,279,200,-191,-245,187,-359,482,786,265,-2,819,197],
  [0,-166,735,-453,2110,-1148,1788,-968,-1589,-979,-271,303,797,446,-1766,-1480,1275,-244,-428,53,-1155,106,84,-355],
  [0,420,1447,1045,848,-752,1137,255,-1531,507,-739,1584,930,1006,-1107,-395,1492,-627,929,-461,-558,1073,-304,143],
  [0,224,-462,-624,-482,154,-328,-398,-54,-75,-126,-1180,282,-327,-342,-610,-121,433,-160,454,-1522,-517,247,-904],
  [0,-149,1398,1040,1895,-1172,1950,-4,-1080,-265,607,976,1023,661,-1679,-1478,-219,-75,1586,-21,-59,95,-543,41],
  [0,240,938,883,305,396,527,-154,-1339,245,-305,-495,-214,-1690,13,-1107,-268,512,242,-273,-1745,485,-369,-75],
  [0,-375,-75,949,-845,195,-735,1403,766,7,-64,912,-1851,-144,1192,678,230,-1235,215,-1432,1240,36,-1656,856],
  [0,-354,-197,497,-824,870,-1194,224,831,691,489,-759,-347,-650,792,313,-306,-285,-807,-581,1219,-633,616,-259],
  [0,76,868,786,964,-902,1095,1003,139,-141,-503,571,-280,673,-596,58,-16,-434,746,379,-1124,760,-375,445],
  [0,-397,-601,-76,1431,-120,896,-1664,-416,-1097,891,1080,70,525,-795,137,-163,-575,581,584,757,-640,277,-577]
]
def bMat4 : List (List ℤ) := [
  [0,629518,1305428,-542098,3579766,-1559855,1394858,-435559,655698,594994,255073,-145026,-52251,1982679,-1280465,-792950,719982,861706,522335,-103747,-50889,-267730,1096719,-1688955],
  [0,-463,1891,-2082,-181,-2684,110,540,-245,993,-1676,-1722,236,430,89,-2694,844,1314,-3356,-2415,-522,-900,996,-887],
  [0,-298,-1072,1770,857,-187,862,62,532,-1641,-478,-352,-3070,1086,686,3692,-731,-1154,-292,3292,544,-1414,173,1432],
  [0,188,1333,-2267,-285,-809,430,10,-189,1211,836,-1073,844,-753,719,-2056,95,1869,-1484,-3187,481,524,739,-1700],
  [1,-646,291,1583,1381,-13,739,-540,-358,-506,1890,693,1564,-205,-1950,-864,-1041,-44,2317,1681,-1134,657,-300,281],
  [0,-395,-1265,535,90,96,865,120,443,-363,1126,1448,-263,-133,1112,1996,121,-258,2433,223,693,-164,-1749,-964],
  [0,1303,576,-1773,919,-736,881,703,204,1804,421,228,927,1193,1031,-423,1393,1609,802,-1791,1001,462,-307,-2229],
  [0,-567,-2521,632,-1262,2930,-932,-1266,-436,-2012,1240,1370,252,-1387,505,782,-2145,-1806,1432,2667,1464,-529,-2531,2256],
  [0,837,-446,-1589,-723,-767,245,327,114,1144,-739,-1417,-2038,-482,2074,1003,793,1582,-1605,-1109,1040,-853,-443,-1198],
  [0,92,-77,1175,318,265,30,228,429,-25,-150,1556,424,454,-995,778,470,-498,2024,74,-506,743,279,317],
  [0,-1295,48,2276,-213,-13,570,-141,204,-1211,280,-31,-737,-537,-84,1336,-722,-2009,-569,1747,-1006,57,888,1094],
  [0,-58,-421,-673,-282,320,-1091,236,-1071,-465,-2130,875,611,1092,998,-384,-49,182,-210,158,1263,-1406,-843,2265],
  [0,198,-48,-1031,765,-661,519,397,-479,232,1047,-423,529,-8,-463,-1126,-46,1546,-315,-273,243,-496,-952,-597],
  [0,344,2085,-729,-122,-908,747,227,-440,1494,-467,77,1067,-373,639,-892,1039,1340,-330,-3674,27,975,1255,-2320],
  [0,-464,915,142,1164,-1455,1271,123,253,412,744,-80,89,569,319,-952,213,-49,-168,-170,-159,-452,318,-737],
  [0,-1060,-289,2110,708,-334,122,-269,1073,-429,1123,-685,-1409,-563,-1062,429,-318,-590,541,2235,-1105,-518,-960,132],
  [0,-1124,-2023,848,-852,1074,259,-1005,363,-1852,850,-458,-1761,-1554,1118,2138,-1880,-1097,-4,2628,238,-1062,-1227,813],
  [0,-397,51,-482,-746,92,-242,-359,-347,-95,-1393,109,-90,68,1328,265,130,-275,-863,-455,1287,-661,-659,204],
  [0,-1018,-1677,1895,-569,1178,-282,-1056,1108,-886,288,43,-1981,-918,477,1723,-407,-2786,-3,3318,-652,281,-102,1382],
  [0,-214,-938,305,76,832,55,159,-879,-1495,-363,1029,350,109,284,796,-936,-384,974,1109,811,-1193,-1226,2030],
  [0,622,573,-845,407,477,-416,163,-704,121,-525,-554,1514,538,-701,-909,-431,1343,179,-536,260,63,230,-372],
  [0,673,1588,-824,1016,-158,198,160,-486,704,-19,-230,2056,1510,-1703,-1978,534,815,462,-1460,-16,1716,1433,-607],
  [0,-403,-414,964,-308,916,-270,-1510,26,226,396,-99,-328,-1029,313,-589,-555,-1286,267,1255,105,60,593,890],
  [0,-146,671,1431,1246,-1595,930,247,621,973,1041,219,-79,-128,-1153,-298,491,-214,687,736,-2037,533,662,-964]
]
def bMat5 : List (List ℤ) := [
  [0,1049817,-637701,-158847,-1559855,4057447,-1249042,67959,-80608,-1073803,1067724,849286,703466,-1283021,-195846,426064,-1413523,-684075,485589,-940546,1361816,1583134,381529,1087105],
  [0,-2362,-1871,1133,-2684,-642,-856,314,-990,1035,2,-2554,-1128,-2579,3898,2795,-1834,2477,-1360,2247,-164,910,-1360,-1583],
  [0,-322,-172,-631,-187,-227,1006,-1272,-898,949,1883,-407,1348,-1995,-1657,-2702,1491,1305,673,-1487,-1518,1629,-286,-1617],
  [0,-678,-899,796,-809,-755,-659,1205,676,-29,-540,-927,-1771,401,1405,1886,-712,-573,-1783,3016,-240,-390,-546,638],
  [0,-811,-282,-148,-13,-1409,-681,-20,318,1308,-1300,-850,-283,409,2230,158,57,-52,-317,226,352,-820,-117,-748],
  [1,372,223,197,96,-1142,777,-55,-49,-480,-705,1037,-730,1875,-2401,-881,2092,-2760,-668,943,-665,-512,677,1874],
  [0,-432,29,1031,-736,-300,19,422,125,-1104,-553,855,-1110,1176,-1133,705,-179,-2010,-513,1702,315,-263,-398,2680],
  [0,2946,1762,-516,2930,1505,-146,1472,2186,240,1770,2720,283,2204,-2611,-1533,1511,-176,1519,-3874,1714,341,1799,573],
  [0,-2597,-767,1695,-767,-2357,41,-6,-71,677,154,-940,-1655,-582,510,-387,-115,457,-378,2170,-146,-196,-1870,143],
  [0,1203,1082,-458,265,289,408,116,-143,-49,-1253,382,1507,1653,-987,-267,326,-2186,1088,-61,-483,172,157,369],
  [0,556,298,-859,-13,94,622,-247,-937,39,163,-512,944,-791,-393,-448,223,1002,-77,-932,-1148,329,649,-1174],
  [0,1906,227,-296,320,2377,1445,374,560,-1086,3044,1436,425,283,-3454,-178,1236,-840,1419,-1813,767,2743,800,-309],
  [0,-2185,-399,836,-661,-2774,-486,-843,-842,1591,-1649,-2250,-1383,-1109,2980,275,-806,1535,-1153,2022,-774,-1414,-880,-968],
  [0,-196,-383,294,-908,-634,527,543,-447,-1285,-1305,-399,-47,1351,-746,1283,-22,-2413,-979,2785,-1226,-530,-208,1368],
  [0,-677,-846,204,-1455,340,-509,-161,-790,102,109,-1125,175,-1208,1054,784,-619,701,-460,520,59,662,-234,-318],
  [0,5,-251,-1148,-334,-1383,523,-931,-1567,1114,-1459,-1220,483,-785,1607,80,-117,1255,77,74,-1247,-350,213,-1123],
  [0,357,418,-752,1074,-338,-66,-447,-118,703,360,-93,-181,-421,-969,-1531,1520,1736,-1006,-1066,-1228,574,1356,-861],
  [0,1429,322,154,92,866,876,1053,55,-1029,1132,1455,-200,842,-2518,285,1061,-337,769,-653,150,1302,568,1324],
  [0,453,387,-1172,1178,-354,40,-292,-262,817,439,-244,1018,-725,-49,-1251,37,2484,668,-2167,-562,-140,545,-1612],
  [0,1353,841,396,832,2297,-20,-328,761,-530,1496,1971,631,359,-2678,-1150,1443,-513,1078,-2231,855,1795,1277,543],
  [0,68,-233,195,477,1202,-975,-88,1233,-344,386,811,-1123,-1060,780,74,-888,228,-724,-495,726,-415,289,748],
  [0,331,105,870,-158,79,-431,731,547,-161,-544,715,-1306,-578,1368,1203,-1185,52,-405,674,912,-1586,-850,1784],
  [0,1259,-172,-902,916,1872,19,461,441,-1140,1645,1411,557,571,-1490,-169,643,412,1005,-2330,1234,688,389,-282],
  [0,-1710,-783,-120,-1595,-1055,129,-622,-1047,241,-1406,-2067,-360,-837,2082,1075,-851,549,-963,1722,-453,151,-736,-334]
]
def bMat6 : List (List ℤ) := [
  [0,895171,737714,-274820,1394858,-1249042,3427380,-321181,-255452,-457201,1055011,-74138,-908797,976082,-1692623,933292,664456,-534500,207119,376228,-354611,446735,1374901,-985697],
  [0,1147,-367,-4705,110,-856,927,-1622,-422,-450,-2132,-1937,385,597,-819,-2073,2555,1515,-317,-2382,-304,378,2392,-296],
  [0,-1699,82,3220,862,1006,-715,-314,329,-362,604,650,-939,-1478,1673,875,-2348,1350,899,-108,2182,-1344,-1061,542],
  [0,742,603,-3251,430,-659,608,-746,162,-366,-1375,-522,228,2076,-986,-733,1816,434,-114,-1772,633,730,2151,-347],
  [0,-275,143,469,739,-681,1196,-554,-599,-181,910,385,1828,726,-904,-205,2,-726,1396,2070,-1820,691,262,57],
  [0,234,185,1439,865,777,512,2682,2045,-1297,3152,2328,-1374,1150,-453,2985,-2613,-2006,-132,545,1750,-828,-1957,-316],
  [1,1810,256,-1660,881,19,420,1324,1496,189,990,-576,-472,1629,-729,801,583,-1507,-1131,164,-121,-4,123,-2456],
  [0,-1330,-2156,442,-932,-146,697,-408,-912,-2401,963,1439,-276,-1139,-780,1437,-150,-718,-823,2684,-1727,-406,-2295,1761],
  [0,1069,263,-2045,245,41,295,-910,-387,-454,-1490,-2103,-472,-154,36,-579,1494,693,-1525,-425,-601,-469,683,-1559],
  [0,480,686,1342,30,408,167,2066,494,141,2138,1553,114,1219,-525,1193,-1900,-2507,327,-222,299,-406,-470,-930],
  [0,-537,324,2070,570,622,-62,12,90,242,400,992,-376,-474,246,246,-1340,26,1576,71,1263,76,-239,1008],
  [0,-809,-62,571,-1091,1445,-1844,946,-715,-1005,-601,491,-382,-913,537,16,-1154,1530,-964,-1184,1456,-884,-967,2471],
  [0,528,-504,-1590,519,-486,531,-294,-367,-677,-731,-778,551,46,-252,-879,609,70,629,389,-1026,-452,-699,-420],
  [0,1148,2074,237,747,527,-465,1010,1246,1819,132,404,-536,1546,-70,355,-683,-514,141,-2421,2470,195,1404,-1829],
  [0,-409,488,-204,1271,-509,406,-1236,-305,-234,-713,-547,252,63,-311,-194,-107,1684,766,-101,451,-256,543,-334],
  [0,-305,459,1788,122,523,-266,868,-6,403,920,335,415,-450,1228,145,-1803,-370,1372,-5,656,-789,-1107,-246],
  [0,-1407,-1447,1137,259,-66,593,-57,761,-2112,1129,661,-1538,-1293,645,1055,-1531,246,784,1306,1230,-1078,-2291,1536],
  [0,-492,-252,-328,-242,876,-1031,-206,311,-781,-542,-211,-1251,-744,1201,489,-641,1051,-1015,-834,1795,-712,-345,155],
  [0,-918,-473,1950,-282,40,46,-367,-429,-105,723,256,-7,-1302,630,552,-459,-199,55,1479,-468,-10,-909,879],
  [0,-1914,-1671,527,55,-20,-156,-166,-401,-2047,631,331,-883,-2103,644,18,-913,1675,-469,610,80,-1358,-2324,2022],
  [0,-659,-548,-735,-416,-975,287,-1329,-1330,-525,-1365,-857,360,-466,-120,-895,1787,1452,-304,448,-1460,-15,-335,463],
  [0,-233,301,-1194,198,-431,-27,-1951,-1113,519,-1295,-1183,1179,7,-312,-1646,1299,1412,-44,-747,-715,512,2339,-639],
  [0,-570,-95,1095,-270,19,130,-686,-307,59,-1,42,-473,-1130,-181,1,177,413,-262,885,-818,1175,259,1301],
  [0,508,237,896,930,129,96,-509,295,837,783,447,911,243,-341,-451,-196,-1439,1457,680,-541,425,652,-1572]
]
def bMat7 : List (List ℤ) := [
  [0,1215004,55887,-248810,-435559,67959,-321181,3597374,1448738,-67125,720253,940148,-735945,1499327,-43021,1183192,-35182,-1221914,-360833,-449835,697141,240733,-973835,1527367],
  [0,-1924,-2145,1043,540,314,-1622,-3363,-752,-246,-803,677,4,-3255,1071,-1557,-1061,953,2751,1749,-222,-1187,-2750,-991],
  [0,38,-1698,-2321,62,-1272,-314,1347,1271,-1389,-1532,725,-356,4961,361,3829,3195,-905,-3045,1132,-120,763,2376,1371],
  [0,-1136,-171,1839,10,1205,-746,-2775,-1927,-60,-742,306,200,-4447,-61,-2877,-1866,945,3015,214,-217,-1336,-2984,-874],
  [0,-231,1302,1274,-540,-20,-554,375,-21,1305,217,-1809,-136,-2120,979,-1458,-2089,1665,435,-1071,622,-890,-1091,-684],
  [0,2178,2541,-761,120,-55,2682,1869,-928,665,1332,-993,-117,987,-1982,-439,779,-69,-1624,-2010,-696,526,1700,-349],
  [0,790,791,-599,703,422,1324,-432,-1836,-473,158,-97,656,-494,-1484,-1530,405,-171,392,-1498,-1024,-1056,448,-1571],
  [1,-339,820,1721,-1266,1472,-408,488,1986,1160,765,-729,-1174,-1642,1604,552,-1450,-51,-1077,-1101,2118,1355,1335,1240],
  [0,-1005,-1018,-286,327,-6,-910,-502,212,-965,-430,122,-36,22,1166,86,-138,-469,-84,858,343,-674,-100,-426],
  [0,2684,1779,-1356,228,116,2066,2738,-583,198,2353,-325,773,2256,-2193,-71,-61,-1910,-1204,-1863,-541,-439,1513,-1191],
  [0,812,-521,-1594,-141,-247,12,253,217,-227,-1021,465,-268,2349,-585,1282,1504,-386,-454,804,-46,878,370,855],
  [0,377,-903,20,236,374,946,-479,1269,-1067,293,1383,-1401,1596,-450,2748,778,-2245,-805,1330,336,1262,1967,45],
  [0,-615,461,54,397,-843,-294,-1110,-365,490,-1427,-986,462,-37,601,-551,94,693,867,378,-394,-135,332,-1368],
  [0,1179,464,-1386,227,543,1010,-418,-2104,-135,833,828,1314,-517,-2425,-2352,486,-537,1328,-797,-1772,-548,-1595,-848],
  [0,-815,-653,-206,123,-161,-1236,-1219,-131,561,-1652,-26,208,-797,1053,-928,412,1476,1276,150,-149,-147,-1129,-148],
  [0,576,1020,-968,-269,-931,868,576,-838,-229,102,-862,1086,1632,-652,539,209,-228,-949,-235,-727,-257,1026,-1077],
  [0,-970,228,255,-1005,-447,-57,-976,-418,-386,-1613,-1037,-294,208,882,883,926,1256,-1288,1013,263,810,939,1553],
  [0,-619,-639,-398,-359,1053,-206,-2040,-990,-1294,-585,28,-170,-1019,275,-83,259,115,-481,576,101,-18,418,284],
  [0,-508,-376,-4,-1056,-292,-367,833,968,147,131,-424,-550,440,1659,1453,77,36,-1868,56,1084,402,529,1263],
  [0,-630,-656,-154,159,-328,-166,-862,1914,183,74,-24,-918,889,1124,1718,1242,225,-1559,482,846,1309,2041,42],
  [0,-1181,-832,1403,163,-88,-1329,67,1891,540,532,170,-639,-853,1609,310,-823,724,618,430,1437,60,-632,456],
  [0,-1150,-1498,224,160,731,-1951,-1132,85,-594,-324,480,409,-1452,938,-939,-739,483,1172,-38,263,-1060,-1296,-601],
  [0,-727,-455,1003,-1510,461,-686,423,1030,184,103,532,-525,-1178,1026,807,-607,65,-492,614,715,932,-746,2172],
  [0,229,739,-1664,247,-622,-509,86,-1538,299,-717,-1351,1467,455,-180,-2116,706,1625,-95,-1597,-761,-1190,116,-1033]
]
def bMat8 : List (List ℤ) := [
  [0,293807,-803309,-95701,655698,-80608,-255452,1448738,3584850,887569,1775754,580355,-1823312,916935,867237,853740,203747,-1799047,-276244,165427,782480,851330,2259,-369053],
  [0,-2054,-800,835,-245,-990,-422,-752,1965,1243,968,-2403,-2210,-3208,2059,-1792,212,-351,-1558,-204,-1578,-428,-132,-1069],
  [0,1532,408,-3329,532,-898,329,1271,-629,-1719,-2365,1309,1896,7138,-1652,2247,2410,-1158,-238,1945,189,1363,2007,968],
  [0,-1534,-507,2001,-189,676,162,-1927,-177,986,1709,-1677,-2272,-6385,1821,-1747,-1475,2147,-753,-2244,-276,-1198,-923,-1158],
  [0,-744,-133,2139,-358,318,-599,-21,330,1162,375,-346,-296,-2512,1519,-1106,-2277,639,1800,-250,826,-1115,-1872,-482],
  [0,701,899,627,443,-49,2045,-928,-3529,-1677,-643,1273,681,-214,-2564,1052,-108,1464,659,-501,239,-1010,-752,83],
  [0,-52,-207,959,204,125,1496,-1836,-2026,-918,909,-1102,-1343,-3307,-1021,363,-141,1491,-824,-887,-949,-1641,-327,-1307],
  [0,1174,-76,1494,-436,2186,-912,1986,1421,-539,1426,1015,-1377,-552,66,683,-3099,-1240,1491,686,3247,-463,-1999,1768],
  [1,-41,-1409,-1219,114,-71,-387,212,1095,536,1389,-226,-636,-498,1386,546,419,746,-939,-808,972,87,251,-590],
  [0,243,763,223,429,-143,494,-583,-1812,-128,-738,928,2176,842,-1402,10,-11,445,819,-686,-216,-623,491,-673],
  [0,-26,457,-1576,204,-937,90,217,-299,-472,-1503,973,1908,3316,-1000,332,1780,-695,-621,711,-933,1099,1082,406],
  [0,200,-468,-381,-1071,560,-715,1269,688,-1388,189,355,-1150,1409,-597,1461,892,-1171,-1102,438,220,264,84,2116],
  [0,-1005,-1402,-263,-479,-842,-367,-365,1101,890,1162,-1176,-631,-1461,1474,-156,223,370,-852,379,-735,-610,-545,-782],
  [0,-751,324,108,-440,-447,1246,-2104,-1905,-415,-50,-125,-1,-2086,-452,272,1220,696,-1017,-1539,-2149,120,655,-1358],
  [0,-885,34,466,253,-790,-305,-131,680,-171,88,-769,-906,-399,220,-174,-67,-75,-529,363,-524,-406,-764,-437],
  [0,-490,731,-1589,1073,-1567,-6,-838,-1125,681,-1705,465,3562,3271,-914,-1745,1644,526,464,661,-856,-38,466,-833],
  [0,574,227,-1531,363,-118,761,-418,-1357,-1367,-991,395,1308,1802,-1617,408,388,895,-290,1361,-249,434,414,779],
  [0,-630,-375,-54,-347,55,311,-990,-371,-1026,167,201,-690,-447,-541,424,1273,-320,-1227,-128,-338,-135,254,392],
  [0,813,1045,-1080,1108,-262,-429,968,-6,-77,-1517,650,1609,3283,-943,-321,-29,-454,338,1183,869,562,154,462],
  [0,1261,-25,-1339,-879,761,-401,1914,428,-1606,-301,719,-86,2636,-795,1727,269,-1200,-231,962,1141,592,217,2154],
  [0,407,-416,766,-704,1233,-1330,1891,2780,724,1358,-704,-1606,-769,1667,630,-1920,-731,192,413,1536,282,-64,703],
  [0,-728,-822,831,-486,547,-1113,85,1958,522,983,-737,-1663,-1510,1702,-464,-476,-952,106,-498,94,-103,-112,-429],
  [0,762,810,139,26,441,-307,1030,773,185,163,399,15,1219,-749,-35,-487,-602,261,660,1358,780,-3,1301],
  [0,-734,-215,-416,621,-1047,295,-1538,-895,382,-521,48,1511,14,-213,-814,717,517,30,60,-1349,-321,437,-1813]
]
def bMat9 : List (List ℤ) := [
  [0,103738,1092597,698862,594994,-1073803,-457201,-67125,887569,3754149,-113577,-1264270,567417,-124584,1419353,-1556925,793838,1084646,241866,-377760,40264,579449,1038472,-1409361],
  [0,1467,2752,2175,993,1035,-450,-246,1243,3452,376,-555,1231,519,572,-351,1147,-663,-1091,-971,1259,912,3638,-2182],
  [0,39,-101,-319,-1641,949,-362,-1389,-1719,-1136,-1777,-426,639,-284,47,-633,-747,-1321,1093,1870,-1286,172,-619,999],
  [0,1081,1748,1230,1211,-29,-366,-60,986,3744,1046,-1350,995,-245,889,-227,1200,1036,-1660,-1412,847,617,2928,-2545],
  [0,445,-866,354,-506,1308,-181,1305,1162,-72,1123,1773,-280,-25,-44,-78,-103,-565,1098,-498,1053,527,-292,1580],
  [0,74,-184,-660,-363,-480,-1297,665,-1677,-717,-1299,-346,1332,-278,-1428,-476,397,1199,-100,182,-2318,-155,-1776,963],
  [0,-326,430,-1160,1804,-1104,189,-473,-918,-1331,816,-608,523,-57,-2188,-502,-273,2419,-878,-1965,-394,-1162,398,-948],
  [0,-1169,-2200,89,-2012,240,-2401,1160,-539,-1266,-1475,-489,-1067,-834,2242,722,-2405,-1001,331,3111,-144,-1228,-4792,2115],
  [0,155,42,-703,1144,677,-454,-965,536,-173,708,368,387,-145,-3,-264,-415,529,174,-1953,906,-157,967,-822],
  [1,-321,-1339,-1053,-25,-49,141,198,-128,-1765,69,1196,-824,-16,-1411,-103,1392,166,-41,-447,-1472,469,-942,605],
  [0,-415,56,574,-1211,39,242,-227,-472,-164,-677,-28,332,-244,282,343,352,-1034,-505,917,-778,353,200,701],
  [0,-1105,-342,520,-465,-1086,-1005,-1067,-1388,-226,-1462,-1431,683,-885,692,183,-1513,186,-378,2447,-1148,-1788,-2069,-521],
  [0,639,-829,-350,232,1591,-677,490,890,-672,1534,1978,38,126,-666,-304,794,-622,101,-1124,287,723,-434,720],
  [0,800,2006,-186,1494,-1285,1819,-135,-415,1191,787,-1114,747,349,-1852,268,1739,1927,-2187,-2176,-16,314,3875,-1597],
  [0,806,1880,1354,412,102,-234,561,-171,911,672,-1172,644,-201,-1426,-130,-461,706,-1458,19,402,-346,1374,-109],
  [0,80,-1776,-979,-429,1114,403,-229,681,-1424,609,2487,-552,601,-926,-498,1728,-1697,997,-104,-699,1175,-296,1380],
  [0,-245,-490,507,-1852,703,-2112,-386,-1367,137,-2383,-523,1113,-323,1059,-150,-151,-940,429,2339,-1891,368,-2056,1154],
  [0,-998,-14,-75,-95,-1029,-781,-1294,-1026,577,-1513,-1378,943,-372,973,-97,157,215,-1126,696,-1048,-728,5,-1032],
  [0,-327,-899,-265,-886,817,-105,147,-77,-2319,-846,723,-1372,250,-377,910,-1062,-1587,441,1447,372,-50,-1526,2159],
  [0,-657,-749,245,-1495,-530,-2047,183,-1606,-411,-2671,-717,472,-240,1402,91,-833,-1055,560,2966,-2260,-613,-3517,271],
  [0,-265,-239,7,121,-344,-525,540,724,222,-429,85,-366,542,1327,-238,-763,-677,1602,305,-97,312,-1411,-658],
  [0,99,1093,691,704,-161,519,-594,522,2158,965,-1298,680,-168,740,-669,-223,854,-10,-776,1431,-149,2169,-2280],
  [0,-390,52,-141,226,-1140,59,184,185,-483,-1273,-950,-1449,786,876,868,-771,-485,142,1611,-348,-138,-1548,119],
  [0,260,42,-1097,973,241,837,299,382,-1032,1083,1359,350,642,-1363,-739,1056,605,317,-2435,274,-163,1062,243]
]
def bMat10 : List (List ℤ) := [
  [0,608807,-1066259,9323,255073,1067724,1055011,720253,1775754,-113577,4360759,511220,-878424,-906844,-696232,446066,-987936,-948071,116643,-235366,984126,824885,-64126,-434866],
  [0,-1278,-2669,-2092,-1676,2,-2132,-803,968,376,-3702,-1480,-502,-1623,1638,293,1919,2524,354,-1705,-238,346,-587,-48],
  [0,11,1555,-4,-478,1883,604,-1532,-2365,-1777,766,73,1919,469,-1495,-1106,-1510,-266,1400,1344,732,1712,167,640],
  [0,-787,-2411,-972,836,-540,-1375,-742,1709,1046,-1838,361,-1732,-786,647,138,1931,2448,62,-1568,527,-943,-391,330],
  [0,-615,786,2027,1890,-1300,910,217,375,1123,1435,-483,794,-109,596,-281,-1334,-309,1177,1097,-447,-271,557,-796],
  [0,977,1626,1430,1126,-705,3152,1332,-643,-1299,2610,2386,-327,1625,-2759,1166,-435,-2670,-881,-57,-306,-547,1068,-9],
  [0,981,-920,-310,421,-553,990,158,909,816,1355,326,-1544,-367,-1038,169,1551,-749,-829,-172,-1243,-472,-346,-967],
  [0,1946,-293,211,1240,1770,963,765,1426,-1475,2871,678,-3475,610,-386,848,-2025,-2051,121,1992,2581,52,-162,1480],
  [0,-476,-2013,-1521,-739,154,-1490,-430,1389,708,715,-934,-909,-1395,1398,-1015,1056,1463,-1390,-572,604,-175,-1494,-342],
  [0,310,2135,1551,-150,-1253,2138,2353,-738,69,2253,1181,1949,1385,-1060,874,-1174,-3103,-677,-997,-1494,-388,448,-1480],
  [1,-773,978,617,280,163,400,-1021,-1503,-677,-1998,1593,2586,1196,-1436,202,446,-463,1525,319,-977,1497,1417,638],
  [0,280,-542,-322,-2130,3044,-601,293,189,-1462,1590,133,-1276,-775,-530,475,-74,-291,-707,-885,1694,1599,146,1992],
  [0,-747,-1783,-1381,1047,-1649,-731,-1427,1162,1534,-175,-1367,-685,-866,1623,-1097,1130,1765,236,419,-1175,-777,-1077,-1181],
  [0,-343,321,621,-467,-1305,132,833,-50,787,-2542,1822,1000,1635,-1284,1871,2231,-1034,-393,-1609,-1580,-270,1185,-667],
  [0,-805,-710,-89,744,109,-713,-1652,88,672,-1669,-43,745,-130,54,-240,680,1548,2091,152,157,861,385,-310],
  [0,-31,1470,-271,1123,-1459,920,102,-1705,609,754,-335,2740,1237,107,-916,-615,612,51,11,-959,-364,297,-1061],
  [0,-274,-306,-739,850,360,1129,-1613,-991,-2383,555,369,-441,137,-845,-252,-236,573,-310,1420,526,344,435,1288],
  [0,-615,-1247,-126,-1393,1132,-542,-585,167,-1513,-512,803,-1453,-782,23,1236,1039,217,-1311,-445,634,404,225,1576],
  [0,363,1586,607,288,439,723,131,-1517,-846,730,-466,1287,462,233,-387,-1961,-575,94,1479,622,359,454,405],
  [0,285,409,-305,-363,1496,631,74,-301,-2671,724,29,-1144,468,-791,111,-480,-874,140,1019,848,1393,502,2090],
  [0,-75,-595,-64,-525,386,-1365,532,1358,-429,-311,-848,-2281,-1093,1722,-184,-595,263,-319,475,582,-470,-1025,1006],
  [0,-562,-590,489,-19,-544,-1295,-324,983,965,-1078,-689,-1408,-1482,1502,-234,-180,1465,40,117,302,-1533,-371,807],
  [0,834,-369,-503,396,1645,-1,103,163,-1273,986,418,-858,774,-378,221,-304,-516,421,946,1327,1379,57,1132],
  [0,-754,475,891,1041,-1406,783,-717,-521,1083,99,195,2457,372,-441,-218,543,-98,1061,372,-1814,821,581,-2121]
]
def bMat11 : List (List ℤ) := [
  [0,362207,-1137985,-11996,-145026,849286,-74138,940148,580355,-1264270,511220,3488084,98742,1166648,-870227,803922,494869,-2198223,1153943,-382722,627073,526787,-744084,1800471],
  [0,-3827,-1468,-443,-1722,-2554,-1937,677,-2403,-555,-1480,-526,-539,-1811,4493,-1340,-397,4089,-1352,-1409,1651,-3915,-5244,1578],
  [0,893,-847,-578,-352,-407,650,725,1309,-426,73,48,-936,1859,-1020,1436,919,-2217,-178,2221,-1316,1495,2387,880],
  [0,-2386,-1299,25,-1073,-927,-522,306,-1677,-1350,361,498,-534,-2602,1601,-1274,-258,1744,-1253,-1591,642,-2391,-4044,1272],
  [0,-961,458,1211,693,-850,385,-1809,-346,1773,-483,-1033,975,-808,1120,-1206,-867,702,2011,801,-970,235,472,-1870],
  [0,2121,101,-192,1448,1037,2328,-993,1273,-346,2386,-19,-1623,-596,-4227,995,-443,-2274,-1073,1068,-2084,2417,3407,-1592],
  [0,268,493,635,228,855,-576,-97,-1102,-608,326,477,561,-1122,-2237,-314,-813,155,-1480,-449,-761,-37,156,85],
  [0,2375,2814,1169,1370,2720,1439,-729,1015,-489,678,466,28,876,-3222,803,-847,-1159,869,-804,1200,2717,4738,-244],
  [0,-2185,-1326,141,-1417,-940,-2103,122,-226,368,-934,-478,-751,-1596,1759,-57,275,1577,-2503,251,-400,-788,-974,791],
  [0,2238,543,-476,1556,382,1553,-325,928,1196,1181,-179,962,1033,-2248,382,-473,-1838,1195,527,-1066,370,1575,-2313],
  [0,426,-752,-408,-31,-512,992,465,973,-28,1593,84,-875,763,84,711,633,-1330,96,751,-71,379,163,96],
  [1,2175,1222,-1958,875,1436,491,1383,355,-1431,133,-72,-246,1526,-2534,-61,739,558,-1732,-1250,271,1221,2351,1707],
  [0,-2470,511,864,-423,-2250,-778,-986,-1176,1978,-1367,-1593,1259,-707,2315,-983,-237,2477,-428,-316,205,-850,167,-1055],
  [0,421,-1791,-1855,77,-399,404,828,-125,-1114,1822,1009,-385,-699,-667,-365,325,-1493,-1270,6,-1412,-902,-3250,-443],
  [0,-1283,-488,-38,-80,-1125,-547,-26,-769,-1172,-43,-434,-315,-831,516,-239,-736,900,-817,418,-735,-901,-1589,435],
  [0,-383,-390,303,-685,-1220,335,-862,465,2487,-335,-1206,829,-16,1308,-216,497,-780,1359,916,-1438,634,1362,-1480],
  [0,-679,29,1584,-458,-93,661,-1037,395,-523,369,343,-1278,-29,-1130,783,290,-321,608,583,874,985,1893,1137],
  [0,696,-488,-1180,109,1455,-211,28,201,-1378,803,813,-665,-724,-1257,-77,421,386,-1718,-856,319,727,722,1292],
  [0,351,368,976,43,-244,256,-424,650,723,-466,-441,-728,678,-148,1025,490,-980,1050,1122,6,853,1181,-273],
  [0,1790,2044,-495,1029,1971,331,-24,719,-717,29,-94,-20,1546,-2350,96,90,484,-345,-903,1522,2036,4285,1591],
  [0,-145,884,912,-554,811,-857,170,-704,85,-848,432,1222,631,-63,-686,-58,1115,1138,-676,2288,-86,312,1669],
  [0,-696,-588,-759,-230,715,-1183,480,-737,-1298,-689,795,1167,117,1195,-771,-195,950,706,-802,575,-634,-2316,780],
  [0,783,699,571,-99,1411,42,532,399,-950,418,278,-342,-242,-950,975,-655,1,-378,295,899,175,652,1235],
  [0,-1407,-981,1080,219,-2067,447,-1351,48,1359,195,-552,-439,-664,1612,436,-70,-220,597,1788,-809,-1035,-1131,-2249]
]
def bMat12 : List (List ℤ) := [
  [0,-222162,1053151,-149041,-52251,703466,-908797,-735945,-1823312,567417,-878424,98742,4288893,444510,-1007762,-2166861,220256,1074229,1426516,-920478,-595868,776099,722985,-292352],
  [0,-263,156,45,236,-1128,385,4,-2210,1231,-502,-539,2207,1298,-749,-135,-326,3139,-98,1222,1402,-388,-1431,-1985],
  [0,-1251,-1388,768,-3070,1348,-939,-356,1896,639,1919,-936,-1589,-3280,2225,282,-670,-3573,-199,694,-981,2344,-535,33],
  [0,-57,831,973,844,-1771,228,200,-2272,995,-1732,-534,2417,1199,-956,-380,-460,3061,266,1073,-87,-1793,-379,-708],
  [0,637,33,-620,1564,-283,1828,-136,-296,-280,794,975,-1162,678,-1201,321,2199,-290,-1240,-382,-110,914,2016,640],
  [0,-424,-172,750,-263,-730,-1374,-117,681,1332,-327,-1623,-966,-1657,1177,-1434,-165,225,98,2,-1830,-525,536,563],
  [0,-94,1326,428,927,-1110,-472,656,-1343,523,-1544,561,2143,613,-1204,-1835,-828,2434,1202,-970,-113,-444,-334,1096],
  [0,259,1552,-347,252,283,-276,-1174,-1377,-1067,-3475,28,1406,1490,137,146,885,-1797,184,-309,-1667,258,2080,525],
  [0,-1878,-819,764,-2038,-1655,-472,-36,-636,387,-909,-751,184,-871,696,404,-576,670,-110,999,-1415,-81,-1405,-220],
  [0,1163,-778,-568,424,1507,114,773,2176,-824,1949,962,-2769,-584,-520,210,1150,-818,-188,-878,220,1380,-202,1611],
  [0,-291,-1383,456,-737,944,-376,-268,1908,332,2586,-875,-1935,-1629,1333,474,-675,-1397,-292,1016,283,246,-260,-80],
  [0,-89,1074,-482,611,425,-382,-1401,-1150,683,-1276,-246,3950,910,-80,-1109,-969,30,1879,-135,440,1169,-16,-2238],
  [1,-456,141,-109,529,-1383,551,462,-631,38,-685,1259,60,1026,-685,-177,917,662,-675,-51,-333,447,131,265],
  [0,1028,61,-42,1067,-47,-536,1314,-1,747,1000,-385,1277,799,-1294,-1244,-1379,3179,826,115,1723,-1417,-524,731],
  [0,227,442,279,89,175,252,208,-906,644,745,-315,1613,265,-1253,-563,-147,812,-97,197,421,592,800,-185],
  [0,-296,-2257,797,-1409,483,415,1086,3562,-552,2740,829,-5243,-1768,982,2314,1288,-3462,-1636,562,-741,1566,349,1468],
  [0,-1185,-1000,930,-1761,-181,-1538,-294,1308,1113,-441,-1278,-1787,-1665,2998,769,109,-2659,-923,766,-1578,318,138,-398],
  [0,-144,498,282,-90,-200,-1251,-170,-690,943,-1453,-665,2540,689,331,-1044,-1513,818,1526,573,-44,-301,-687,-269],
  [0,-880,-1447,1023,-1981,1018,-7,-550,1609,-1372,1287,-728,-3304,-1934,1071,1855,-371,-3007,-639,1308,-1071,346,254,856],
  [0,337,907,-214,350,631,-883,-918,-86,472,-1144,-20,1969,1085,410,-719,-244,-1850,1796,196,-1018,1536,456,-1252],
  [0,497,946,-1851,1514,-1123,360,-639,-1606,-366,-2281,1222,1648,2131,-442,-875,1300,30,237,-727,-816,-268,-110,-799],
  [0,1158,2075,-347,2056,-1306,1179,409,-1663,680,-1408,1167,2121,1837,-1304,-660,50,1989,13,-129,1063,-1537,74,415],
  [0,-602,-428,-280,-328,557,-473,-525,15,-1449,-858,-342,448,678,781,963,-65,-1795,632,320,-936,77,-136,-939],
  [0,-166,-743,70,-79,-360,911,1467,1511,350,2457,-439,-2335,-590,20,546,634,614,-607,-227,356,956,-437,696]
]
def bMat13 : List (List ℤ) := [
  [0,1321160,1109135,-1376103,1982679,-1283021,976082,1499327,916935,-124584,-906844,1166648,444510,5082798,-1709054,553970,2348516,-1662156,656275,19659,182124,1149747,1163458,-149058],
  [0,-2902,2201,1371,430,-2579,597,-3255,-3208,519,-1623,-1811,1298,-1669,15,-4906,-279,2184,792,-233,-143,-1293,-1521,-1702],
  [0,589,-4751,-3229,1086,-1995,-1478,4961,7138,-284,469,1859,-3280,8255,2601,7931,4522,-3816,-3813,2382,1052,1891,3033,1601],
  [0,-1241,3784,2837,-753,401,2076,-4447,-6385,-245,-786,-2602,1199,-6891,-751,-5708,-3685,3787,2584,-1906,-244,-2073,-2368,-1940],
  [0,-837,802,1576,-205,409,726,-2120,-2512,-25,-109,-808,678,-3600,-705,-2310,-1467,1861,1336,54,-1330,-885,-1402,-413],
  [0,1700,-171,191,-133,1875,1150,987,-214,-278,1625,-596,-1657,-3154,-293,1405,-2488,860,-212,-685,-630,-829,-641,-732],
  [0,1705,2497,535,1193,1176,1629,-494,-3307,-57,-367,-1122,613,-2362,-1232,-1507,-2367,2688,884,-1910,354,-1345,-109,-1828],
  [0,-1064,-1368,654,-1387,2204,-1139,-1642,-552,-834,610,876,1490,-3142,102,-101,-1214,767,-540,187,-268,-661,-1021,1805],
  [0,213,-112,-1505,-482,-582,-154,22,-498,-145,-1395,-1596,-871,656,1696,1677,6,1251,-1106,668,229,219,1095,-970],
  [0,3080,393,-514,454,1653,1219,2256,842,-16,1385,1033,-584,1283,-2443,1501,-386,-2186,502,-625,-55,427,1317,-32],
  [0,-36,-1391,-406,-537,-791,-474,2349,3316,-244,1196,763,-1629,3147,762,2494,1325,-3563,-1043,1604,415,907,352,1159],
  [0,884,-1022,-2194,1092,283,-913,1596,1409,-885,-775,1526,910,3771,-258,1653,941,-1110,-1101,664,607,926,1024,990],
  [0,-547,902,-131,-8,-1109,46,-37,-1461,126,-866,-707,1026,401,217,-998,-565,1240,232,614,571,-770,-563,-305],
  [1,1498,2654,-35,-373,1351,1546,-517,-2086,349,1635,-699,799,-2860,-1136,-2979,-2573,539,1771,-2407,-140,297,-1003,-2124],
  [0,-1332,645,200,569,-1208,63,-797,-399,-201,-130,-831,265,-308,403,-1560,-42,793,-121,203,-535,-314,-944,-787],
  [0,-369,-1014,446,-563,-785,-450,1632,3271,601,1237,-16,-1768,1637,238,1379,845,-3175,-370,1917,-313,55,-281,104],
  [0,-1830,-2182,1006,-1554,-421,-1293,208,1802,-323,137,-29,-1665,-400,2402,2318,45,-527,-411,1612,1265,-713,-1167,1688],
  [0,-368,591,-327,68,842,-744,-1019,-447,-372,-782,-724,689,-792,633,-988,-1241,716,-199,192,624,-259,-206,-274],
  [0,-1548,-2721,661,-918,-725,-1302,440,3283,250,462,678,-1934,1090,1304,2501,2080,-2413,-1260,1946,-183,293,-145,1524],
  [0,-632,-2521,-1690,109,359,-2103,889,2636,-240,468,1546,1085,1849,1482,2282,959,332,-1370,450,1014,512,647,1549],
  [0,-779,52,-144,538,-1060,-466,-853,-769,542,-1093,631,2131,1334,-65,-561,1438,1769,392,-317,979,-286,467,594],
  [0,-254,1242,-650,1510,-578,7,-1452,-1510,-168,-1482,117,1837,945,-767,-2421,750,1212,750,-878,-467,325,600,-741],
  [0,-1219,-512,673,-1029,571,-1130,-1178,1219,786,774,-242,678,-1439,606,-349,-202,-46,-649,611,-134,647,475,761],
  [0,-63,360,525,-128,-837,243,455,14,642,372,-664,-590,-59,-84,-610,201,-428,582,220,-516,-171,-266,-730]
]
def bMat14 : List (List ℤ) := [
  [0,-1314875,-1142994,177469,-1280465,-195846,-1692623,-43021,867237,1419353,-696232,-870227,-1007762,-1709054,4413654,322891,-614725,875615,-636014,-182459,853853,-1009718,-1112590,-387423],
  [0,2321,-267,1680,89,3898,-819,1071,2059,572,1638,4493,-749,15,-559,1895,-379,-3824,1896,-1143,526,2406,1534,2005],
  [0,1605,1818,-2134,686,-1657,1673,361,-1652,47,-1495,-1020,2225,2601,-1175,-1109,813,834,893,186,-1221,-1137,-54,-1680],
  [0,243,-855,1117,719,1405,-986,-61,1821,889,647,1601,-956,-751,136,724,521,-1979,132,-158,-226,1236,-52,335],
  [0,360,-1084,194,-1950,2230,-904,979,1519,-44,596,1120,-1201,-705,1641,75,-538,-831,366,-1439,2299,124,-328,998],
  [0,-1963,1508,-293,1112,-2401,-453,-1982,-2564,-1428,-2759,-4227,1177,-293,-145,-943,321,4178,-2033,1101,-307,-2545,-1750,-1165],
  [0,-2280,819,1678,1031,-1133,-729,-1484,-1021,-2188,-1038,-2237,-1204,-1232,-951,1272,-1064,2645,-1947,1253,157,-2057,-1782,511],
  [0,-662,1382,448,505,-2611,-780,1604,66,2242,-386,-3222,137,102,1604,-1025,-1614,2280,290,-356,603,-1805,-1455,-2827],
  [0,546,1520,1184,2074,510,36,1166,1386,-3,1398,1759,696,1696,-1401,441,-729,-1319,719,-851,1288,-281,-220,374],
  [0,-2457,-927,249,-995,-987,-525,-2193,-1402,-1411,-1060,-2248,-520,-2443,941,-941,413,3466,-2128,1508,83,-758,-338,1446],
  [0,749,-190,-2169,-84,-393,246,-585,-1000,282,-1436,84,1333,762,-185,-770,1585,1026,132,-675,-976,336,506,-777],
  [0,-526,635,360,998,-3454,537,-450,-597,692,-530,-2534,-80,-258,-354,150,-421,815,-278,1780,-2654,-1863,-930,-2283],
  [0,1077,-110,787,-463,2980,-252,601,1474,-666,1623,2315,-685,217,-948,1461,-89,-1694,247,-1240,1660,1187,872,1370],
  [0,-1585,-1407,-512,639,-746,-70,-2425,-452,-1852,-1284,-667,-1294,-1136,-534,425,2306,568,-2103,1752,-1765,411,-281,1221],
  [1,1508,308,-191,319,1054,-311,1053,220,-1426,54,516,-1253,403,-2047,1728,-592,-573,-766,-198,7,-387,-715,533],
  [0,914,-696,-1766,-1062,1607,1228,-652,-914,-926,107,1308,982,238,414,-68,1087,947,256,-1019,1249,986,1225,814],
  [0,1463,2547,-1107,1118,-969,645,882,-1617,1059,-845,-1130,2998,2402,-1382,-899,-40,1145,419,-956,-914,-904,210,-2588],
  [0,132,779,-342,1328,-2518,1201,275,-541,973,23,-1257,331,633,-484,515,770,343,-456,279,-1834,-801,-514,-1983],
  [0,1660,1404,-1679,477,-49,630,1659,-943,-377,233,-148,1071,1304,-1125,-423,-672,1234,-256,-1719,884,-406,304,-754],
  [0,416,1796,13,284,-2678,644,1124,-795,1402,-791,-2350,410,1482,-140,354,-707,13,-451,919,-937,-1785,-759,-2815],
  [0,385,17,1192,-701,780,-120,1609,1667,1327,1722,-63,-442,-65,1005,730,-2199,-2016,1072,220,854,165,20,-892],
  [0,186,-1644,792,-1703,1368,-312,938,1702,740,1502,1195,-1304,-767,853,971,-383,-2775,1011,206,-98,1814,-203,467],
  [0,511,810,-596,313,-1490,-181,1026,-749,876,-378,-950,781,606,-371,-502,-787,582,-164,-471,-335,-1195,-173,-1206],
  [0,563,-491,-795,-1153,2082,-341,-180,-213,-1363,-441,1612,20,-84,-427,74,434,-239,-634,-1044,949,622,819,2682]
]
def bMat15 : List (List ℤ) := [
  [0,624131,-909876,52709,-792950,426064,933292,1183192,853740,-1556925,446066,803922,-2166861,553970,322891,3868473,-449898,-1499501,-897495,786003,801389,333730,31364,579668],
  [0,-669,-937,-436,-2694,2795,-2073,-1557,-1792,-351,293,-1340,-135,-4906,1895,-1551,-1513,2471,428,-2277,162,116,-66,2211],
  [0,1854,-151,-2775,3692,-2702,875,3829,2247,-633,-1106,1436,282,7931,-1109,3412,3300,198,-805,37,844,303,1723,-949],
  [0,-1836,274,1498,-2056,1886,-733,-2877,-1747,-227,138,-1274,-380,-5708,724,-3157,-1746,602,421,-925,-385,-873,-1416,874],
  [0,-820,607,1562,-864,158,-205,-1458,-1106,-78,-281,-1206,321,-2310,75,-659,-2237,921,676,672,-216,-1207,-1509,-731],
  [0,253,512,816,1996,-881,2985,-439,1052,-476,1166,995,-1434,1405,-943,1077,-205,-2204,-22,1687,1199,-1090,-1175,-2217],
  [0,-1080,-381,1569,-423,705,801,-1530,363,-502,169,-314,-1835,-1507,1272,553,-268,-2381,-487,1049,341,-1427,-684,-1398],
  [0,-194,1063,1215,782,-1533,1437,552,683,722,848,803,146,-101,-1025,-91,435,576,787,-712,-720,247,-156,-1449],
  [0,-815,549,-185,1003,-387,-579,86,546,-264,-1015,-57,404,1677,441,-573,1360,-615,-581,15,341,-439,341,-310],
  [0,849,-225,-331,778,-267,1193,-71,10,-103,874,382,210,1501,-941,451,-641,-2201,-25,1192,87,-596,115,-1529],
  [0,1770,-134,-2183,1336,-448,246,1282,332,343,202,711,474,2494,-770,525,770,1130,347,-555,702,696,324,-179],
  [0,958,-367,-1279,-384,-178,16,2748,1461,183,475,-61,-1109,1653,150,790,2278,-123,-968,-1446,-373,1088,1436,1364],
  [0,-1007,122,630,-1126,275,-879,-551,-156,-304,-1097,-983,-177,-998,1461,479,-651,-33,-69,129,-93,-578,-174,101],
  [0,-643,-806,439,-892,1283,355,-2352,272,268,1871,-365,-1244,-2979,425,-1518,-1056,-2362,-68,1158,-11,-503,-1564,-757],
  [0,-353,-811,-245,-952,784,-194,-928,-174,-130,-240,-239,-563,-1560,1728,580,-531,787,583,-278,605,-98,-544,-37],
  [1,1126,865,-1480,429,80,145,539,-1745,-498,-916,-216,2314,1379,-68,761,-1291,1876,409,-677,877,-528,6,-897],
  [0,241,1146,-395,2138,-1531,1055,883,408,-150,-252,783,769,2318,-899,194,580,1960,821,-491,819,-99,-177,-833],
  [0,165,-257,-610,265,285,489,-83,424,-97,1236,-77,-1044,-988,515,-139,641,697,-164,-1095,376,-108,-61,-670],
  [0,1404,779,-1478,1723,-1251,552,1453,-321,910,-387,1025,1855,2501,-423,295,960,2046,552,-1319,461,661,617,-965],
  [0,-37,-128,-1107,796,-1150,18,1718,1727,91,111,96,-719,2282,354,693,1918,857,-985,-709,599,287,494,448],
  [0,-758,-409,678,-909,74,-895,310,630,-238,-184,-686,-875,-561,730,561,73,482,-601,428,-198,36,43,1308],
  [0,-895,-1275,313,-1978,1203,-1646,-939,-464,-669,-234,-771,-660,-2421,971,-209,-535,-46,-517,-193,-710,-293,366,1214],
  [0,334,429,58,-589,-169,1,807,-35,868,221,975,963,-349,-502,-613,475,856,560,-954,-402,1537,205,904],
  [0,-149,-913,137,-298,1075,-451,-2116,-814,-739,-218,436,546,-610,74,392,-1368,-1203,343,1299,444,-334,1,-1045]
]
def bMat16 : List (List ℤ) := [
  [0,390854,-91783,-1343031,719982,-1413523,664456,-35182,203747,793838,-987936,494869,220256,2348516,-614725,-449898,3746667,-903063,-310746,-280017,-1339055,1262496,931029,-506780],
  [0,165,540,199,844,-1834,2555,-1061,212,1147,1919,-397,-326,-279,-379,-1513,3157,-2738,-1110,442,-1891,1043,-303,-2343],
  [0,988,-764,336,-731,1491,-2348,3195,2410,-747,-1510,919,-670,4522,813,3300,-1374,-2027,822,1895,2444,784,1465,2393],
  [0,-343,870,629,95,-712,1816,-1866,-1475,1200,1931,-258,-460,-3685,521,-1746,1846,181,-1697,-2098,-1194,372,-774,-1964],
  [0,-800,135,283,-1041,57,2,-2089,-2277,-103,-1334,-867,2199,-1467,-538,-2237,-613,1877,2081,398,-2217,-787,-774,-473],
  [0,497,344,35,121,2092,-2613,779,-108,397,-435,-443,-165,-2488,321,-205,-2319,3096,-805,-1645,613,-298,-183,751],
  [0,521,479,-462,1393,-179,583,405,-141,-273,1551,-813,-828,-2367,-1064,-268,-1052,2181,-1544,-1917,-189,-477,43,-552],
  [0,-111,-53,-181,-2145,1511,-150,-1450,-3099,-2405,-2025,-847,885,-1214,-1614,435,-1186,426,-1019,2238,-1262,-761,49,2044],
  [0,1098,-734,-2057,793,-115,1494,-138,419,-415,1056,275,-576,6,-729,1360,1416,-226,-1835,-602,-720,1286,1797,-368],
  [0,-469,418,728,470,326,-1900,-61,-11,1392,-1174,-473,1150,-386,413,-641,-1421,2973,1417,-682,798,-826,-61,-36],
  [0,-434,-526,691,-722,223,-1340,1504,1780,352,446,633,-675,1325,1585,770,-302,-1594,-154,259,1842,-106,-534,869],
  [0,18,-535,515,-49,1236,-1154,778,892,-1513,-74,739,-969,941,-421,2278,-1235,-975,-1134,1429,858,327,139,959],
  [0,51,-280,-154,-46,-806,609,94,223,794,1130,-237,917,-565,-89,-651,539,-200,-323,-8,-704,-260,-38,-562],
  [0,-361,775,-134,1039,-22,-683,486,1220,1739,2231,325,-1379,-2573,2306,-1056,-78,1224,-1280,-3869,1353,537,-1046,-1493],
  [0,-164,764,187,213,-619,-107,412,-67,-461,680,-736,-147,-42,-592,-531,227,-454,-1305,-20,-1139,61,-717,-601],
  [0,-1150,-365,1275,-318,-117,-1803,209,1644,1728,-615,497,1288,845,1087,-1291,-809,-206,2518,496,915,-503,-558,204],
  [1,234,-705,1492,-1880,1520,-1531,926,388,-151,-236,290,109,45,-40,580,-1234,-1314,890,1515,1403,-210,-680,2068],
  [0,-27,-357,-121,130,1061,-641,259,1273,157,1039,421,-1513,-1241,770,641,-197,-799,-2311,-467,1037,691,208,387],
  [0,-124,-409,-219,-407,37,-459,77,-29,-1062,-1961,490,-371,2080,-672,960,357,-1434,458,1406,903,-374,-124,1561],
  [0,1247,-426,-268,-936,1443,-913,1242,269,-833,-480,90,-244,959,-707,1918,-929,-1059,-874,1957,586,351,643,1271],
  [0,394,490,230,-431,-888,1787,-823,-1920,-763,-595,-58,1300,1438,-2199,73,867,-219,1124,1409,-700,-429,901,407],
  [0,-85,396,-306,534,-1185,1299,-739,-476,-223,-180,-195,50,750,-383,-535,1273,-355,171,373,-1768,340,112,-1111],
  [0,-30,492,-16,-555,643,177,-607,-487,-771,-304,-655,-65,-202,-787,475,-706,-222,-1002,858,478,-191,716,398],
  [0,-327,162,-163,491,-851,-196,706,717,1056,543,-70,634,201,434,-1368,210,1061,1229,-1531,393,-468,-703,-402]
]
def bMat17 : List (List ℤ) := [
  [0,-566346,1145179,-359430,861706,-684075,-534500,-1221914,-1799047,1084646,-948071,-2198223,1074229,-1662156,875615,-1499501,-903063,5247151,-231648,-1343446,368391,-1512221,-24582,-968361],
  [0,2706,2046,1000,1314,2477,1515,953,-351,-663,2524,4089,3139,2184,-3824,2471,-2738,-1349,1034,-1708,1324,1627,4539,-19],
  [0,663,326,838,-1154,1305,1350,-905,-1158,-1321,-266,-2217,-3573,-3816,834,198,-2027,-1175,-403,774,340,-2081,-2762,-262],
  [0,726,379,-690,1869,-573,434,945,2147,1036,2448,1744,3061,3787,-1979,602,181,-607,63,-70,226,1285,3242,-1010],
  [0,823,-11,-1761,-44,-52,-726,1665,639,-565,-309,702,-290,1861,-831,921,1877,68,-1770,-1306,681,260,109,931],
  [0,-2896,-899,-747,-258,-2760,-2006,-69,1464,1199,-2670,-2274,225,860,4178,-2204,3096,2075,1140,254,189,-1316,-2962,108],
  [0,-1836,270,-624,1609,-2010,-1507,-171,1491,2419,-749,155,2434,2688,2645,-2381,2181,2465,1742,-738,1263,-74,-673,-1037],
  [0,-541,-1638,-1650,-1806,-176,-718,-51,-1240,-1001,-2051,-1159,-1797,767,2280,576,426,-1011,-578,2046,370,-751,-2712,1282],
  [0,84,1017,1750,1582,457,693,-469,746,529,1463,1577,670,1251,-1319,-615,-226,-1283,1755,-406,695,-524,-346,-727],
  [0,-3538,-1835,-464,-498,-2186,-2507,-1910,445,166,-3103,-1838,-818,-2186,3466,-2201,2973,3411,-259,197,-1446,60,-1751,800],
  [0,-452,-433,1096,-2009,1002,26,-386,-695,-1034,-463,-1330,-1397,-3563,1026,1130,-1594,29,-1326,-15,-647,-683,-160,449],
  [0,-406,-1184,531,182,-840,1530,-2245,-1171,186,-291,558,30,-1110,815,-123,-975,-1264,1521,2146,176,-986,-1311,-1251],
  [0,1188,387,-340,1546,1535,70,693,370,-622,1765,2477,662,1240,-1694,-33,-200,157,610,-1941,1159,370,-273,-17],
  [0,-1947,922,1049,1340,-2413,-514,-537,696,1927,-1034,-1493,3179,539,568,-2362,1224,3221,638,-22,-430,-131,2157,-480],
  [0,1894,893,-359,-49,701,1684,1476,-75,706,1548,900,812,793,-573,787,-454,-350,59,-1511,1336,-163,1615,-270],
  [0,262,-1545,-244,-590,1255,-370,-228,526,-1697,612,-780,-3462,-3175,947,1876,-206,1357,-1115,-687,12,-360,-1529,261],
  [0,934,-619,-627,-1097,1736,246,1256,895,-940,573,-321,-2659,-527,1145,1960,-1314,-2598,-1189,77,203,-581,-1494,13],
  [1,-32,-352,433,-275,-337,1051,115,-320,215,217,386,818,716,343,697,-799,-1135,1078,718,338,-497,-421,-432],
  [0,816,-1093,-75,-2786,2484,-199,36,-454,-1587,-575,-980,-3007,-2413,1234,2046,-1434,-1584,-791,812,-282,21,-802,1192],
  [0,356,-127,512,-384,-513,1675,225,-1200,-1055,-874,484,-1850,332,13,857,-1059,-2979,1200,1446,-339,-1352,-2845,-1078],
  [0,1684,904,-1235,1343,228,1452,724,-731,-677,263,1115,30,1769,-2016,482,-219,-1715,-23,-134,-1197,929,36,-1523],
  [0,1559,1225,-285,815,52,1412,483,-952,854,1465,950,1989,1212,-2775,-46,-355,-78,-68,-872,531,947,2279,-781],
  [0,758,-1004,-434,-1286,412,413,65,-602,-485,-516,1,-1795,-46,582,856,-222,-2131,242,877,-641,225,-631,396],
  [0,509,808,-575,-214,549,-1439,1625,517,605,-98,-220,614,-428,-239,-1203,1061,1784,-885,-2786,-557,368,788,1186]
]
def bMat18 : List (List ℤ) := [
  [0,106205,367976,786717,522335,485589,207119,-360833,-276244,241866,116643,1153943,1426516,656275,-636014,-897495,-310746,-231648,3348810,-365785,616722,843081,-472861,-129381],
  [0,-1346,-156,33,-3356,-1360,-317,2751,-1558,-1091,354,-1352,-98,792,1896,428,-1110,1034,-921,-1433,2016,-1741,-2274,285],
  [0,-1395,-1373,141,-292,673,899,-3045,-238,1093,1400,-178,-199,-3813,893,-805,822,-403,-732,18,-1014,1400,315,-809],
  [0,-278,804,390,-1484,-1783,-114,3015,-753,-1660,62,-1253,266,2584,132,421,-1697,63,23,480,700,-2120,-1402,628],
  [0,640,-557,-628,2317,-317,1396,435,1800,1098,1177,2011,-1240,1336,366,676,2081,-1770,132,285,138,2232,1744,80],
  [0,213,216,-505,2433,-668,-132,-1624,659,-100,-881,-1073,98,-212,-2033,-22,-805,1140,-136,2372,-3184,257,1348,-1343],
  [0,375,1512,-169,802,-513,-1131,392,-824,-878,-829,-1480,1202,884,-1947,-487,-1544,1742,-684,749,-1238,-1068,71,-832],
  [0,285,-272,356,1432,1519,-823,-1077,1491,331,121,869,184,-540,290,787,-1019,-578,-239,477,564,394,1219,669],
  [0,-1020,114,256,-1605,-378,-1525,-84,-939,174,-1390,-2503,-110,-1106,719,-581,-1835,1755,-749,761,-546,-1329,-1111,-1066],
  [0,1402,14,-1007,2024,1088,327,-1204,819,-41,-677,1195,-188,502,-2128,-25,1417,-259,963,140,-585,1426,1513,-312],
  [0,-543,-80,1368,-569,-77,1576,-454,-621,-505,1525,96,-292,-1043,132,347,-154,-1326,250,754,-183,281,146,694],
  [0,78,564,-1187,-210,1419,-964,-805,-1102,-378,-707,-1732,1879,-1101,-278,-968,-1134,1521,-747,-663,-421,466,64,-365],
  [0,-277,542,401,-315,-1153,629,867,-852,101,236,-428,-675,232,247,-69,-323,610,-766,113,653,-916,-61,192],
  [0,421,900,168,-330,-979,141,1328,-1017,-2187,-393,-1270,826,1771,-2103,-68,-1280,638,396,1208,-1560,-1261,-654,-272],
  [0,-277,437,482,-168,-460,766,1276,-529,-1458,2091,-817,-97,-121,-766,583,-1305,59,-1151,129,-234,-81,-379,-47],
  [0,483,-1074,-428,541,77,1372,-949,464,997,51,1359,-1636,-370,256,409,2518,-1115,518,87,-201,1444,1292,327],
  [0,-1019,-631,929,-4,-1006,784,-1288,-290,429,-310,608,-923,-411,419,821,890,-1189,178,690,427,-231,-191,615],
  [0,-16,477,-160,-863,769,-1015,-481,-1227,-1126,-1311,-1718,1526,-199,-456,-164,-2311,1078,59,906,-869,-847,-29,-221],
  [1,-776,-1181,1586,-3,668,55,-1868,338,441,94,1050,-639,-1260,-256,552,458,-791,1477,1120,97,710,-107,975],
  [0,-411,415,242,974,1078,-469,-1559,-231,560,140,-345,1796,-1370,-451,-985,-874,1200,252,-540,-327,344,913,21],
  [0,14,323,215,179,-724,-304,618,192,1602,-319,1138,237,392,1072,-601,1124,-23,170,-1841,1981,-879,-568,518],
  [0,492,457,-807,462,-405,-44,1172,106,-10,40,706,13,750,1011,-517,171,-68,-524,-1317,585,-918,-263,219],
  [0,-36,10,746,267,1005,-262,-492,261,142,421,-378,632,-649,-164,560,-1002,242,199,550,104,477,489,281],
  [0,-82,-237,581,687,-963,1457,-95,30,317,1061,597,-607,582,-634,343,1229,-885,944,684,-384,870,280,-1113]
]
def bMat19 : List (List ℤ) := [
  [0,-590244,-634221,976207,-103747,-940546,376228,-449835,165427,-377760,-235366,-382722,-920478,19659,-182459,786003,-280017,-1343446,-365785,3376440,-1265383,-342142,-871912,370217],
  [0,1897,570,-1185,-2415,2247,-2382,1749,-204,-971,-1705,-1409,1222,-233,-1143,-2277,442,-1708,-1433,-317,-1807,-1570,-1104,2014],
  [0,173,424,-473,3292,-1487,-108,1132,1945,1870,1344,2221,694,2382,186,37,1895,774,18,-1972,882,541,988,-868],
  [0,1041,492,486,-3187,3016,-1772,214,-2244,-1412,-1568,-1591,1073,-1906,-158,-925,-2098,-70,480,530,-616,-1100,-1250,1524],
  [0,407,649,760,1681,226,2070,-1071,-250,-498,1097,801,-382,54,-1439,672,398,-1306,285,909,-177,1472,1414,225],
  [0,-620,139,2323,223,943,545,-2010,-501,182,-57,1068,2,-685,1101,1687,-1645,254,2372,758,1919,1074,585,-840],
  [0,-248,-1658,-75,-1791,1702,164,-1498,-887,-1965,-172,-449,-970,-1910,1253,1049,-1917,-738,749,723,935,-1046,-474,-119],
  [0,-741,343,212,2667,-3874,2684,-1101,686,3111,1992,-804,-309,187,-356,-712,2238,2046,477,-141,-1712,1279,1034,-3686],
  [0,2369,-194,-2355,-1109,2170,-425,858,-808,-1953,-572,251,999,668,-851,15,-602,-406,761,-1429,476,-891,-135,604],
  [0,-1631,-521,1171,74,-61,-222,-1863,-686,-447,-997,527,-878,-625,1508,1192,-682,197,140,928,1340,34,375,-387],
  [0,-220,1327,947,1747,-932,71,804,711,917,319,751,1016,1604,-675,-555,259,-15,754,189,-123,771,578,-48],
  [0,-536,1043,-274,158,-1813,-1184,1330,438,2447,-885,-1250,-135,664,1780,-1446,1429,2146,-663,-1850,-133,-735,227,-61],
  [0,2013,392,-990,-273,2022,389,378,379,-1124,419,-316,-51,614,-1240,129,-8,-1941,113,64,60,840,946,513],
  [0,-1297,-804,2118,-3674,2785,-2421,-797,-1539,-2176,-1609,6,115,-2407,1752,1158,-3869,-22,1208,1170,1459,-1515,-1784,1724],
  [0,178,234,786,-170,520,-101,150,363,19,152,418,197,203,-198,-278,-20,-1511,129,873,-348,-103,-34,702],
  [0,-122,1138,53,2235,74,-5,-235,661,-104,11,916,562,1917,-1019,-677,496,-687,87,-47,1138,757,892,92],
  [0,1657,1255,-461,2628,-1066,1306,1013,1361,2339,1420,583,766,1612,-956,-491,1515,77,690,-780,-536,1783,1111,-1948],
  [0,-291,560,454,-455,-653,-834,576,-128,696,-445,-856,573,192,279,-1095,-467,718,906,-401,-382,-1183,-762,-1064],
  [0,-234,849,-21,3318,-2167,1479,56,1183,1447,1479,1122,1308,1946,-1719,-1319,1406,812,1120,-481,-747,981,887,-1370],
  [1,-333,205,-273,1109,-2231,610,482,962,2966,1019,-903,196,450,919,-709,1957,1446,-540,-729,-1081,947,1082,-1330],
  [0,123,-836,-1432,-536,-495,448,430,413,305,475,-676,-727,-317,220,428,1409,-134,-1841,-431,-970,529,89,-115],
  [0,-561,-1120,-581,-1460,674,-747,-38,-498,-776,117,-802,-129,-878,206,-193,373,-872,-1317,226,-664,-387,-561,247],
  [0,-553,268,379,1255,-2330,885,614,660,1611,946,295,320,611,-471,-954,858,877,550,312,-1104,236,-577,-216],
  [0,196,-467,584,736,1722,680,-1597,60,-2435,372,1788,-227,220,-1044,1299,-1531,-2786,684,1453,972,-56,886,343]
]
def bMat20 : List (List ℤ) := [
  [0,342458,138393,469375,-50889,1361816,-354611,697141,782480,40264,984126,627073,-595868,182124,853853,801389,-1339055,368391,616722,-1265383,3790245,-444455,-201840,575827],
  [0,-2004,1249,2887,-522,-164,-304,-222,-1578,1259,-238,1651,1402,-143,526,162,-1891,1324,2016,-1807,3907,137,1289,1382],
  [0,757,-1226,-2595,544,-1518,2182,-120,189,-1286,732,-1316,-981,1052,-1221,844,2444,340,-1014,882,-2820,40,-496,-1916],
  [0,-596,844,1401,481,-240,633,-217,-276,847,527,642,-87,-244,-226,-385,-1194,226,700,-616,3141,-597,786,949],
  [0,-692,-200,846,-1134,352,-1820,622,826,1053,-447,-970,-110,-1330,2299,-216,-2217,681,138,-177,1215,-1313,-1275,-445],
  [0,255,-681,-2377,693,-665,1750,-696,239,-2318,-306,-2084,-1830,-630,-307,1199,613,189,-3184,1919,-2831,-982,-413,-1355],
  [0,-195,1150,57,1001,315,-121,-1024,-949,-394,-1243,-761,-113,354,157,341,-189,1263,-1238,935,269,-510,-101,-398],
  [0,1302,-861,-944,1464,1714,-1727,2118,3247,-144,2581,1200,-1667,-268,603,-720,-1262,370,564,-1712,1269,-270,-2151,-144],
  [0,-828,509,941,1040,-146,-601,343,972,906,604,-400,-1415,229,1288,341,-720,695,-546,476,1165,76,-454,-741],
  [0,55,-676,-1380,-506,-483,299,-541,-216,-1472,-1494,-1066,220,-55,83,87,798,-1446,-585,1340,-3344,437,-400,-479],
  [0,171,-275,-726,-1006,-1148,1263,-46,-933,-778,-977,-71,283,415,-976,702,1842,-647,-183,-123,-1715,55,390,-177],
  [0,1831,-431,-2254,1263,767,1456,336,220,-1148,1694,271,440,607,-2654,-373,858,176,-421,-133,-1096,1371,951,-334],
  [0,-1304,85,369,243,-774,-1026,-394,-735,287,-1175,205,-333,571,1660,-93,-704,1159,653,60,1055,-939,-1648,-152],
  [0,58,1232,-285,27,-1226,2470,-1772,-2149,-16,-1580,-1412,1723,-140,-1765,-11,1353,-430,-1560,1459,-1459,113,2692,-191],
  [0,-107,458,265,-159,59,451,-149,-524,402,157,-735,421,-535,7,605,-1139,1336,-234,-348,1689,-763,584,-326],
  [0,-244,-1088,-1155,-1105,-1247,656,-727,-856,-699,-959,-1438,-741,-313,1249,877,915,12,-201,1138,-2250,-673,-1376,-1088],
  [0,-382,-501,-558,238,-1228,1230,263,-249,-1891,526,874,-1578,1265,-914,819,1403,203,427,-536,-250,-1087,-1833,-69],
  [0,1218,520,-1522,1287,150,1795,101,-338,-1048,634,319,-44,624,-1834,376,1037,338,-869,-382,-854,800,1126,-441],
  [0,209,-729,-59,-652,-562,-468,1084,869,372,622,6,-1071,-183,884,461,903,-282,97,-747,-487,-317,-1399,-566],
  [0,546,-822,-1745,811,855,80,846,1141,-2260,848,1522,-1018,1014,-937,599,586,-339,-327,-1081,-491,434,-1100,79],
  [1,-261,-384,1240,260,726,-1460,1437,1536,-97,582,2288,-816,979,854,-198,-700,-1197,1981,-970,2141,89,-1966,1171],
  [0,434,859,1219,-16,912,-715,263,94,1431,302,575,1063,-467,-98,-710,-1768,531,585,-664,2263,-289,1531,1219],
  [0,980,-943,-1124,105,1234,-818,715,1358,-348,1327,899,-936,-134,-335,-402,478,-641,104,-1104,-563,1390,-409,-3],
  [0,-1015,-232,757,-2037,-453,-541,-761,-1349,274,-1814,-809,356,-516,949,444,393,-557,-384,972,-810,64,-178,232]
]
def bMat21 : List (List ℤ) := [
  [0,1162743,117349,-589864,-267730,1583134,446735,240733,851330,579449,824885,526787,776099,1149747,-1009718,333730,1262496,-1512221,843081,-342142,-444455,4238985,2067923,-206470],
  [0,164,-90,-1999,-900,910,378,-1187,-428,912,346,-3915,-388,-1293,2406,116,1043,1627,-1741,-1570,137,2059,449,-5175],
  [0,-322,-1438,-211,-1414,1629,-1344,763,1363,172,1712,1495,2344,1891,-1137,303,784,-2081,1400,541,40,3945,1762,1209],
  [0,158,1374,224,524,-390,730,-1336,-1198,617,-943,-2391,-1793,-2073,1236,-873,372,1285,-2120,-1100,-597,-813,375,-2580],
  [0,-866,75,1671,657,-820,691,-890,-1115,527,-271,235,914,-885,124,-1207,-787,260,2232,1472,-1313,-506,-791,594],
  [0,58,-38,2335,-164,-512,-828,526,-1010,-155,-547,2417,-525,-829,-2545,-1090,-298,-1316,257,1074,-982,-1381,-830,3975],
  [0,-94,351,364,462,-263,-4,-1056,-1641,-1162,-472,-37,-444,-1345,-2057,-1427,-477,-74,-1068,-1046,-510,-1806,736,331],
  [0,230,-290,1798,-529,341,-406,1355,-463,-1228,52,2717,258,-661,-1805,247,-761,-751,394,1279,-270,-1526,-1551,4287],
  [0,-514,-803,-1414,-853,-196,-469,-674,87,-157,-175,-788,-81,219,-281,-439,1286,-524,-1329,-891,76,735,1241,-1194],
  [0,126,454,610,743,172,-406,-439,-623,469,-388,370,1380,427,-758,-596,-826,60,1426,34,437,-1388,-57,-152],
  [0,287,-215,-152,57,329,76,878,1099,353,1497,379,246,907,336,696,-106,-683,281,771,55,1495,396,431],
  [0,343,-881,-379,-1406,2743,-884,1262,264,-1788,1599,1221,1169,926,-1863,1088,327,-986,466,-735,1371,2560,-655,831],
  [0,-699,-310,-80,-496,-1414,-452,-135,-610,723,-777,-850,447,-770,1187,-578,-260,370,-916,840,-939,-1471,-164,-172],
  [0,362,1001,-826,975,-530,195,-548,120,314,-270,-902,-1417,297,411,-503,537,-131,-1261,-1515,113,-165,413,-1941],
  [0,-199,2,-2,-452,662,-256,-147,-406,-346,861,-901,592,-314,-387,-98,61,-163,-81,-103,-763,2188,153,-796],
  [0,-511,-739,106,-518,-350,-789,-257,-38,1175,-364,634,1566,55,986,-528,-503,-360,1444,757,-673,-113,606,603],
  [0,147,-634,1073,-1062,574,-1078,810,434,368,344,985,318,-713,-904,-99,-210,-581,-231,1783,-1087,1003,251,2718],
  [0,449,-418,-517,-661,1302,-712,-18,-135,-728,404,727,-301,-259,-801,-108,691,-497,-847,-1183,800,663,556,547],
  [0,-114,-506,95,281,-140,-10,402,562,-50,359,853,346,293,-406,661,-374,21,710,981,-317,518,55,1366],
  [0,343,-1049,485,-1193,1795,-1358,1309,592,-613,1393,2036,1536,512,-1785,287,351,-1352,344,947,434,1564,-184,2922],
  [0,279,323,36,63,-415,-15,60,282,312,-470,-86,-268,-286,165,36,-429,929,-879,529,89,-1170,763,987],
  [1,24,830,-633,1716,-1586,512,-1060,-103,-149,-1533,-634,-1537,325,1814,-293,340,947,-918,-387,-289,-2765,347,-1437],
  [0,518,808,760,60,688,1175,932,780,-138,1379,175,77,647,-1195,1537,-191,225,477,236,1390,1708,403,776],
  [0,-896,-596,-640,533,151,425,-1190,-321,-163,821,-1035,956,-171,622,-334,-468,368,870,-56,64,259,239,-2215]
]
def bMat22 : List (List ℤ) := [
  [0,1274636,1673023,-497684,1096719,381529,1374901,-973835,2259,1038472,-64126,-744084,722985,1163458,-1112590,31364,931029,-24582,-472861,-871912,-201840,2067923,4861484,-1099191],
  [0,784,2982,-878,996,-1360,2392,-2750,-132,3638,-587,-5244,-1431,-1521,1534,-66,-303,4539,-2274,-1104,1289,449,4131,-4906],
  [0,5,-2095,-44,173,-286,-1061,2376,2007,-619,167,2387,-535,3033,-54,1723,1465,-2762,315,988,-496,1762,783,2312],
  [0,442,3690,609,739,-546,2151,-2984,-923,2928,-391,-4044,-379,-2368,-52,-1416,-774,3242,-1402,-1250,786,375,3743,-3515],
  [0,-1239,-492,1200,-300,-117,262,-1091,-1872,-292,557,472,2016,-1402,-328,-1509,-774,109,1744,1414,-1275,-791,-1267,809],
  [0,-823,-2240,1464,-1749,677,-1957,1700,-752,-1776,1068,3407,536,-641,-1750,-1175,-183,-2962,1348,585,-413,-830,-3694,4075],
  [0,398,1138,1116,-307,-398,123,448,-327,398,-346,156,-334,-109,-1782,-684,43,-673,71,-474,-101,736,301,1046],
  [0,-1476,-3421,243,-2531,1799,-2295,1335,-1999,-4792,-162,4738,2080,-1021,-1455,-156,49,-2712,1219,1034,-2151,-1551,-5605,4722],
  [0,-84,764,-139,-443,-1870,683,-100,251,967,-1494,-974,-1405,1095,-220,341,1797,-346,-1111,-135,-454,1241,1435,-495],
  [0,401,-694,-19,279,157,-470,1513,491,-942,448,1575,-202,1317,-338,115,-61,-1751,1513,375,-400,-57,-2540,1106],
  [0,395,-751,-465,888,649,-239,370,1082,200,1417,163,-260,352,506,324,-534,-160,146,578,390,396,510,-3],
  [0,139,-1366,156,-843,800,-967,1967,84,-2069,146,2351,-16,1024,-930,1436,139,-1311,64,227,951,-655,-2086,2394],
  [0,-1025,-1013,-279,-952,-880,-699,332,-545,-434,-1077,167,131,-563,872,-174,-38,-273,-61,946,-1648,-164,-1804,370],
  [0,1277,3552,737,1255,-208,1404,-1595,655,3875,1185,-3250,-524,-1003,-281,-1564,-1046,2157,-654,-1784,2692,413,3598,-2866],
  [0,53,1341,819,318,-234,543,-1129,-764,1374,385,-1589,800,-944,-715,-544,-717,1615,-379,-34,584,153,2258,-599],
  [0,-609,-1732,84,-960,213,-1107,1026,466,-296,297,1362,349,-281,1225,6,-558,-1529,1292,892,-1376,606,-1585,1212],
  [0,-963,-2756,-304,-1227,1356,-2291,939,414,-2056,435,1893,138,-1167,210,-177,-680,-1494,-191,1111,-1833,251,-1927,2271],
  [0,477,83,247,-659,568,-345,418,254,5,225,722,-687,-206,-514,-61,208,-421,-29,-762,1126,556,-175,1118],
  [0,-540,-1829,-543,-102,545,-909,529,154,-1526,454,1181,254,-145,304,617,-124,-802,-107,887,-1399,55,-1032,1084],
  [0,-760,-3541,-369,-1226,1277,-2324,2041,217,-3517,502,4285,456,647,-759,494,643,-2845,913,1082,-1100,-184,-4272,4028],
  [0,-37,-749,-1656,230,289,-335,-632,-64,-1411,-1025,312,-110,467,20,43,901,36,-568,89,-1966,763,-3,-334],
  [0,959,3026,616,1433,-850,2339,-1296,-112,2169,-371,-2316,74,600,-203,366,112,2279,-263,-561,1531,347,3523,-1977],
  [1,-383,-120,-375,593,389,259,-746,-3,-1548,57,652,-136,475,-173,205,716,-631,489,-577,-409,403,-216,-650],
  [0,-142,367,277,662,-736,652,116,437,1062,581,-1131,-437,-266,819,1,-703,788,280,886,-178,239,-133,-676]
]
def bMat23 : List (List ℤ) := [
  [0,64144,-641610,625403,-1688955,1087105,-985697,1527367,-369053,-1409361,-434866,1800471,-292352,-149058,-387423,579668,-506780,-968361,-129381,370217,575827,-206470,-1099191,4304708],
  [0,-2595,-2742,1275,-887,-1583,-296,-991,-1069,-2182,-48,1578,-1985,-1702,2005,2211,-2343,-19,285,2014,1382,-5175,-4906,-834],
  [0,1154,-39,-1336,1432,-1617,542,1371,968,999,640,880,33,1601,-1680,-949,2393,-262,-809,-868,-1916,1209,2312,477],
  [0,-1740,-2197,1046,-1700,638,-347,-874,-1158,-2545,330,1272,-708,-1940,335,874,-1964,-1010,628,1524,949,-2580,-3515,538],
  [0,-516,1225,498,281,-748,57,-684,-482,1580,-796,-1870,640,-413,998,-731,-473,931,80,225,-445,594,809,-532],
  [0,913,694,-1147,-964,1874,-316,-349,83,963,-9,-1592,563,-732,-1165,-2217,751,108,-1343,-840,-1355,3975,4075,2013],
  [0,-913,-1338,-136,-2229,2680,-2456,-1571,-1307,-948,-967,85,1096,-1828,511,-1398,-552,-1037,-832,-119,-398,331,1046,1283],
  [0,2561,3636,-296,2256,573,1761,1240,1768,2115,1480,-244,525,1805,-2827,-1449,2044,1282,669,-3686,-144,4287,4722,-659],
  [0,-1235,-1668,17,-1198,143,-1559,-426,-590,-822,-342,791,-220,-970,374,-310,-368,-727,-1066,604,-741,-1194,-495,4],
  [0,-21,547,-1403,317,369,-930,-1191,-673,605,-1480,-2313,1611,-32,1446,-1529,-36,800,-312,-387,-479,-152,1106,-802],
  [0,799,460,-378,1094,-1174,1008,855,406,701,638,96,-80,1159,-777,-179,869,449,694,-48,-177,431,-3,38],
  [0,1939,264,-269,2265,-309,2471,45,2116,-521,1992,1707,-2238,990,-2283,1364,959,-1251,-365,-61,-334,831,2394,-1349],
  [0,-1541,18,719,-597,-968,-420,-1368,-782,720,-1181,-1055,265,-305,1370,101,-562,-17,192,513,-152,-172,370,-1430],
  [0,-1184,-2277,-517,-2320,1368,-1829,-848,-1358,-1597,-667,-443,731,-2124,1221,-757,-1493,-480,-272,1724,-191,-1941,-2866,1569],
  [0,-552,-829,197,-737,-318,-334,-148,-437,-109,-310,435,-185,-787,533,-37,-601,-270,-47,702,-326,-796,-599,1057],
  [0,-429,410,-355,132,-1123,-246,-1077,-833,1380,-1061,-1480,1468,104,814,-897,204,261,327,92,-1088,603,1212,-1306],
  [0,1211,1488,143,813,-861,1536,1553,779,1154,1288,1137,-398,1688,-2588,-833,2068,13,615,-1948,-69,2718,2271,1131],
  [0,1134,-524,-904,204,1324,155,284,392,-1032,1576,1292,-269,-274,-1983,-670,387,-432,-221,-1064,-441,547,1118,175],
  [0,927,1715,41,1382,-1612,879,1263,462,2159,405,-273,856,1524,-754,-965,1561,1192,975,-1370,-566,1366,1084,-610],
  [0,1945,1232,-75,2030,543,2022,42,2154,271,2090,1591,-1252,1549,-2815,448,1271,-1078,21,-1330,79,2922,4028,-335],
  [0,260,-365,856,-372,748,463,456,703,-658,1006,1669,-799,594,-892,1308,407,-1523,518,-115,1171,987,-334,637],
  [0,-755,-1773,-259,-607,1784,-639,-601,-429,-2280,807,780,415,-741,467,1214,-1111,-781,219,247,1219,-1437,-1977,-959],
  [0,1332,1030,445,890,-282,1301,2172,1301,119,1132,1235,-939,761,-1206,904,398,396,281,-216,-3,776,-650,1116],
  [1,-1474,-246,-577,-964,-334,-1572,-1033,-1813,243,-2121,-2249,696,-730,2682,-1045,-402,1186,-1113,343,232,-2215,-676,153]
]
def bMats : List (List (List ℤ)) := [bMat0, bMat1, bMat2, bMat3, bMat4, bMat5, bMat6, bMat7, bMat8, bMat9, bMat10, bMat11, bMat12, bMat13, bMat14, bMat15, bMat16, bMat17, bMat18, bMat19, bMat20, bMat21, bMat22, bMat23]
def tMat : List (List ℤ) := [
  [24,3,10,-5,-6,-6,6,-4,-8,5,5,7,1,-3,-8,-8,7,2,8,8,6,11,-8,6],
  [3,63473845,17682913,-28357865,15112661,25227164,21439169,29151039,7081791,2459796,14602140,8733650,-5325394,31719728,-31535991,15018608,9406722,-13571190,2526758,-14180741,8236755,27914328,30613689,1578485],
  [10,17682913,76409596,22545171,31320374,-15280202,17672662,1280048,-19285442,26215473,-25563323,-27292765,25295525,26524927,-27401866,-21875288,-2225157,27497486,8826928,-15233096,3312336,2785249,40097430,-15398394],
  [-5,-28357865,22545171,85178133,-12995729,-3819902,-6555881,-6020391,-2365763,16773898,230596,-305452,-3588212,-33104046,4241769,1195028,-32216710,-8609922,18886778,23392731,11241519,-14188042,-11978153,14985965],
  [-6,15112661,31320374,-12995729,85928220,-37425012,33470254,-10437698,15727356,14242053,6068681,-3468511,-1256289,47637181,-30745662,-18987188,17273533,20653850,12531548,-2439842,-1220002,-6431809,26342592,-40477782],
  [-6,25227164,-15280202,-3819902,-37425012,97432360,-29961860,1612692,-1934206,-25776544,25671236,20408640,16906190,-30842430,-4748256,10192084,-33918142,-16382084,11671164,-22634256,32672660,38037518,9174104,26085000],
  [6,21439169,17672662,-6555881,33470254,-29961860,82227428,-7723976,-6142980,-10991785,25322041,-1775719,-21824349,23372743,-40589804,22384702,15922965,-12790104,4975132,9023178,-8485032,10690121,32970314,-23620642],
  [-4,29151039,1280048,-6020391,-10437698,1612692,-7723976,86331068,34808554,-1651903,17264953,22586639,-17678379,36086299,-1016706,28482588,-769171,-29348376,-8719884,-10765826,16743746,5793357,-23301406,36671176],
  [-8,7081791,-19285442,-2365763,15727356,-1934206,-6142980,34808554,86053920,21249867,42576801,13940865,-43744099,22143481,20782358,20546332,4942207,-43234496,-6658518,4021716,18762708,20465519,114006,-8820502],
  [5,2459796,26215473,16773898,14242053,-25776544,-10991785,-1651903,21249867,90074695,-2789001,-30368613,13641949,-2999675,34090353,-37379916,19024761,26005650,5830770,-9005679,924147,13886029,24880187,-33836167],
  [5,14602140,-25563323,230596,6068681,25671236,25322041,17264953,42576801,-2789001,104651267,12255907,-21076965,-21790215,-16720833,10698134,-23739093,-22769346,2800244,-5621091,23616407,19827619,-1532185,-10389553],
  [7,8733650,-27292765,-305452,-3468511,20408640,-1775719,22586639,13940865,-30368613,12255907,83734631,2375677,28083669,-20925341,19312768,11906827,-52769162,27718138,-9185845,15095517,12669995,-17803459,43260213],
  [1,-5325394,25295525,-3588212,-1256289,16906190,-21824349,-17678379,-43744099,13641949,-21076965,2375677,102957523,10656817,-24155459,-52027848,5261671,25742430,34267156,-22094413,-14285823,18659267,17323477,-7034751],
  [-3,31719728,26524927,-33104046,47637181,-30842430,23372743,36086299,22143481,-2999675,-21790215,28083669,10656817,122228403,-40988391,13434370,56495385,-39970556,15694900,506827,4424699,27632581,27994727,-3515453],
  [-8,-31535991,-27401866,4241769,-30745662,-4748256,-40589804,-1016706,20782358,34090353,-16720833,-20925341,-24155459,-40988391,105913776,7746878,-14764009,21010484,-15248834,-4353596,20435038,-24243123,-26695530,-9349042],
  [-8,15018608,-21875288,1195028,-18987188,10192084,22384702,28482588,20546332,-37379916,10698134,19312768,-52027848,13434370,7746878,92916384,-10715342,-35979422,-21576824,18848482,19241752,8028430,817990,13929626],
  [7,9406722,-2225157,-32216710,17273533,-33918142,15922965,-769171,4942207,19024761,-23739093,11906827,5261671,56495385,-14764009,-10715342,89911879,-21745888,-7428208,-6649037,-32078357,30304325,22361533,-12105709],
  [2,-13571190,27497486,-8609922,20653850,-16382084,-12790104,-29348376,-43234496,26005650,-22769346,-52769162,25742430,-39970556,21010484,-35979422,-21745888,125885536,-5559452,-32225238,8822950,-36306950,-625064,-23264718],
  [8,2526758,8826928,18886778,12531548,11671164,4975132,-8719884,-6658518,5830770,2800244,27718138,34267156,15694900,-15248834,-21576824,-7428208,-5559452,80382580,-8824760,14823318,20235948,-11359580,-3100536],
  [8,-14180741,-15233096,23392731,-2439842,-22634256,9023178,-10765826,4021716,-9005679,-5621091,-9185845,-22094413,506827,-4353596,18848482,-6649037,-32225238,-8824760,80990332,-30387598,-8203483,-20898876,8842674],
  [6,8236755,3312336,11241519,-1220002,32672660,-8485032,16743746,18762708,924147,23616407,15095517,-14285823,4424699,20435038,19241752,-32078357,8822950,14823318,-30387598,90933664,-10648129,-4847528,13837710],
  [11,27914328,2785249,-14188042,-6431809,38037518,10690121,5793357,20465519,13886029,19827619,12669995,18659267,27632581,-24243123,8028430,30304325,-36306950,20235948,-8203483,-10648129,101762379,49655739,-4939391],
  [-8,30613689,40097430,-11978153,26342592,9174104,32970314,-23301406,114006,24880187,-1532185,-17803459,17323477,27994727,-26695530,817990,22361533,-625064,-11359580,-20898876,-4847528,49655739,116660296,-26329804],
  [6,1578485,-15398394,14985965,-40477782,26085000,-23620642,36671176,-8820502,-33836167,-10389553,43260213,-7034751,-3515453,-9349042,13929626,-12105709,-23264718,-3100536,8842674,13837710,-4939391,-26329804,103282548]
]
def aMat : List (List ℤ) := [
  [1299642222,2040,-4558,4027,423,1082,2223,-1421,770,191,-1080,-1785,856,3704,716,-866,-2141,391,-1927,-2965,-1747,28,-968,690],
  [2040,7642,-3664,5445,-1171,-3879,566,-2971,1988,-3956,-562,-636,2136,2077,2218,-2567,-1426,1059,-2619,-1803,309,2100,-1098,25],
  [-4558,-3664,5652,-4783,94,586,-2168,1456,-772,754,1471,1391,-1089,-3383,-729,1994,2355,-761,2423,2546,625,-1152,924,-253],
  [4027,5445,-4783,6192,-944,-1422,1948,-2205,1514,-2585,-913,-791,1416,3741,1848,-2747,-1879,1492,-2967,-2345,-681,1562,-1117,-85],
  [423,-1171,94,-944,2362,339,-583,452,-1126,998,11,-1015,176,-1191,-263,1343,273,-1397,413,-427,129,51,-228,832],
  [1082,-3879,586,-1422,339,4366,1532,1159,-535,2827,-177,133,-1200,1025,-850,762,213,215,572,293,-1392,-1778,-21,64],
  [2223,566,-2168,1948,-583,1532,3068,-545,1190,402,-1220,-185,547,2177,413,-1237,-1243,867,-1484,-1025,-832,-12,-881,148],
  [-1421,-2971,1456,-2205,452,1159,-545,3444,-961,219,-222,880,-931,-2422,-796,75,1593,-10,1565,2207,866,-725,1640,-1200],
  [770,1988,-772,1514,-1126,-535,1190,-961,2574,-1437,-837,-20,1182,421,350,-903,-107,1009,-713,-245,1,106,-368,-11],
  [191,-3956,754,-2585,998,2827,402,219,-1437,4416,137,-343,-1132,457,-1664,2172,-639,-1083,724,-567,-1119,-1331,-519,921],
  [-1080,-562,1471,-913,11,-177,-1220,-222,-837,137,1526,119,-431,-110,251,733,562,-235,667,321,-265,-336,216,257],
  [-1785,-636,1391,-791,-1015,133,-185,880,-20,-343,119,2222,-690,-556,44,-711,352,918,53,1543,286,-59,705,-1197],
  [856,2136,-1089,1416,176,-1200,547,-931,1182,-1132,-431,-690,1796,-51,604,-147,-154,-66,-864,-641,344,510,-590,422],
  [3704,2077,-3383,3741,-1191,1025,2177,-2422,421,457,-110,-556,-51,5310,1018,-1517,-2682,1221,-2290,-2466,-2028,346,-1385,473],
  [716,2218,-729,1848,-263,-850,413,-796,350,-1664,251,44,604,1018,1720,-1103,-297,472,-871,-362,-218,682,-243,26],
  [-866,-2567,1994,-2747,1343,762,-1237,75,-903,2172,733,-711,-147,-1517,-1103,3004,795,-1355,1498,-61,-255,-971,-140,989],
  [-2141,-1426,2355,-1879,273,213,-1243,1593,-107,-639,562,352,-154,-2682,-297,795,2676,-130,1650,1879,962,-822,1030,-429],
  [391,1059,-761,1492,-1397,215,867,-10,1009,-1083,-235,918,-66,1221,472,-1355,-130,1810,-616,450,-277,130,214,-727],
  [-1927,-2619,2423,-2967,413,572,-1484,1565,-713,724,667,53,-864,-2290,-871,1498,1650,-616,2576,1434,334,-1162,1163,-37],
  [-2965,-1803,2546,-2345,-427,293,-1025,2207,-245,-567,321,1543,-641,-2466,-362,-61,1879,450,1434,3072,1183,-573,1483,-1191],
  [-1747,309,625,-681,129,-1392,-832,866,1,-1119,-265,286,344,-2028,-218,-255,962,-277,334,1183,1814,520,574,-565],
  [28,2100,-1152,1562,51,-1778,-12,-725,106,-1331,-336,-59,510,346,682,-971,-822,130,-1162,-573,520,1764,-538,-79],
  [-968,-1098,924,-1117,-228,-21,-881,1640,-368,-519,216,705,-590,-1385,-243,-140,1030,214,1163,1483,574,-538,1610,-732],
  [690,25,-253,-85,832,64,148,-1200,-11,921,257,-1197,422,473,26,989,-429,-727,-37,-1191,-565,-79,-732,1560]
]
-- ALL MAXIMAL ORDER IDENTITIES ASSERTED

end MaximalOrderData

/-! ## 8. Instantiation to `f₂₃` and proof of `T2b` -/

private lemma f23_evalRev_eq : OrderCert.evalRev MaximalOrderData.f23CoeffsRev = f23 := by
  unfold OrderCert.evalRev MaximalOrderData.f23CoeffsRev f23
  simp only [List.foldl, map_neg, map_ofNat, map_one]
  ring

set_option maxHeartbeats 2000000 in
/-- Kernel-checked (`decide +kernel`, zero `native_decide`) verification of the entire maximal-order
certificate for `f₂₃`. -/
theorem f23_orderCert_ok :
    OrderCert.checkCert 24 MaximalOrderData.W MaximalOrderData.W2
      10000000 2000000000 100 MaximalOrderData.dCert
      MaximalOrderData.f23CoeffsRev MaximalOrderData.trVec
      MaximalOrderData.xMat MaximalOrderData.tMat MaximalOrderData.aMat
      MaximalOrderData.bMats = true := by
  decide +kernel

private instance : Fact (Irreducible f23Q) := ⟨f23Q_irreducible⟩

/-- The stem field `AdjoinRoot f23Q` is a number field of degree 24. -/
noncomputable instance instNumberFieldAdjoinRootF23Q : NumberField (AdjoinRoot f23Q) := by
  have hfQ_ne : f23Q ≠ 0 := f23Q_irreducible.ne_zero
  haveI : Module.Finite ℚ (AdjoinRoot f23Q) := (AdjoinRoot.powerBasis hfQ_ne).finite
  exact NumberField.of_module_finite ℚ (AdjoinRoot f23Q)

/-- **Field discriminant divisibility for `f₂₃`:**
`NumberField.discr (AdjoinRoot f23Q) ∣ 31191279938^24`, where
`31191279938 = 2 * 7 * 13 * 23^2 * 47 * 61 * 113`. -/
theorem f23Q_adjoinRoot_discr_dvd :
    NumberField.discr (AdjoinRoot f23Q) ∣ (31191279938 : ℤ) ^ 24 := by
  haveI : Fact (Irreducible (f23.map (Int.castRingHom ℚ))) := ⟨f23Q_irreducible⟩
  exact OrderCert.discr_dvd_pow_of_cert f23_orderCert_ok f23_evalRev_eq f23_natDegree f23_monic

private lemma exists_prime_mem_of_heightOneSpectrum_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 ℚ) ∈ v.asIdeal := by
  let I : Ideal ℤ := Ideal.comap (algebraMap ℤ (𝓞 ℚ)) v.asIdeal
  have hI_prime : I.IsPrime := Ideal.IsPrime.comap _
  have hring : algebraMap ℤ (𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm.toRingHom :=
    RingHom.ext_int _ _
  have hsurj : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
    rw [hring]; exact Rat.ringOfIntegersEquiv.symm.surjective
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨m, rfl⟩ := hsurj x
    have hm : m ∈ I := hx
    rw [hbot, Ideal.mem_bot] at hm
    simp [hm]
  let g : ℤ := Submodule.IsPrincipal.generator I
  have hI_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hg0 : g ≠ 0 := by
    intro h0
    apply hI_ne
    rw [hI_span, h0, Ideal.span_singleton_zero]
  have hg_prime : Prime g := by
    rw [← Ideal.span_singleton_prime hg0, ← hI_span]
    exact hI_prime
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hg_prime, ?_⟩
  have hmemI : (g.natAbs : ℤ) ∈ I := by
    rw [hI_span, Ideal.mem_span_singleton]
    rcases Int.natAbs_eq g with h | h
    · exact ⟨1, by linarith⟩
    · exact ⟨-1, by linarith⟩
  have hmem : algebraMap ℤ (𝓞 ℚ) (g.natAbs : ℤ) ∈ v.asIdeal := hmemI
  simpa using hmem

/-- **Target `T2b` (unconditional in the `PSL₂(𝔽₂₃)`-isomorphism):**
At every finite place `v` of `ℚ` not above `{2, 7, 13, 23, 47, 61, 113}`, the local Brauer
invariant of `sl2_23_brauerClass` attached to `f23Q.SplittingField` vanishes. -/
theorem finiteInvAt_f23_unramified_odd_of_iso
    (iso : PSL2 23 ≃* (f23Q.SplittingField ≃ₐ[ℚ] f23Q.SplittingField))
    (v : HeightOneSpectrum (𝓞 ℚ))
    (h2 : (2 : 𝓞 ℚ) ∉ v.asIdeal)
    (h7 : (7 : 𝓞 ℚ) ∉ v.asIdeal)
    (h13 : (13 : 𝓞 ℚ) ∉ v.asIdeal)
    (h23 : (23 : 𝓞 ℚ) ∉ v.asIdeal)
    (h47 : (47 : 𝓞 ℚ) ∉ v.asIdeal)
    (h61 : (61 : 𝓞 ℚ) ∉ v.asIdeal)
    (h113 : (113 : 𝓞 ℚ) ∉ v.asIdeal) :
    finiteInvAt ℚ v (sl2_23_brauerClass
      { L := f23Q.SplittingField
        to_field := inferInstance
        to_algebra := inferInstance
        to_isGalois := IsGalois.of_separable_splitting_field f23Q_irreducible.separable
        iso := iso }) = 0 := by
  obtain ⟨p, hp, hpv⟩ := exists_prime_mem_of_heightOneSpectrum_rat v
  have hndvd : ¬ (p : ℤ) ∣ NumberField.discr (AdjoinRoot f23Q) := by
    intro hdvd
    have hdvd_pow : (p : ℤ) ∣ (31191279938 : ℤ) ^ 24 := dvd_trans hdvd f23Q_adjoinRoot_discr_dvd
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hd1 : (p : ℤ) ∣ 31191279938 := hpZ.dvd_of_dvd_pow hdvd_pow
    have hfac : (31191279938 : ℤ) = 2 * (7 * (13 * (23 * (23 * (47 * (61 * 113)))))) := by
      decide
    rw [hfac] at hd1
    have hcases : (p : ℤ) ∣ 2 ∨ (p : ℤ) ∣ 7 ∨ (p : ℤ) ∣ 13 ∨ (p : ℤ) ∣ 23 ∨
        (p : ℤ) ∣ 47 ∨ (p : ℤ) ∣ 61 ∨ (p : ℤ) ∣ 113 := by
      rcases hpZ.dvd_mul.mp hd1 with h | hd1
      · exact Or.inl h
      rcases hpZ.dvd_mul.mp hd1 with h | hd1
      · exact Or.inr (Or.inl h)
      rcases hpZ.dvd_mul.mp hd1 with h | hd1
      · exact Or.inr (Or.inr (Or.inl h))
      rcases hpZ.dvd_mul.mp hd1 with h | hd1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      rcases hpZ.dvd_mul.mp hd1 with h | hd1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      rcases hpZ.dvd_mul.mp hd1 with h | hd1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      rcases hpZ.dvd_mul.mp hd1 with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rcases hcases with h | h | h | h | h | h | h
    · have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h)
      subst heq; exact h2 hpv
    · have heq : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h)
      subst heq; exact h7 hpv
    · have heq : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h)
      subst heq; exact h13 hpv
    · have heq : p = 23 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h)
      subst heq; exact h23 hpv
    · have heq : p = 47 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h)
      subst heq; exact h47 hpv
    · have heq : p = 61 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h)
      subst heq; exact h61 hpv
    · have heq : p = 113 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h)
      subst heq; exact h113 hpv
  exact finiteInvAt_sl2_23_eq_zero_of_not_dvd_discr_adjoinRoot iso hp hndvd v hpv

end Sl2F23Galois
