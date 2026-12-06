import Sl2F23Galois.Psl23Factor11Cert
import Sl2F23Galois.Psl23Irreducible
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Soundness of the degree-11 factorization certificate for `f₂₃` over `𝒪_K ⊗ 𝒪_K`

This module proves that the kernel-checked CRT certificate in `Sl2F23Galois/Psl23Factor11Cert.lean`
implies that for every root `α₁` of `f₂₃` in `f23Q.SplittingField`, the point stabilizer `G_{α₁}`
is **not** 2-transitive on the 23 remaining roots:

* `Sl2F23Galois.f23_gal_stabilizer_not_two_transitive`
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Sl2F23Galois.Factor11

open Polynomial BigOperators Sl2F23Galois.Factor11Data
open scoped Matrix

/-! ## Section 1: Generic `List` and finite-sum specification lemmas -/

section ListSpecs

private lemma poly_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coeff_add, ih]

private lemma sum_mul_sum {R : Type*} [CommSemiring R] (f g : Fin 24 → R) :
    (∑ c : Fin 24, f c) * (∑ d : Fin 24, g d) = ∑ c : Fin 24, ∑ d : Fin 24, f c * g d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _

private lemma sum2_mul_sum2 {R : Type*} [CommSemiring R] (f g : Fin 24 → Fin 24 → R) :
    (∑ a1 : Fin 24, ∑ b1 : Fin 24, f a1 b1) * (∑ a2 : Fin 24, ∑ b2 : Fin 24, g a2 b2) =
      ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24, f a1 b1 * g a2 b2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a2 _ => Finset.mul_sum _ _ _

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma getD_map {α β : Type*} (f : α → β) (l : List α) (d1 : α) (d2 : β)
    {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i d2 = f (l.getD i d1) := by
  rw [getD_eq_getElem_of_lt (l.map f) d2 (by simpa using hi),
      getD_eq_getElem_of_lt l d1 hi, List.getElem_map]

private lemma getD_tail {α : Type*} (l : List α) (d : α) (i : ℕ) :
    l.tail.getD i d = l.getD (i + 1) d := by
  cases l with
  | nil => simp [List.getD]
  | cons a t => simp [List.getD]

private lemma getD_take {α : Type*} (l : List α) (d : α) {n i : ℕ} (hi : i < n) :
    (l.take n).getD i d = l.getD i d := by
  by_cases hl : i < l.length
  · rw [getD_eq_getElem_of_lt (l.take n) d (by simp [hl, hi]),
        getD_eq_getElem_of_lt l d hl, List.getElem_take]
  · have hge : l.length ≤ i := Nat.le_of_not_lt hl
    have hge' : (l.take n).length ≤ i := by
      simp only [List.length_take]; omega
    rw [List.getD_eq_default _ _ hge', List.getD_eq_default _ _ hge]

private lemma getD_drop {α : Type*} (l : List α) (d : α) (n i : ℕ) :
    (l.drop n).getD i d = l.getD (n + i) d := by
  by_cases h : n + i < l.length
  · rw [getD_eq_getElem_of_lt (l.drop n) d (by simp; omega),
        getD_eq_getElem_of_lt l d h, List.getElem_drop]
  · have hge : l.length ≤ n + i := Nat.le_of_not_lt h
    have hge' : (l.drop n).length ≤ i := by
      simp only [List.length_drop]; omega
    rw [List.getD_eq_default _ _ hge', List.getD_eq_default _ _ hge]

private lemma getD_zipWith {α β γ : Type*} (f : α → β → γ) (xs : List α) (ys : List β)
    (da : α) (db : β) (dc : γ) {i : ℕ} (hx : i < xs.length) (hy : i < ys.length) :
    (List.zipWith f xs ys).getD i dc = f (xs.getD i da) (ys.getD i db) := by
  rw [getD_eq_getElem_of_lt (List.zipWith f xs ys) dc (by simp [hx, hy]),
      getD_eq_getElem_of_lt xs da hx, getD_eq_getElem_of_lt ys db hy, List.getElem_zipWith]

private lemma dotNatAcc_eq : ∀ (xs ys : List ℕ) (acc : ℕ), xs.length = ys.length →
    dotNatAcc xs ys acc = acc + ∑ i : Fin xs.length, xs.getD i.val 0 * ys.getD i.val 0
  | [], [], acc, _ => by simp [dotNatAcc]
  | x :: xs, y :: ys, acc, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [dotNatAcc, List.length_cons, Fin.sum_univ_succ]
    rw [dotNatAcc_eq xs ys (acc + x * y) h]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
    ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

private lemma dotNatMod_cast_zmod {m : ℕ} {xs ys : List ℕ}
    (hx : xs.length = 24) (hy : ys.length = 24) :
    ((dotNatMod xs ys m : ℕ) : ZMod m) =
      ∑ i : Fin 24, (xs.getD i.val 0 : ZMod m) * (ys.getD i.val 0 : ZMod m) := by
  unfold dotNatMod
  rw [ZMod.natCast_mod, dotNatAcc_eq xs ys 0 (hx.trans hy.symm), zero_add]
  have hsum : (∑ i : Fin xs.length, xs.getD i.val 0 * ys.getD i.val 0) =
      ∑ i : Fin 24, xs.getD i.val 0 * ys.getD i.val 0 :=
    Fintype.sum_equiv (finCongr hx) _ _ fun _ => rfl
  rw [hsum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul]

private lemma dotNatIntAcc_cast_zmod (m : ℕ) : ∀ (xs : List ℕ) (ys : List ℤ) (pos neg : ℕ),
    xs.length = ys.length →
    ((dotNatIntAcc xs ys pos neg).1 : ZMod m) - ((dotNatIntAcc xs ys pos neg).2 : ZMod m) =
      (pos : ZMod m) - (neg : ZMod m) +
        ∑ i : Fin xs.length, (xs.getD i.val 0 : ZMod m) * (ys.getD i.val 0 : ZMod m)
  | [], [], pos, neg, _ => by simp [dotNatIntAcc]
  | x :: xs, (.ofNat y) :: ys, pos, neg, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [dotNatIntAcc, List.length_cons, Fin.sum_univ_succ]
    rw [dotNatIntAcc_cast_zmod m xs ys (pos + x * y) neg h]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
      Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
    ring
  | x :: xs, (.negSucc y) :: ys, pos, neg, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [dotNatIntAcc, List.length_cons, Fin.sum_univ_succ]
    rw [dotNatIntAcc_cast_zmod m xs ys pos (neg + x * (y + 1)) h]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
      Int.cast_negSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

private lemma dotNatIntMod_cast_zmod {m : ℕ} (hm : 0 < m) {xs : List ℕ} {ys : List ℤ}
    (hx : xs.length = 24) (hy : ys.length = 24) :
    ((dotNatIntMod xs ys m : ℕ) : ZMod m) =
      ∑ i : Fin 24, (xs.getD i.val 0 : ZMod m) * (ys.getD i.val 0 : ZMod m) := by
  unfold dotNatIntMod
  set pn := dotNatIntAcc xs ys 0 0
  set p := pn.1 % m
  set n := pn.2 % m
  have hn_lt : n < m := Nat.mod_lt _ hm
  have hcast : (((if n ≤ p then p - n else p + m - n) : ℕ) : ZMod m) =
      (p : ZMod m) - (n : ZMod m) := by
    split_ifs with hle
    · rw [Nat.cast_sub hle]
    · have hle' : n ≤ p + m := by omega
      rw [Nat.cast_sub hle', Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [hcast]
  change ((pn.1 % m : ℕ) : ZMod m) - ((pn.2 % m : ℕ) : ZMod m) = _
  rw [ZMod.natCast_mod, ZMod.natCast_mod, dotNatIntAcc_cast_zmod m xs ys 0 0 (hx.trans hy.symm)]
  simp only [Nat.cast_zero, sub_self, zero_add]
  exact Fintype.sum_equiv (finCongr hx) _ _ fun _ => rfl

private lemma dotIntAcc_eq : ∀ (xs ys : List ℤ) (acc : ℤ), xs.length = ys.length →
    dotIntAcc xs ys acc = acc + ∑ i : Fin xs.length, xs.getD i.val 0 * ys.getD i.val 0
  | [], [], acc, _ => by simp [dotIntAcc]
  | x :: xs, y :: ys, acc, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [dotIntAcc, List.length_cons, Fin.sum_univ_succ]
    rw [dotIntAcc_eq xs ys (acc + x * y) h]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
    ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

private lemma prependCol_length {α : Type*} :
    ∀ (xs : List α) (rs : List (List α)), xs.length = rs.length →
      (prependCol xs rs).length = rs.length
  | [], [], _ => rfl
  | x :: xs, r :: rs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [prependCol, prependCol_length xs rs h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma prependCol_getD {α : Type*} (d : α) :
    ∀ (xs : List α) (rs : List (List α)), xs.length = rs.length →
      ∀ {j : ℕ}, j < rs.length →
        (prependCol xs rs).getD j [] = xs.getD j d :: rs.getD j []
  | [], [], _, j, hj => by simp at hj
  | x :: xs, r :: rs, h, 0, _ => by simp [prependCol]
  | x :: xs, r :: rs, h, j + 1, hj => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    simp only [prependCol, List.getD_cons_succ]
    exact prependCol_getD d xs rs h hj
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

private lemma transposeStrict_spec {α : Type*} (d : α) (n : ℕ) :
    ∀ (rows : List (List α)), (∀ r ∈ rows, r.length = n) →
      (transposeStrict n rows).length = n ∧
      (∀ j, j < n → ((transposeStrict n rows).getD j []).length = rows.length) ∧
      (∀ j, j < n → ∀ i, i < rows.length →
        ((transposeStrict n rows).getD j []).getD i d = (rows.getD i []).getD j d)
  | [], _ => by
    refine ⟨by simp [transposeStrict], ?_, ?_⟩
    · intro j hj
      rw [transposeStrict, List.foldr_nil,
          getD_eq_getElem_of_lt (List.replicate n ([] : List α)) [] (by simp [hj]),
          List.getElem_replicate]
      rfl
    · intro _ _ i hi; simp at hi
  | r :: rs, hlen => by
    have hr : r.length = n := hlen r (by simp)
    have hrs : ∀ r' ∈ rs, r'.length = n := fun r' hr' => hlen r' (by simp [hr'])
    obtain ⟨htlen, htrow, htget⟩ := transposeStrict_spec d n rs hrs
    have hfold : transposeStrict n (r :: rs) = prependCol r (transposeStrict n rs) := rfl
    rw [hfold]
    have hpre_len : (prependCol r (transposeStrict n rs)).length = n := by
      rw [prependCol_length r (transposeStrict n rs) (hr.trans htlen.symm), htlen]
    refine ⟨hpre_len, ?_, ?_⟩
    · intro j hj
      have hj' : j < (transposeStrict n rs).length := by omega
      rw [prependCol_getD d r (transposeStrict n rs) (hr.trans htlen.symm) hj']
      simp only [List.length_cons, Nat.succ.injEq]
      exact htrow j hj
    · intro j hj i hi
      have hj' : j < (transposeStrict n rs).length := by omega
      rw [prependCol_getD d r (transposeStrict n rs) (hr.trans htlen.symm) hj']
      cases i with
      | zero => simp
      | succ i' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        simp only [List.getD_cons_succ]
        exact htget j hj i' hi

/-! ### Polynomial list specs over `ZMod m` -/

private noncomputable def polyOfListNat (m : ℕ) : List ℕ → (ZMod m)[X]
  | [] => 0
  | c :: cs => C (c : ZMod m) + X * polyOfListNat m cs

private lemma coeff_polyOfListNat (m : ℕ) : ∀ (cs : List ℕ) (k : ℕ),
    (polyOfListNat m cs).coeff k = (cs.getD k 0 : ZMod m)
  | [], k => by simp [polyOfListNat]
  | c :: cs, 0 => by simp [polyOfListNat]
  | c :: cs, k + 1 => by
    simp [polyOfListNat, coeff_X_mul, coeff_polyOfListNat m cs k]

private lemma polyOfListNat_map_mod (m : ℕ) : ∀ (cs : List ℕ),
    polyOfListNat m (cs.map (· % m)) = polyOfListNat m cs
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, polyOfListNat, ZMod.natCast_mod, polyOfListNat_map_mod m cs]

private lemma polyOfListNat_addScaledNat (m : ℕ) (a : ℕ) :
    ∀ (xs ys : List ℕ),
      polyOfListNat m (addScaledNat a xs ys) =
        C (a : ZMod m) * polyOfListNat m xs + polyOfListNat m ys
  | [], ys => by simp [addScaledNat, polyOfListNat]
  | x :: xs, [] => by
    simp only [addScaledNat, polyOfListNat, polyOfListNat_addScaledNat m a xs [],
      Nat.cast_mul, map_mul, add_zero]
    ring
  | x :: xs, y :: ys => by
    simp only [addScaledNat, polyOfListNat, polyOfListNat_addScaledNat m a xs ys,
      Nat.cast_add, Nat.cast_mul, map_add, map_mul]
    ring

private lemma polyOfListNat_polyMulNat (m : ℕ) :
    ∀ (xs ys : List ℕ),
      polyOfListNat m (polyMulNat xs ys) = polyOfListNat m xs * polyOfListNat m ys
  | [], ys => by simp [polyMulNat, polyOfListNat]
  | x :: xs, ys => by
    simp only [polyMulNat, polyOfListNat_addScaledNat, polyOfListNat,
      polyOfListNat_polyMulNat m xs ys, Nat.cast_zero, map_zero, zero_add]
    ring

private lemma polyOfListNat_polyMulMod (m : ℕ) (xs ys : List ℕ) :
    polyOfListNat m (polyMulMod xs ys m) = polyOfListNat m xs * polyOfListNat m ys := by
  rw [polyMulMod, polyOfListNat_map_mod, polyOfListNat_polyMulNat]

private lemma polyOfListNat_mulLinearSubModAux {m : ℕ} (hm : 0 < m) (r : ℕ) :
    ∀ (prev : ℕ) (cs : List ℕ),
      polyOfListNat m (mulLinearSubModAux r m prev cs) =
        C (prev : ZMod m) + (X - C (r : ZMod m)) * polyOfListNat m cs
  | prev, [] => by
    simp [mulLinearSubModAux, polyOfListNat, ZMod.natCast_mod]
  | prev, c :: cs => by
    have hlt : (r * c) % m < m := Nat.mod_lt _ hm
    have hle : (r * c) % m ≤ m := Nat.le_of_lt hlt
    have hcoeff : (((prev + (m - (r * c) % m)) % m : ℕ) : ZMod m) =
        (prev : ZMod m) - (r : ZMod m) * (c : ZMod m) := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self,
          ZMod.natCast_mod, Nat.cast_mul]
      ring
    simp only [mulLinearSubModAux, polyOfListNat, hcoeff,
      polyOfListNat_mulLinearSubModAux hm r c cs, map_sub, map_mul]
    ring

private lemma polyOfListNat_mulLinearSubMod {m : ℕ} (hm : 0 < m) (p : List ℕ) (r : ℕ) :
    polyOfListNat m (mulLinearSubMod p r m) = (X - C (r : ZMod m)) * polyOfListNat m p := by
  rw [mulLinearSubMod, polyOfListNat_mulLinearSubModAux hm r 0 p]
  simp

private lemma intToModNat_cast_zmod {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ((intToModNat x m : ℕ) : ZMod m) = (x : ZMod m) := by
  cases x with
  | ofNat n =>
    simp [intToModNat, ZMod.natCast_mod]
  | negSucc n =>
    have hle : (n + 1) % m ≤ m := Nat.le_of_lt (Nat.mod_lt _ hm)
    simp only [intToModNat, ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self,
      Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    ring

private lemma polyOfListNat_f23ScaledMod {m : ℕ} (hm : 0 < m) (d : ℕ) :
    polyOfListNat m (f23ScaledMod d m) =
      C ((d : ZMod m) ^ 2) * f23.map (Int.castRingHom (ZMod m)) := by
  rw [RealRootCert.f23_eq_polyOfListInt]
  unfold f23ScaledMod
  suffices ∀ cs : List ℤ,
      polyOfListNat m (cs.map (fun c => ((d * d) % m * intToModNat c m) % m)) =
        C ((d : ZMod m) ^ 2) * (RealRootCert.polyOfListInt cs).map (Int.castRingHom (ZMod m)) by
    exact this RealRootCert.f23Coeffs
  intro cs
  induction cs with
  | nil => simp [polyOfListNat, RealRootCert.polyOfListInt]
  | cons c cs ih =>
    simp only [List.map_cons, polyOfListNat, RealRootCert.polyOfListInt, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, ih, ZMod.natCast_mod,
      Nat.cast_mul, intToModNat_cast_zmod hm, Int.coe_castRingHom]
    rw [sq, map_mul]
    ring

/-! ### Bounds list specs -/

private lemma le_maxNatList_of_mem : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ maxNatList l
  | [], _, h => by simp at h
  | a :: l, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (le_maxNatList_of_mem hx) (le_max_right _ _)

private lemma sumAbsList_eq : ∀ (l : List ℤ),
    sumAbsList l = ∑ i : Fin l.length, (l.getD i.val 0).natAbs
  | [] => by simp [sumAbsList]
  | x :: xs => by
    simp only [sumAbsList, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ, sumAbsList_eq xs]

private lemma matL1_eq : ∀ (A : List (List ℤ)),
    matL1 A = ∑ i : Fin A.length, sumAbsList (A.getD i.val [])
  | [] => by simp [matL1]
  | r :: rs => by
    have hstep : matL1 (r :: rs) = sumAbsList r + matL1 rs := rfl
    rw [hstep, matL1_eq rs]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ]

private lemma getD_addScaledNat (a : ℕ) : ∀ (xs ys : List ℕ) (k : ℕ),
    (addScaledNat a xs ys).getD k 0 = ys.getD k 0 + a * xs.getD k 0
  | [], ys, k => by simp [addScaledNat]
  | x :: xs, [], 0 => by simp [addScaledNat]
  | x :: xs, [], k + 1 => by
    simp only [addScaledNat, List.getD_cons_succ, List.getD_nil]
    simpa using getD_addScaledNat a xs [] k
  | x :: xs, y :: ys, 0 => by simp [addScaledNat]
  | x :: xs, y :: ys, k + 1 => by
    simp only [addScaledNat, List.getD_cons_succ]
    exact getD_addScaledNat a xs ys k

private lemma getD_polyMulNat : ∀ (xs ys : List ℕ) (k : ℕ),
    (polyMulNat xs ys).getD k 0 =
      ∑ i : Fin xs.length, if i.val ≤ k then xs.getD i.val 0 * ys.getD (k - i.val) 0 else 0
  | [], ys, k => by simp [polyMulNat]
  | x :: xs, ys, 0 => by
    rw [polyMulNat, getD_addScaledNat, List.getD_cons_zero, zero_add]
    simp
  | x :: xs, ys, k + 1 => by
    rw [polyMulNat, getD_addScaledNat, List.getD_cons_succ, getD_polyMulNat xs ys k]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, List.getD_cons_zero,
      List.getD_cons_succ, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.succ_le_succ_iff,
      Nat.succ_sub_succ_eq_sub]
    rw [add_comm]

private lemma length_addScaledNat (a : ℕ) : ∀ (xs ys : List ℕ),
    (addScaledNat a xs ys).length = max xs.length ys.length
  | [], ys => by simp [addScaledNat]
  | x :: xs, [] => by simp [addScaledNat, length_addScaledNat a xs []]
  | x :: xs, y :: ys => by
    simp only [addScaledNat, List.length_cons, length_addScaledNat a xs ys]
    omega

private lemma length_polyMulNat : ∀ (xs ys : List ℕ), ys ≠ [] →
    (polyMulNat xs ys).length = if xs = [] then 0 else xs.length + ys.length - 1
  | [], ys, _ => by simp [polyMulNat]
  | [x], ys, hy => by
    simp only [polyMulNat, length_addScaledNat, List.length_cons, List.length_nil,
      List.cons_ne_nil, ↓reduceIte]
    have : 0 < ys.length := List.length_pos_iff.mpr hy
    omega
  | x :: x' :: xs, ys, hy => by
    have ih := length_polyMulNat (x' :: xs) ys hy
    simp only [List.cons_ne_nil, ↓reduceIte] at ih
    rw [polyMulNat, length_addScaledNat, List.length_cons, ih]
    simp only [List.length_cons, List.cons_ne_nil, ↓reduceIte]
    have : 0 < ys.length := List.length_pos_iff.mpr hy
    omega

end ListSpecs

/-! ## Section 2: Concrete matrix/vector accessors and facts from `Psl23Factor11Cert` -/

section ExtractedFacts

/-- Entry `(i, a)` of the evaluation matrix `V` (`24 × 24` over `ℕ`). -/
def V (i a : Fin 24) : ℕ := (Vmat.getD i.val []).getD a.val 0

/-- Entry `(a, i)` of the inverse matrix `W` (`24 × 24` over `ℕ`). -/
def W (a i : Fin 24) : ℕ := (Wmat.getD a.val []).getD i.val 0

/-- `i`-th root of `f₂₃` mod `M`. -/
def rVec (i : Fin 24) : ℕ := rList.getD i.val 0

/-- Structure constant `(B_a)_{c, b}` of the LLL-reduced basis `ω_0, …, ω_23`. -/
def B (a c b : Fin 24) : ℤ := ((Blist.getD a.val []).getD c.val []).getD b.val 0

/-- Numerator coefficient matrix `C_k` (`k = 0..10`) of `N₁₁`. -/
def Cmat (k : Fin 11) (a b : Fin 24) : ℤ := ((Clist.getD k.val []).getD a.val []).getD b.val 0

/-- Elementary matrix `e₀₀ = e₀ ⊗ e₀` representing `1 ⊗ 1` in `R ⊗ R`. -/
def e00 : Matrix (Fin 24) (Fin 24) ℤ :=
  fun a b => if a = 0 ∧ b = 0 then 1 else 0

/-- All 12 coefficient matrices of `N₁₁(X) = d₂ X¹¹ + ∑_{k=0}^{10} C_k X^k`. -/
def Cmat12 (k : Fin 12) : Matrix (Fin 24) (Fin 24) ℤ :=
  if hk : k.val < 11 then Cmat ⟨k.val, hk⟩ else (d2 : ℤ) • e00

private lemma hBounds_parts :
    0 < M ∧ 0 < d2 ∧ d2 < M ∧ rList.length = 24 ∧ Blist.length = 24 ∧
    48 * certMaxB * certMaxB < M ∧ 2 * certMaxB < M ∧
    ∀ k : Fin 25, certQBound k.val < M := by
  have h := cert_bounds_ok
  unfold checkBounds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun k => h8 k.val k.isLt⟩

private lemma hM_pos : 0 < M := hBounds_parts.1
private lemma hd2_pos : 0 < d2 := hBounds_parts.2.1
private lemma hrList_len : rList.length = 24 := hBounds_parts.2.2.2.1
private lemma hBlist_len : Blist.length = 24 := hBounds_parts.2.2.2.2.1
private lemma h48_maxB : 48 * certMaxB * certMaxB < M := hBounds_parts.2.2.2.2.2.1
private lemma h2_maxB : 2 * certMaxB < M := hBounds_parts.2.2.2.2.2.2.1
private lemma hQBound_lt (k : Fin 25) : certQBound k.val < M := hBounds_parts.2.2.2.2.2.2.2 k

private lemma checkRowEqId_spec {m : ℕ} {vt : List (List ℕ)} {row : List ℕ} {i : ℕ}
    (h : checkRowEqId m vt row i = true) :
    ∀ {j : ℕ}, j < vt.length → dotNatMod row (vt.getD j []) m = if i == j then 1 else 0 := by
  unfold checkRowEqId at h
  suffices ∀ (k : ℕ) (cols : List (List ℕ)),
      checkRowEqId.go m row i k cols = true →
      ∀ {t : ℕ}, t < cols.length →
        dotNatMod row (cols.getD t []) m = if i == k + t then 1 else 0 by
    intro j hj; simpa using this 0 vt h hj
  intro k cols
  induction cols generalizing k with
  | nil => intro _ t ht; simp at ht
  | cons col cols ih =>
    intro hgo t ht
    unfold checkRowEqId.go at hgo
    simp only [Bool.and_eq_true, beq_iff_eq] at hgo
    cases t with
    | zero => simpa using hgo.1
    | succ t' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
      have hrec := ih (k + 1) hgo.2 ht
      simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private lemma hWV_shapes_and_eq :
    Wmat.length = 24 ∧ Vmat.length = 24 ∧
    (∀ r ∈ Wmat, r.length = 24) ∧ (∀ r ∈ Vmat, r.length = 24) ∧
    ∀ a b : Fin 24, (∑ i : Fin 24, (W a i : ZMod M) * (V i b : ZMod M)) = if a = b then 1 else 0 := by
  have h := cert_wv_ok
  unfold checkWV at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hWlen, hVlen⟩, hWrows⟩, hVrows⟩, hgo⟩ := h
  refine ⟨hWlen, hVlen, hWrows, hVrows, ?_⟩
  have hgo_spec : ∀ (k : ℕ) (rows : List (List ℕ)),
      checkWV.go M (transposeStrict 24 Vmat) k rows = true →
      ∀ {t : ℕ}, t < rows.length →
        checkRowEqId M (transposeStrict 24 Vmat) (rows.getD t []) (k + t) = true := by
    intro k rows
    induction rows generalizing k with
    | nil => intro _ t ht; simp at ht
    | cons r rs ih =>
      intro hg t ht
      unfold checkWV.go at hg
      simp only [Bool.and_eq_true] at hg
      cases t with
      | zero => simpa using hg.1
      | succ t' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
        have hrec := ih (k + 1) hg.2 ht
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
  obtain ⟨hvt_len, hvt_row, hvt_get⟩ := transposeStrict_spec 0 24 Vmat hVrows
  intro a b
  have ha_lt : a.val < Wmat.length := by rw [hWlen]; exact a.isLt
  have hb_lt : b.val < (transposeStrict 24 Vmat).length := by rw [hvt_len]; exact b.isLt
  have hrow := hgo_spec 0 Wmat hgo ha_lt
  simp only [zero_add] at hrow
  have hdot := checkRowEqId_spec hrow hb_lt
  have hWa_len : (Wmat.getD a.val []).length = 24 := by
    rw [getD_eq_getElem_of_lt Wmat [] ha_lt]
    exact hWrows _ (List.getElem_mem _)
  have hVtb_len : ((transposeStrict 24 Vmat).getD b.val []).length = 24 := by
    rw [hvt_row b.val b.isLt, hVlen]
  have hcast := congrArg (fun n : ℕ => (n : ZMod M)) hdot
  rw [dotNatMod_cast_zmod hWa_len hVtb_len] at hcast
  have hsum : (∑ i : Fin 24, ((Wmat.getD a.val []).getD i.val 0 : ZMod M) *
        (((transposeStrict 24 Vmat).getD b.val []).getD i.val 0 : ZMod M)) =
      ∑ i : Fin 24, (W a i : ZMod M) * (V i b : ZMod M) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_lt : i.val < Vmat.length := by rw [hVlen]; exact i.isLt
    rw [hvt_get b.val b.isLt i.val hi_lt]; rfl
  rw [hsum] at hcast
  rw [hcast]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : a.val ≠ b.val := fun heq => hab (Fin.ext heq)
    simp [hab, hne]

private lemma hVmat_len : Vmat.length = 24 := hWV_shapes_and_eq.2.1
private lemma hVmat_rows : ∀ r ∈ Vmat, r.length = 24 := hWV_shapes_and_eq.2.2.2.1
private lemma hWV : ∀ a b : Fin 24,
    (∑ i : Fin 24, (W a i : ZMod M) * (V i b : ZMod M)) = if a = b then 1 else 0 :=
  hWV_shapes_and_eq.2.2.2.2

private lemma hVCols01 : ∀ i : Fin 24,
    (V i 0 : ZMod M) = 1 ∧ (V i 1 : ZMod M) = (rVec i : ZMod M) := by
  have h := cert_vcols01_ok
  unfold checkVCols01 at h
  suffices ∀ (rows : List (List ℕ)) (rs : List ℕ),
      checkVCols01.go M rows rs = true →
      ∀ {k : ℕ}, k < rows.length →
        ((rows.getD k []).getD 0 0 : ZMod M) = 1 ∧
        ((rows.getD k []).getD 1 0 : ZMod M) = (rs.getD k 0 : ZMod M) by
    intro i; exact this Vmat rList h (by rw [hVmat_len]; exact i.isLt)
  intro rows
  induction rows with
  | nil => intro rs _ k hk; simp at hk
  | cons row rows ih =>
    intro rs hgo k hk
    cases row with
    | nil => cases rs <;> simp [checkVCols01.go] at hgo
    | cons v0 rest =>
      cases rest with
      | nil => cases rs <;> simp [checkVCols01.go] at hgo
      | cons v1 rest' =>
        cases rs with
        | nil => simp [checkVCols01.go] at hgo
        | cons r rrest =>
          unfold checkVCols01.go at hgo
          simp only [Bool.and_eq_true, beq_iff_eq] at hgo
          cases k with
          | zero =>
            have h0 := congrArg (fun n : ℕ => (n : ZMod M)) hgo.1.1
            have h1 := congrArg (fun n : ℕ => (n : ZMod M)) hgo.1.2
            simp only [ZMod.natCast_mod, Nat.cast_one] at h0 h1
            exact ⟨h0, h1⟩
          | succ k' =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
            exact ih rrest hgo.2 hk

private lemma hV0 (i : Fin 24) : (V i 0 : ZMod M) = 1 := (hVCols01 i).1
private lemma hV1 (i : Fin 24) : (V i 1 : ZMod M) = (rVec i : ZMod M) := (hVCols01 i).2

private lemma hB0 : ∀ c b : Fin 24, B 0 c b = if c = b then 1 else 0 := by
  have h := cert_b0_id_ok
  unfold checkIsIdInt at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hcr : ∀ (i k : ℕ) (xs : List ℤ),
      checkIsIdInt.checkRow i k xs = true →
      ∀ {t : ℕ}, t < xs.length → xs.getD t 0 = if i == k + t then 1 else 0 := by
    intro i k xs
    induction xs generalizing k with
    | nil => intro _ t ht; simp at ht
    | cons x xs ih =>
      intro hg t ht
      unfold checkIsIdInt.checkRow at hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      cases t with
      | zero => simpa using hg.1
      | succ t' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
        have hrec := ih (k + 1) hg.2 ht
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
  have hgo : ∀ (k : ℕ) (rows : List (List ℤ)),
      checkIsIdInt.go k rows = true →
      ∀ {t : ℕ}, t < rows.length →
        (rows.getD t []).length = 24 ∧ checkIsIdInt.checkRow (k + t) 0 (rows.getD t []) = true := by
    intro k rows
    induction rows generalizing k with
    | nil => intro _ t ht; simp at ht
    | cons r rs ih =>
      intro hg t ht
      unfold checkIsIdInt.go at hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      cases t with
      | zero => simpa using hg.1
      | succ t' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
        have hrec := ih (k + 1) hg.2 ht
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
  intro c b
  have hB0_eq : Blist.getD 0 [] = Bmat0 := rfl
  have hc_lt : c.val < Bmat0.length := by rw [h.1]; exact c.isLt
  obtain ⟨hrlen, hrc⟩ := hgo 0 Bmat0 h.2 hc_lt
  simp only [zero_add] at hrc
  have hb_lt : b.val < (Bmat0.getD c.val []).length := by rw [hrlen]; exact b.isLt
  have hval := hcr c.val 0 _ hrc hb_lt
  simp only [zero_add] at hval
  change ((Blist.getD 0 []).getD c.val []).getD b.val 0 = _
  rw [hB0_eq, hval]
  by_cases hcb : c = b
  · subst hcb; simp
  · have hne : c.val ≠ b.val := fun heq => hcb (Fin.ext heq)
    simp [hcb, hne]

private lemma checkVBOne_spec {vcol : List ℕ} {Ba : List (List ℤ)}
    (h : checkVBOne Vmat vcol Ba M = true) :
    Ba.length = 24 ∧ (∀ r ∈ Ba, r.length = 24) ∧
    ∀ i j : Fin 24,
      (∑ c : Fin 24, (V i c : ZMod M) * ((Ba.getD c.val []).getD j.val 0 : ZMod M)) =
        (vcol.getD i.val 0 : ZMod M) * (V i j : ZMod M) := by
  unfold checkVBOne at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hBlen, hBrows⟩, hgo⟩ := h
  refine ⟨hBlen, hBrows, ?_⟩
  obtain ⟨hbt_len, hbt_row, hbt_get⟩ := transposeStrict_spec (0 : ℤ) 24 Ba hBrows
  have hcheckRow : ∀ (vi : List ℕ) (via : ℕ) (cols : List (List ℤ)) (vijs : List ℕ),
      checkVBOne.checkRow M vi via cols vijs = true →
      ∀ {j : ℕ}, j < cols.length → j < vijs.length →
        dotNatIntMod vi (cols.getD j []) M = (via * vijs.getD j 0) % M := by
    intro vi via cols
    induction cols with
    | nil => intro _ _ j hj _; simp at hj
    | cons col cols ih =>
      intro vijs hg j hj1 hj2
      cases vijs with
      | nil => simp [checkVBOne.checkRow] at hg
      | cons vij vijs =>
        unfold checkVBOne.checkRow at hg
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        cases j with
        | zero => simpa using hg.1
        | succ j' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj1 hj2
          exact ih vijs hg.2 hj1 hj2
  have hgo_spec : ∀ (vis : List (List ℕ)) (vias : List ℕ),
      checkVBOne.go M (transposeStrict 24 Ba) vis vias = true →
      ∀ {i : ℕ}, i < vis.length →
        checkVBOne.checkRow M (vis.getD i []) (vias.getD i 0) (transposeStrict 24 Ba)
          (vis.getD i []) = true := by
    intro vis
    induction vis with
    | nil => intro _ _ i hi; simp at hi
    | cons vi vis ih =>
      intro vias hg i hi
      cases vias with
      | nil => simp [checkVBOne.go] at hg
      | cons via vias =>
        unfold checkVBOne.go at hg
        simp only [Bool.and_eq_true] at hg
        cases i with
        | zero => simpa using hg.1
        | succ i' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          exact ih vias hg.2 hi
  intro i j
  have hi_lt : i.val < Vmat.length := by rw [hVmat_len]; exact i.isLt
  have hr := hgo_spec Vmat vcol hgo hi_lt
  have hVi_len : (Vmat.getD i.val []).length = 24 := by
    rw [getD_eq_getElem_of_lt Vmat [] hi_lt]
    exact hVmat_rows _ (List.getElem_mem _)
  have hj_lt1 : j.val < (transposeStrict 24 Ba).length := by rw [hbt_len]; exact j.isLt
  have hj_lt2 : j.val < (Vmat.getD i.val []).length := by rw [hVi_len]; exact j.isLt
  have hdot := hcheckRow _ _ _ _ hr hj_lt1 hj_lt2
  have hbtj_len : ((transposeStrict 24 Ba).getD j.val []).length = 24 := by
    rw [hbt_row j.val j.isLt, hBlen]
  have hcast := congrArg (fun n : ℕ => (n : ZMod M)) hdot
  rw [dotNatIntMod_cast_zmod hM_pos hVi_len hbtj_len, ZMod.natCast_mod, Nat.cast_mul] at hcast
  change _ = (vcol.getD i.val 0 : ZMod M) * ((Vmat.getD i.val []).getD j.val 0 : ZMod M)
  rw [← hcast]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc_lt : c.val < Ba.length := by rw [hBlen]; exact c.isLt
  rw [hbt_get j.val j.isLt c.val hc_lt]; rfl

private lemma checkVBBatch_spec : ∀ (vcols : List (List ℕ)) (Bs : List (List (List ℤ))),
    checkVBBatch Vmat vcols Bs M = true →
    ∀ {k : ℕ}, k < Bs.length → checkVBOne Vmat (vcols.getD k []) (Bs.getD k []) M = true
  | [], [], _, k, hk => by simp at hk
  | vc :: vcs, b :: bs, h, 0, _ => by
    unfold checkVBBatch checkVBBatch.go at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  | vc :: vcs, b :: bs, h, k + 1, hk => by
    unfold checkVBBatch checkVBBatch.go at h
    simp only [Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
    exact checkVBBatch_spec vcs bs h.2 hk
  | [], _ :: _, h, _, _ => by simp [checkVBBatch, checkVBBatch.go] at h
  | _ :: _, [], h, _, _ => by simp [checkVBBatch, checkVBBatch.go] at h

private lemma hVB_all (a : Fin 24) :
    (Blist.getD a.val []).length = 24 ∧ (∀ r ∈ Blist.getD a.val [], r.length = 24) ∧
    ∀ i j : Fin 24,
      (∑ c : Fin 24, (V i c : ZMod M) * (B a c j : ZMod M)) = (V i a : ZMod M) * (V i j : ZMod M) := by
  have hvcol_a : checkVBOne Vmat (vColsAll.getD a.val []) (Blist.getD a.val []) M = true := by
    by_cases h1 : a.val < 6
    · have h := checkVBBatch_spec _ _ cert_vb_0_ok (by simp [hBlist_len]; omega)
      rwa [getD_take _ _ h1, getD_take _ _ h1] at h
    · by_cases h2 : a.val < 12
      · have hk : a.val - 6 < ((Blist.drop 6).take 6).length := by simp [hBlist_len]; omega
        have h := checkVBBatch_spec _ _ cert_vb_1_ok hk
        rw [getD_take _ _ (by omega), getD_drop, getD_take _ _ (by omega), getD_drop] at h
        have heq : 6 + (a.val - 6) = a.val := by omega
        rwa [heq] at h
      · by_cases h3 : a.val < 18
        · have hk : a.val - 12 < ((Blist.drop 12).take 6).length := by simp [hBlist_len]; omega
          have h := checkVBBatch_spec _ _ cert_vb_2_ok hk
          rw [getD_take _ _ (by omega), getD_drop, getD_take _ _ (by omega), getD_drop] at h
          have heq : 12 + (a.val - 12) = a.val := by omega
          rwa [heq] at h
        · have hk : a.val - 18 < (Blist.drop 18).length := by simp [hBlist_len]; omega
          have h := checkVBBatch_spec _ _ cert_vb_3_ok hk
          rw [getD_drop, getD_drop] at h
          have heq : 18 + (a.val - 18) = a.val := by omega
          rwa [heq] at h
  obtain ⟨hBlen, hBrows, hvb⟩ := checkVBOne_spec hvcol_a
  obtain ⟨_, _, hvt_get⟩ := transposeStrict_spec 0 24 Vmat hVmat_rows
  refine ⟨hBlen, hBrows, fun i j => ?_⟩
  have h1 := hvb i j
  have hi_lt : i.val < Vmat.length := by rw [hVmat_len]; exact i.isLt
  have hvc : (vColsAll.getD a.val []).getD i.val 0 = V i a :=
    hvt_get a.val a.isLt i.val hi_lt
  rw [hvc] at h1
  exact h1

private lemma hVB (a i j : Fin 24) :
    (∑ c : Fin 24, (V i c : ZMod M) * (B a c j : ZMod M)) = (V i a : ZMod M) * (V i j : ZMod M) :=
  (hVB_all a).2.2 i j

private lemma hB_shapes (a : Fin 24) :
    (Blist.getD a.val []).length = 24 ∧ ∀ r ∈ Blist.getD a.val [], r.length = 24 :=
  ⟨(hVB_all a).1, (hVB_all a).2.1⟩

private lemma hMaxB (a c b : Fin 24) : (B a c b).natAbs ≤ certMaxB := by
  unfold certMaxB B
  obtain ⟨hBa_len, hBa_rows⟩ := hB_shapes a
  have ha_lt : a.val < Blist.length := by rw [hBlist_len]; exact a.isLt
  have hBa_mem : Blist.getD a.val [] ∈ Blist := by
    rw [getD_eq_getElem_of_lt Blist [] ha_lt]
    exact List.getElem_mem _
  have h1 : matMaxAbs (Blist.getD a.val []) ≤ maxNatList (Blist.map matMaxAbs) :=
    le_maxNatList_of_mem (List.mem_map_of_mem hBa_mem)
  have hc_lt : c.val < (Blist.getD a.val []).length := by rw [hBa_len]; exact c.isLt
  have hrow_mem : (Blist.getD a.val []).getD c.val [] ∈ Blist.getD a.val [] := by
    rw [getD_eq_getElem_of_lt _ [] hc_lt]
    exact List.getElem_mem _
  have hrow_len : ((Blist.getD a.val []).getD c.val []).length = 24 := hBa_rows _ hrow_mem
  have h2 : maxNatList (((Blist.getD a.val []).getD c.val []).map Int.natAbs) ≤
      matMaxAbs (Blist.getD a.val []) :=
    le_maxNatList_of_mem (List.mem_map_of_mem hrow_mem)
  have hb_lt : b.val < ((Blist.getD a.val []).getD c.val []).length := by rw [hrow_len]; exact b.isLt
  have hentry_mem : ((Blist.getD a.val []).getD c.val []).getD b.val 0 ∈
      (Blist.getD a.val []).getD c.val [] := by
    rw [getD_eq_getElem_of_lt _ 0 hb_lt]
    exact List.getElem_mem _
  have h3 : (((Blist.getD a.val []).getD c.val []).getD b.val 0).natAbs ≤
      maxNatList (((Blist.getD a.val []).getD c.val []).map Int.natAbs) :=
    le_maxNatList_of_mem (List.mem_map_of_mem hentry_mem)
  exact le_trans h3 (le_trans h2 h1)

private lemma hColL1_le (a b : Fin 24) :
    (∑ c : Fin 24, (B a c b).natAbs) ≤ matColL1Max (Blist.getD a.val []) := by
  obtain ⟨hBa_len, hBa_rows⟩ := hB_shapes a
  obtain ⟨hbt_len, hbt_row, hbt_get⟩ := transposeStrict_spec (0 : ℤ) 24 (Blist.getD a.val []) hBa_rows
  have hb_lt : b.val < (transposeStrict 24 (Blist.getD a.val [])).length := by rw [hbt_len]; exact b.isLt
  have hcol_mem : (transposeStrict 24 (Blist.getD a.val [])).getD b.val [] ∈
      transposeStrict 24 (Blist.getD a.val []) := by
    rw [getD_eq_getElem_of_lt _ [] hb_lt]
    exact List.getElem_mem _
  have hle : sumAbsList ((transposeStrict 24 (Blist.getD a.val [])).getD b.val []) ≤
      matColL1Max (Blist.getD a.val []) :=
    le_maxNatList_of_mem (List.mem_map_of_mem hcol_mem)
  have hcol_len : ((transposeStrict 24 (Blist.getD a.val [])).getD b.val []).length = 24 := by
    rw [hbt_row b.val b.isLt, hBa_len]
  rw [sumAbsList_eq] at hle
  have hsum : (∑ c : Fin 24, (B a c b).natAbs) =
      ∑ c : Fin ((transposeStrict 24 (Blist.getD a.val [])).getD b.val []).length,
        (((transposeStrict 24 (Blist.getD a.val [])).getD b.val []).getD c.val 0).natAbs := by
    refine Fintype.sum_equiv (finCongr hcol_len.symm) _ _ fun c => ?_
    simp only [finCongr_apply, Fin.val_cast]
    have hc_lt : c.val < (Blist.getD a.val []).length := by rw [hBa_len]; exact c.isLt
    rw [hbt_get b.val b.isLt c.val hc_lt]; rfl
  rw [hsum]
  exact hle

private lemma hCR (a b : Fin 24) : (∑ c : Fin 24, (B a c b).natAbs) ≤ certCR := by
  have ha_lt : a.val < Blist.length := by rw [hBlist_len]; exact a.isLt
  have hBa_mem : Blist.getD a.val [] ∈ Blist := by
    rw [getD_eq_getElem_of_lt Blist [] ha_lt]
    exact List.getElem_mem _
  exact le_trans (hColL1_le a b) (le_maxNatList_of_mem (List.mem_map_of_mem hBa_mem))

private lemma hCy (b : Fin 24) : (∑ c : Fin 24, (B 1 c b).natAbs) ≤ certCy := by
  have hB1_eq : Blist.getD (1 : Fin 24).val [] = Bmat1 := rfl
  have h := hColL1_le 1 b
  rwa [hB1_eq] at h

private lemma hHorner (c : Fin 24) :
    (evalHornerVec Bmat1 RealRootCert.f23Coeffs).getD c.val 0 = 0 := by
  have h := cert_horner_ok
  unfold checkHornerZero at h
  rw [beq_iff_eq] at h
  rw [h, getD_eq_getElem_of_lt (List.replicate 24 (0 : ℤ)) 0 (by simp [c.isLt]), List.getElem_replicate]

/-! ### Extraction of the 276 off-diagonal polynomial factorizations mod `M` -/

private lemma conjMatMod_spec {Cm : List (List ℤ)}
    (hClen : Cm.length = 24) (hCrows : ∀ r ∈ Cm, r.length = 24) :
    (conjMatMod Vmat Cm M).length = 24 ∧
    (∀ r ∈ conjMatMod Vmat Cm M, r.length = 24) ∧
    ∀ i j : Fin 24,
      (((conjMatMod Vmat Cm M).getD i.val []).getD j.val 0 : ZMod M) =
        ∑ a : Fin 24, ∑ b : Fin 24,
          (V i a : ZMod M) * (((Cm.getD a.val []).getD b.val 0 : ℤ) : ZMod M) * (V j b : ZMod M) := by
  obtain ⟨hct_len, hct_row, hct_get⟩ := transposeStrict_spec (0 : ℤ) 24 Cm hCrows
  refine ⟨by simp [conjMatMod, hVmat_len], ?_, ?_⟩
  · intro r hr
    simp only [conjMatMod, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp [hVmat_len]
  · intro i j
    unfold conjMatMod
    have hi_lt : i.val < Vmat.length := by rw [hVmat_len]; exact i.isLt
    have hj_lt : j.val < Vmat.length := by rw [hVmat_len]; exact j.isLt
    have hvc_len : (Vmat.map (fun vi => (transposeStrict 24 Cm).map
        (fun col => dotNatIntMod vi col M))).length = 24 := by
      simp [hVmat_len]
    rw [getD_map _ _ [] [] (by rw [hvc_len]; exact i.isLt),
        getD_map _ _ [] 0 hj_lt]
    set vcRow := ((transposeStrict 24 Cm).map (fun col => dotNatIntMod (Vmat.getD i.val []) col M))
    have hvcRow_eq : (Vmat.map (fun vi => (transposeStrict 24 Cm).map
        (fun col => dotNatIntMod vi col M))).getD i.val [] = vcRow :=
      getD_map _ _ [] [] hi_lt
    rw [hvcRow_eq]
    have hvcRow_len : vcRow.length = 24 := by simp [vcRow, hct_len]
    have hVj_len : (Vmat.getD j.val []).length = 24 := by
      rw [getD_eq_getElem_of_lt Vmat [] hj_lt]
      exact hVmat_rows _ (List.getElem_mem _)
    have hVi_len : (Vmat.getD i.val []).length = 24 := by
      rw [getD_eq_getElem_of_lt Vmat [] hi_lt]
      exact hVmat_rows _ (List.getElem_mem _)
    rw [dotNatMod_cast_zmod hvcRow_len hVj_len]
    have hterm : ∀ b : Fin 24,
        (vcRow.getD b.val 0 : ZMod M) =
          ∑ a : Fin 24, (V i a : ZMod M) * (((Cm.getD a.val []).getD b.val 0 : ℤ) : ZMod M) := by
      intro b
      have hb_lt : b.val < (transposeStrict 24 Cm).length := by rw [hct_len]; exact b.isLt
      rw [getD_map _ _ [] 0 hb_lt]
      have hcol_len : ((transposeStrict 24 Cm).getD b.val []).length = 24 := by
        rw [hct_row b.val b.isLt, hClen]
      rw [dotNatIntMod_cast_zmod hM_pos hVi_len hcol_len]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha_lt : a.val < Cm.length := by rw [hClen]; exact a.isLt
      rw [hct_get b.val b.isLt a.val ha_lt]; rfl
    simp_rw [hterm, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl

private lemma stackPolysStrict_spec (d m : ℕ) :
    ∀ (cts : List (List (List ℕ))),
      (∀ mat ∈ cts, mat.length = 24 ∧ ∀ r ∈ mat, r.length = 24) →
      (stackPolysStrict cts d m).length = 24 ∧
      (∀ r ∈ stackPolysStrict cts d m, r.length = 24) ∧
      ∀ i j : Fin 24,
        ((stackPolysStrict cts d m).getD i.val []).getD j.val [] =
          (cts.map (fun mat => (mat.getD i.val []).getD j.val 0)) ++ [d % m]
  | [], _ => by
    refine ⟨by simp [stackPolysStrict], ?_, ?_⟩
    · intro r hr
      simp only [stackPolysStrict, List.foldr_nil, List.mem_replicate] at hr
      rw [hr.2]; simp
    · intro i j
      rw [stackPolysStrict, List.foldr_nil]
      rw [getD_eq_getElem_of_lt (List.replicate 24 (List.replicate 24 [d % m])) []
            (by simp [i.isLt]), List.getElem_replicate]
      rw [getD_eq_getElem_of_lt (List.replicate 24 [d % m]) [] (by simp [j.isLt]),
          List.getElem_replicate]
      simp
  | mat :: mats, hshape => by
    have hmat := hshape mat (by simp)
    have hmats : ∀ mat' ∈ mats, mat'.length = 24 ∧ ∀ r ∈ mat', r.length = 24 :=
      fun mat' hm' => hshape mat' (by simp [hm'])
    obtain ⟨hlen, hrows, hget⟩ := stackPolysStrict_spec d m mats hmats
    have hfold : stackPolysStrict (mat :: mats) d m =
        prependMat mat (stackPolysStrict mats d m) := rfl
    rw [hfold]
    refine ⟨by simp [prependMat, hmat.1, hlen], ?_, ?_⟩
    · intro r hr
      simp only [prependMat, List.mem_iff_getElem] at hr
      obtain ⟨idx, hidx, rfl⟩ := hr
      have hidx_mat : idx < mat.length := by simp [hmat.1, hlen] at hidx; omega
      have hidx_acc : idx < (stackPolysStrict mats d m).length := by simp [hmat.1, hlen] at hidx; omega
      rw [List.getElem_zipWith]
      have hr1 : mat[idx].length = 24 := hmat.2 _ (List.getElem_mem _)
      have hr2 : (stackPolysStrict mats d m)[idx].length = 24 := hrows _ (List.getElem_mem _)
      simp [hr1, hr2]
    · intro i j
      have hi1 : i.val < mat.length := by rw [hmat.1]; exact i.isLt
      have hi2 : i.val < (stackPolysStrict mats d m).length := by rw [hlen]; exact i.isLt
      have hj1 : j.val < (mat.getD i.val []).length := by
        rw [getD_eq_getElem_of_lt mat [] hi1]
        rw [hmat.2 _ (List.getElem_mem hi1)]; exact j.isLt
      have hj2 : j.val < ((stackPolysStrict mats d m).getD i.val []).length := by
        rw [getD_eq_getElem_of_lt _ [] hi2]
        rw [hrows _ (List.getElem_mem hi2)]; exact j.isLt
      rw [prependMat, getD_zipWith _ _ _ [] [] [] hi1 hi2,
          getD_zipWith _ _ _ 0 [] [] hj1 hj2, hget i j]
      simp

private lemma checkPairsFrom_spec {ri : ℕ} {rhs : List ℕ} {m : ℕ} :
    ∀ (rjs : List ℕ) (p1s p2s : List (List ℕ)),
      checkPairsFrom ri rhs m rjs p1s p2s = true →
      ∀ {t : ℕ}, t < rjs.length →
        checkOnePair ri (rjs.getD t 0) (p1s.getD t []) (p2s.getD t []) rhs m = true
  | [], [], [], _, t, ht => by simp at ht
  | rj :: rjs, p1 :: p1s, p2 :: p2s, h, 0, _ => by
    unfold checkPairsFrom at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  | rj :: rjs, p1 :: p1s, p2 :: p2s, h, t + 1, ht => by
    unfold checkPairsFrom at h
    simp only [Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
    exact checkPairsFrom_spec rjs p1s p2s h.2 ht
  | [], _ :: _, _, h, _, _ => by simp [checkPairsFrom] at h
  | [], [], _ :: _, h, _, _ => by simp [checkPairsFrom] at h
  | _ :: _, [], _, h, _, _ => by simp [checkPairsFrom] at h
  | _ :: _, _ :: _, [], h, _, _ => by simp [checkPairsFrom] at h

private lemma checkAllPairs_lens {rhs : List ℕ} {m : ℕ} :
    ∀ (rs : List ℕ) (A B : List (List (List ℕ))),
      checkAllPairs rhs m rs A B = true → A.length = rs.length ∧ B.length = rs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: rjs, (_ :: _) :: rows1, (_ :: _) :: rows2, h => by
    unfold checkAllPairs at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := checkAllPairs_lens rjs (rows1.map List.tail) (rows2.map List.tail) h.2
    simp only [List.length_map] at h1 h2
    exact ⟨by simp [h1], by simp [h2]⟩
  | [], _ :: _, _, h => by simp [checkAllPairs] at h
  | [], [], _ :: _, h => by simp [checkAllPairs] at h
  | _ :: _, [], _, h => by simp [checkAllPairs] at h
  | _ :: _, [] :: _, _, h => by simp [checkAllPairs] at h
  | _ :: _, (_ :: _) :: _, [], h => by simp [checkAllPairs] at h
  | _ :: _, (_ :: _) :: _, [] :: _, h => by simp [checkAllPairs] at h

private lemma checkAllPairs_spec {rhs : List ℕ} {m : ℕ} :
    ∀ (rs : List ℕ) (M1 M2 : List (List (List ℕ))),
      checkAllPairs rhs m rs M1 M2 = true →
      ∀ {i j : ℕ}, i < j → j < rs.length →
        checkOnePair (rs.getD i 0) (rs.getD j 0)
          ((M1.getD i []).getD j []) ((M2.getD i []).getD j []) rhs m = true
  | [], [], [], _, i, j, _, hj => by simp at hj
  | ri :: rjs, (_ :: row1) :: rows1, (_ :: row2) :: rows2, h, 0, j + 1, _, hj => by
    unfold checkAllPairs at h
    simp only [Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    exact checkPairsFrom_spec rjs row1 row2 h.1 hj
  | ri :: rjs, (_ :: row1) :: rows1, (_ :: row2) :: rows2, h, i + 1, j + 1, hij, hj => by
    unfold checkAllPairs at h
    simp only [Bool.and_eq_true] at h
    simp only [Nat.succ_lt_succ_iff] at hij
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    have ih := checkAllPairs_spec rjs (rows1.map List.tail) (rows2.map List.tail) h.2 hij hj
    obtain ⟨hL1, hL2⟩ := checkAllPairs_lens rjs (rows1.map List.tail) (rows2.map List.tail) h.2
    simp only [List.length_map] at hL1 hL2
    have hi_lt1 : i < rows1.length := by omega
    have hi_lt2 : i < rows2.length := by omega
    rw [getD_map List.tail rows1 [] [] hi_lt1, getD_tail,
        getD_map List.tail rows2 [] [] hi_lt2, getD_tail] at ih
    simpa [List.getD_cons_succ] using ih
  | _, _, _, _, _, 0, hij, _ => by omega
  | [], _ :: _, _, h, _, _, _, _ => by simp [checkAllPairs] at h
  | [], [], _ :: _, h, _, _, _, _ => by simp [checkAllPairs] at h
  | _ :: _, [], _, h, _, _, _, _ => by simp [checkAllPairs] at h
  | _ :: _, [] :: _, _, h, _, _, _, _ => by simp [checkAllPairs] at h
  | _ :: _, (_ :: _) :: _, [], h, _, _, _, _ => by simp [checkAllPairs] at h
  | _ :: _, (_ :: _) :: _, [] :: _, h, _, _, _, _ => by simp [checkAllPairs] at h

/-- Evaluation map `A ↦ V * A * Vᵀ mod M` on `24 × 24` integer matrices. -/
def evalMat (A : Matrix (Fin 24) (Fin 24) ℤ) (i j : Fin 24) : ZMod M :=
  ∑ a : Fin 24, ∑ b : Fin 24, (V i a : ZMod M) * (A a b : ZMod M) * (V j b : ZMod M)

private lemma evalMat_e00 (i j : Fin 24) : evalMat e00 i j = 1 := by
  unfold evalMat e00
  rw [Finset.sum_eq_single (0 : Fin 24)]
  · rw [Finset.sum_eq_single (0 : Fin 24)]
    · simp [hV0 i, hV0 j]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Polynomial `N₁₁(r_i, r_j; X) mod M`. -/
noncomputable def polyEvalMod (i j : Fin 24) : (ZMod M)[X] :=
  ∑ k : Fin 12, Polynomial.C (evalMat (Cmat12 k) i j) * X ^ k.val

private lemma hC_shapes :
    Clist.length = 11 ∧ ∀ Cm ∈ Clist, Cm.length = 24 ∧ ∀ r ∈ Cm, r.length = 24 := by
  have h := cert_pairs_ok
  unfold checkFactorPairs checkCShapes at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun Cm hCm => h.1.2 Cm hCm⟩

private lemma hCNorms_eq (k : Fin 12) :
    (∑ a : Fin 24, ∑ b : Fin 24, (Cmat12 k a b).natAbs) = certCNorms.getD k.val 0 := by
  unfold certCNorms
  by_cases hk : k.val < 11
  · have hlen_map : (Clist.map matL1).length = 11 := by simp [hC_shapes.1]
    have hk_C : k.val < Clist.length := by rw [hC_shapes.1]; exact hk
    rw [getD_eq_getElem_of_lt _ 0 (by simp [hlen_map, Nat.lt_succ_of_lt hk]),
        List.getElem_append_left (by omega), List.getElem_map]
    have hCk_mem : Clist[k.val]'hk_C ∈ Clist := List.getElem_mem _
    obtain ⟨hCk_len, hCk_rows⟩ := hC_shapes.2 _ hCk_mem
    rw [matL1_eq]
    have hsum1 : (∑ a : Fin (Clist[k.val]'hk_C).length,
        sumAbsList ((Clist[k.val]'hk_C).getD a.val [])) =
        ∑ a : Fin 24, sumAbsList ((Clist[k.val]'hk_C).getD a.val []) :=
      Fintype.sum_equiv (finCongr hCk_len) _ _ fun _ => rfl
    rw [hsum1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sumAbsList_eq]
    have ha_lt : a.val < (Clist[k.val]'hk_C).length := by rw [hCk_len]; exact a.isLt
    have hrow_len : ((Clist[k.val]'hk_C).getD a.val []).length = 24 := by
      rw [getD_eq_getElem_of_lt _ [] ha_lt]
      exact hCk_rows _ (List.getElem_mem _)
    refine (Fintype.sum_equiv (finCongr hrow_len) _ _ fun b => ?_).symm
    simp only [finCongr_apply, Fin.val_cast, Cmat12, hk, ↓reduceDIte, Cmat]
    rw [getD_eq_getElem_of_lt Clist [] hk_C]
  · have hk11 : k.val = 11 := by omega
    have hlen_map : (Clist.map matL1).length = 11 := by simp [hC_shapes.1]
    rw [hk11, getD_eq_getElem_of_lt _ 0 (by simp [hlen_map]),
        List.getElem_append_right (by omega)]
    simp only [hlen_map, Nat.sub_self, List.getElem_cons_zero]
    rw [Finset.sum_eq_single (0 : Fin 24)]
    · rw [Finset.sum_eq_single (0 : Fin 24)]
      · simp [Cmat12, hk, e00]
      · intro b _ hb; simp [Cmat12, hk, e00, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Cmat12, hk, e00, ha]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma hPairs_mod (i j : Fin 24) (hij : i < j) :
    (X - Polynomial.C (rVec i : ZMod M)) * (X - Polynomial.C (rVec j : ZMod M)) *
      polyEvalMod i j * polyEvalMod j i =
      Polynomial.C ((d2 : ZMod M) ^ 2) * f23.map (Int.castRingHom (ZMod M)) := by
  have h := cert_pairs_ok
  unfold checkFactorPairs at h
  simp only [Bool.and_eq_true] at h
  set cts := Clist.map (fun Cm => conjMatMod Vmat Cm M)
  set polys := stackPolysStrict cts d2 M
  set polysT := transposeStrict 24 polys
  set rhs := f23ScaledMod d2 M
  have hcts_shape : ∀ mat ∈ cts, mat.length = 24 ∧ ∀ r ∈ mat, r.length = 24 := by
    intro mat hmat
    simp only [cts, List.mem_map] at hmat
    obtain ⟨Cm, hCm, rfl⟩ := hmat
    obtain ⟨h1, h2⟩ := hC_shapes.2 Cm hCm
    obtain ⟨ha, hb, _⟩ := conjMatMod_spec h1 h2
    exact ⟨ha, hb⟩
  obtain ⟨hp_len, hp_rows, hp_get⟩ := stackPolysStrict_spec d2 M cts hcts_shape
  obtain ⟨_, _, hpT_get⟩ := transposeStrict_spec ([] : List ℕ) 24 polys hp_rows
  have hj_lt : j.val < rList.length := by rw [hrList_len]; exact j.isLt
  have hone := checkAllPairs_spec rList polys polysT h.2 hij hj_lt
  unfold checkOnePair at hone
  rw [beq_iff_eq] at hone
  have hpoly_eq := congrArg (polyOfListNat M) hone
  rw [polyOfListNat_mulLinearSubMod hM_pos, polyOfListNat_mulLinearSubMod hM_pos,
      polyOfListNat_polyMulMod, polyOfListNat_f23ScaledMod hM_pos] at hpoly_eq
  have hpoly_ij : ∀ a b : Fin 24,
      polyOfListNat M ((polys.getD a.val []).getD b.val []) = polyEvalMod a b := by
    intro a b
    rw [hp_get a b]
    ext k
    rw [coeff_polyOfListNat]
    simp only [polyEvalMod, poly_sum_coeff, coeff_C_mul, coeff_X_pow]
    have hcts_len : cts.length = 11 := by simp [cts, hC_shapes.1]
    by_cases hk11 : k < 11
    · have hk12 : k < 12 := by omega
      have hk_C : k < Clist.length := by rw [hC_shapes.1]; exact hk11
      rw [Finset.sum_eq_single (⟨k, hk12⟩ : Fin 12)]
      · simp only [↓reduceIte, mul_one]
        rw [getD_eq_getElem_of_lt _ 0 (by simp [hcts_len]; omega),
            List.getElem_append_left (by simp [hcts_len]; omega),
            List.getElem_map]
        have hct_eq : cts[k]'(by simp [hcts_len]; omega) =
            conjMatMod Vmat (Clist[k]'hk_C) M := by
          simp [cts]
        rw [hct_eq]
        obtain ⟨h1, h2⟩ := hC_shapes.2 _ (List.getElem_mem hk_C)
        obtain ⟨_, _, hspec⟩ := conjMatMod_spec h1 h2
        rw [hspec a b]
        simp only [Cmat12, hk11, ↓reduceDIte, evalMat, Cmat]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [getD_eq_getElem_of_lt Clist [] hk_C]
      · intro m _ hm
        have : k ≠ m.val := fun heq => hm (Fin.ext heq.symm)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · by_cases hk12 : k = 11
      · subst hk12
        rw [Finset.sum_eq_single (⟨11, by omega⟩ : Fin 12)]
        · simp only [↓reduceIte, mul_one]
          rw [getD_eq_getElem_of_lt _ 0 (by simp [hcts_len]),
              List.getElem_append_right (by simp [hcts_len])]
          simp only [List.length_map, hcts_len, Nat.sub_self, List.getElem_cons_zero,
            ZMod.natCast_mod, Cmat12, lt_self_iff_false, ↓reduceDIte]
          have : evalMat ((d2 : ℤ) • e00) a b = (d2 : ZMod M) * evalMat e00 a b := by
            unfold evalMat
            simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
          rw [this, evalMat_e00, mul_one]
        · intro m _ hm
          have : (11 : ℕ) ≠ m.val := fun heq => hm (Fin.ext heq.symm)
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hge : ((cts.map (fun mat => (mat.getD a.val []).getD b.val 0)) ++ [d2 % M]).length ≤ k := by
          simp [hcts_len]; omega
        rw [List.getD_eq_default _ _ hge, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        have : k ≠ m.val := by omega
        simp [this]
  have hi_p : i.val < polys.length := by rw [hp_len]; exact i.isLt
  have hj_p : j.val < polys.length := by rw [hp_len]; exact j.isLt
  have hpT_ij : (polysT.getD i.val []).getD j.val [] = (polys.getD j.val []).getD i.val [] :=
    hpT_get i.val i.isLt j.val hj_p
  rw [hpT_ij, hpoly_ij i j, hpoly_ij j i] at hpoly_eq
  change (X - Polynomial.C (rList.getD j.val 0 : ZMod M)) *
      ((X - Polynomial.C (rList.getD i.val 0 : ZMod M)) * (polyEvalMod i j * polyEvalMod j i)) = _ at hpoly_eq
  calc
    (X - Polynomial.C (rVec i : ZMod M)) * (X - Polynomial.C (rVec j : ZMod M)) *
        polyEvalMod i j * polyEvalMod j i
        = (X - Polynomial.C (rVec j : ZMod M)) *
            ((X - Polynomial.C (rVec i : ZMod M)) * (polyEvalMod i j * polyEvalMod j i)) := by ring
    _ = Polynomial.C ((d2 : ZMod M) ^ 2) * f23.map (Int.castRingHom (ZMod M)) := hpoly_eq

end ExtractedFacts

/-! ## Section 3: Exact `ZMod M` injectivity and the 24-dimensional algebra `OrderAlg` -/

section OrderAlgebra

private lemma int_eq_zero_of_zmod_eq_zero {x : ℤ} (hz : (x : ZMod M) = 0) (hlt : x.natAbs < M) :
    x = 0 := by
  have hdvd : (M : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x M).mp hz
  have hdvd_nat : M ∣ x.natAbs := Int.natCast_dvd.mp hdvd
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt)

private lemma vec_eq_zero_of_eval_zero {x : Fin 24 → ℤ}
    (heval : ∀ i : Fin 24, (∑ a : Fin 24, (V i a : ZMod M) * (x a : ZMod M)) = 0)
    (hlt : ∀ a : Fin 24, (x a).natAbs < M) :
    ∀ a : Fin 24, x a = 0 := by
  intro b
  apply int_eq_zero_of_zmod_eq_zero _ (hlt b)
  have h1 : (x b : ZMod M) =
      ∑ a : Fin 24, (if b = a then (1 : ZMod M) else 0) * (x a : ZMod M) := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [Ne.symm hab]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  simp_rw [← hWV b, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (∑ a : Fin 24, (W b i : ZMod M) * (V i a : ZMod M) * (x a : ZMod M)) =
      (W b i : ZMod M) * (∑ a : Fin 24, (V i a : ZMod M) * (x a : ZMod M)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [this, heval i, mul_zero]

private lemma mat_eq_zero_of_eval_zero {A : Matrix (Fin 24) (Fin 24) ℤ}
    (heval : ∀ i j : Fin 24, evalMat A i j = 0)
    (hlt : ∀ a b : Fin 24, (A a b).natAbs < M) :
    A = 0 := by
  ext a₀ b₀
  simp only [Matrix.zero_apply]
  apply int_eq_zero_of_zmod_eq_zero _ (hlt a₀ b₀)
  have h1 : (A a₀ b₀ : ZMod M) =
      ∑ a : Fin 24, ∑ b : Fin 24,
        (if a₀ = a then (1 : ZMod M) else 0) * (if b₀ = b then (1 : ZMod M) else 0) * (A a b : ZMod M) := by
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single b₀]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 :
      (∑ i : Fin 24, ∑ j : Fin 24, (W a₀ i : ZMod M) * (W b₀ j : ZMod M) * evalMat A i j) =
      (A a₀ b₀ : ZMod M) := by
    rw [h1]
    simp_rw [← hWV]
    calc
      (∑ i : Fin 24, ∑ j : Fin 24, (W a₀ i : ZMod M) * (W b₀ j : ZMod M) * evalMat A i j)
          = ∑ i : Fin 24, ∑ j : Fin 24, ∑ a : Fin 24, ∑ b : Fin 24,
              ((W a₀ i : ZMod M) * (V i a : ZMod M)) *
              ((W b₀ j : ZMod M) * (V j b : ZMod M)) * (A a b : ZMod M) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            unfold evalMat
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin 24, ∑ b : Fin 24, ∑ i : Fin 24, ∑ j : Fin 24,
            ((W a₀ i : ZMod M) * (V i a : ZMod M)) *
            ((W b₀ j : ZMod M) * (V j b : ZMod M)) * (A a b : ZMod M) := by
            have swap1 : ∀ (f : Fin 24 → Fin 24 → Fin 24 → ZMod M),
                (∑ j, ∑ a, ∑ b, f j a b) = ∑ a, ∑ b, ∑ j, f j a b := by
              intro f
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            calc
              (∑ i, ∑ j, ∑ a, ∑ b,
                  ((W a₀ i : ZMod M) * (V i a : ZMod M)) *
                  ((W b₀ j : ZMod M) * (V j b : ZMod M)) * (A a b : ZMod M))
                  = ∑ i, ∑ a, ∑ b, ∑ j,
                      ((W a₀ i : ZMod M) * (V i a : ZMod M)) *
                      ((W b₀ j : ZMod M) * (V j b : ZMod M)) * (A a b : ZMod M) :=
                    Finset.sum_congr rfl fun i _ => swap1 _
              _ = _ := swap1 _
      _ = ∑ a : Fin 24, ∑ b : Fin 24,
            (∑ i : Fin 24, (W a₀ i : ZMod M) * (V i a : ZMod M)) *
            (∑ j : Fin 24, (W b₀ j : ZMod M) * (V j b : ZMod M)) * (A a b : ZMod M) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
  rw [← h2]
  simp_rw [heval, mul_zero, Finset.sum_const_zero]

private lemma B_comm (a c b : Fin 24) : B a c b = B b c a := by
  have h := vec_eq_zero_of_eval_zero (x := fun c => B a c b - B b c a)
    (fun i => by
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hVB]
      ring)
    (fun c => by
      have h1 : (B a c b - B b c a).natAbs ≤ (B a c b).natAbs + (B b c a).natAbs :=
        Int.natAbs_sub_le _ _
      have h2 := hMaxB a c b
      have h3 := hMaxB b c a
      have h4 := h2_maxB
      omega)
    c
  exact sub_eq_zero.mp h

private lemma B_zero_right (a c : Fin 24) : B a c 0 = if c = a then 1 else 0 := by
  rw [B_comm, hB0]

private lemma B_assoc (a b d c : Fin 24) :
    (∑ k : Fin 24, B a k b * B k c d) = ∑ k : Fin 24, B b k d * B a c k := by
  have h := vec_eq_zero_of_eval_zero
    (x := fun c => (∑ k : Fin 24, B a k b * B k c d) - ∑ k : Fin 24, B b k d * B a c k)
    (fun i => by
      simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      have hL : (∑ c : Fin 24, ∑ k : Fin 24, (V i c : ZMod M) * ((B a k b : ZMod M) * (B k c d : ZMod M))) =
          (V i a : ZMod M) * (V i b : ZMod M) * (V i d : ZMod M) := by
        rw [Finset.sum_comm]
        calc
          (∑ k : Fin 24, ∑ c : Fin 24, (V i c : ZMod M) * ((B a k b : ZMod M) * (B k c d : ZMod M)))
              = ∑ k : Fin 24, (B a k b : ZMod M) * (∑ c : Fin 24, (V i c : ZMod M) * (B k c d : ZMod M)) := by
                refine Finset.sum_congr rfl fun k _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = ∑ k : Fin 24, (B a k b : ZMod M) * ((V i k : ZMod M) * (V i d : ZMod M)) := by
                simp_rw [hVB]
          _ = (∑ k : Fin 24, (V i k : ZMod M) * (B a k b : ZMod M)) * (V i d : ZMod M) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = (V i a : ZMod M) * (V i b : ZMod M) * (V i d : ZMod M) := by rw [hVB]
      have hR : (∑ c : Fin 24, ∑ k : Fin 24, (V i c : ZMod M) * ((B b k d : ZMod M) * (B a c k : ZMod M))) =
          (V i a : ZMod M) * (V i b : ZMod M) * (V i d : ZMod M) := by
        rw [Finset.sum_comm]
        calc
          (∑ k : Fin 24, ∑ c : Fin 24, (V i c : ZMod M) * ((B b k d : ZMod M) * (B a c k : ZMod M)))
              = ∑ k : Fin 24, (B b k d : ZMod M) * (∑ c : Fin 24, (V i c : ZMod M) * (B a c k : ZMod M)) := by
                refine Finset.sum_congr rfl fun k _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = ∑ k : Fin 24, (B b k d : ZMod M) * ((V i a : ZMod M) * (V i k : ZMod M)) := by
                simp_rw [hVB]
          _ = (V i a : ZMod M) * (∑ k : Fin 24, (V i k : ZMod M) * (B b k d : ZMod M)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = (V i a : ZMod M) * ((V i b : ZMod M) * (V i d : ZMod M)) := by rw [hVB]
          _ = (V i a : ZMod M) * (V i b : ZMod M) * (V i d : ZMod M) := by ring
      rw [hL, hR, sub_self])
    (fun c => by
      have hsub := Int.natAbs_sub_le (∑ k : Fin 24, B a k b * B k c d)
        (∑ k : Fin 24, B b k d * B a c k)
      have h1 : (∑ k : Fin 24, B a k b * B k c d).natAbs ≤ 24 * (certMaxB * certMaxB) := by
        refine le_trans (natAbs_sum_le Finset.univ _) ?_
        calc
          (∑ k : Fin 24, (B a k b * B k c d).natAbs)
              ≤ ∑ _k : Fin 24, certMaxB * certMaxB := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [Int.natAbs_mul]
                exact Nat.mul_le_mul (hMaxB a k b) (hMaxB k c d)
          _ = 24 * (certMaxB * certMaxB) := by simp
      have h2 : (∑ k : Fin 24, B b k d * B a c k).natAbs ≤ 24 * (certMaxB * certMaxB) := by
        refine le_trans (natAbs_sum_le Finset.univ _) ?_
        calc
          (∑ k : Fin 24, (B b k d * B a c k).natAbs)
              ≤ ∑ _k : Fin 24, certMaxB * certMaxB := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [Int.natAbs_mul]
                exact Nat.mul_le_mul (hMaxB b k d) (hMaxB a c k)
          _ = 24 * (certMaxB * certMaxB) := by simp
      have h48 := h48_maxB
      have : 24 * (certMaxB * certMaxB) + 24 * (certMaxB * certMaxB) = 48 * certMaxB * certMaxB := by
        ring
      omega)
    c
  exact sub_eq_zero.mp h

/-- The 24-dimensional commutative `ℚ`-algebra determined by the structure constants `B`. -/
@[ext]
structure OrderAlg where
  val : Fin 24 → ℚ

instance : Zero OrderAlg := ⟨⟨0⟩⟩
instance : One OrderAlg := ⟨⟨fun c => if c = 0 then 1 else 0⟩⟩
instance : Add OrderAlg := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg OrderAlg := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub OrderAlg := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℚ OrderAlg := ⟨fun q x => ⟨fun c => q * x.val c⟩⟩
instance : Mul OrderAlg := ⟨fun x y => ⟨fun c => ∑ a : Fin 24, ∑ b : Fin 24, x.val a * y.val b * (B a c b : ℚ)⟩⟩

instance : Nontrivial OrderAlg :=
  ⟨⟨1, 0, fun h => by
    have h0 := congrArg (fun x : OrderAlg => x.val 0) h
    change (if (0 : Fin 24) = 0 then (1 : ℚ) else 0) = 0 at h0
    simp at h0⟩⟩

instance : AddCommGroup OrderAlg where
  add_assoc x y z := by ext c; exact add_assoc _ _ _
  zero_add x := by ext c; exact zero_add _
  add_zero x := by ext c; exact add_zero _
  add_comm x y := by ext c; exact add_comm _ _
  neg_add_cancel x := by ext c; exact neg_add_cancel _
  sub_eq_add_neg x y := by ext c; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : CommRing OrderAlg where
  mul_assoc x y z := by
    ext c
    change (∑ k : Fin 24, ∑ d : Fin 24,
        (∑ a : Fin 24, ∑ b : Fin 24, x.val a * y.val b * (B a k b : ℚ)) * z.val d * (B k c d : ℚ)) =
      ∑ a : Fin 24, ∑ k : Fin 24,
        x.val a * (∑ b : Fin 24, ∑ d : Fin 24, y.val b * z.val d * (B b k d : ℚ)) * (B a c k : ℚ)
    have hL : (∑ k : Fin 24, ∑ d : Fin 24,
        (∑ a : Fin 24, ∑ b : Fin 24, x.val a * y.val b * (B a k b : ℚ)) * z.val d * (B k c d : ℚ)) =
        ∑ a : Fin 24, ∑ b : Fin 24, ∑ d : Fin 24,
          x.val a * y.val b * z.val d * (∑ k : Fin 24, (B a k b : ℚ) * (B k c d : ℚ)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        (∑ d : Fin 24, ∑ k : Fin 24, ∑ a : Fin 24, ∑ b : Fin 24,
            x.val a * y.val b * (B a k b : ℚ) * z.val d * (B k c d : ℚ))
            = ∑ d : Fin 24, ∑ a : Fin 24, ∑ b : Fin 24, ∑ k : Fin 24,
                x.val a * y.val b * z.val d * ((B a k b : ℚ) * (B k c d : ℚ)) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ a : Fin 24, ∑ b : Fin 24, ∑ d : Fin 24, ∑ k : Fin 24,
              x.val a * y.val b * z.val d * ((B a k b : ℚ) * (B k c d : ℚ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
    have hR : (∑ a : Fin 24, ∑ k : Fin 24,
        x.val a * (∑ b : Fin 24, ∑ d : Fin 24, y.val b * z.val d * (B b k d : ℚ)) * (B a c k : ℚ)) =
        ∑ a : Fin 24, ∑ b : Fin 24, ∑ d : Fin 24,
          x.val a * y.val b * z.val d * (∑ k : Fin 24, (B b k d : ℚ) * (B a c k : ℚ)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun d _ => ?_
    congr 1
    have := congrArg (fun z : ℤ => (z : ℚ)) (B_assoc a b d c)
    simpa only [Int.cast_sum, Int.cast_mul] using this
  zero_mul x := by ext c; change (∑ a, ∑ b, (0 : ℚ) * x.val b * (B a c b : ℚ)) = 0; simp
  mul_zero x := by ext c; change (∑ a, ∑ b, x.val a * (0 : ℚ) * (B a c b : ℚ)) = 0; simp
  one_mul x := by
    ext c
    change (∑ a : Fin 24, ∑ b : Fin 24, (if a = 0 then (1 : ℚ) else 0) * x.val b * (B a c b : ℚ)) = x.val c
    rw [Finset.sum_eq_single (0 : Fin 24)]
    · rw [Finset.sum_eq_single c]
      · simp [hB0]
      · intro b _ hbc; simp [hB0, Ne.symm hbc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one x := by
    ext c
    change (∑ a : Fin 24, ∑ b : Fin 24, x.val a * (if b = 0 then (1 : ℚ) else 0) * (B a c b : ℚ)) = x.val c
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single (0 : Fin 24)]
      · simp [B_zero_right]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ hac
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b = 0
      · subst hb; simp [B_zero_right, Ne.symm hac]
      · simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  left_distrib x y z := by
    ext c
    change (∑ a, ∑ b, x.val a * (y.val b + z.val b) * (B a c b : ℚ)) =
      (∑ a, ∑ b, x.val a * y.val b * (B a c b : ℚ)) + (∑ a, ∑ b, x.val a * z.val b * (B a c b : ℚ))
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  right_distrib x y z := by
    ext c
    change (∑ a, ∑ b, (x.val a + y.val a) * z.val b * (B a c b : ℚ)) =
      (∑ a, ∑ b, x.val a * z.val b * (B a c b : ℚ)) + (∑ a, ∑ b, y.val a * z.val b * (B a c b : ℚ))
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  mul_comm x y := by
    ext c
    change (∑ a, ∑ b, x.val a * y.val b * (B a c b : ℚ)) =
      ∑ b, ∑ a, y.val b * x.val a * (B b c a : ℚ)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [B_comm a c b]; ring

instance : Module ℚ OrderAlg where
  one_smul x := by ext c; exact one_mul _
  mul_smul q r x := by ext c; exact mul_assoc q r _
  smul_zero q := by ext c; exact mul_zero q
  smul_add q x y := by ext c; exact mul_add q _ _
  add_smul q r x := by ext c; exact add_mul q r _
  zero_smul x := by ext c; exact zero_mul _

instance : Algebra ℚ OrderAlg := Algebra.ofModule
  (fun r x y => by
    ext c
    change (∑ a, ∑ b, (r * x.val a) * y.val b * (B a c b : ℚ)) =
      r * ∑ a, ∑ b, x.val a * y.val b * (B a c b : ℚ)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
  (fun r x y => by
    ext c
    change (∑ a, ∑ b, x.val a * (r * y.val b) * (B a c b : ℚ)) =
      r * ∑ a, ∑ b, x.val a * y.val b * (B a c b : ℚ)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

private def orderAlgLinEquiv : OrderAlg ≃ₗ[ℚ] (Fin 24 → ℚ) where
  toFun := OrderAlg.val
  invFun := OrderAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Finite ℚ OrderAlg := Module.Finite.equiv orderAlgLinEquiv.symm

/-- The `a`-th standard basis vector `ω_a` of `OrderAlg`. -/
def ω (a : Fin 24) : OrderAlg := ⟨fun c => if c = a then 1 else 0⟩

private lemma ω_zero : ω 0 = 1 := rfl

private lemma ω_mul (a b : Fin 24) :
    ω a * ω b = ∑ c : Fin 24, (B a c b : ℚ) • ω c := by
  ext c
  have hL : (ω a * ω b).val c = (B a c b : ℚ) := by
    change (∑ u : Fin 24, ∑ v : Fin 24,
      (if u = a then (1 : ℚ) else 0) * (if v = b then (1 : ℚ) else 0) * (B u c v : ℚ)) = _
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_val : ∀ (s : Finset (Fin 24)) (f : Fin 24 → OrderAlg),
      (∑ x ∈ s, f x).val c = ∑ x ∈ s, (f x).val c := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      change (f x).val c + (∑ y ∈ s, f y).val c = _
      rw [ih]
  rw [hL, hsum_val]
  rw [Finset.sum_eq_single c]
  · change (B a c b : ℚ) = (B a c b : ℚ) * (if c = c then 1 else 0); simp
  · intro u _ hu
    change (B a u b : ℚ) * (if c = u then 1 else 0) = 0; simp [Ne.symm hu]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma orderAlg_finrank : Module.finrank ℚ OrderAlg = 24 := by
  rw [LinearEquiv.finrank_eq orderAlgLinEquiv, Module.finrank_fin_fun]

private lemma evalHornerVec_len (cs : List ℤ) :
    (evalHornerVec Bmat1 cs).length = 24 := by
  have hB1_eq : Blist.getD (1 : Fin 24).val [] = Bmat1 := rfl
  have hB1_len : Bmat1.length = 24 := by
    have := (hB_shapes 1).1
    rwa [hB1_eq] at this
  induction cs with
  | nil => simp [evalHornerVec]
  | cons c cs ih =>
    simp only [evalHornerVec]
    cases h : matVecInt Bmat1 (evalHornerVec Bmat1 cs) with
    | nil =>
      have : (matVecInt Bmat1 (evalHornerVec Bmat1 cs)).length = 24 := by
        simp [matVecInt, hB1_len]
      rw [h] at this; simp at this
    | cons x xs =>
      have : (x :: xs).length = 24 := by
        rw [← h]; simp [matVecInt, hB1_len]
      simpa [addHeadInt] using this

private lemma aeval_ω1_polyOfListInt (cs : List ℤ) :
    Polynomial.aeval (ω 1) ((RealRootCert.polyOfListInt cs).map (Int.castRingHom ℚ)) =
      ⟨fun c => ((evalHornerVec Bmat1 cs).getD c.val 0 : ℚ)⟩ := by
  have hB1_eq : Blist.getD (1 : Fin 24).val [] = Bmat1 := rfl
  obtain ⟨hB1_len, hB1_rows⟩ := hB_shapes 1
  rw [hB1_eq] at hB1_len hB1_rows
  induction cs with
  | nil =>
    ext c
    simp only [RealRootCert.polyOfListInt, Polynomial.map_zero, map_zero, evalHornerVec]
    rw [getD_eq_getElem_of_lt (List.replicate 24 (0 : ℤ)) 0 (by simp [c.isLt]), List.getElem_replicate]
    rfl
  | cons a cs ih =>
    simp only [RealRootCert.polyOfListInt, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_X, map_add, map_mul, aeval_C, aeval_X, ih, Int.coe_castRingHom]
    ext c
    set v := evalHornerVec Bmat1 cs
    have hv_len : v.length = 24 := evalHornerVec_len cs
    have hmv_len : (matVecInt Bmat1 v).length = 24 := by simp [matVecInt, hB1_len]
    have hmv_get : ∀ u : Fin 24,
        ((matVecInt Bmat1 v).getD u.val 0 : ℚ) =
          ∑ b : Fin 24, (B 1 u b : ℚ) * (v.getD b.val 0 : ℚ) := by
      intro u
      have hu_lt : u.val < Bmat1.length := by rw [hB1_len]; exact u.isLt
      rw [matVecInt, getD_map _ _ [] 0 hu_lt]
      have hrow_len : (Bmat1.getD u.val []).length = 24 := by
        rw [getD_eq_getElem_of_lt Bmat1 [] hu_lt]
        exact hB1_rows _ (List.getElem_mem _)
      rw [dotIntAcc_eq _ _ 0 (hrow_len.trans hv_len.symm), zero_add]
      have hsum : (∑ b : Fin (Bmat1.getD u.val []).length,
            (Bmat1.getD u.val []).getD b.val 0 * v.getD b.val 0) =
          ∑ b : Fin 24, B 1 u b * v.getD b.val 0 := by
        refine Fintype.sum_equiv (finCongr hrow_len) _ _ fun b => ?_
        simp only [finCongr_apply, Fin.val_cast, B, hB1_eq]
      rw [hsum, Int.cast_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [Int.cast_mul]
    have hmul_val : (ω 1 * (⟨fun b => (v.getD b.val 0 : ℚ)⟩ : OrderAlg)).val c =
        ((matVecInt Bmat1 v).getD c.val 0 : ℚ) := by
      rw [hmv_get c]
      change (∑ a' : Fin 24, ∑ b : Fin 24,
        (if a' = 1 then (1 : ℚ) else 0) * (v.getD b.val 0 : ℚ) * (B a' c b : ℚ)) = _
      rw [Finset.sum_eq_single (1 : Fin 24)]
      · refine Finset.sum_congr rfl fun b _ => by simp [mul_comm]
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b _ => ?_; simp [ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    have halg_val : (algebraMap ℚ OrderAlg (a : ℚ)).val c = if c = 0 then (a : ℚ) else 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      change (a : ℚ) * (if c = 0 then (1 : ℚ) else 0) = _
      split_ifs <;> simp
    change (algebraMap ℚ OrderAlg (a : ℚ)).val c +
        (ω 1 * (⟨fun b => (v.getD b.val 0 : ℚ)⟩ : OrderAlg)).val c =
      ((addHeadInt a (matVecInt Bmat1 v)).getD c.val 0 : ℚ)
    rw [halg_val, hmul_val]
    cases hmv : matVecInt Bmat1 v with
    | nil => rw [hmv] at hmv_len; simp at hmv_len
    | cons m0 ms =>
      by_cases hc : c = 0
      · subst hc; simp [addHeadInt, add_comm]
      · have hne : c.val ≠ 0 := fun h0 => hc (Fin.ext h0)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        simp [addHeadInt, hc, hk]

private lemma aeval_ω1_f23Q : Polynomial.aeval (ω 1) f23Q = 0 := by
  have h : f23Q = (RealRootCert.polyOfListInt RealRootCert.f23Coeffs).map (Int.castRingHom ℚ) := by
    rw [← RealRootCert.f23_eq_polyOfListInt]; rfl
  rw [h, aeval_ω1_polyOfListInt]
  ext c
  change ((evalHornerVec Bmat1 RealRootCert.f23Coeffs).getD c.val 0 : ℚ) = 0
  rw [hHorner c]
  simp

private lemma eval₂_ofId_eq_aeval {A : Type*} [CommSemiring A] [Algebra ℚ A] (x : A) (p : ℚ[X]) :
    Polynomial.eval₂ (Algebra.ofId ℚ A).toRingHom x p = Polynomial.aeval x p := rfl

private lemma eval₂_ω1_f23Q :
    Polynomial.eval₂ (Algebra.ofId ℚ OrderAlg).toRingHom (ω 1) f23Q = 0 := by
  rw [eval₂_ofId_eq_aeval]
  exact aeval_ω1_f23Q

private noncomputable def adjoinRootToOrderAlg : AdjoinRoot f23Q →ₐ[ℚ] OrderAlg :=
  AdjoinRoot.liftAlgHom f23Q (Algebra.ofId ℚ OrderAlg) (ω 1) eval₂_ω1_f23Q

private lemma adjoinRootToOrderAlg_bijective : Function.Bijective adjoinRootToOrderAlg := by
  haveI : Fact (Irreducible f23Q) := ⟨f23Q_irreducible⟩
  haveI : Module.Finite ℚ (AdjoinRoot f23Q) := (AdjoinRoot.powerBasis f23Q_monic.ne_zero).finite
  have hinj : Function.Injective adjoinRootToOrderAlg :=
    RingHom.injective adjoinRootToOrderAlg.toRingHom
  have hfin : Module.finrank ℚ (AdjoinRoot f23Q) = Module.finrank ℚ OrderAlg := by
    rw [orderAlg_finrank, (AdjoinRoot.powerBasis f23Q_monic.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, f23Q_natDegree]
  have hsurj : Function.Surjective adjoinRootToOrderAlg :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := adjoinRootToOrderAlg.toLinearMap) hfin).mp hinj
  exact ⟨hinj, hsurj⟩

/-- Canonical `ℚ`-algebra isomorphism `AdjoinRoot f23Q ≃ₐ[ℚ] OrderAlg` sending `root ↦ ω 1`. -/
noncomputable def adjoinRootEquivOrderAlg : AdjoinRoot f23Q ≃ₐ[ℚ] OrderAlg :=
  AlgEquiv.ofBijective adjoinRootToOrderAlg adjoinRootToOrderAlg_bijective

private lemma adjoinRootEquivOrderAlg_root :
    adjoinRootEquivOrderAlg (AdjoinRoot.root f23Q) = ω 1 := by
  rw [adjoinRootEquivOrderAlg, AlgEquiv.ofBijective_apply]
  exact AdjoinRoot.liftAlgHom_root f23Q (Algebra.ofId ℚ OrderAlg) (ω 1) eval₂_ω1_f23Q

/-- Every root `α` of `f₂₃` in a `ℚ`-algebra `L` induces a `ℚ`-algebra hom `OrderAlg →ₐ[ℚ] L`
sending `ω 1 ↦ α`. -/
noncomputable def evalOrderAlg {L : Type*} [Field L] [Algebra ℚ L]
    (α : L) (hα : Polynomial.aeval α f23Q = 0) : OrderAlg →ₐ[ℚ] L :=
  (AdjoinRoot.liftAlgHom f23Q (Algebra.ofId ℚ L) α
    ((eval₂_ofId_eq_aeval α f23Q).trans hα)).comp adjoinRootEquivOrderAlg.symm.toAlgHom

private lemma evalOrderAlg_ω1 {L : Type*} [Field L] [Algebra ℚ L]
    (α : L) (hα : Polynomial.aeval α f23Q = 0) :
    evalOrderAlg α hα (ω 1) = α := by
  unfold evalOrderAlg
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← adjoinRootEquivOrderAlg_root,
      AlgEquiv.symm_apply_apply]
  exact AdjoinRoot.liftAlgHom_root f23Q (Algebra.ofId ℚ L) α ((eval₂_ofId_eq_aeval α f23Q).trans hα)

private lemma orderAlg_algHom_ext {L : Type*} [Field L] [Algebra ℚ L]
    {φ ψ : OrderAlg →ₐ[ℚ] L} (h : φ (ω 1) = ψ (ω 1)) : φ = ψ := by
  have hcomp : φ.comp adjoinRootEquivOrderAlg.toAlgHom = ψ.comp adjoinRootEquivOrderAlg.toAlgHom := by
    apply AlgHom.ext
    intro z
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq p, AlgHom.comp_apply, AlgHom.comp_apply,
        ← Polynomial.aeval_algHom_apply adjoinRootEquivOrderAlg.toAlgHom,
        AlgEquiv.coe_toAlgHom, adjoinRootEquivOrderAlg_root,
        ← Polynomial.aeval_algHom_apply φ, ← Polynomial.aeval_algHom_apply ψ, h]
  apply AlgHom.ext
  intro x
  have := AlgHom.congr_fun hcomp (adjoinRootEquivOrderAlg.symm x)
  simpa using this

end OrderAlgebra

/-! ## Section 4: Exact vanishing of `E(X)` in `(R ⊗ R)[X]` -/

section TensorIdentity

abbrev Mat24 := Matrix (Fin 24) (Fin 24) ℤ

/-- Multiplication in `R ⊗ R ≅ Mat24`. -/
def tmul (A D : Mat24) : Mat24 :=
  fun c d => ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
    A a1 b1 * D a2 b2 * B a1 c a2 * B b1 d b2

/-- Left multiplication by `y₁ = ω₁ ⊗ 1` in `R ⊗ R`. -/
def mulY1 (A : Mat24) : Mat24 :=
  fun c d => ∑ a : Fin 24, B 1 c a * A a d

/-- Left multiplication by `y₂ = 1 ⊗ ω₁` in `R ⊗ R`. -/
def mulY2 (A : Mat24) : Mat24 :=
  fun c d => ∑ b : Fin 24, B 1 d b * A c b

/-- `L¹` norm of a `24 × 24` integer matrix. -/
def l1Mat (A : Mat24) : ℕ :=
  ∑ a : Fin 24, ∑ b : Fin 24, (A a b).natAbs

private lemma evalMat_add (A D : Mat24) (i j : Fin 24) :
    evalMat (A + D) i j = evalMat A i j + evalMat D i j := by
  unfold evalMat
  simp only [Matrix.add_apply, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib]

private lemma evalMat_sub (A D : Mat24) (i j : Fin 24) :
    evalMat (A - D) i j = evalMat A i j - evalMat D i j := by
  unfold evalMat
  simp only [Matrix.sub_apply, Int.cast_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma evalMat_zero (i j : Fin 24) : evalMat 0 i j = 0 := by
  unfold evalMat; simp

private lemma evalMat_smul (c : ℤ) (A : Mat24) (i j : Fin 24) :
    evalMat (c • A) i j = (c : ZMod M) * evalMat A i j := by
  unfold evalMat
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma evalMat_sum {ι : Type*} (s : Finset ι) (f : ι → Mat24) (i j : Fin 24) :
    evalMat (∑ x ∈ s, f x) i j = ∑ x ∈ s, evalMat (f x) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalMat_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, evalMat_add, ih]

private lemma evalMat_transpose (A : Mat24) (i j : Fin 24) :
    evalMat Aᵀ i j = evalMat A j i := by
  unfold evalMat
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [Matrix.transpose_apply]; ring

private lemma evalMat_mulY1 (A : Mat24) (i j : Fin 24) :
    evalMat (mulY1 A) i j = (rVec i : ZMod M) * evalMat A i j := by
  unfold evalMat mulY1
  have h1 : (∑ c : Fin 24, ∑ d : Fin 24,
      (V i c : ZMod M) * ((∑ a : Fin 24, B 1 c a * A a d : ℤ) : ZMod M) * (V j d : ZMod M)) =
      ∑ c : Fin 24, ∑ d : Fin 24, ∑ a : Fin 24,
        (V i c : ZMod M) * ((B 1 c a : ZMod M) * (A a d : ZMod M)) * (V j d : ZMod M) := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by rw [Int.cast_mul]
  rw [h1]
  calc
    (∑ c : Fin 24, ∑ d : Fin 24, ∑ a : Fin 24,
        (V i c : ZMod M) * ((B 1 c a : ZMod M) * (A a d : ZMod M)) * (V j d : ZMod M))
        = ∑ a : Fin 24, ∑ d : Fin 24,
            (∑ c : Fin 24, (V i c : ZMod M) * (B 1 c a : ZMod M)) * (A a d : ZMod M) * (V j d : ZMod M) := by
          rw [Finset.sum_comm]
          calc
            (∑ d : Fin 24, ∑ c : Fin 24, ∑ a : Fin 24,
                (V i c : ZMod M) * ((B 1 c a : ZMod M) * (A a d : ZMod M)) * (V j d : ZMod M))
                = ∑ d : Fin 24, ∑ a : Fin 24, ∑ c : Fin 24,
                    (V i c : ZMod M) * (B 1 c a : ZMod M) * (A a d : ZMod M) * (V j d : ZMod M) := by
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
            _ = ∑ a : Fin 24, ∑ d : Fin 24,
                  (∑ c : Fin 24, (V i c : ZMod M) * (B 1 c a : ZMod M)) * (A a d : ZMod M) * (V j d : ZMod M) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ a : Fin 24, ∑ d : Fin 24,
          (V i 1 : ZMod M) * (V i a : ZMod M) * (A a d : ZMod M) * (V j d : ZMod M) := by
        simp_rw [hVB]
    _ = (rVec i : ZMod M) * ∑ a : Fin 24, ∑ d : Fin 24,
          (V i a : ZMod M) * (A a d : ZMod M) * (V j d : ZMod M) := by
        rw [hV1 i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring

private lemma evalMat_mulY2 (A : Mat24) (i j : Fin 24) :
    evalMat (mulY2 A) i j = (rVec j : ZMod M) * evalMat A i j := by
  have htr : mulY2 A = (mulY1 Aᵀ)ᵀ := by
    ext c d; simp [mulY2, mulY1]
  rw [htr, evalMat_transpose, evalMat_mulY1, evalMat_transpose]

private lemma evalMat_tmul (A D : Mat24) (i j : Fin 24) :
    evalMat (tmul A D) i j = evalMat A i j * evalMat D i j := by
  unfold evalMat tmul
  have hexpand :
      (∑ c : Fin 24, ∑ d : Fin 24,
        (V i c : ZMod M) *
          ((∑ a1, ∑ b1, ∑ a2, ∑ b2, A a1 b1 * D a2 b2 * B a1 c a2 * B b1 d b2 : ℤ) : ZMod M) *
          (V j d : ZMod M)) =
      ∑ c : Fin 24, ∑ d : Fin 24, ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
        (V i c : ZMod M) *
          ((A a1 b1 : ZMod M) * (D a2 b2 : ZMod M) * (B a1 c a2 : ZMod M) * (B b1 d b2 : ZMod M)) *
          (V j d : ZMod M) := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Int.cast_sum, Int.cast_mul]
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hexpand]
  have hsplit : ∀ (a1 b1 a2 b2 : Fin 24),
      (∑ c : Fin 24, ∑ d : Fin 24,
        (V i c : ZMod M) * ((A a1 b1 : ZMod M) * (D a2 b2 : ZMod M) * (B a1 c a2 : ZMod M) * (B b1 d b2 : ZMod M)) * (V j d : ZMod M)) =
      ((V i a1 : ZMod M) * (A a1 b1 : ZMod M) * (V j b1 : ZMod M)) *
      ((V i a2 : ZMod M) * (D a2 b2 : ZMod M) * (V j b2 : ZMod M)) := by
    intro a1 b1 a2 b2
    calc
      (∑ c : Fin 24, ∑ d : Fin 24,
          (V i c : ZMod M) * ((A a1 b1 : ZMod M) * (D a2 b2 : ZMod M) * (B a1 c a2 : ZMod M) * (B b1 d b2 : ZMod M)) * (V j d : ZMod M))
          = (A a1 b1 : ZMod M) * (D a2 b2 : ZMod M) *
            ((∑ c : Fin 24, (V i c : ZMod M) * (B a1 c a2 : ZMod M)) *
             (∑ d : Fin 24, (V j d : ZMod M) * (B b1 d b2 : ZMod M))) := by
            rw [sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
      _ = (A a1 b1 : ZMod M) * (D a2 b2 : ZMod M) *
            (((V i a1 : ZMod M) * (V i a2 : ZMod M)) *
             ((V j b1 : ZMod M) * (V j b2 : ZMod M))) := by simp_rw [hVB]
      _ = _ := by ring
  have hreord :
      (∑ c : Fin 24, ∑ d : Fin 24, ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
        (V i c : ZMod M) * ((A a1 b1 : ZMod M) * (D a2 b2 : ZMod M) * (B a1 c a2 : ZMod M) * (B b1 d b2 : ZMod M)) * (V j d : ZMod M)) =
      ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
        ∑ c : Fin 24, ∑ d : Fin 24,
          (V i c : ZMod M) * ((A a1 b1 : ZMod M) * (D a2 b2 : ZMod M) * (B a1 c a2 : ZMod M) * (B b1 d b2 : ZMod M)) * (V j d : ZMod M) := by
    have push1 : ∀ (f : Fin 24 → Fin 24 → Fin 24 → Fin 24 → Fin 24 → ZMod M),
        (∑ d, ∑ a1, ∑ b1, ∑ a2, ∑ b2, f d a1 b1 a2 b2) =
        ∑ a1, ∑ b1, ∑ a2, ∑ b2, ∑ d, f d a1 b1 a2 b2 := by
      intro f
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_comm]
    calc
      (∑ c, ∑ d, ∑ a1, ∑ b1, ∑ a2, ∑ b2,
          (V i c : ZMod M) * ((A a1 b1 : ZMod M) * (D a2 b2 : ZMod M) * (B a1 c a2 : ZMod M) * (B b1 d b2 : ZMod M)) * (V j d : ZMod M))
          = ∑ c, ∑ a1, ∑ b1, ∑ a2, ∑ b2, ∑ d,
              (V i c : ZMod M) * ((A a1 b1 : ZMod M) * (D a2 b2 : ZMod M) * (B a1 c a2 : ZMod M) * (B b1 d b2 : ZMod M)) * (V j d : ZMod M) :=
            Finset.sum_congr rfl fun c _ => push1 _
      _ = _ := push1 _
  rw [hreord, sum2_mul_sum2]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
    Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => hsplit a1 b1 a2 b2

/-! ### `L¹` norm inequalities -/

private lemma l1Mat_zero : l1Mat 0 = 0 := by simp [l1Mat]

private lemma l1Mat_add_le (A D : Mat24) : l1Mat (A + D) ≤ l1Mat A + l1Mat D := by
  unfold l1Mat
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Int.natAbs_add_le _ _

private lemma l1Mat_sub_le (A D : Mat24) : l1Mat (A - D) ≤ l1Mat A + l1Mat D := by
  unfold l1Mat
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Int.natAbs_sub_le _ _

private lemma l1Mat_sum_le {ι : Type*} (s : Finset ι) (f : ι → Mat24) :
    l1Mat (∑ x ∈ s, f x) ≤ ∑ x ∈ s, l1Mat (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Mat_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact le_trans (l1Mat_add_le _ _) (Nat.add_le_add_left ih _)

private lemma l1Mat_transpose (A : Mat24) : l1Mat Aᵀ = l1Mat A := by
  unfold l1Mat; rw [Finset.sum_comm]; rfl

private lemma l1Mat_smul_e00 (c : ℤ) : l1Mat (c • e00) = c.natAbs := by
  unfold l1Mat
  rw [Finset.sum_eq_single (0 : Fin 24)]
  · rw [Finset.sum_eq_single (0 : Fin 24)]
    · simp [e00]
    · intro b _ hb; simp [e00, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_; simp [e00, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma l1Mat_mulY1_le (A : Mat24) : l1Mat (mulY1 A) ≤ certCy * l1Mat A := by
  unfold l1Mat mulY1
  calc
    (∑ c : Fin 24, ∑ d : Fin 24, (∑ a : Fin 24, B 1 c a * A a d).natAbs)
        ≤ ∑ c : Fin 24, ∑ d : Fin 24, ∑ a : Fin 24, (B 1 c a).natAbs * (A a d).natAbs := by
          refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
          refine le_trans (natAbs_sum_le _ _) ?_
          refine Finset.sum_le_sum fun a _ => by rw [Int.natAbs_mul]
    _ = ∑ a : Fin 24, ∑ d : Fin 24, (∑ c : Fin 24, (B 1 c a).natAbs) * (A a d).natAbs := by
          rw [Finset.sum_comm]
          calc
            (∑ d : Fin 24, ∑ c : Fin 24, ∑ a : Fin 24, (B 1 c a).natAbs * (A a d).natAbs)
                = ∑ d : Fin 24, ∑ a : Fin 24, (∑ c : Fin 24, (B 1 c a).natAbs) * (A a d).natAbs := by
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_comm]
                  simp_rw [Finset.sum_mul]
            _ = _ := Finset.sum_comm
    _ ≤ ∑ a : Fin 24, ∑ d : Fin 24, certCy * (A a d).natAbs := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d _ =>
            Nat.mul_le_mul_right _ (hCy a)
    _ = certCy * ∑ a : Fin 24, ∑ d : Fin 24, (A a d).natAbs := by
          simp_rw [Finset.mul_sum]

private lemma l1Mat_mulY2_le (A : Mat24) : l1Mat (mulY2 A) ≤ certCy * l1Mat A := by
  have htr : mulY2 A = (mulY1 Aᵀ)ᵀ := by ext c d; simp [mulY2, mulY1]
  rw [htr, l1Mat_transpose]
  simpa [l1Mat_transpose] using l1Mat_mulY1_le Aᵀ

private lemma l1Mat_tmul_le (A D : Mat24) :
    l1Mat (tmul A D) ≤ certCR * certCR * (l1Mat A * l1Mat D) := by
  unfold l1Mat tmul
  have hstep1 :
      (∑ c : Fin 24, ∑ d : Fin 24,
        (∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
          A a1 b1 * D a2 b2 * B a1 c a2 * B b1 d b2).natAbs) ≤
      ∑ c : Fin 24, ∑ d : Fin 24,
        ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
          (A a1 b1).natAbs * (D a2 b2).natAbs * (B a1 c a2).natAbs * (B b1 d b2).natAbs := by
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
    refine le_trans (natAbs_sum_le _ _) (Finset.sum_le_sum fun a1 _ => ?_)
    refine le_trans (natAbs_sum_le _ _) (Finset.sum_le_sum fun b1 _ => ?_)
    refine le_trans (natAbs_sum_le _ _) (Finset.sum_le_sum fun a2 _ => ?_)
    refine le_trans (natAbs_sum_le _ _) (Finset.sum_le_sum fun b2 _ => ?_)
    simp [Int.natAbs_mul]
  refine le_trans hstep1 ?_
  have hreord :
      (∑ c : Fin 24, ∑ d : Fin 24,
        ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
          (A a1 b1).natAbs * (D a2 b2).natAbs * (B a1 c a2).natAbs * (B b1 d b2).natAbs) =
      ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
        (A a1 b1).natAbs * (D a2 b2).natAbs *
          (∑ c : Fin 24, (B a1 c a2).natAbs) * (∑ d : Fin 24, (B b1 d b2).natAbs) := by
    have push1 : ∀ (f : Fin 24 → Fin 24 → Fin 24 → Fin 24 → Fin 24 → ℕ),
        (∑ d, ∑ a1, ∑ b1, ∑ a2, ∑ b2, f d a1 b1 a2 b2) =
        ∑ a1, ∑ b1, ∑ a2, ∑ b2, ∑ d, f d a1 b1 a2 b2 := by
      intro f
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_comm]
    calc
      (∑ c, ∑ d, ∑ a1, ∑ b1, ∑ a2, ∑ b2,
          (A a1 b1).natAbs * (D a2 b2).natAbs * (B a1 c a2).natAbs * (B b1 d b2).natAbs)
          = ∑ c, ∑ a1, ∑ b1, ∑ a2, ∑ b2, ∑ d,
              (A a1 b1).natAbs * (D a2 b2).natAbs * (B a1 c a2).natAbs * (B b1 d b2).natAbs :=
            Finset.sum_congr rfl fun c _ => push1 _
      _ = ∑ a1, ∑ b1, ∑ a2, ∑ b2, ∑ c, ∑ d,
            (A a1 b1).natAbs * (D a2 b2).natAbs * (B a1 c a2).natAbs * (B b1 d b2).natAbs :=
          push1 _
      _ = _ := by
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
            Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
          rw [mul_assoc ((A a1 b1).natAbs * (D a2 b2).natAbs), sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
  rw [hreord]
  calc
    (∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
        (A a1 b1).natAbs * (D a2 b2).natAbs *
          (∑ c : Fin 24, (B a1 c a2).natAbs) * (∑ d : Fin 24, (B b1 d b2).natAbs))
        ≤ ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
            (A a1 b1).natAbs * (D a2 b2).natAbs * certCR * certCR := by
          refine Finset.sum_le_sum fun a1 _ => Finset.sum_le_sum fun b1 _ =>
            Finset.sum_le_sum fun a2 _ => Finset.sum_le_sum fun b2 _ => ?_
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hCR a1 a2)) (hCR b1 b2)
    _ = certCR * certCR * ((∑ a1, ∑ b1, (A a1 b1).natAbs) * (∑ a2, ∑ b2, (D a2 b2).natAbs)) := by
          rw [sum2_mul_sum2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b2 _ => by ring

private lemma natAbs_le_l1Mat (A : Mat24) (a b : Fin 24) : (A a b).natAbs ≤ l1Mat A := by
  unfold l1Mat
  have h1 : (A a b).natAbs ≤ ∑ b' : Fin 24, (A a b').natAbs :=
    Finset.single_le_sum (f := fun b' => (A a b').natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h2 : (∑ b' : Fin 24, (A a b').natAbs) ≤ ∑ a' : Fin 24, ∑ b' : Fin 24, (A a' b').natAbs :=
    Finset.single_le_sum (f := fun a' => ∑ b' : Fin 24, (A a' b').natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  exact le_trans h1 h2

/-! ### Constructing `Pmat`, `Hmat`, `Emat` and proving `Emat k = 0` -/

/-- `k`-th coefficient matrix of `N₁₁(X) * N₁₁ᵀ(X)` in `R ⊗ R`. -/
def Pmat (k : ℕ) : Mat24 :=
  ∑ m1 : Fin 12, ∑ m2 : Fin 12, if m1.val + m2.val = k then tmul (Cmat12 m1) (Cmat12 m2)ᵀ else 0

/-- `k`-th coefficient matrix of `(X - y₁)(X - y₂) N₁₁(X) N₁₁ᵀ(X) - d₂² f₂₃(X)` in `R ⊗ R`. -/
noncomputable def Hmat (k : ℕ) : Mat24 :=
  (if 2 ≤ k then Pmat (k - 2) else 0)
  - (if 1 ≤ k then mulY1 (Pmat (k - 1)) + mulY2 (Pmat (k - 1)) else 0)
  + mulY1 (mulY2 (Pmat k))
  - ((d2 : ℤ) ^ 2 * f23.coeff k) • e00

/-- `k`-th coefficient matrix of `(y₁ - y₂) * H(X)` in `R ⊗ R`. -/
noncomputable def Emat (k : ℕ) : Mat24 :=
  mulY1 (Hmat k) - mulY2 (Hmat k)

private lemma Pmat_eq_zero_of_ge (k : ℕ) (hk : 23 ≤ k) : Pmat k = 0 := by
  unfold Pmat
  refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun m2 _ => ?_
  have : m1.val + m2.val ≠ k := by omega
  simp [this]

private lemma l1Mat_Pmat_le (k : ℕ) : l1Mat (Pmat k) ≤ certPBounds.getD k 0 := by
  have hcn_len : certCNorms.length = 12 := by simp [certCNorms, hC_shapes.1]
  have hcn_ne : certCNorms ≠ [] := by intro h; rw [h] at hcn_len; simp at hcn_len
  have hpm_len : (polyMulNat certCNorms certCNorms).length = 23 := by
    rw [length_polyMulNat certCNorms certCNorms hcn_ne]
    simp [hcn_ne, hcn_len]
  by_cases hk : k < 23
  · unfold certPBounds
    rw [getD_map _ _ 0 0 (by omega), getD_polyMulNat]
    refine le_trans (l1Mat_sum_le _ _) ?_
    calc
      (∑ m1 : Fin 12, l1Mat (∑ m2 : Fin 12,
          if m1.val + m2.val = k then tmul (Cmat12 m1) (Cmat12 m2)ᵀ else 0))
          ≤ ∑ m1 : Fin 12, ∑ m2 : Fin 12,
              l1Mat (if m1.val + m2.val = k then tmul (Cmat12 m1) (Cmat12 m2)ᵀ else 0) :=
            Finset.sum_le_sum fun m1 _ => l1Mat_sum_le _ _
      _ ≤ ∑ m1 : Fin 12, certCR * certCR *
            (if m1.val ≤ k then certCNorms.getD m1.val 0 * certCNorms.getD (k - m1.val) 0 else 0) := by
          refine Finset.sum_le_sum fun m1 _ => ?_
          by_cases hle : m1.val ≤ k
          · simp only [hle, ↓reduceIte]
            by_cases hsub : k - m1.val < 12
            · rw [Finset.sum_eq_single (⟨k - m1.val, hsub⟩ : Fin 12)]
              · have heq : m1.val + (k - m1.val) = k := by omega
                simp only [heq, ↓reduceIte]
                refine le_trans (l1Mat_tmul_le _ _) ?_
                rw [l1Mat_transpose, l1Mat, hCNorms_eq m1, l1Mat, hCNorms_eq ⟨k - m1.val, hsub⟩]
              · intro m2 _ hm2
                have hne : m1.val + m2.val ≠ k := by
                  intro h; apply hm2; apply Fin.ext; dsimp; omega
                simp [hne, l1Mat_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hzero : (∑ m2 : Fin 12,
                  l1Mat (if m1.val + m2.val = k then tmul (Cmat12 m1) (Cmat12 m2)ᵀ else 0)) = 0 := by
                refine Finset.sum_eq_zero fun m2 _ => ?_
                have : m1.val + m2.val ≠ k := by omega
                simp [this, l1Mat_zero]
              rw [hzero]; exact Nat.zero_le _
          · simp only [hle, ↓reduceIte, mul_zero]
            have hzero : (∑ m2 : Fin 12,
                l1Mat (if m1.val + m2.val = k then tmul (Cmat12 m1) (Cmat12 m2)ᵀ else 0)) = 0 := by
              refine Finset.sum_eq_zero fun m2 _ => ?_
              have : m1.val + m2.val ≠ k := by omega
              simp [this, l1Mat_zero]
            rw [hzero]
      _ = certCR * certCR * ∑ m1 : Fin certCNorms.length,
            if m1.val ≤ k then certCNorms.getD m1.val 0 * certCNorms.getD (k - m1.val) 0 else 0 := by
          rw [← Finset.mul_sum]
          exact congrArg (certCR * certCR * ·)
            (Fintype.sum_equiv (finCongr hcn_len.symm) _ _ fun _ => rfl)
  · rw [Pmat_eq_zero_of_ge k (by omega), l1Mat_zero]
    exact Nat.zero_le _

private lemma l1Mat_Emat_le (k : Fin 25) : l1Mat (Emat k.val) ≤ certQBound k.val := by
  have h1 : l1Mat (Emat k.val) ≤ 2 * certCy * l1Mat (Hmat k.val) := by
    unfold Emat
    refine le_trans (l1Mat_sub_le _ _) ?_
    have ha := l1Mat_mulY1_le (Hmat k.val)
    have hb := l1Mat_mulY2_le (Hmat k.val)
    have : certCy * l1Mat (Hmat k.val) + certCy * l1Mat (Hmat k.val) = 2 * certCy * l1Mat (Hmat k.val) := by
      ring
    omega
  have h2 : l1Mat (Hmat k.val) ≤
      (if 2 ≤ k.val then certPBounds.getD (k.val - 2) 0 else 0) +
      (if 1 ≤ k.val then 2 * certCy * certPBounds.getD (k.val - 1) 0 else 0) +
      certCy * certCy * certPBounds.getD k.val 0 +
      d2 * d2 * (RealRootCert.f23Coeffs.map Int.natAbs).getD k.val 0 := by
    unfold Hmat
    refine le_trans (l1Mat_sub_le _ _) ?_
    have hf_coeff : f23.coeff k.val = RealRootCert.f23Coeffs.getD k.val 0 := by
      rw [RealRootCert.f23_eq_polyOfListInt]
      suffices ∀ (cs : List ℤ) (j : ℕ), (RealRootCert.polyOfListInt cs).coeff j = cs.getD j 0 by
        exact this RealRootCert.f23Coeffs k.val
      intro cs
      induction cs with
      | nil => intro j; simp [RealRootCert.polyOfListInt]
      | cons c cs ih =>
        intro j; cases j with
        | zero => simp [RealRootCert.polyOfListInt]
        | succ j' =>
          rw [RealRootCert.polyOfListInt, coeff_add, coeff_C, coeff_X_mul, ih j']
          simp
    have hf_term : l1Mat (((d2 : ℤ) ^ 2 * f23.coeff k.val) • e00) =
        d2 * d2 * (RealRootCert.f23Coeffs.map Int.natAbs).getD k.val 0 := by
      rw [l1Mat_smul_e00, hf_coeff, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, sq]
      rw [getD_map Int.natAbs RealRootCert.f23Coeffs 0 0 (by exact k.isLt)]
    rw [hf_term]
    refine Nat.add_le_add_right ?_ _
    refine le_trans (l1Mat_add_le _ _) ?_
    have ht0 : l1Mat (mulY1 (mulY2 (Pmat k.val))) ≤ certCy * certCy * certPBounds.getD k.val 0 := by
      refine le_trans (l1Mat_mulY1_le _) ?_
      refine le_trans (Nat.mul_le_mul_left _ (l1Mat_mulY2_le _)) ?_
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (l1Mat_Pmat_le k.val)
    refine Nat.add_le_add ?_ ht0
    refine le_trans (l1Mat_sub_le _ _) ?_
    refine Nat.add_le_add ?_ ?_
    · split_ifs
      · exact l1Mat_Pmat_le (k.val - 2)
      · simp [l1Mat_zero]
    · split_ifs
      · refine le_trans (l1Mat_add_le _ _) ?_
        have ha := le_trans (l1Mat_mulY1_le (Pmat (k.val - 1))) (Nat.mul_le_mul_left _ (l1Mat_Pmat_le _))
        have hb := le_trans (l1Mat_mulY2_le (Pmat (k.val - 1))) (Nat.mul_le_mul_left _ (l1Mat_Pmat_le _))
        have : certCy * certPBounds.getD (k.val - 1) 0 + certCy * certPBounds.getD (k.val - 1) 0 =
            2 * certCy * certPBounds.getD (k.val - 1) 0 := by ring
        omega
      · simp [l1Mat_zero]
  exact le_trans h1 (Nat.mul_le_mul_left _ h2)

private lemma evalMat_Pmat (k : ℕ) (i j : Fin 24) :
    evalMat (Pmat k) i j = (polyEvalMod i j * polyEvalMod j i).coeff k := by
  unfold Pmat
  rw [evalMat_sum]
  simp_rw [evalMat_sum]
  have hterm : ∀ m1 m2 : Fin 12,
      evalMat (if m1.val + m2.val = k then tmul (Cmat12 m1) (Cmat12 m2)ᵀ else 0) i j =
      if m1.val + m2.val = k then evalMat (Cmat12 m1) i j * evalMat (Cmat12 m2) j i else 0 := by
    intro m1 m2
    split_ifs
    · rw [evalMat_tmul, evalMat_transpose]
    · exact evalMat_zero i j
  simp_rw [hterm]
  unfold polyEvalMod
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, poly_sum_coeff]
  refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
  have hmul : Polynomial.C (evalMat (Cmat12 m1) i j) * X ^ m1.val *
      (Polynomial.C (evalMat (Cmat12 m2) j i) * X ^ m2.val) =
      Polynomial.C (evalMat (Cmat12 m1) i j * evalMat (Cmat12 m2) j i) * X ^ (m1.val + m2.val) := by
    rw [map_mul, pow_add]; ring
  rw [hmul, coeff_C_mul, coeff_X_pow]
  by_cases h : m1.val + m2.val = k
  · simp [h]
  · have h' : k ≠ m1.val + m2.val := fun heq => h heq.symm
    simp [h, h']

private lemma evalMat_Hmat (k : ℕ) (i j : Fin 24) :
    evalMat (Hmat k) i j =
      ((X - Polynomial.C (rVec i : ZMod M)) * (X - Polynomial.C (rVec j : ZMod M)) *
        polyEvalMod i j * polyEvalMod j i -
        Polynomial.C ((d2 : ZMod M) ^ 2) * f23.map (Int.castRingHom (ZMod M))).coeff k := by
  unfold Hmat
  rw [evalMat_sub, evalMat_add, evalMat_sub, evalMat_smul, evalMat_e00, mul_one,
      evalMat_mulY1, evalMat_mulY2, evalMat_Pmat]
  have h1 : evalMat (if 2 ≤ k then Pmat (k - 2) else 0) i j =
      if 2 ≤ k then (polyEvalMod i j * polyEvalMod j i).coeff (k - 2) else 0 := by
    split_ifs <;> [exact evalMat_Pmat _ i j; exact evalMat_zero i j]
  have h2 : evalMat (if 1 ≤ k then mulY1 (Pmat (k - 1)) + mulY2 (Pmat (k - 1)) else 0) i j =
      if 1 ≤ k then ((rVec i : ZMod M) + (rVec j : ZMod M)) *
        (polyEvalMod i j * polyEvalMod j i).coeff (k - 1) else 0 := by
    split_ifs
    · rw [evalMat_add, evalMat_mulY1, evalMat_mulY2, evalMat_Pmat]; ring
    · exact evalMat_zero i j
  rw [h1, h2]
  set P := polyEvalMod i j * polyEvalMod j i
  have hexp : (X - Polynomial.C (rVec i : ZMod M)) * (X - Polynomial.C (rVec j : ZMod M)) * P =
      X ^ 2 * P - Polynomial.C ((rVec i : ZMod M) + (rVec j : ZMod M)) * (X * P) +
      Polynomial.C ((rVec i : ZMod M) * (rVec j : ZMod M)) * P := by
    rw [map_add, map_mul]; ring
  rw [mul_assoc ((X - Polynomial.C (rVec i : ZMod M)) * (X - Polynomial.C (rVec j : ZMod M))), hexp]
  rw [coeff_sub, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_map]
  have hX2 : (X ^ 2 * P).coeff k = if 2 ≤ k then P.coeff (k - 2) else 0 := by
    rw [mul_comm, coeff_mul_X_pow']
  have hX1 : (X * P).coeff k = if 1 ≤ k then P.coeff (k - 1) else 0 := by
    cases k with
    | zero => simp
    | succ k' => simp [coeff_X_mul]
  rw [hX2, hX1]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.coe_castRingHom]
  split_ifs <;> ring

private lemma evalMat_Emat_eq_zero (k : ℕ) (i j : Fin 24) : evalMat (Emat k) i j = 0 := by
  unfold Emat
  rw [evalMat_sub, evalMat_mulY1, evalMat_mulY2]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [evalMat_Hmat, hPairs_mod i j hij, sub_self, coeff_zero]; ring
  · ring
  · rw [evalMat_Hmat]
    have hcomm : (X - Polynomial.C (rVec i : ZMod M)) * (X - Polynomial.C (rVec j : ZMod M)) *
        polyEvalMod i j * polyEvalMod j i =
        (X - Polynomial.C (rVec j : ZMod M)) * (X - Polynomial.C (rVec i : ZMod M)) *
        polyEvalMod j i * polyEvalMod i j := by ring
    rw [hcomm, hPairs_mod j i hji, sub_self, coeff_zero]; ring

/-- **Core exact identity:** every coefficient matrix `Emat k` vanishes identically over `ℤ`. -/
theorem Emat_eq_zero (k : ℕ) : Emat k = 0 := by
  by_cases hk : k < 25
  · refine mat_eq_zero_of_eval_zero (evalMat_Emat_eq_zero k) fun a b => ?_
    exact lt_of_le_of_lt (natAbs_le_l1Mat _ a b)
      (lt_of_le_of_lt (l1Mat_Emat_le ⟨k, hk⟩) (hQBound_lt ⟨k, hk⟩))
  · have hH : Hmat k = 0 := by
      unfold Hmat
      have hp2 : Pmat (k - 2) = 0 := Pmat_eq_zero_of_ge (k - 2) (by omega)
      have hp1 : Pmat (k - 1) = 0 := Pmat_eq_zero_of_ge (k - 1) (by omega)
      have hp0 : Pmat k = 0 := Pmat_eq_zero_of_ge k (by omega)
      have hf0 : f23.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [f23_natDegree]; omega)
      have hmul1_zero : mulY1 (0 : Mat24) = 0 := by ext c d; simp [mulY1]
      have hmul2_zero : mulY2 (0 : Mat24) = 0 := by ext c d; simp [mulY2]
      simp [hp2, hp1, hp0, hf0, hmul1_zero, hmul2_zero]
    unfold Emat
    rw [hH]
    have hmul1_zero : mulY1 (0 : Mat24) = 0 := by ext c d; simp [mulY1]
    have hmul2_zero : mulY2 (0 : Mat24) = 0 := by ext c d; simp [mulY2]
    rw [hmul1_zero, hmul2_zero, sub_self]

end TensorIdentity

/-! ## Section 5: Evaluation in `f23Q.SplittingField` and non-2-transitivity of `G_{α₁}` -/

section GaloisTransport

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- Evaluate a tensor matrix `A ∈ R ⊗ R` along a pair of algebra homs `φ₁, φ₂ : OrderAlg →ₐ[ℚ] L`. -/
noncomputable def phiPair (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (A : Mat24) : L :=
  ∑ a : Fin 24, ∑ b : Fin 24, (A a b : L) * φ₁ (ω a) * φ₂ (ω b)

private lemma phiPair_add (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (A D : Mat24) :
    phiPair φ₁ φ₂ (A + D) = phiPair φ₁ φ₂ A + phiPair φ₁ φ₂ D := by
  unfold phiPair
  simp only [Matrix.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

private lemma phiPair_sub (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (A D : Mat24) :
    phiPair φ₁ φ₂ (A - D) = phiPair φ₁ φ₂ A - phiPair φ₁ φ₂ D := by
  unfold phiPair
  simp only [Matrix.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private lemma phiPair_zero (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) : phiPair φ₁ φ₂ 0 = 0 := by
  unfold phiPair; simp

private lemma phiPair_smul (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (c : ℤ) (A : Mat24) :
    phiPair φ₁ φ₂ (c • A) = (c : L) * phiPair φ₁ φ₂ A := by
  unfold phiPair
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma phiPair_sum {ι : Type*} (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (s : Finset ι) (f : ι → Mat24) :
    phiPair φ₁ φ₂ (∑ x ∈ s, f x) = ∑ x ∈ s, phiPair φ₁ φ₂ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiPair_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, phiPair_add, ih]

private lemma phiPair_e00 (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) : phiPair φ₁ φ₂ e00 = 1 := by
  unfold phiPair e00
  rw [Finset.sum_eq_single (0 : Fin 24)]
  · rw [Finset.sum_eq_single (0 : Fin 24)]
    · simp [ω_zero]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma phiPair_transpose (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (A : Mat24) :
    phiPair φ₁ φ₂ Aᵀ = phiPair φ₂ φ₁ A := by
  unfold phiPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [Matrix.transpose_apply]; ring

private lemma map_ω_mul (φ : OrderAlg →ₐ[ℚ] L) (a b : Fin 24) :
    (∑ c : Fin 24, (B a c b : L) * φ (ω c)) = φ (ω a) * φ (ω b) := by
  rw [← map_mul, ω_mul, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, Algebra.smul_def, map_intCast]

private lemma phiPair_mulY1 (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (A : Mat24) :
    phiPair φ₁ φ₂ (mulY1 A) = φ₁ (ω 1) * phiPair φ₁ φ₂ A := by
  unfold phiPair mulY1
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ d : Fin 24, ∑ c : Fin 24, ∑ a : Fin 24,
        (B 1 c a : L) * (A a d : L) * φ₁ (ω c) * φ₂ (ω d))
        = ∑ a : Fin 24, ∑ d : Fin 24,
            (A a d : L) * (∑ c : Fin 24, (B 1 c a : L) * φ₁ (ω c)) * φ₂ (ω d) := by
          calc
            (∑ d : Fin 24, ∑ c : Fin 24, ∑ a : Fin 24,
                (B 1 c a : L) * (A a d : L) * φ₁ (ω c) * φ₂ (ω d))
                = ∑ d : Fin 24, ∑ a : Fin 24, ∑ c : Fin 24,
                    (A a d : L) * ((B 1 c a : L) * φ₁ (ω c)) * φ₂ (ω d) := by
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
            _ = _ := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by
                    simp_rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a : Fin 24, ∑ d : Fin 24,
          (A a d : L) * (φ₁ (ω 1) * φ₁ (ω a)) * φ₂ (ω d) := by
        simp_rw [map_ω_mul]
    _ = ∑ a : Fin 24, ∑ d : Fin 24,
          φ₁ (ω 1) * ((A a d : L) * φ₁ (ω a) * φ₂ (ω d)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring

private lemma phiPair_mulY2 (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (A : Mat24) :
    phiPair φ₁ φ₂ (mulY2 A) = φ₂ (ω 1) * phiPair φ₁ φ₂ A := by
  have htr : mulY2 A = (mulY1 Aᵀ)ᵀ := by ext c d; simp [mulY2, mulY1]
  rw [htr, phiPair_transpose, phiPair_mulY1, phiPair_transpose]

private lemma phiPair_tmul (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (A D : Mat24) :
    phiPair φ₁ φ₂ (tmul A D) = phiPair φ₁ φ₂ A * phiPair φ₁ φ₂ D := by
  unfold phiPair tmul
  have hexpand :
      (∑ c : Fin 24, ∑ d : Fin 24,
        ((∑ a1, ∑ b1, ∑ a2, ∑ b2, A a1 b1 * D a2 b2 * B a1 c a2 * B b1 d b2 : ℤ) : L) *
          φ₁ (ω c) * φ₂ (ω d)) =
      ∑ c : Fin 24, ∑ d : Fin 24, ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
        (A a1 b1 : L) * (D a2 b2 : L) * (B a1 c a2 : L) * (B b1 d b2 : L) * φ₁ (ω c) * φ₂ (ω d) := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hexpand]
  have hsplit : ∀ (a1 b1 a2 b2 : Fin 24),
      (∑ c : Fin 24, ∑ d : Fin 24,
        (A a1 b1 : L) * (D a2 b2 : L) * (B a1 c a2 : L) * (B b1 d b2 : L) * φ₁ (ω c) * φ₂ (ω d)) =
      ((A a1 b1 : L) * φ₁ (ω a1) * φ₂ (ω b1)) *
      ((D a2 b2 : L) * φ₁ (ω a2) * φ₂ (ω b2)) := by
    intro a1 b1 a2 b2
    calc
      (∑ c : Fin 24, ∑ d : Fin 24,
          (A a1 b1 : L) * (D a2 b2 : L) * (B a1 c a2 : L) * (B b1 d b2 : L) * φ₁ (ω c) * φ₂ (ω d))
          = (A a1 b1 : L) * (D a2 b2 : L) *
            ((∑ c : Fin 24, (B a1 c a2 : L) * φ₁ (ω c)) *
             (∑ d : Fin 24, (B b1 d b2 : L) * φ₂ (ω d))) := by
            rw [sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
      _ = (A a1 b1 : L) * (D a2 b2 : L) * ((φ₁ (ω a1) * φ₁ (ω a2)) * (φ₂ (ω b1) * φ₂ (ω b2))) := by
            simp_rw [map_ω_mul]
      _ = _ := by ring
  have hreord :
      (∑ c : Fin 24, ∑ d : Fin 24, ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
        (A a1 b1 : L) * (D a2 b2 : L) * (B a1 c a2 : L) * (B b1 d b2 : L) * φ₁ (ω c) * φ₂ (ω d)) =
      ∑ a1 : Fin 24, ∑ b1 : Fin 24, ∑ a2 : Fin 24, ∑ b2 : Fin 24,
        ∑ c : Fin 24, ∑ d : Fin 24,
          (A a1 b1 : L) * (D a2 b2 : L) * (B a1 c a2 : L) * (B b1 d b2 : L) * φ₁ (ω c) * φ₂ (ω d) := by
    have push1 : ∀ (f : Fin 24 → Fin 24 → Fin 24 → Fin 24 → Fin 24 → L),
        (∑ d, ∑ a1, ∑ b1, ∑ a2, ∑ b2, f d a1 b1 a2 b2) =
        ∑ a1, ∑ b1, ∑ a2, ∑ b2, ∑ d, f d a1 b1 a2 b2 := by
      intro f
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_comm]
    calc
      (∑ c, ∑ d, ∑ a1, ∑ b1, ∑ a2, ∑ b2,
          (A a1 b1 : L) * (D a2 b2 : L) * (B a1 c a2 : L) * (B b1 d b2 : L) * φ₁ (ω c) * φ₂ (ω d))
          = ∑ c, ∑ a1, ∑ b1, ∑ a2, ∑ b2, ∑ d,
              (A a1 b1 : L) * (D a2 b2 : L) * (B a1 c a2 : L) * (B b1 d b2 : L) * φ₁ (ω c) * φ₂ (ω d) :=
            Finset.sum_congr rfl fun c _ => push1 _
      _ = _ := push1 _
  rw [hreord, sum2_mul_sum2]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
    Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => hsplit a1 b1 a2 b2

/-- The degree-11 factor `N₁₁(α₁, α₂; X) ∈ L[X]` attached to `φ₁, φ₂ : OrderAlg →ₐ[ℚ] L`. -/
noncomputable def N11Poly (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) : L[X] :=
  ∑ k : Fin 12, Polynomial.C (phiPair φ₁ φ₂ (Cmat12 k)) * X ^ k.val

private lemma N11Poly_coeff_11 (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) :
    (N11Poly φ₁ φ₂).coeff 11 = (d2 : L) := by
  unfold N11Poly
  rw [poly_sum_coeff, Finset.sum_eq_single (⟨11, by omega⟩ : Fin 12)]
  · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, Cmat12, lt_self_iff_false, ↓reduceDIte]
    rw [phiPair_smul, phiPair_e00, mul_one, Int.cast_natCast]
  · intro m _ hm
    have : (11 : ℕ) ≠ m.val := fun heq => hm (Fin.ext heq.symm)
    simp [coeff_C_mul, coeff_X_pow, this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma N11Poly_natDegree (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) :
    (N11Poly φ₁ φ₂).natDegree = 11 := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hd2_ne : (d2 : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd2_pos)
  have hle : (N11Poly φ₁ φ₂).natDegree ≤ 11 := by
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    omega
  have hge : 11 ≤ (N11Poly φ₁ φ₂).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [N11Poly_coeff_11]; exact hd2_ne
  omega

private lemma N11Poly_factorization (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L) (hne : φ₁ (ω 1) ≠ φ₂ (ω 1)) :
    (X - Polynomial.C (φ₁ (ω 1))) * (X - Polynomial.C (φ₂ (ω 1))) * N11Poly φ₁ φ₂ * N11Poly φ₂ φ₁ =
      Polynomial.C ((d2 : L) ^ 2) * f23Q.map (algebraMap ℚ L) := by
  have hP : ∀ k : ℕ, phiPair φ₁ φ₂ (Pmat k) = (N11Poly φ₁ φ₂ * N11Poly φ₂ φ₁).coeff k := by
    intro k
    unfold Pmat
    rw [phiPair_sum]
    simp_rw [phiPair_sum]
    have hterm : ∀ m1 m2 : Fin 12,
        phiPair φ₁ φ₂ (if m1.val + m2.val = k then tmul (Cmat12 m1) (Cmat12 m2)ᵀ else 0) =
        if m1.val + m2.val = k then phiPair φ₁ φ₂ (Cmat12 m1) * phiPair φ₂ φ₁ (Cmat12 m2) else 0 := by
      intro m1 m2
      split_ifs
      · rw [phiPair_tmul, phiPair_transpose]
      · exact phiPair_zero φ₁ φ₂
    simp_rw [hterm]
    unfold N11Poly
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, poly_sum_coeff]
    refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
    have hmul : Polynomial.C (phiPair φ₁ φ₂ (Cmat12 m1)) * X ^ m1.val *
        (Polynomial.C (phiPair φ₂ φ₁ (Cmat12 m2)) * X ^ m2.val) =
        Polynomial.C (phiPair φ₁ φ₂ (Cmat12 m1) * phiPair φ₂ φ₁ (Cmat12 m2)) * X ^ (m1.val + m2.val) := by
      rw [map_mul, pow_add]; ring
    rw [hmul, coeff_C_mul, coeff_X_pow]
    by_cases h : m1.val + m2.val = k
    · simp [h]
    · have h' : k ≠ m1.val + m2.val := fun heq => h heq.symm
      simp [h, h']
  have hH_zero : ∀ k : ℕ, phiPair φ₁ φ₂ (Hmat k) = 0 := by
    intro k
    have hE := congrArg (phiPair φ₁ φ₂) (Emat_eq_zero k)
    rw [phiPair_zero] at hE
    unfold Emat at hE
    rw [phiPair_sub, phiPair_mulY1, phiPair_mulY2] at hE
    have hfac : (φ₁ (ω 1) - φ₂ (ω 1)) * phiPair φ₁ φ₂ (Hmat k) = 0 := by
      linear_combination hE
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  ext k
  have hk := hH_zero k
  unfold Hmat at hk
  rw [phiPair_sub, phiPair_add, phiPair_sub, phiPair_smul, phiPair_e00, mul_one,
      phiPair_mulY1, phiPair_mulY2, hP] at hk
  have h1 : phiPair φ₁ φ₂ (if 2 ≤ k then Pmat (k - 2) else 0) =
      if 2 ≤ k then (N11Poly φ₁ φ₂ * N11Poly φ₂ φ₁).coeff (k - 2) else 0 := by
    split_ifs <;> [exact hP _; exact phiPair_zero φ₁ φ₂]
  have h2 : phiPair φ₁ φ₂ (if 1 ≤ k then mulY1 (Pmat (k - 1)) + mulY2 (Pmat (k - 1)) else 0) =
      if 1 ≤ k then (φ₁ (ω 1) + φ₂ (ω 1)) * (N11Poly φ₁ φ₂ * N11Poly φ₂ φ₁).coeff (k - 1) else 0 := by
    split_ifs
    · rw [phiPair_add, phiPair_mulY1, phiPair_mulY2, hP]; ring
    · exact phiPair_zero φ₁ φ₂
  rw [h1, h2] at hk
  set P := N11Poly φ₁ φ₂ * N11Poly φ₂ φ₁
  have hexp : (X - Polynomial.C (φ₁ (ω 1))) * (X - Polynomial.C (φ₂ (ω 1))) * P =
      X ^ 2 * P - Polynomial.C (φ₁ (ω 1) + φ₂ (ω 1)) * (X * P) +
      Polynomial.C (φ₁ (ω 1) * φ₂ (ω 1)) * P := by
    rw [map_add, map_mul]; ring
  rw [mul_assoc ((X - Polynomial.C (φ₁ (ω 1))) * (X - Polynomial.C (φ₂ (ω 1)))), hexp]
  rw [coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_map]
  have hX2 : (X ^ 2 * P).coeff k = if 2 ≤ k then P.coeff (k - 2) else 0 := by
    rw [mul_comm, coeff_mul_X_pow']
  have hX1 : (X * P).coeff k = if 1 ≤ k then P.coeff (k - 1) else 0 := by
    cases k with
    | zero => simp
    | succ k' => simp [coeff_X_mul]
  have hf_map : (algebraMap ℚ L) (f23Q.coeff k) = (f23.coeff k : L) := by
    unfold f23Q
    rw [coeff_map, Int.coe_castRingHom, map_intCast]
  rw [hX2, hX1, hf_map]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hk
  split_ifs at hk ⊢ <;> linear_combination hk

private lemma map_N11Poly_of_fix (φ₁ φ₂ : OrderAlg →ₐ[ℚ] L)
    (σ : L ≃ₐ[ℚ] L) (h1 : σ (φ₁ (ω 1)) = φ₁ (ω 1)) (h2 : σ (φ₂ (ω 1)) = φ₂ (ω 1)) :
    (N11Poly φ₁ φ₂).map σ.toRingHom = N11Poly φ₁ φ₂ := by
  have hφ1 : σ.toAlgHom.comp φ₁ = φ₁ := orderAlg_algHom_ext (by simpa using h1)
  have hφ2 : σ.toAlgHom.comp φ₂ = φ₂ := orderAlg_algHom_ext (by simpa using h2)
  have hfix : ∀ A : Mat24, σ (phiPair φ₁ φ₂ A) = phiPair φ₁ φ₂ A := by
    intro A
    unfold phiPair
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_mul, map_intCast]
    have ha : σ (φ₁ (ω a)) = φ₁ (ω a) := AlgHom.congr_fun hφ1 (ω a)
    have hb : σ (φ₂ (ω b)) = φ₂ (ω b) := AlgHom.congr_fun hφ2 (ω b)
    rw [ha, hb]
  unfold N11Poly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  congr 1
  exact congrArg Polynomial.C (hfix (Cmat12 k))

end GaloisTransport

end Sl2F23Galois.Factor11

namespace Sl2F23Galois

open Polynomial Sl2F23Galois.Factor11 Sl2F23Galois.Factor11Data

/-- **Non-2-transitivity of the point stabilizer `G_{α₁}` of `f₂₃`:**
For any root `α₁` of `f₂₃` in `f23Q.SplittingField`, there is another root `α₂ ≠ α₁` such that
the two-point stabilizer `G_{α₁, α₂}` does not act transitively on the remaining `22` roots
(specifically, it preserves the 11-element root set of `N₁₁(α₁, α₂; X)`). -/
theorem f23_gal_stabilizer_not_two_transitive :
    ∀ α₁ : f23Q.rootSet f23Q.SplittingField,
      ∃ α₂ : {r : f23Q.rootSet f23Q.SplittingField // r ≠ α₁},
        ¬ ∀ β γ : {r : f23Q.rootSet f23Q.SplittingField // r ≠ α₁},
          β ≠ α₂ → γ ≠ α₂ →
          ∃ σ : f23Q.Gal, σ α₁.1 = α₁.1 ∧ σ α₂.1.1 = α₂.1.1 ∧ σ β.1.1 = γ.1.1 := by
  classical
  let L := f23Q.SplittingField
  let fL : L[X] := f23Q.map (algebraMap ℚ L)
  have hsplits : fL.Splits := Polynomial.SplittingField.splits f23Q
  have hsep : fL.Separable := f23Q_irreducible.separable.map
  have hroots_card : Fintype.card (f23Q.rootSet L) = 24 := by
    have hnd : (f23Q.map (algebraMap ℚ L)).roots.toFinset.card = 24 := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
          ← Polynomial.Splits.natDegree_eq_card_roots hsplits,
          Polynomial.natDegree_map, f23Q_natDegree]
    have : Fintype.card (f23Q.rootSet L) = (f23Q.map (algebraMap ℚ L)).roots.toFinset.card := by
      simp [Polynomial.rootSet, Fintype.card_coe]
    rw [this, hnd]
  intro α₁
  have hother : ∃ r : f23Q.rootSet L, r ≠ α₁ := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card (f23Q.rootSet L) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
    omega
  obtain ⟨r₂, hr₂_ne⟩ := hother
  refine ⟨⟨r₂, hr₂_ne⟩, ?_⟩
  intro h2trans
  have hα₁_root : Polynomial.aeval α₁.1 f23Q = 0 := (Polynomial.mem_rootSet.mp α₁.2).2
  have hr₂_root : Polynomial.aeval r₂.1 f23Q = 0 := (Polynomial.mem_rootSet.mp r₂.2).2
  have hne_val : α₁.1 ≠ r₂.1 := fun h => hr₂_ne (Subtype.ext h.symm)
  let φ₁ : OrderAlg →ₐ[ℚ] L := evalOrderAlg α₁.1 hα₁_root
  let φ₂ : OrderAlg →ₐ[ℚ] L := evalOrderAlg r₂.1 hr₂_root
  have hφ₁ : φ₁ (ω 1) = α₁.1 := evalOrderAlg_ω1 α₁.1 hα₁_root
  have hφ₂ : φ₂ (ω 1) = r₂.1 := evalOrderAlg_ω1 r₂.1 hr₂_root
  have hfac := N11Poly_factorization φ₁ φ₂ (by rw [hφ₁, hφ₂]; exact hne_val)
  rw [hφ₁, hφ₂] at hfac
  have hd2_ne : ((d2 : L) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd2_pos))
  have hN1_dvd : N11Poly φ₁ φ₂ ∣ fL := by
    refine ⟨Polynomial.C (((d2 : L) ^ 2)⁻¹) * ((X - Polynomial.C α₁.1) * (X - Polynomial.C r₂.1) * N11Poly φ₂ φ₁), ?_⟩
    have hmul : Polynomial.C (((d2 : L) ^ 2)⁻¹) * (Polynomial.C ((d2 : L) ^ 2) * fL) = fL := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd2_ne, map_one, one_mul]
    calc
      fL = Polynomial.C (((d2 : L) ^ 2)⁻¹) * (Polynomial.C ((d2 : L) ^ 2) * fL) := hmul.symm
      _ = Polynomial.C (((d2 : L) ^ 2)⁻¹) *
            ((X - Polynomial.C α₁.1) * (X - Polynomial.C r₂.1) * N11Poly φ₁ φ₂ * N11Poly φ₂ φ₁) := by
          rw [hfac]
      _ = N11Poly φ₁ φ₂ * (Polynomial.C (((d2 : L) ^ 2)⁻¹) *
            ((X - Polynomial.C α₁.1) * (X - Polynomial.C r₂.1) * N11Poly φ₂ φ₁)) := by
          ring
  have hN2_dvd : N11Poly φ₂ φ₁ ∣ fL := by
    refine ⟨Polynomial.C (((d2 : L) ^ 2)⁻¹) * ((X - Polynomial.C α₁.1) * (X - Polynomial.C r₂.1) * N11Poly φ₁ φ₂), ?_⟩
    have hmul : Polynomial.C (((d2 : L) ^ 2)⁻¹) * (Polynomial.C ((d2 : L) ^ 2) * fL) = fL := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd2_ne, map_one, one_mul]
    calc
      fL = Polynomial.C (((d2 : L) ^ 2)⁻¹) * (Polynomial.C ((d2 : L) ^ 2) * fL) := hmul.symm
      _ = Polynomial.C (((d2 : L) ^ 2)⁻¹) *
            ((X - Polynomial.C α₁.1) * (X - Polynomial.C r₂.1) * N11Poly φ₁ φ₂ * N11Poly φ₂ φ₁) := by
          rw [hfac]
      _ = N11Poly φ₂ φ₁ * (Polynomial.C (((d2 : L) ^ 2)⁻¹) *
            ((X - Polynomial.C α₁.1) * (X - Polynomial.C r₂.1) * N11Poly φ₁ φ₂)) := by
          ring
  have hN1_splits : (N11Poly φ₁ φ₂).Splits := Polynomial.Splits.of_dvd hsplits hsep.ne_zero hN1_dvd
  have hN2_splits : (N11Poly φ₂ φ₁).Splits := Polynomial.Splits.of_dvd hsplits hsep.ne_zero hN2_dvd
  have hN1_deg : (N11Poly φ₁ φ₂).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; have := N11Poly_natDegree φ₁ φ₂; rw [h0] at this; simp at this),
      N11Poly_natDegree]
    decide
  have hN2_deg : (N11Poly φ₂ φ₁).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; have := N11Poly_natDegree φ₂ φ₁; rw [h0] at this; simp at this),
      N11Poly_natDegree]
    decide
  obtain ⟨β_val, hβ_N1⟩ := hN1_splits.exists_eval_eq_zero hN1_deg
  obtain ⟨γ_val, hγ_N2⟩ := hN2_splits.exists_eval_eq_zero hN2_deg
  have hnot_sq : ∀ x : L, ¬ ((X - Polynomial.C x) * (X - Polynomial.C x) ∣ fL) := by
    intro x hsq
    have hisunit : IsUnit (X - Polynomial.C x) := hsep.squarefree (X - Polynomial.C x) hsq
    have hdeg1 : (X - Polynomial.C x).natDegree = 1 := Polynomial.natDegree_X_sub_C x
    have hdeg0 : (X - Polynomial.C x).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hisunit
    omega
  have hβ_mem : β_val ∈ f23Q.rootSet L := by
    rw [Polynomial.mem_rootSet]
    refine ⟨f23Q_monic.ne_zero, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    obtain ⟨q, hq⟩ := hN1_dvd
    rw [show f23Q.map (algebraMap ℚ L) = fL from rfl, hq, eval_mul, hβ_N1, zero_mul]
  have hγ_mem : γ_val ∈ f23Q.rootSet L := by
    rw [Polynomial.mem_rootSet]
    refine ⟨f23Q_monic.ne_zero, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    obtain ⟨q, hq⟩ := hN2_dvd
    rw [show f23Q.map (algebraMap ℚ L) = fL from rfl, hq, eval_mul, hγ_N2, zero_mul]
  have hβ_dvd : X - Polynomial.C β_val ∣ N11Poly φ₁ φ₂ := Polynomial.dvd_iff_isRoot.mpr hβ_N1
  have hγ_dvd : X - Polynomial.C γ_val ∣ N11Poly φ₂ φ₁ := Polynomial.dvd_iff_isRoot.mpr hγ_N2
  have hprod_dvd : (X - Polynomial.C α₁.1) * (X - Polynomial.C r₂.1) * N11Poly φ₁ φ₂ * N11Poly φ₂ φ₁ ∣ fL := by
    refine ⟨Polynomial.C (((d2 : L) ^ 2)⁻¹), ?_⟩
    rw [hfac, mul_comm (Polynomial.C ((d2 : L) ^ 2)), mul_assoc, ← map_mul, mul_inv_cancel₀ hd2_ne,
        map_one, mul_one]
  have hβ_ne_α₁ : β_val ≠ α₁.1 := by
    intro h; subst h
    obtain ⟨q, hq⟩ := hβ_dvd
    apply hnot_sq α₁.1
    refine dvd_trans ?_ hprod_dvd
    exact ⟨(X - Polynomial.C r₂.1) * q * N11Poly φ₂ φ₁, by rw [hq]; ring⟩
  have hβ_ne_r₂ : β_val ≠ r₂.1 := by
    intro h; subst h
    obtain ⟨q, hq⟩ := hβ_dvd
    apply hnot_sq r₂.1
    refine dvd_trans ?_ hprod_dvd
    exact ⟨(X - Polynomial.C α₁.1) * q * N11Poly φ₂ φ₁, by rw [hq]; ring⟩
  have hγ_ne_α₁ : γ_val ≠ α₁.1 := by
    intro h; subst h
    obtain ⟨q, hq⟩ := hγ_dvd
    apply hnot_sq α₁.1
    refine dvd_trans ?_ hprod_dvd
    exact ⟨(X - Polynomial.C r₂.1) * N11Poly φ₁ φ₂ * q, by rw [hq]; ring⟩
  have hγ_ne_r₂ : γ_val ≠ r₂.1 := by
    intro h; subst h
    obtain ⟨q, hq⟩ := hγ_dvd
    apply hnot_sq r₂.1
    refine dvd_trans ?_ hprod_dvd
    exact ⟨(X - Polynomial.C α₁.1) * N11Poly φ₁ φ₂ * q, by rw [hq]; ring⟩
  let β : {r : f23Q.rootSet L // r ≠ α₁} :=
    ⟨⟨β_val, hβ_mem⟩, fun h => hβ_ne_α₁ (congrArg Subtype.val h)⟩
  let γ : {r : f23Q.rootSet L // r ≠ α₁} :=
    ⟨⟨γ_val, hγ_mem⟩, fun h => hγ_ne_α₁ (congrArg Subtype.val h)⟩
  have hβ_ne : β ≠ ⟨r₂, hr₂_ne⟩ := fun h => hβ_ne_r₂ (congrArg (fun x => x.1.1) h)
  have hγ_ne : γ ≠ ⟨r₂, hr₂_ne⟩ := fun h => hγ_ne_r₂ (congrArg (fun x => x.1.1) h)
  obtain ⟨σ, hσα₁, hσr₂, hσβ⟩ := h2trans β γ hβ_ne hγ_ne
  have hmap := map_N11Poly_of_fix φ₁ φ₂ σ (by rw [hφ₁]; exact hσα₁) (by rw [hφ₂]; exact hσr₂)
  have hγ_N1 : (N11Poly φ₁ φ₂).eval γ_val = 0 := by
    have hev : ((N11Poly φ₁ φ₂).map σ.toRingHom).eval (σ β_val) =
        σ ((N11Poly φ₁ φ₂).eval β_val) := by
      rw [Polynomial.eval_map]
      have hhom := (Polynomial.hom_eval₂ (N11Poly φ₁ φ₂) (RingHom.id L) σ.toRingHom β_val).symm
      simp only [RingHom.comp_id, Polynomial.eval₂_id] at hhom
      exact hhom
    rw [hmap, show σ β_val = γ_val from hσβ, hβ_N1, map_zero] at hev
    exact hev
  obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hγ_N1
  obtain ⟨q2, hq2⟩ := hγ_dvd
  apply hnot_sq γ_val
  refine dvd_trans ?_ hprod_dvd
  exact ⟨(X - Polynomial.C α₁.1) * (X - Polynomial.C r₂.1) * q1 * q2, by rw [hq1, hq2]; ring⟩

end Sl2F23Galois
