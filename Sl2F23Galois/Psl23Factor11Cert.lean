import Sl2F23Galois.Psl23Factor11Data
import Sl2F23Galois.Psl23TotallyReal

/-!
# Kernel-checked CRT certificate for the degree-11 factorization of `f₂₃`

This module contains the pure executable `List`-based GMP certificate checkers and their
`decide +kernel` proofs (zero `sorry`, zero `native_decide`), consuming the 386 KB data in
`Sl2F23Galois/Psl23Factor11Data.lean`. Soundness and Galois-theoretic consequences are proved
separately in `Sl2F23Galois/Psl23Factor11.lean`.
-/

namespace Sl2F23Galois.Factor11

open Sl2F23Galois.Factor11Data

/-! ## Section 1: Executable `List`-based GMP CRT checkers -/

def dotNatAcc : List Nat → List Nat → Nat → Nat
  | x :: xs, y :: ys, acc => dotNatAcc xs ys (acc + x * y)
  | _, _, acc => acc

def dotNatMod (xs ys : List Nat) (m : Nat) : Nat :=
  dotNatAcc xs ys 0 % m

def dotNatIntAcc : List Nat → List Int → Nat → Nat → Nat × Nat
  | x :: xs, (.ofNat y) :: ys, pos, neg => dotNatIntAcc xs ys (pos + x * y) neg
  | x :: xs, (.negSucc y) :: ys, pos, neg => dotNatIntAcc xs ys pos (neg + x * (y + 1))
  | _, _, pos, neg => (pos, neg)

def dotNatIntMod (xs : List Nat) (ys : List Int) (m : Nat) : Nat :=
  let pn := dotNatIntAcc xs ys 0 0
  let p := pn.1 % m
  let n := pn.2 % m
  if n ≤ p then p - n else p + m - n

def dotIntAcc : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => dotIntAcc xs ys (acc + x * y)
  | _, _, acc => acc

def matVecInt (A : List (List Int)) (v : List Int) : List Int :=
  A.map (fun row => dotIntAcc row v 0)

def addHeadInt (c : Int) : List Int → List Int
  | x :: xs => (x + c) :: xs
  | [] => []

def evalHornerVec (B1 : List (List Int)) : List Int → List Int
  | [] => List.replicate 24 0
  | c :: cs => addHeadInt c (matVecInt B1 (evalHornerVec B1 cs))

/-- Single-pass structural transpose for `m × n` rectangular lists (`n` columns). -/
def prependCol : List α → List (List α) → List (List α)
  | x :: xs, r :: rs => (x :: r) :: prependCol xs rs
  | _, rs => rs

def transposeStrict (n : Nat) (rows : List (List α)) : List (List α) :=
  rows.foldr prependCol (List.replicate n [])

/-- Check `W * V ≡ I (mod m)`. -/
def checkRowEqId (m : Nat) (vt : List (List Nat)) (row : List Nat) (i : Nat) : Bool :=
  let rec go : Nat → List (List Nat) → Bool
    | _, [] => true
    | j, col :: cols =>
      (dotNatMod row col m == if i == j then 1 else 0) && go (j + 1) cols
  go 0 vt

def checkWV (W V : List (List Nat)) (m : Nat) : Bool :=
  let vt := transposeStrict 24 V
  let rec go : Nat → List (List Nat) → Bool
    | _, [] => true
    | i, row :: rows => checkRowEqId m vt row i && go (i + 1) rows
  W.length == 24 && V.length == 24 &&
    W.all (fun r => r.length == 24) && V.all (fun r => r.length == 24) &&
    go 0 W

/-- Check `V[i, 0] ≡ 1` and `V[i, 1] ≡ r[i] (mod m)` for all `i`. -/
def checkVCols01 (V : List (List Nat)) (rs : List Nat) (m : Nat) : Bool :=
  let rec go : List (List Nat) → List Nat → Bool
    | (v0 :: v1 :: _) :: rows, r :: rrest =>
      (v0 % m == 1) && (v1 % m == r % m) && go rows rrest
    | [], [] => true
    | _, _ => false
  go V rs

/-- Check `V * B_a ≡ diag(V_{·, a}) * V (mod m)` for one matrix `B_a` and column `vcol_a` of `V`. -/
def checkVBOne (V : List (List Nat)) (vcol : List Nat) (Ba : List (List Int)) (m : Nat) : Bool :=
  let bt := transposeStrict 24 Ba
  let rec checkRow (vi : List Nat) (via : Nat) : List (List Int) → List Nat → Bool
    | col :: cols, vij :: vijs =>
      (dotNatIntMod vi col m == (via * vij) % m) && checkRow vi via cols vijs
    | [], [] => true
    | _, _ => false
  let rec go : List (List Nat) → List Nat → Bool
    | vi :: vis, via :: vias => checkRow vi via bt vi && go vis vias
    | [], [] => true
    | _, _ => false
  Ba.length == 24 && Ba.all (fun r => r.length == 24) && go V vcol

def checkVBBatch (V : List (List Nat)) (vcols : List (List Nat))
    (Bs : List (List (List Int))) (m : Nat) : Bool :=
  let rec go : List (List Nat) → List (List (List Int)) → Bool
    | vc :: vcs, b :: bs => checkVBOne V vc b m && go vcs bs
    | [], [] => true
    | _, _ => false
  go vcols Bs

/-- Check `B_0 = I_{24}`. -/
def checkIsIdInt (B0 : List (List Int)) : Bool :=
  let rec checkRow (i : Nat) : Nat → List Int → Bool
    | _, [] => true
    | j, x :: xs => (x == if i == j then 1 else 0) && checkRow i (j + 1) xs
  let rec go : Nat → List (List Int) → Bool
    | _, [] => true
    | i, r :: rs => (r.length == 24) && checkRow i 0 r && go (i + 1) rs
  B0.length == 24 && go 0 B0

/-- Compute `V * C * Vᵀ mod m` as a `24 × 24` matrix of `Nat`s `< m`. -/
def conjMatMod (V : List (List Nat)) (C : List (List Int)) (m : Nat) : List (List Nat) :=
  let ct := transposeStrict 24 C
  let vc := V.map (fun vi => ct.map (fun col => dotNatIntMod vi col m))
  vc.map (fun row => V.map (fun vj => dotNatMod row vj m))

/-- Polynomial multiplication over `Nat` (ascending degree list). -/
def addScaledNat : Nat → List Nat → List Nat → List Nat
  | _, [], ys => ys
  | a, x :: xs, [] => (a * x) :: addScaledNat a xs []
  | a, x :: xs, y :: ys => (y + a * x) :: addScaledNat a xs ys

def polyMulNat : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, bs => addScaledNat a bs (0 :: polyMulNat as bs)

def polyMulMod (p q : List Nat) (m : Nat) : List Nat :=
  (polyMulNat p q).map (· % m)

/-- Multiply ascending polynomial `p` by `(X - r)` modulo `m`. -/
def mulLinearSubModAux (r m : Nat) : Nat → List Nat → List Nat
  | prev, [] => [prev % m]
  | prev, c :: cs => ((prev + (m - (r * c) % m)) % m) :: mulLinearSubModAux r m c cs

def mulLinearSubMod (p : List Nat) (r m : Nat) : List Nat :=
  mulLinearSubModAux r m 0 p

def intToModNat (x : Int) (m : Nat) : Nat :=
  match x with
  | .ofNat n => n % m
  | .negSucc n => (m - (n + 1) % m) % m

def f23ScaledMod (d m : Nat) : List Nat :=
  let d2sq := (d * d) % m
  RealRootCert.f23Coeffs.map (fun c => (d2sq * intToModNat c m) % m)

def checkOnePair (ri rj : Nat) (p1 p2 rhs : List Nat) (m : Nat) : Bool :=
  let prod := polyMulMod p1 p2 m
  let q1 := mulLinearSubMod prod ri m
  let q2 := mulLinearSubMod q1 rj m
  q2 == rhs

def checkPairsFrom (ri : Nat) (rhs : List Nat) (m : Nat) :
    List Nat → List (List Nat) → List (List Nat) → Bool
  | rj :: rjs, p1 :: p1s, p2 :: p2s =>
    checkOnePair ri rj p1 p2 rhs m && checkPairsFrom ri rhs m rjs p1s p2s
  | [], [], [] => true
  | _, _, _ => false

def checkAllPairs (rhs : List Nat) (m : Nat) :
    List Nat → List (List (List Nat)) → List (List (List Nat)) → Bool
  | ri :: rjs, (_ :: row1) :: rows1, (_ :: row2) :: rows2 =>
    checkPairsFrom ri rhs m rjs row1 row2 &&
      checkAllPairs rhs m rjs (rows1.map List.tail) (rows2.map List.tail)
  | [], [], [] => true
  | _, _, _ => false

def prependMat (mat : List (List Nat)) (acc : List (List (List Nat))) : List (List (List Nat)) :=
  List.zipWith (List.zipWith List.cons) mat acc

/-- Stack 11 matrices `Ct[0..10]` (`11 × 24 × 24`) into a `24 × 24` matrix of degree-11 polynomials
    with leading coefficient `d % m`. -/
def stackPolysStrict (cts : List (List (List Nat))) (d m : Nat) : List (List (List Nat)) :=
  cts.foldr prependMat (List.replicate 24 (List.replicate 24 [d % m]))

def checkCShapes (Cs : List (List (List Int))) : Bool :=
  Cs.length == 11 && Cs.all (fun C => C.length == 24 && C.all (fun r => r.length == 24))

def checkFactorPairs : Bool :=
  let cts := Clist.map (fun C => conjMatMod Vmat C M)
  let polys := stackPolysStrict cts d2 M
  let polysT := transposeStrict 24 polys
  let rhs := f23ScaledMod d2 M
  checkCShapes Clist && checkAllPairs rhs M rList polys polysT

/-- Exact vector Horner check `f₂₃(e₁) = 0` in `ℤ²⁴`. -/
def checkHornerZero : Bool :=
  evalHornerVec Bmat1 RealRootCert.f23Coeffs == List.replicate 24 0

/-! ## Section 2: Named `L¹` and entry bounds -/

def maxNatList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxNatList xs)

def sumAbsList : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + sumAbsList xs

def matL1 (A : List (List Int)) : Nat :=
  A.foldr (fun r acc => sumAbsList r + acc) 0

def matColL1Max (A : List (List Int)) : Nat :=
  maxNatList ((transposeStrict 24 A).map sumAbsList)

def matMaxAbs (A : List (List Int)) : Nat :=
  maxNatList (A.map (fun r => maxNatList (r.map Int.natAbs)))

def certCR : Nat := maxNatList (Blist.map matColL1Max)
def certCy : Nat := matColL1Max Bmat1
def certMaxB : Nat := maxNatList (Blist.map matMaxAbs)
def certCNorms : List Nat := Clist.map matL1 ++ [d2]
def certPBounds : List Nat := (polyMulNat certCNorms certCNorms).map (fun s => certCR * certCR * s)

def certQBound (k : Nat) : Nat :=
  let getP (j : Nat) : Nat := certPBounds.getD j 0
  let fAbs := RealRootCert.f23Coeffs.map Int.natAbs
  let t2 := if 2 ≤ k then getP (k - 2) else 0
  let t1 := if 1 ≤ k then 2 * certCy * getP (k - 1) else 0
  let t0 := certCy * certCy * getP k
  let fTerm := d2 * d2 * fAbs.getD k 0
  2 * certCy * (t2 + t1 + t0 + fTerm)

def checkBounds : Bool :=
  (0 < M) && (0 < d2) && (d2 < M) &&
    (rList.length == 24) && (Blist.length == 24) &&
    (48 * certMaxB * certMaxB < M) && (2 * certMaxB < M) &&
    ((List.range 25).all (fun k => certQBound k < M))

def vColsAll : List (List Nat) := transposeStrict 24 Vmat

/-! ## Section 3: Kernel verification (`decide +kernel`) -/

theorem cert_wv_ok : checkWV Wmat Vmat M = true := by decide +kernel
theorem cert_vcols01_ok : checkVCols01 Vmat rList M = true := by decide +kernel
theorem cert_b0_id_ok : checkIsIdInt Bmat0 = true := by decide +kernel
theorem cert_horner_ok : checkHornerZero = true := by decide +kernel
theorem cert_bounds_ok : checkBounds = true := by decide +kernel

theorem cert_vb_0_ok : checkVBBatch Vmat (vColsAll.take 6) (Blist.take 6) M = true := by decide +kernel
theorem cert_vb_1_ok : checkVBBatch Vmat ((vColsAll.drop 6).take 6) ((Blist.drop 6).take 6) M = true := by decide +kernel
theorem cert_vb_2_ok : checkVBBatch Vmat ((vColsAll.drop 12).take 6) ((Blist.drop 12).take 6) M = true := by decide +kernel
theorem cert_vb_3_ok : checkVBBatch Vmat (vColsAll.drop 18) (Blist.drop 18) M = true := by decide +kernel

theorem cert_pairs_ok : checkFactorPairs = true := by decide +kernel

end Sl2F23Galois.Factor11
