
import Sl2F23Galois.Basic
import Sl2F23Galois.GaloisCertVerifier
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The mod-`p` layer for `f₂₃` at the two subset-sum primes: a corrected module

This module supersedes `Sl2F23Galois.Psl23KernelCertificate` in the sense that its claim is the
one to cite.  Review R88 objected to the predecessor because its docstrings claimed delivered
results the module did not contain; this module states exactly what is kernel-checked and
nothing more.  The mathematics of the predecessor is correct and is not re-derived here
(everything it makes beyond `f23`/`f23Q` is `private`, so it cannot be imported anyway); all
data below is re-emitted from `f₂₃` itself by
`compute/psl23-verdict-repair/02-f23-integer-lifts.gp`, which asserts every identity before
printing it, and the identities were re-verified independently in exact integer arithmetic.

## What this module proves (no `sorry`, only `propext`, `Classical.choice`, `Quot.sound`)

* `f₂₃ ∈ ℤ[X]` is monic of degree `24`, as is its rational image `f₂₃^ℚ`.
* `f₂₃^ℚ` has `24` roots in its splitting field **given that it is irreducible**.
* the abstract two-prime subset-sum irreducibility criterion (a reusable scaffold, generic in
  the field and the polynomial; it is **not** applied to `f₂₃` here), and the finite-set
  bookkeeping of the `{0,1,23,24} ∩ {0,12,24} = {0,24}` intersection.
* the **reduction** identities `f₂₃ mod 17 = f23p17` and `f₂₃ mod 73 = f23p73`.
* at both primes, and this is what review R88 called missing, over `ℤ`:
  - the product identities `f23p17 = X * h17Z + 17 * w17Z` and
    `f23p73 = h73aZ * h73bZ + 73 * w73Z` (correction form, L146), which reduce mod `p` to the
    factorizations the certificate consumes;
  - the factor degrees `natDegree h17Z = 23` and `natDegree h73aZ = natDegree h73bZ = 12`,
    i.e. the degree multisets `{1, 23}` and `{12, 12}` of the subset-sum argument;
  - the scaled Bézout identities `u17Z * f23p17 + v17Z * f23p17' = den17Z` and
    `u73Z * f23p73 + v73Z * f23p73' = den73Z`, i.e. coprimality with the derivative, hence
    `Separable` at both primes.  The predecessor transcribed seven unscaled Bézout pairs and
    used none of them; these two are consumed by proofs.

## What this module does NOT prove, and does not claim

* **`Irreducible f₂₃^ℚ`.**  This is the central non-delivery, and the predecessor's docstring
  claimed it.  A mod-`p` irreducibility certificate is impossible here (the discriminant is a
  square, so the Frobenius set lies in `A₂₄`; L80).  The recorded replacement is the
  subset-sum argument: mod `17` the degrees are `{1, 23}` and mod `73` they are `{12, 12}`,
  whose subset sums intersect in `{0, 24}`.  The scaffold is
  `irreducible_of_two_subset_sum_sets` and the bookkeeping is `subset_sum_intersection`, but the
  missing step is real: every *monic divisor* of `f₂₃` must have degree in both subset-sum
  sets, which requires the irreducibility of the individual factors mod `17` and `73` and the
  transport of those degree bounds to divisors over `ℚ`.  Neither is done here.  `f₂₃`'s
  irreducibility is therefore a recorded computation
  (`compute/psl23-kernel-certificate/01-modp-certificate-data.gp`), not a kernel result, and
  the writeup states it as a conjecture with a certificate for that reason.
* **the irreducibility of the individual factors.**  The Rabin data (the remainder chain
  `X^(q^k) mod g` and the coprimality Bézout pair) is recorded in
  `compute/psl23-kernel-certificate/04-rabin-chain.gp` (exit `0`) and was re-verified for this
  repair: `r_0 = X`, `r_{k+1} = r_k^q mod g`, `r_d = X` and `X^(q^d) ≡ X` all hold at
  `(17,23)`, `(73,12)` and `(41,11)`.  What is not done is the Lean transcription plus a Rabin
  template lemma: the promoted template `Sl2F23Galois.irreducible_deg13_mod23` of
  `GaloisCertVerifierPSL13` is `private`, so it cannot be instantiated downstream.  A public
  general Rabin lemma has to be promoted first.
* **the mod-`p` obligations at the other five primes** (`11, 29, 41, 59, 131`) that realise the
  remaining Frobenius cycle types.  No proof consumes them, here or in the predecessor.
* **`IsSquare (discr f₂₃)`**, the source of `G ≤ A₂₄`.  Measured and recorded in
  `compute/psl23-verdict-repair/01-f23-discriminant-chain.jl`: `23` Euclidean steps, `322`
  rational coefficients, `88811` coefficient digits (`90629` printed characters) with a single
  `1341`-digit coefficient, and the exponent identity verified against PARI's `poldisc`, a
  `1729`-digit perfect square.  The size, not the technique, is the obstruction.
* **`23 ∣ |G| ⇒ primitivity`** (needs the imprimitive-wreath bound, not in Mathlib) and the
  **upper-bound separating invariant** (the degree-`10626` four-sum resolvent); see
  `writeups/psl23-separator-scoping/01-separator-decision-table` for the corrected route.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000


namespace Sl2F23Galois

open Polynomial

noncomputable section

/-! ## Section 1: the polynomial `f₂₃` and its shape -/

/-- The flagship degree-`24` polynomial `f₂₃` over `ℤ`, the defining polynomial of the LMFDB
field `24.24.112…056.1` (transcribed from
`compute/psl23-unconditional-cert/05-psl23-local-crosscheck.gp`). -/
def f23 : ℤ[X] :=
  X^24 - 3*X^23 - 31736918*X^22 - 93193240*X^21 + 397334588156280*X^20
  + 15575077276599214*X^19 - 2565536329766517720794*X^18 - 251942006168606045041056*X^17
  + 9374462732627321011564454618*X^16 + 1581961293959318386547524941312*X^15
  - 19887739265602643898735549371605760*X^14 - 4777139427694499928985662670279284712*X^13
  + 23983599687677260618277819709400953465084*X^12
  + 7130079085153405316850773471693745326879740*X^11
  - 15363765038032982180292909169739661946854828740*X^10
  - 4792874537779029906965398727081898649453829343364*X^9
  + 4770276793686236930134991338547402792833215311116220*X^8
  + 1126989691927223119068999150551751904735368204640521880*X^7
  - 778443170015202904490542420810692251677970498768803908952*X^6
  - 80645596480030396143868404523621785015141210431088050067848*X^5
  + 61147748026948165027990234826662216065665438288953733873093000*X^4
  - 1583762691583196572616100936718848899247377998673590848492387840*X^3
  - 1376061532465821834582120829507451852743664659993622369884616469216*X^2
  + 119637890944300107302785419223439270020163993364235792284838875354040*X
  - 1004854847578073077040514069862155780231571628782661459360175650444200

/-- Its image in `ℚ[X]`, the polynomial the Galois theory applies to. -/
def f23Q : ℚ[X] := f23.map (Int.castRingHom ℚ)

theorem f23_monic : f23.Monic := by
  unfold f23
  monicity!

theorem f23_natDegree : f23.natDegree = 24 := by
  unfold f23
  compute_degree!

theorem f23Q_monic : f23Q.Monic := f23_monic.map _

theorem f23Q_natDegree : f23Q.natDegree = 24 := by
  rw [f23Q, f23_monic.natDegree_map]
  exact f23_natDegree

/-- `f₂₃` has `24` roots in its splitting field **given** that it is irreducible
(this module does not prove that). -/
theorem f23Q_card_roots (hirr : Irreducible f23Q) :
    Fintype.card (f23Q.rootSet f23Q.SplittingField) = 24 := by
  rw [Polynomial.card_rootSet_eq_natDegree hirr.separable (SplittingField.splits f23Q),
    f23Q_natDegree]

/-! ## Section 2: the abstract two-prime subset-sum criterion -/

section SubsetSum

/-- The monic normalization `C c⁻¹ * g` of a nonzero polynomial with leading coefficient `c`:
same degree, monic, and associated to `g`.  A factor of a monic polynomial need not be monic,
which is why this step is essential and not cosmetic. -/
private def monicNorm {K : Type*} [Field K] (g : K[X]) : K[X] := C g.leadingCoeff⁻¹ * g

private lemma monicNorm_natDegree {K : Type*} [Field K] {g : K[X]} (hg0 : g ≠ 0) :
    (monicNorm g).natDegree = g.natDegree := by
  have hc0 : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)
  rw [monicNorm]
  exact Polynomial.natDegree_C_mul hc0

private lemma monicNorm_monic {K : Type*} [Field K] {g : K[X]} (hg0 : g ≠ 0) :
    (monicNorm g).Monic := by
  have hc0 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  rw [monicNorm, Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul
    (inv_ne_zero hc0), Polynomial.coeff_C_mul]
  exact inv_mul_cancel₀ hc0

private lemma monicNorm_dvd {K : Type*} [Field K] {f g : K[X]} (hf : f.Monic) (hgf : g ∣ f) :
    monicNorm g ∣ f := by
  obtain ⟨h, hgh⟩ := hgf
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [monicNorm, hgh]
  have hc0 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  refine ⟨Polynomial.C g.leadingCoeff * h, ?_⟩
  have key : monicNorm g * (Polynomial.C g.leadingCoeff * h)
      = Polynomial.C (g.leadingCoeff⁻¹ * g.leadingCoeff) * (g * h) := by
    rw [monicNorm, Polynomial.C_mul]
    ring
  rw [key, show g.leadingCoeff⁻¹ * g.leadingCoeff = 1 from inv_mul_cancel₀ hc0, Polynomial.C_1,
    one_mul, hgh]

/-- **Two-prime subset-sum irreducibility criterion.**

Let `f` be monic of degree `n ≠ 0`, and let `S`, `T` be sets of naturals with
`S ∩ T ⊆ {0, n}`.  If every *monic* divisor of `f` has degree in `S` and in `T`, then `f` is
irreducible.  Applied with `S`, `T` the subset-sum sets of the factorization degree multisets
of `f mod p` and `f mod q`, this is the classical degree-pattern certificate. -/
theorem irreducible_of_two_subset_sum_sets {K : Type*} [Field K] {f : K[X]} (hmon : f.Monic)
    {n : ℕ} (hdeg : f.natDegree = n) (hn0 : n ≠ 0)
    {S T : Set ℕ}
    (hinter : ∀ m, m ∈ S → m ∈ T → m = 0 ∨ m = n)
    (hS : ∀ g, g.Monic → g ∣ f → g.natDegree ∈ S)
    (hT : ∀ g, g.Monic → g ∣ f → g.natDegree ∈ T) :
    Irreducible f := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : f.degree = 0 := degree_eq_zero_of_isUnit h
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at h1
    exact hn0 (WithBot.coe_eq_zero.mp h1)
  · intro g h hgh
    have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hmon.ne_zero hgh
    have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hmon.ne_zero hgh
    have hsum : g.natDegree + h.natDegree = n := by
      rw [← hdeg, hgh, Polynomial.natDegree_mul hg0 hh0]
    have hdvd : monicNorm g ∣ f := monicNorm_dvd hmon ⟨h, hgh⟩
    have hmemS : (monicNorm g).natDegree ∈ S := hS _ (monicNorm_monic hg0) hdvd
    have hmemT : (monicNorm g).natDegree ∈ T := hT _ (monicNorm_monic hg0) hdvd
    have hgn : g.natDegree = (monicNorm g).natDegree := (monicNorm_natDegree hg0).symm
    rcases hinter _ hmemS hmemT with hgd | hgd
    · left
      have : g.natDegree = 0 := by rw [hgn]; exact hgd
      rw [Polynomial.natDegree_eq_zero] at this
      obtain ⟨d, rfl⟩ := this
      have hd : d ≠ 0 := by rintro rfl; exact hg0 (by simp)
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd)
    · right
      have : g.natDegree = n := by rw [hgn]; exact hgd
      have h0 : h.natDegree = 0 := by omega
      rw [Polynomial.natDegree_eq_zero] at h0
      obtain ⟨d, rfl⟩ := h0
      have hd : d ≠ 0 := by rintro rfl; exact hh0 (by simp)
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd)

end SubsetSum

/-- The bookkeeping half of the subset-sum certificate at `17` and `73`: a natural in both
subset-sum sets `{0,1,23,24}` and `{0,12,24}` is `0` or `24`. -/
theorem subset_sum_intersection :
    ∀ m : ℕ, m ≤ 24 → (m ∈ ({0, 1, 23, 24} : Finset ℕ) ∧ m ∈ ({0, 12, 24} : Finset ℕ)) →
      m = 0 ∨ m = 24 := by
  intro m _ hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

/-! ## Section 3: the two subset-sum primes

The data are re-emitted from `f₂₃` by `compute/psl23-verdict-repair/02-f23-integer-lifts.gp`,
which asserts every identity below before printing.  The reductions `f23p17` and `f23p73` are
`f₂₃` with each coefficient reduced into `[0, p)`, i.e. the canonical `ℤ`-lift of the
reduction; a `lift` of a `t_POLMOD` factor is *not* a `ℤ`-lift of a factorization of the
unreduced `f₂₃` (the quotient is not integral), which is why the correction form is used. -/

/-- The coefficientwise reduction of `f₂₃` into `[0, 17)`: the canonical `ℤ`-lift of
`f₂₃ mod 17`. -/
def f23p17 : (ZMod 17)[X] :=
  X^24 + 14*X^23 + 8*X^22 + 12*X^21 + 6*X^20 + X^18 + 2*X^17 + 16*X^16 + 11*X^15 + 7*X^14
  + 4*X^13 + 14*X^12 + 13*X^11 + 7*X^9 + 6*X^8 + 6*X^6 + 13*X^5 + X^4 + 14*X^3 + 8*X^2 + 10*X

/-- The coefficientwise reduction of `f₂₃` into `[0, 73)`. -/
def f23p73 : (ZMod 73)[X] :=
  X^24 + 70*X^23 + 51*X^22 + 20*X^21 + 48*X^20 + 38*X^19 + 49*X^18 + 50*X^17 + 71*X^16
  + 45*X^15 + 41*X^14 + 58*X^13 + 14*X^12 + 47*X^11 + 63*X^10 + 25*X^9 + 48*X^8 + 27*X^7
  + 11*X^6 + 8*X^5 + 41*X^4 + 47*X^3 + 44*X^2 + 45*X + 31

open scoped Polynomial in
/-- The reduction of `f₂₃` mod `17`. -/
theorem f23_mod17 : f23.map (Int.castRingHom (ZMod 17)) = f23p17 := by
  unfold f23 f23p17
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat]
  reduce_mod_char

open scoped Polynomial in
/-- The reduction of `f₂₃` mod `73`. -/
theorem f23_mod73 : f23.map (Int.castRingHom (ZMod 73)) = f23p73 := by
  unfold f23 f23p73
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat]
  reduce_mod_char

/-! ### The integer-lift data

Each object is the coefficientwise lift to `ℤ` of the corresponding object mod `p`, and the
identities are `ℤ`-polynomial identities. -/

/-- The degree-`23` monic factor of `f₂₃ mod 17`, lifted to `ℤ` coefficientwise
(the mod-`17` linear factor is literally `X`). -/
def h17Z : ℤ[X] :=
  X^23 + 14*X^22 + 8*X^21 + 12*X^20 + 6*X^19 + X^17 + 2*X^16 + 16*X^15 + 11*X^14 + 7*X^13 + 4*X^12 + 14*X^11 + 13*X^10 + 7*X^8 + 6*X^7 + 6*X^5 + 13*X^4 + X^3 + 14*X^2 + 8*X + 10

/-- The first degree-`12` monic factor of `f₂₃ mod 73`, coefficientwise lift to `ℤ`. -/
def h73aZ : ℤ[X] :=
  X^12 + 4*X^11 + 17*X^10 + 9*X^9 + 54*X^8 + 24*X^7 + 57*X^6 + 59*X^5 + 72*X^4 + 53*X^3 + 42*X^2 + X + 6

/-- The second degree-`12` monic factor of `f₂₃ mod 73`. -/
def h73bZ : ℤ[X] :=
  X^12 + 66*X^11 + 62*X^10 + 28*X^9 + 59*X^8 + 71*X^7 + 18*X^6 + 33*X^5 + 46*X^4 + 35*X^3 + 63*X^2 + 33*X + 66

/-- The mod-`17` product correction: `f₂₃^{17} = X * h17Z + 17 * w17Z`, and here
`w17Z = 0` because the coefficientwise reduction of `f₂₃` to `[0,17)` is already the product. -/
def w17Z : ℤ[X] :=
  0

/-- The mod-`73` product correction: `f₂₃^{73} = h73aZ * h73bZ + 73 * w73Z`. -/
def w73Z : ℤ[X] :=
  -4*X^22 - 19*X^21 - 25*X^20 - 67*X^19 - 89*X^18 - 118*X^17 - 170*X^16 - 222*X^15 - 232*X^14 - 261*X^13 - 253*X^12 - 235*X^11 - 248*X^10 - 207*X^9 - 222*X^8 - 191*X^7 - 194*X^6 - 155*X^5 - 129*X^4 - 70*X^3 - 43*X^2 - 3*X - 5

/-- One Bézout cofactor at `17`: `u17Z * f₂₃^{17} + v17Z * (f₂₃^{17})' = den17Z`. -/
def u17Z : ℤ[X] :=
  -2854616658525922512306787022405438021515430376924367689499295049797279869098192*X^22 - 38230252719531792068773286873181552861654487816461274348965598830414926130466356*X^21 - 19833306003064731084023882409469239580547658441310598767567554221915789682286298*X^20 - 27332715028630497729852689805345032531054615990525538196187910971339883230674236*X^19 - 14619765624179766209507410837725805393372979852150935867751065347181067833395850*X^18 + 1623994271971224178600811151971475432405506729003340461268180703441797238057900*X^17 - 1978506927214201878152314950520525938919476652809540748509701571302684730535794*X^16 - 5012479504728689952427229748759752821094076627451678198713639119751674281448182*X^15 - 29369675397365075325257969780315168554678012588289250033017633226069685414411228*X^14 - 18794694466144334790460395897606122047595397945703943210610725245188587230687540*X^13 - 10119146433565133475730049786479663079957725277026623753434072127802021439193159*X^12 - 6071594073449496266022691124773888454284065764440218405133985519138371863541826*X^11 - 19744166049720157745276657197620005331823008855921833690549932851855271437614809*X^10 - 16058177122622923337280571490256236785710779506517578765056771794772355148683004*X^9 + 1067982526387023892216648928500153233364615315620639786581679926515906051703640*X^8 - 7728590625853068698802386466216580420643622408827439580412352188414149114866554*X^7 - 6063597261340566160954291285861993050523823804025522575411829313427175266895719*X^6 + 1103165031826780764313292237754584769818547186196317508040371214650149541715040*X^5 - 4505876068772487675278968127252605933978659644213192903503728679202993136472838*X^4 - 7975283573259098128849404195404351076266203609469122589175317806756900570446740*X^3 + 567757148987169525089709908912109960784901152113854686535502536304185049408593*X^2 - 5325722818592102016948883839302845094831950026343755899756715031357494117692816*X - 2588590990693128051508979443212471383331995081773602296494083272548250134163443

/-- The other Bézout cofactor at `17`. -/
def v17Z : ℤ[X] :=
  118942360771913438012782792600226584229809599038515320395803960408219994545758*X^23 + 1662310240430774175039676915399363543369659258458353701437785594838750252254457*X^22 + 904001017922964612178269023209147667764881676366449704852159986507445591483844*X^21 + 1311167322023712220685323186389226413786623041136817118860900956214947615644931*X^20 + 723318162824992146798931671088072589117592833599896980937354096256396835369688*X^19 - 77656226022658140387797225825908647652828074949396333969621237317734559245805*X^18 + 113075144208629301600730052105938868626913136751803186368177224113047409394808*X^17 + 282000211856177453268497987658229077114485741995589253960412652283908238099536*X^16 + 1849869554445029326775395513254026547035795358887530261921770030088850305350468*X^15 + 1257169868066165085038154281480756925987393974150233996425823886025139612886933*X^14 + 724009530269196634079422910804540391579491418534997269258338818100940949133051*X^13 + 468259498071326477543467849476139483745686401338284969219410902507592897962322*X^12 + 1648392655809698929540005627911780084334387587473814220363945274779485235370467*X^11 + 1473820262731033709315887301564261969859950560675574039288261170485978845234309*X^10 - 102015577819325203992307892563875213327520108248678736337064777081383068147740*X^9 + 839005709344590543205326388235820659749948297468941600184172203040033973235256*X^8 + 748287147500788953859170841094192475281426799535770014325778237058941349776063*X^7 - 114265312191702647407555687811514080831604830876528436031258911856677377382505*X^6 + 730736199149913384776234768473118954455827414708717732875506534555513895109698*X^5 + 1573580970630108184876996853837107652754687927766714671397335304124711995352599*X^4 - 24405009634934748504743037284417978624746218329825495033418440466810761865257*X^3 + 1652514888724279753890418394898923860311683805981442553254127436113772806378757*X^2 + 1025337198192328225312606867764721014693292491584888628877184758201790422960219*X + 977033620312999891372732859654843980399189118867946042260561571466537319502015

/-- One Bézout cofactor at `73`. -/
def u73Z : ℤ[X] :=
  3726904710312946457608112696348816211863045444320235693376684611450672273332497159988185850208112997499328*X^22 + 246736202560236325065292109747301040281112443173087776610940897450559742388719261560407831312989422287580072*X^21 - 43146721054287844050057759674209139504837666661830920151570153507909643764354876466590730720739695231394214*X^20 + 74146621561137518999317232525577839825638194468236870966090272690510781768656697933917161391189672453460482*X^19 + 51878760814958098111414422397041185238223081363852921150083852576811402037027874994302411059268341162917858*X^18 + 121067438184268470456680582130392943390213735898560295969169472309074132898030083159587639451676324627413558*X^17 + 57007532896668430500306919774763888220608386285421731494165750782321777010673408323481680756858794038594126*X^16 - 35932611658912181399329579224316762029197467842085669281070693442114187396493167452819054101431188016289886*X^15 + 256367375858800850761292026409792004384273409160881213571788211540060416428331829684358518243672150415727128*X^14 - 126525306667924168977087593142186283764814481723899337116285875928982561751360348169460737694366558610925258*X^13 + 196113656022048040211123603088806847936194472259801215576377766876614122796247821150793733192300780938074861*X^12 - 7101666004173701030328814802953788161128375795664800426967619760899905021921592552476657376120042565810622*X^11 - 84857620958325103026379009961939910300167966428749531215641819241170093096515326330661390135752401269446991*X^10 + 177789295266575794282292033678176438966915828849999290625204424083950094450979185998598400208192125058593256*X^9 - 13435349745377448105423365017688850573401213525117718418302066148804083231593954322197428440882791916408547*X^8 + 69485018782203452421648945903680137279798589425450184938252914816198489594850560653246169262295043519033396*X^7 - 71017560831125666382649501444401627472831941112411638793237164583541047664051867958992037680520815684083340*X^6 + 44236132248837999805615364431056255454801575766677223898965202596576696061361050910762173772910239258525458*X^5 + 25273281977414431505466112749243293910480522901218108632066777405104373957118306144191208037710401781039048*X^4 - 13127170504962899395336298707517051018293019392755722253264824064567305918147366513997171893406101143181136*X^3 + 61332702311050025589405035092704496028851824765635731913942052218146208407787896493559547147606052495236158*X^2 - 106105422559293308696999761031959420593528478817915356871655068863616505232112046239541225867623040420197426*X + 89633229198225548847327453055148954825145865006791446146150857921651689100041034374709858327542060486012686

/-- The other Bézout cofactor at `73`. -/
def v73Z : ℤ[X] :=
  -155287696263039435733671362347867342160960226846676487224028525477111344722187381666174410425338041562472*X^23 - 10733597554110378565277046046318823093015819127181463779859287259748230688303015761543335001781795216539713*X^22 + 1536052455692689880450822207373292945084062340395093385929537940196405315008284599702587575699414728764790*X^21 - 3195322419258722385590417670226887523957710454868651962168449455112791069132643700953333225178137740414642*X^20 - 3211232198642935921928032519719802722878708398830196299708076457770448869600649230986442558160911603978502*X^19 - 5400797673602749930413865910307098396060495825554127164768969462019273852867852579605785580622443553476993*X^18 - 3987326412349843546069374902059671815701209537002794677877562471269417757218756797461389080637901163024534*X^17 + 959350853297226310383464785964036120839298708046264632937277463316841743584805729139569346944747966933427*X^16 - 13844504632696242498608041402514577337478731775450662483875086718901342056948762514779088751036669174739248*X^15 + 5449633470379163494576166245353060224024026547554443855355304829681076364897541795116561108585711552404012*X^14 - 10527531059441030892737635927364467146494749982948734034304406841783671301996969922998403061482768038111837*X^13 - 1943843813747388239451089451585032340493377443394662982470063064893026761302606660980968293392242145137687*X^12 + 4601326229852746846307269248629624214117844656475663679699256239869666599062560551821507313178887777377069*X^11 - 12068386037442118120565849481287504254059269475661696400788397290442653654857537020414277714247647457893463*X^10 - 650834326727813029068342014518043529464689209601556610485756936935765959773115918637275432774641174561065*X^9 - 4865863087066441566869161189833073222826463702830395683774995133283595803825825793570233322425458793376121*X^8 + 961115266373701365111751840674268041386125711684791015538803386338910555710599047015261569728541613388242*X^7 - 2640119105174370115227406978989393789744847829612645307182046070116454679384575523330761251111769976196256*X^6 - 3410262711854250804120958536949938978381587285096577549750181840990923143236390749689060908726113954268856*X^5 + 4107214518314476062264743041644928764289487622058900062951277579817262665985691677836281580112000732090741*X^4 - 11988128306754322313099279817587377441987259781483704470043334735488486229691162831081288652085458265941276*X^3 + 5550922188937438700038332638011527037246944713854013408519676307291077712508167430519122059587364007988611*X^2 - 8036895380553605886400888747802336537212408620360353905497496991191766107201070518284583389718961193303008*X - 4347351391558464359485259111816543006336621523113898725091978489756646278208237955833629208019604717566083


def den17Z : ℕ := 9770336203129998913727328596548439803991891188679460422605615714665373195020150

def den73Z : ℕ := 2582999292524861118090314384677873164294373846670409387901537563532153279581901357603492293792921662775919531


/-- The coefficientwise reduction of `f₂₃` into `[0, 17)`, i.e. the canonical `ℤ`-polynomial
whose reduction mod `17` is `f₂₃ mod 17`; the product and Bézout identities below are stated
for this polynomial. -/
def fr17Z : ℤ[X] :=
  X^24 + 14*X^23 + 8*X^22 + 12*X^21 + 6*X^20 + X^18 + 2*X^17 + 16*X^16 + 11*X^15 + 7*X^14 + 4*X^13 + 14*X^12 + 13*X^11 + 7*X^9 + 6*X^8 + 6*X^6 + 13*X^5 + X^4 + 14*X^3 + 8*X^2 + 10*X

/-- The same at `73`. -/
def fr73Z : ℤ[X] :=
  X^24 + 70*X^23 + 51*X^22 + 20*X^21 + 48*X^20 + 38*X^19 + 49*X^18 + 50*X^17 + 71*X^16 + 45*X^15 + 41*X^14 + 58*X^13 + 14*X^12 + 47*X^11 + 63*X^10 + 25*X^9 + 48*X^8 + 27*X^7 + 11*X^6 + 8*X^5 + 41*X^4 + 47*X^3 + 44*X^2 + 45*X + 31

open scoped Polynomial in
/-- `fr17Z` really is the coefficientwise reduction of `f₂₃` mod `17`. -/
theorem fr17Z_map : fr17Z.map (Int.castRingHom (ZMod 17)) = f23p17 := by
  unfold fr17Z f23p17
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat]

open scoped Polynomial in
/-- `fr73Z` really is the coefficientwise reduction of `f₂₃` mod `73`. -/
theorem fr73Z_map : fr73Z.map (Int.castRingHom (ZMod 73)) = f23p73 := by
  unfold fr73Z f23p73
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat]

/-! ### The product identities and the degree multisets -/

/-- The mod-`17` product identity: `f₂₃ mod 17` factors as `X` times the degree-`23` factor. -/
theorem f23p17_int_fac : fr17Z = X * h17Z + 17 * w17Z := by
  unfold fr17Z h17Z w17Z
  norm_num
  ring

/-- The correction `w17Z` vanishes: the coefficientwise reduction of `f₂₃` to `[0,17)` is
already the product, so the product identity is an identity with no correction term. -/
theorem w17Z_eq_zero : w17Z = 0 := by
  unfold w17Z
  rfl

/-- The mod-`73` product identity: `f₂₃ mod 73` factors as the two degree-`12` factors. -/
theorem f23p73_int_fac : fr73Z = h73aZ * h73bZ + 73 * w73Z := by
  unfold fr73Z h73aZ h73bZ w73Z
  norm_num
  ring

/-- The mod-`17` degree multiset is `{1, 23}`. -/
theorem h17Z_natDegree : h17Z.natDegree = 23 := by
  unfold h17Z
  compute_degree!

/-- The mod-`73` degree multiset is `{12, 12}`. -/
theorem h73Z_natDegree : h73aZ.natDegree = 12 ∧ h73bZ.natDegree = 12 := by
  constructor
  · unfold h73aZ; compute_degree!
  · unfold h73bZ; compute_degree!

/-! ### The separability Bézout identities -/

/-- The mod-`17` Bézout identity over `ℤ`, scaled by `den17Z`: coprimality of `f₂₃` with its
derivative, hence separability at `17`. -/
theorem f23p17_int_bezout :
    u17Z * fr17Z + v17Z * fr17Z.derivative = (den17Z : ℤ[X]) := by
  unfold u17Z v17Z fr17Z den17Z
  norm_num
  ring

/-- The mod-`73` Bézout identity over `ℤ`, scaled by `den73Z`. -/
theorem f23p73_int_bezout :
    u73Z * fr73Z + v73Z * fr73Z.derivative = (den73Z : ℤ[X]) := by
  unfold u73Z v73Z fr73Z den73Z
  norm_num
  ring

end

end Sl2F23Galois
