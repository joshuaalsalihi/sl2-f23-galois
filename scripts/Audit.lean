/-
Axiom audit for the verified library `Sl2F23Galois` **and** the assembly library `Targets`.

Checks every declaration defined in a module under `Sl2F23Galois`, and every declaration in
`Targets`, and fails unless its axioms are among `propext`, `Classical.choice`, `Quot.sound`
(so no `sorry`, which appears as `sorryAx`, and no `native_decide`, which appears as
`Lean.ofReduceBool`).

`Targets` is audited separately and reported separately: until 2026-12-09 this file filtered on
the `Sl2F23Galois` module prefix, so `Targets.lean` — the 11 leaf statements the whole proof is
assembled from — was not covered, and a fresh `sorry` there would not have failed the audit.

Run with `lake env lean scripts/Audit.lean` after `lake build`.
-/
import Targets
import Sl2F23Galois
import Sl2F23Galois.Basic
import Sl2F23Galois.QuotientClosure
import Sl2F23Galois.SeparableReduction
import Sl2F23Galois.FrobeniusBridge
import Sl2F23Galois.GaloisCertVerifier
import Sl2F23Galois.CentralLifting
import Sl2F23Galois.LocalLiftingTame
import Sl2F23Galois.Psl23Poly
import Sl2F23Galois.Rabin
import Sl2F23Galois.Psl23Irreducible
import Sl2F23Galois.Psl23Discr
import Sl2F23Galois.Psl23Frobenius
import Sl2F23Galois.BurnsidePrimeDegree
import Sl2F23Galois.Psl23Identification
import Sl2F23Galois.Psl23Factor11Data
import Sl2F23Galois.Psl23Factor11Cert
import Sl2F23Galois.Psl23Factor11
import Sl2F23Galois.Psl23GaloisGroup
import Sl2F23Galois.Psl23TotallyReal
import Sl2F23Galois.Sl2SnapEndgame
import Sl2F23Galois.TauCetiInputs
import Sl2F23Galois.EmbeddingReduction
import Sl2F23Galois.LocalBrauerBridge
import Sl2F23Galois.LocalBrauerUnramified
import Sl2F23Galois.Psl23Unramified
import Sl2F23Galois.Psl23Local23_47
import Sl2F23Galois.Psl23Local61_113
import Sl2F23Galois.Psl23Local7
import Sl2F23Galois.LocalOddReduction
import Sl2F23Galois.Psl23Local13
import Sl2F23Galois.Fidelity.HilbertSymbol
import Sl2F23Galois.Fidelity.EmbeddingObstruction
import Sl2F23Galois.Fidelity.PlacesOfRat

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`Sl2F23Galois).isPrefixOf mod then
        count := count + 1
        let axs ← liftCoreM <| Lean.collectAxioms name
        for a in axs do
          unless allowed.contains a do
            bad := bad.push (name, a)
  if count == 0 then
    throwError "axiom audit found no declarations: check the imports"
  unless bad.isEmpty do
    throwError m!"axiom audit FAILED: {bad.toList}"
  logInfo m!"axiom audit passed: {count} declarations, axioms ⊆ [propext, Classical.choice, Quot.sound]"

/-
The same audit, restricted to the assembly library `Targets`.

Kept separate from the library audit so that the two declaration counts are reported (and can
regress) independently: a new `sorry` or `native_decide` in `Targets.lean` fails here even when
every `Sl2F23Galois.*` module is clean.
-/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `Targets then
        count := count + 1
        let axs ← liftCoreM <| Lean.collectAxioms name
        for a in axs do
          unless allowed.contains a do
            bad := bad.push (name, a)
  if count == 0 then
    throwError "Targets audit found no declarations: check the imports"
  unless bad.isEmpty do
    throwError m!"Targets audit FAILED: {bad.toList}"
  logInfo m!"Targets audit passed: {count} declarations, axioms ⊆ [propext, Classical.choice, Quot.sound]"
