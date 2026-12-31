import Bjerknes
import Lean.Util.CollectAxioms

/-!
# Axiom audit

Every declaration in the library may use only Lean's three standard axioms. Anything else,
including `sorry`, fails the build.
-/

open Lean Elab Command

run_cmd
  let env ← getEnv
  let mut checked := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Bjerknes).isPrefixOf name then
      for constant in data.constNames do
        let extra := (← collectAxioms constant).filter fun a =>
          a ∉ [``propext, ``Classical.choice, ``Quot.sound]
        unless extra.isEmpty do
          logError m!"{constant} uses {extra.toList}"
        checked := checked + 1
  -- The audit must not pass because it looked at nothing.
  unless env.contains ``Bjerknes.Numeric.logBounds_spec && checked > 0 do
    logError "no declarations were audited"
