module

import Bjerknes

/-!
# Axiom audit

Each main theorem may use only Lean's three standard axioms. If one uses anything else,
including `sorry`, the message changes and the build fails.
-/

open Bjerknes

/-- info: 'Bjerknes.Numeric.logBounds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Numeric.logBounds_spec
