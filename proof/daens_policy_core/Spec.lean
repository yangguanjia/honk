module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent fail-closed safety predicate for persistent `dae0` reuse:
    `REUSE (0)` is permitted ONLY when ALL 6 precondition guards hold simultaneously;
    otherwise the action MUST be `RECREATE (1)`. -/
def validDae0Action (p e v m pr mac : Bool) (action : Nat) : Prop :=
  (action = 0 ↔ (p = true ∧ e = true ∧ v = true ∧ m = true ∧ pr = true ∧ mac = true)) ∧
  (action = 0 ∨ action = 1)

/-- Postcondition on `TerminalOut` for the 6 boolean probes. -/
def dae0Post (p e v m pr mac : Bool) (outcome : TerminalOut) : Prop :=
  ∃ a : Nat,
    outcome = .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 a⟩, ⟨[]⟩⟩ ∧
    validDae0Action p e v m pr mac a

/-- Exhaustive total correctness, termination, and fail-closed reuse soundness
    across all `2^6 = 64` boolean probe states. -/
noncomputable def dae0Contract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  ∀ p e v m pr mac : Bool,
    let call : Query := { args := [.bool p, .bool e, .bool v, .bool m, .bool pr, .bool mac] }
    SatisfiesPost entry call (dae0Post p e v m pr mac) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ dae0Post p e v m pr mac out)

/-- Non-vacuous total precondition (`True`: safe for every 6-tuple of `bool` arguments). -/
noncomputable def specs : Specs := ⟨fun _ _ => True, dae0Contract⟩

/-- Explicit non-vacuity witness: all-true yields `REUSE (0)`, any single false yields `RECREATE (1)`. -/
theorem non_vacuity_witness :
    validDae0Action true true true true true true 0 ∧
    validDae0Action false true true true true true 1 ∧
    validDae0Action true true true true true false 1 := by
  refine ⟨⟨⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩, Or.inl rfl⟩,
          ⟨⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩, Or.inr rfl⟩,
          ⟨⟨fun h => absurd h (by decide), fun h => absurd h.2.2.2.2.2 (by decide)⟩, Or.inr rfl⟩⟩

end Spec

end
