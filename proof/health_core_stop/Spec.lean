module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent mathematical specification for `should_stop_probing(ht : bool, f : u32) -> bool`:
    - High-tolerance (`ht = true`): NEVER permanently stops probing (`stop = false` for all `f`).
    - Default (`ht = false`, upstream `beta.8`): stops iff `f ≥ 10`. -/
def validStopFor (ht : Bool) (f : Nat) (stop : Bool) : Prop :=
  (ht = true → stop = false) ∧
  (ht = false → (stop = true ↔ 10 ≤ f))

/-- Exact postcondition on `TerminalOut` for `(ht, f)`. -/
def stopPost (ht : Bool) (f : Nat) (outcome : TerminalOut) : Prop :=
  ∃ stop : Bool,
    outcome = .returned ⟨.bool stop, ⟨[]⟩⟩ ∧
    validStopFor ht f stop

/-- Total correctness, termination, perpetual high-tolerance liveness, and upstream parity
    across all `Bool × u32` (`2 × 2^32`) inputs. -/
noncomputable def stopContract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  ∀ (ht : Bool) (f : Nat), f < 2 ^ 32 →
    let call : Query := { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] }
    SatisfiesPost entry call (stopPost ht f) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ stopPost ht f out)

/-- Non-vacuous total precondition (`True`: valid for every `(bool, u32)` caller argument). -/
noncomputable def specs : Specs := ⟨fun _ _ => True, stopContract⟩

/-- Explicit non-vacuity witness across both modes and threshold boundary. -/
theorem non_vacuity_witness :
    validStopFor true 0 false ∧
    validStopFor true 100 false ∧
    validStopFor false 9 false ∧
    validStopFor false 10 true := by
  refine ⟨⟨fun _ => rfl, fun h => absurd h (by decide)⟩,
          ⟨fun _ => rfl, fun h => absurd h (by decide)⟩,
          ⟨fun h => absurd h (by decide), fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩,
          ⟨fun h => absurd h (by decide), fun _ => ⟨fun _ => by decide, fun _ => rfl⟩⟩⟩

end Spec

end
