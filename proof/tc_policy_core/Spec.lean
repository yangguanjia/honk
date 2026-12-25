module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent mathematical domain bounds for `backoff_delay_ms(r : u8) -> u64`:
    - Fast-backoff regime (`r < 5`): delay lies strictly in `[10, 1000]` ms.
    - Saturated regime (`r >= 5`): delay equals `60_000` ms (steady reconcile fallback). -/
def validDelayFor (r : Nat) (d : Nat) : Prop :=
  (r < 5 → 10 ≤ d ∧ d ≤ 1000) ∧
  (5 ≤ r → d = 60000)

/-- Exact postcondition on `TerminalOut` for input `r : u8`. -/
def delayPost (r : Nat) (outcome : TerminalOut) : Prop :=
  ∃ d : Nat,
    d < 2 ^ 64 ∧
    outcome = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 d⟩, ⟨[]⟩⟩ ∧
    validDelayFor r d

/-- Total correctness + boundedness + saturation + monotonicity across all 256 `u8` inputs. -/
noncomputable def backoffContract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  (∀ r : Nat, r < 256 →
    let call : Query := { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 r⟩] }
    SatisfiesPost entry call (delayPost r) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ delayPost r out)) ∧
  (∀ r₁ r₂ d₁ d₂ : Nat, r₁ < 256 → r₂ < 256 → d₁ < 2 ^ 64 → d₂ < 2 ^ 64 → r₁ ≤ r₂ →
    Behavior entry { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 r₁⟩] }
      (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 d₁⟩, ⟨[]⟩⟩) →
    Behavior entry { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 r₂⟩] }
      (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 d₂⟩, ⟨[]⟩⟩) →
    d₁ ≤ d₂)

/-- Non-vacuous total precondition (`True`: valid for every `u8` caller argument). -/
noncomputable def specs : Specs := ⟨fun _ _ => True, backoffContract⟩

/-- Non-vacuity witness: concrete inputs `0`, `4`, `5`, `255` satisfy `validDelayFor`. -/
theorem non_vacuity_witness :
    validDelayFor 0 10 ∧ validDelayFor 4 1000 ∧ validDelayFor 5 60000 ∧ validDelayFor 255 60000 := by
  refine ⟨⟨fun _ => ⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩,
          ⟨fun _ => ⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩,
          ⟨fun h => absurd h (by decide), fun _ => rfl⟩,
          ⟨fun h => absurd h (by decide), fun _ => rfl⟩⟩

end Spec

end
