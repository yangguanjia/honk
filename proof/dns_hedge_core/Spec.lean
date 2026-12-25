module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent mathematical specification for `dns_hedge_delay_ms(ht : bool, attempt : u8) -> u64`:
    - Default mode (`ht = false`): always `0` (strictly single-shot `k = 1`).
    - High-tolerance (`ht = true`): staggered `250ms` on attempt 1, `500ms` on attempt 2,
      and `0` for `attempt = 0` or `attempt ≥ 3` (bounded `k ≤ 3`). -/
def validHedgeDelay (ht : Bool) (attempt : Nat) (delayMs : Nat) : Prop :=
  (ht = false → delayMs = 0) ∧
  (ht = true →
    (attempt = 1 → delayMs = 250) ∧
    (attempt = 2 → delayMs = 500) ∧
    (attempt ≠ 1 ∧ attempt ≠ 2 → delayMs = 0))

def hedgePost (ht : Bool) (attempt : Nat) (outcome : TerminalOut) : Prop :=
  ∃ delayMs : Nat,
    delayMs < 2 ^ 64 ∧
    outcome = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 delayMs⟩, ⟨[]⟩⟩ ∧
    validHedgeDelay ht attempt delayMs

noncomputable def hedgeContract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  ∀ (ht : Bool) (attempt : Nat), attempt < 2 ^ 8 →
    let call : Query := { args := [.bool ht, .scalar ⟨.i8, false, BitVec.ofNat 128 attempt⟩] }
    SatisfiesPost entry call (hedgePost ht attempt) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ hedgePost ht attempt out)

noncomputable def specs : Specs := ⟨fun _ _ => True, hedgeContract⟩

/-- Explicit non-vacuity witnesses matching the Wave 2 SOP. -/
theorem non_vacuity_witness :
    validHedgeDelay false 1 0 ∧
    validHedgeDelay true 1 250 ∧
    validHedgeDelay true 2 500 ∧
    validHedgeDelay true 3 0 := by
  unfold validHedgeDelay
  decide

end Spec

end
