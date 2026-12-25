module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent mathematical specification for `should_emit_ht_log` (Wave 4 full 5-level gate):
    1. Default mode (`ht = false`): always `false` (0 extra logs).
    2. Invalid severity (`ev > 4 ∨ maxLv > 4`): Fail-Closed `false`.
    3. Level order (`ev > maxLv`): filtered `false`.
    4. State transitions (`isTrans = true`): NEVER dropped when valid and `ev ≤ maxLv`.
    5. Storm events (`isTrans = false`): rate-limited by `minInt > 0 ∧ elapsed ≥ minInt`. -/
def validEmitLog (ht : Bool) (ev maxLv : Nat) (isTrans : Bool) (elapsed minInt : Nat) (emit : Bool) : Prop :=
  emit = true ↔
    (ht = true ∧ ev ≤ 4 ∧ maxLv ≤ 4 ∧ ev ≤ maxLv ∧
      (isTrans = true ∨ (0 < minInt ∧ minInt ≤ elapsed)))

def emitLogPost (ht : Bool) (ev maxLv : Nat) (isTrans : Bool) (elapsed minInt : Nat) (outcome : TerminalOut) : Prop :=
  ∃ emit : Bool,
    outcome = .returned ⟨.bool emit, ⟨[]⟩⟩ ∧
    validEmitLog ht ev maxLv isTrans elapsed minInt emit

noncomputable def observabilityContract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  ∀ (ht : Bool) (ev maxLv : Nat) (isTrans : Bool) (elapsed minInt : Nat),
    ev < 2 ^ 8 → maxLv < 2 ^ 8 → elapsed < 2 ^ 64 → minInt < 2 ^ 64 →
    let call : Query := {
      args := [
        .bool ht,
        .scalar ⟨.i8, false, BitVec.ofNat 128 ev⟩,
        .scalar ⟨.i8, false, BitVec.ofNat 128 maxLv⟩,
        .bool isTrans,
        .scalar ⟨.i64, false, BitVec.ofNat 128 elapsed⟩,
        .scalar ⟨.i64, false, BitVec.ofNat 128 minInt⟩
      ]
    }
    SatisfiesPost entry call (emitLogPost ht ev maxLv isTrans elapsed minInt) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ emitLogPost ht ev maxLv isTrans elapsed minInt out)

noncomputable def specs : Specs := ⟨fun _ _ => True, observabilityContract⟩

/-- Explicit non-vacuity witnesses across all 5 severity levels (ERROR..TRACE). -/
theorem non_vacuity_witness :
    validEmitLog false 0 4 true 60000 30000 false ∧
    validEmitLog true 0 0 true 0 30000 true ∧
    validEmitLog true 1 1 false 30000 30000 true ∧
    validEmitLog true 2 1 true 60000 30000 false ∧
    validEmitLog true 4 4 false 5000 10000 false := by
  unfold validEmitLog
  decide

end Spec

end
