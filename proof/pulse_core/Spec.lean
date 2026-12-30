module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent mathematical domain specification for `pulse_select(incumbent_is_standby, v_p, v_s) -> u8`:
    - Inputs are clamped into `[0, 1024]`: `vp := min v_p 1024`, `vs := min v_s 1024`.
    - Zero sudden-death: output is strictly in `{0 (Primary), 1 (Standby)}` — NEVER `Block`.
    - Failover (`incumbent = false`): switches to Standby (`1`) iff `vs > vp + 512`.
    - Return (`incumbent = true`): returns to Primary (`0`) iff `vp + 128 ≥ vs`.
    - 384-point anti-oscillation deadband: `(vs > vp + 512)` and `(vp + 128 ≥ vs)` are mutually exclusive. -/
def validPulseSelect (incStandby : Bool) (v_p v_s : Nat) (pick : Nat) : Prop :=
  let vp := min v_p 1024
  let vs := min v_s 1024
  (pick = 0 ∨ pick = 1) ∧
  match incStandby with
  | true => (pick = 0 ↔ vs ≤ vp + 128)
  | false => (pick = 1 ↔ vp + 512 < vs)

/-- Exact postcondition on `TerminalOut` for `(incStandby, v_p, v_s)`. -/
def selectPost (incStandby : Bool) (v_p v_s : Nat) (outcome : TerminalOut) : Prop :=
  ∃ pick : Nat,
    pick < 2 ^ 8 ∧
    outcome = .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 pick⟩, ⟨[]⟩⟩ ∧
    validPulseSelect incStandby v_p v_s pick

/-- Total correctness, termination, zero sudden-death, and 384-point anti-oscillation
    across ALL `Bool × u64 × u64` inputs. -/
noncomputable def pulseSelectContract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  (∀ (inc : Bool) (v_p v_s : Nat), v_p < 2 ^ 64 → v_s < 2 ^ 64 →
    let call : Query := {
      args := [
        .bool inc,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩
      ]
    }
    SatisfiesPost entry call (selectPost inc v_p v_s) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ selectPost inc v_p v_s out)) ∧
  (∀ (v_p v_s p_fail p_ret : Nat),
    v_p < 2 ^ 64 → v_s < 2 ^ 64 → p_fail < 2 ^ 8 → p_ret < 2 ^ 8 →
    Behavior entry {
      args := [
        .bool false,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩
      ]
    } (.returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 p_fail⟩, ⟨[]⟩⟩) →
    Behavior entry {
      args := [
        .bool true,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩
      ]
    } (.returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 p_ret⟩, ⟨[]⟩⟩) →
    ¬ (p_fail = 1 ∧ p_ret = 0))

/-- Non-vacuous total precondition (`True`: valid for every `Bool × u64 × u64` caller argument). -/
noncomputable def specs : Specs := ⟨fun _ _ => True, pulseSelectContract⟩

/-- Explicit non-vacuity witnesses covering healthy, 5s pulse hold, 6s failover,
    2-probe hold, 3-probe return, blackout tie-break, and `u64::MAX` clamping. -/
theorem non_vacuity_witness :
    validPulseSelect false 1024 1024 0 ∧
    validPulseSelect false 526 1024 0 ∧
    validPulseSelect false 461 1024 1 ∧
    validPulseSelect true 768 1024 1 ∧
    validPulseSelect true 896 1024 0 ∧
    validPulseSelect false 0 0 0 ∧
    validPulseSelect true 0 0 0 ∧
    validPulseSelect false (2 ^ 64 - 1) (2 ^ 64 - 1) 0 := by
  unfold validPulseSelect
  decide

end Spec

end
