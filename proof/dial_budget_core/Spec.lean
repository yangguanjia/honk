module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent mathematical specification for `can_admit_dial` (Wave 1):
    1. Hard cap: `admit = true` requires `active_bulk + active_critical < total_cap`.
    2. Critical path (`is_critical = true`): admitted iff `active_bulk + active_critical < total_cap`
       (guarantees zero starvation whenever `active_critical < reserved` and `active_bulk ≤ total_cap - reserved`).
    3. Bulk path (`is_critical = false`): admitted iff `active_bulk + active_critical < total_cap`
       AND `active_bulk < total_cap - min(reserved_critical, total_cap)`. -/
def validDialAdmit (isCrit : Bool) (activeBulk activeCrit totalCap reserved : Nat) (admit : Bool) : Prop :=
  let underTotal := activeBulk + activeCrit < totalCap
  let bulkCap := totalCap - reserved
  (admit = true ↔
    if isCrit then underTotal else (underTotal ∧ activeBulk < bulkCap))

def admitPost (isCrit : Bool) (activeBulk activeCrit totalCap reserved : Nat) (outcome : TerminalOut) : Prop :=
  ∃ admit : Bool,
    outcome = .returned ⟨.bool admit, ⟨[]⟩⟩ ∧
    validDialAdmit isCrit activeBulk activeCrit totalCap reserved admit

/-- Total correctness, termination, hard cap, critical zero-starvation, and bulk isolation
    across all `Bool × u32^4` inputs. -/
noncomputable def dialBudgetContract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  ∀ (isCrit : Bool) (ab ac tc rc : Nat),
    ab < 2 ^ 32 → ac < 2 ^ 32 → tc < 2 ^ 32 → rc < 2 ^ 32 →
    let call : Query := {
      args := [
        .bool isCrit,
        .scalar ⟨.i32, false, BitVec.ofNat 128 ab⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 ac⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 tc⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 rc⟩
      ]
    }
    SatisfiesPost entry call (admitPost isCrit ab ac tc rc) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ admitPost isCrit ab ac tc rc out)

noncomputable def specs : Specs := ⟨fun _ _ => True, dialBudgetContract⟩

/-- Explicit non-vacuity witnesses matching the Wave 1 SOP. -/
theorem non_vacuity_witness :
    validDialAdmit true 52 0 64 12 true ∧
    validDialAdmit false 52 0 64 12 false ∧
    validDialAdmit false 51 0 64 12 true ∧
    validDialAdmit true 52 12 64 12 false := by
  unfold validDialAdmit
  decide

end Spec

end
