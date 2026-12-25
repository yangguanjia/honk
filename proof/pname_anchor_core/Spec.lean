module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent mathematical specification for `should_enroll_cgroup` (Wave 3 Layer 2):
    Zero collateral damage to shared desktop cgroups — enrollment is permitted iff
    the process belongs to an exclusive systemd `.service` unit not under `user.slice`
    and its comm matches a configured `pname` direct target. -/
def validEnroll (isSvc isShared isExcl commMatch enroll : Bool) : Prop :=
  enroll = true ↔ (isSvc = true ∧ isShared = false ∧ isExcl = true ∧ commMatch = true)

def enrollPost (isSvc isShared isExcl commMatch : Bool) (outcome : TerminalOut) : Prop :=
  ∃ enroll : Bool,
    outcome = .returned ⟨.bool enroll, ⟨[]⟩⟩ ∧
    validEnroll isSvc isShared isExcl commMatch enroll

noncomputable def enrollContract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  ∀ (isSvc isShared isExcl commMatch : Bool),
    let call : Query := { args := [.bool isSvc, .bool isShared, .bool isExcl, .bool commMatch] }
    SatisfiesPost entry call (enrollPost isSvc isShared isExcl commMatch) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ enrollPost isSvc isShared isExcl commMatch out)

noncomputable def specs : Specs := ⟨fun _ _ => True, enrollContract⟩

/-- Explicit non-vacuity witnesses matching the Wave 3 SOP. -/
theorem non_vacuity_witness :
    validEnroll true false true true true ∧
    validEnroll true true true true false ∧
    validEnroll false false true true false := by
  unfold validEnroll
  decide

end Spec

end
