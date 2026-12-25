module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent mathematical specification for `should_bypass_mark(skb, target, mask)` (Wave 3 Layer 3):
    Fail-closed on `mask = 0`; otherwise exact masked bitwise equality. -/
def validBypassMark (skb target mask : Nat) (bypass : Bool) : Prop :=
  bypass = true ↔ (mask ≠ 0 ∧ (skb &&& mask) = (target &&& mask))

def bypassMarkPost (skb target mask : Nat) (outcome : TerminalOut) : Prop :=
  ∃ bypass : Bool,
    outcome = .returned ⟨.bool bypass, ⟨[]⟩⟩ ∧
    validBypassMark skb target mask bypass

noncomputable def bypassMarkContract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  ∀ (skb target mask : Nat), skb < 2 ^ 32 → target < 2 ^ 32 → mask < 2 ^ 32 →
    let call : Query := {
      args := [
        .scalar ⟨.i32, false, BitVec.ofNat 128 skb⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 target⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 mask⟩
      ]
    }
    SatisfiesPost entry call (bypassMarkPost skb target mask) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ bypassMarkPost skb target mask out)

noncomputable def specs : Specs := ⟨fun _ _ => True, bypassMarkContract⟩

/-- Explicit non-vacuity witnesses matching the Wave 3 SOP. -/
theorem non_vacuity_witness :
    validBypassMark 0x100cf 0x100cf 0xffffffff true ∧
    validBypassMark 0x100cf 0 0 false ∧
    validBypassMark 0x100ce 0x100cf 0xffffffff false := by
  unfold validBypassMark
  decide

end Spec

end
