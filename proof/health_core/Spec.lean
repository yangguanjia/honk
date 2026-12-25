module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Independent mathematical domain bounds for `probe_cooldown_secs(ht : bool, f : u32) -> u64`:
    - High-tolerance (`ht = true`, Foster-Lyapunov rapid self-healing): `1 ≤ c ≤ 8`, saturating at `8s` for `f ≥ 4`.
    - Default (`ht = false`, upstream `beta.8`): `5 ≤ c ≤ 300`, saturating at `300s` for `f ≥ 6`. -/
def validCooldownFor (ht : Bool) (f : Nat) (c : Nat) : Prop :=
  match ht with
  | true => (1 ≤ c ∧ c ≤ 8) ∧ (4 ≤ f → c = 8)
  | false => (5 ≤ c ∧ c ≤ 300) ∧ (6 ≤ f → c = 300)

/-- Exact postcondition on `TerminalOut` for `(ht, f)`. -/
def cooldownPost (ht : Bool) (f : Nat) (outcome : TerminalOut) : Prop :=
  ∃ c : Nat,
    c < 2 ^ 64 ∧
    outcome = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 c⟩, ⟨[]⟩⟩ ∧
    validCooldownFor ht f c

/-- Total correctness + Foster-Lyapunov boundedness + saturation + monotonicity +
    strict rapid-recovery dominance (`c(true, f) < c(false, f)`) across ALL `Bool × u32` inputs. -/
noncomputable def cooldownContract (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  (∀ (ht : Bool) (f : Nat), f < 2 ^ 32 →
    let call : Query := { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] }
    SatisfiesPost entry call (cooldownPost ht f) ∧
      (¬ Diverges entry call) ∧
      (∃ out, Behavior entry call out ∧ cooldownPost ht f out)) ∧
  (∀ (ht : Bool) (f₁ f₂ c₁ c₂ : Nat),
    f₁ < 2 ^ 32 → f₂ < 2 ^ 32 → c₁ < 2 ^ 64 → c₂ < 2 ^ 64 → f₁ ≤ f₂ →
    Behavior entry { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f₁⟩] }
      (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 c₁⟩, ⟨[]⟩⟩) →
    Behavior entry { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f₂⟩] }
      (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 c₂⟩, ⟨[]⟩⟩) →
    c₁ ≤ c₂) ∧
  (∀ (f c_ht c_def : Nat),
    f < 2 ^ 32 → c_ht < 2 ^ 64 → c_def < 2 ^ 64 →
    Behavior entry { args := [.bool true, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] }
      (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 c_ht⟩, ⟨[]⟩⟩) →
    Behavior entry { args := [.bool false, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] }
      (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 c_def⟩, ⟨[]⟩⟩) →
    c_ht < c_def)

/-- Non-vacuous total precondition (`True`: valid for every `(bool, u32)` caller argument). -/
noncomputable def specs : Specs := ⟨fun _ _ => True, cooldownContract⟩

/-- Non-vacuity witness: concrete inputs satisfy `validCooldownFor` in both modes. -/
theorem non_vacuity_witness :
    validCooldownFor true 0 1 ∧
    validCooldownFor true 4 8 ∧
    validCooldownFor false 0 5 ∧
    validCooldownFor false 6 300 := by
  refine ⟨⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩,
          ⟨⟨by decide, by decide⟩, fun _ => rfl⟩,
          ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩,
          ⟨⟨by decide, by decide⟩, fun _ => rfl⟩⟩

end Spec

end
