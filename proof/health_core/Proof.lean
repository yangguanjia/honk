module
prelude
import Init.Data.BitVec.Basic
import Init.Data.Nat.Lemmas
import Spec
public import Expected
import Anneal.MirWp
import Anneal.MirWp.Scalars

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-- Exact mathematical cooldown returned by `probe_cooldown_secs(ht, f)`. -/
private def expectedCooldown : Bool → Nat → Nat
  | true, 0 => 1
  | true, 1 => 1
  | true, 2 => 2
  | true, 3 => 4
  | true, _ + 4 => 8
  | false, 0 => 5
  | false, 1 => 10
  | false, 2 => 20
  | false, 3 => 40
  | false, 4 => 80
  | false, 5 => 160
  | false, _ + 6 => 300

private theorem expectedCooldown_valid (ht : Bool) (f : Nat) :
    Spec.validCooldownFor ht f (expectedCooldown ht f) := by
  cases ht with
  | true =>
    cases f with
    | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
    | succ f => cases f with
      | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
      | succ f => cases f with
        | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
        | succ f => cases f with
          | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
          | succ _ =>
            change (1 ≤ 8 ∧ 8 ≤ 8) ∧ (4 ≤ _ → 8 = 8)
            exact ⟨⟨by decide, by decide⟩, fun _ => rfl⟩
  | false =>
    cases f with
    | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
    | succ f => cases f with
      | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
      | succ f => cases f with
        | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
        | succ f => cases f with
          | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
          | succ f => cases f with
            | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
            | succ f => cases f with
              | zero => exact ⟨⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
              | succ _ =>
                change (5 ≤ 300 ∧ 300 ≤ 300) ∧ (6 ≤ _ → 300 = 300)
                exact ⟨⟨by decide, by decide⟩, fun _ => rfl⟩

private theorem expectedCooldown_lt (ht : Bool) (f : Nat) :
    expectedCooldown ht f < 2 ^ 64 := by
  cases ht with
  | true =>
    cases f with
    | zero => decide
    | succ f => cases f with
      | zero => decide
      | succ f => cases f with
        | zero => decide
        | succ f => cases f with
          | zero => decide
          | succ _ => change 8 < 2 ^ 64; decide
  | false =>
    cases f with
    | zero => decide
    | succ f => cases f with
      | zero => decide
      | succ f => cases f with
        | zero => decide
        | succ f => cases f with
          | zero => decide
          | succ f => cases f with
            | zero => decide
            | succ f => cases f with
              | zero => decide
              | succ _ => change 300 < 2 ^ 64; decide

private theorem expectedCooldown_strict_dom (f : Nat) :
    expectedCooldown true f < expectedCooldown false f := by
  cases f with
  | zero => decide
  | succ f => cases f with
    | zero => decide
    | succ f => cases f with
      | zero => decide
      | succ f => cases f with
        | zero => decide
        | succ f => cases f with
          | zero => decide
          | succ f => cases f with
            | zero => decide
            | succ _ => change 8 < 300; decide

private theorem expectedCooldown_step (ht : Bool) (f : Nat) :
    expectedCooldown ht f ≤ expectedCooldown ht (f + 1) := by
  cases ht with
  | true =>
    cases f with
    | zero => decide
    | succ f => cases f with
      | zero => decide
      | succ f => cases f with
        | zero => decide
        | succ f => cases f with
          | zero => decide
          | succ _ => change 8 ≤ 8; decide
  | false =>
    cases f with
    | zero => decide
    | succ f => cases f with
      | zero => decide
      | succ f => cases f with
        | zero => decide
        | succ f => cases f with
          | zero => decide
          | succ f => cases f with
            | zero => decide
            | succ f => cases f with
              | zero => decide
              | succ _ => change 300 ≤ 300; decide

private theorem expectedCooldown_mono (ht : Bool) {f₁ f₂ : Nat} (h : f₁ ≤ f₂) :
    expectedCooldown ht f₁ ≤ expectedCooldown ht f₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (expectedCooldown_step ht _)

private theorem toNat_ofNat_128_of_lt {x : Nat} (hx : x < 2 ^ 128) :
    (BitVec.ofNat 128 x).toNat = x := by
  change x % 2 ^ 128 = x
  exact Nat.mod_eq_of_lt hx

private theorem truncate_i32_of_lt (f : Nat) (hlt : f < 2 ^ 32) :
    truncateBits .i32 (BitVec.ofNat 128 f) = BitVec.ofNat 128 f := by
  have hlt128 : f < 2 ^ 128 := Nat.lt_trans hlt (by decide)
  have hToNat : (BitVec.ofNat 128 f).toNat < intWidthModulus .i32 := by
    rw [toNat_ofNat_128_of_lt hlt128]
    exact hlt
  exact truncateBits_of_toNat_lt hToNat

private theorem bv_beq_false_of_lt {k f : Nat} (hkf : k < f) (hf : f < 2 ^ 32) :
    (BitVec.ofNat 128 f == BitVec.ofNat 128 k) = false := by
  cases h : (BitVec.ofNat 128 f == BitVec.ofNat 128 k)
  · rfl
  · have heq := congrArg BitVec.toNat (beq_iff_eq.mp h)
    rw [toNat_ofNat_128_of_lt (Nat.lt_trans hf (by decide)),
        toNat_ofNat_128_of_lt (Nat.lt_trans (Nat.lt_trans hkf hf) (by decide))] at heq
    exact absurd heq (Nat.ne_of_gt hkf)

private theorem evalSwitchBranches_cons_ne {discr caseBits : BitVec 128}
    {otherwise target : BasicBlockId} {rest : List (BitVec 128 × BasicBlockId)}
    (hCase : truncateBits .i32 caseBits = caseBits)
    (hDiscr : truncateBits .i32 discr = discr)
    (hNe : (discr == caseBits) = false) :
    evalSwitchBranches .i32 discr otherwise ((caseBits, target) :: rest) =
      evalSwitchBranches .i32 discr otherwise rest := by
  change (if (truncateBits .i32 caseBits != caseBits) = true then Except.error FaultKind.unsupported
    else if (truncateBits .i32 discr == truncateBits .i32 caseBits) = true then Except.ok target
    else evalSwitchBranches .i32 discr otherwise rest) = _
  rw [hCase, hDiscr, hNe]
  have hBne : (caseBits != caseBits) = false := bne_self_eq_false _
  rw [hBne]
  rfl

/-- Prove `execProg` for every `(ht, f)` with `f < 2^32`. -/
private theorem exec_for_nat :
    ∀ (ht : Bool) (f : Nat), f < 2 ^ 32 →
      execProg (entryProgForBody Captured.program 0) 20
        { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] }
        (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedCooldown ht f)⟩, ⟨[]⟩⟩) := by
  intro ht f hf
  cases ht with
  | true =>
    match f with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 =>
      have hWf : ScalarVal.wf ⟨.i32, false, BitVec.ofNat 128 (n + 4)⟩ = true := by
        unfold ScalarVal.wf
        rw [truncate_i32_of_lt (n + 4) hf]
        exact beq_self_eq_true _
      have hCheck : checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 4)⟩) (.int .i32 false) = true := by
        unfold checkVal Val.ty?
        dsimp only
        rw [hWf]
        rfl
      have hInit :
          initState (entryProgForBody Captured.program 0)
            { args := [.bool true, .scalar ⟨.i32, false, BitVec.ofNat 128 (n + 4)⟩] } =
          .ok {
            frames := [{
              defId := 0, blockIdx := 0, stmtIdx := 0,
              locals := [
                .immediate none,
                .immediate (some (.bool true)),
                .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 4)⟩)),
                .dead
              ]
            }],
            mem := entryMemory
          } := by
        change (if (!(true && (checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 4)⟩) (.int .i32 false) && true))) = true
          then Except.error FaultKind.unsupported
          else Except.ok _) = _
        rw [hCheck]
        rfl
      let sSw : State := {
        frames := [{
          defId := 0, blockIdx := 1, stmtIdx := 1,
          locals := [
            .immediate none,
            .immediate (some (.bool true)),
            .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 4)⟩)),
            .immediate none
          ]
        }],
        mem := entryMemory
      }
      let sBB2 : State := {
        frames := [{
          defId := 0, blockIdx := 2, stmtIdx := 0,
          locals := [
            .immediate none,
            .immediate (some (.bool true)),
            .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 4)⟩)),
            .immediate none
          ]
        }],
        mem := entryMemory
      }
      have hNe0 : (BitVec.ofNat 128 (n + 4) == 0#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 4 n)) hf
      have hNe1 : (BitVec.ofNat 128 (n + 4) == 1#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 4 n)) hf
      have hNe2 : (BitVec.ofNat 128 (n + 4) == 2#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 4 n)) hf
      have hNe3 : (BitVec.ofNat 128 (n + 4) == 3#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 4 n)) hf
      have hTrunc : truncateBits .i32 (BitVec.ofNat 128 (n + 4)) = BitVec.ofNat 128 (n + 4) :=
        truncate_i32_of_lt (n + 4) hf
      have hSwitch : evalSwitchBranches .i32 (BitVec.ofNat 128 (n + 4)) 2
          [(0#128, 5), (1#128, 5), (2#128, 4), (3#128, 3)] = .ok 2 := by
        rw [evalSwitchBranches_cons_ne rfl hTrunc hNe0,
            evalSwitchBranches_cons_ne rfl hTrunc hNe1,
            evalSwitchBranches_cons_ne rfl hTrunc hNe2,
            evalSwitchBranches_cons_ne rfl hTrunc hNe3]
        rfl
      have hEvalSw : evalStep (entryProgForBody Captured.program 0) 0 sSw = .step sBB2 := by
        change (match evalSwitchBranches .i32 (BitVec.ofNat 128 (n + 4)) 2
            [(0#128, 5), (1#128, 5), (2#128, 4), (3#128, 3)] with
          | Except.error k => StepResult.fault k
          | Except.ok nextBlock =>
            StepResult.step {
              frames := [{
                defId := 0,
                blockIdx := nextBlock,
                stmtIdx := 0,
                locals := [
                  .immediate none,
                  .immediate (some (.bool true)),
                  .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 4)⟩)),
                  .immediate none
                ]
              }],
              mem := entryMemory
            }) = StepResult.step sBB2
        rw [hSwitch]
      unfold execProg
      rw [hInit]
      dsimp only
      change execState (entryProgForBody Captured.program 0) 16 sSw
        (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 8⟩, ⟨[]⟩⟩)
      unfold execState execOutcomeState
      rw [Anneal.Framework.StepWp.execStepOutcome.eq_def, Anneal.Framework.StepWp.execStepPred_succ_iff, hEvalSw]
      rfl
  | false =>
    match f with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | n + 6 =>
      have hWf : ScalarVal.wf ⟨.i32, false, BitVec.ofNat 128 (n + 6)⟩ = true := by
        unfold ScalarVal.wf
        rw [truncate_i32_of_lt (n + 6) hf]
        exact beq_self_eq_true _
      have hCheck : checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 6)⟩) (.int .i32 false) = true := by
        unfold checkVal Val.ty?
        dsimp only
        rw [hWf]
        rfl
      have hInit :
          initState (entryProgForBody Captured.program 0)
            { args := [.bool false, .scalar ⟨.i32, false, BitVec.ofNat 128 (n + 6)⟩] } =
          .ok {
            frames := [{
              defId := 0, blockIdx := 0, stmtIdx := 0,
              locals := [
                .immediate none,
                .immediate (some (.bool false)),
                .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 6)⟩)),
                .dead
              ]
            }],
            mem := entryMemory
          } := by
        change (if (!(true && (checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 6)⟩) (.int .i32 false) && true))) = true
          then Except.error FaultKind.unsupported
          else Except.ok _) = _
        rw [hCheck]
        rfl
      let sSw : State := {
        frames := [{
          defId := 0, blockIdx := 6, stmtIdx := 1,
          locals := [
            .immediate none,
            .immediate (some (.bool false)),
            .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 6)⟩)),
            .immediate none
          ]
        }],
        mem := entryMemory
      }
      let sBB7 : State := {
        frames := [{
          defId := 0, blockIdx := 7, stmtIdx := 0,
          locals := [
            .immediate none,
            .immediate (some (.bool false)),
            .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 6)⟩)),
            .immediate none
          ]
        }],
        mem := entryMemory
      }
      have hNe0 : (BitVec.ofNat 128 (n + 6) == 0#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 6 n)) hf
      have hNe1 : (BitVec.ofNat 128 (n + 6) == 1#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 6 n)) hf
      have hNe2 : (BitVec.ofNat 128 (n + 6) == 2#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 6 n)) hf
      have hNe3 : (BitVec.ofNat 128 (n + 6) == 3#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 6 n)) hf
      have hNe4 : (BitVec.ofNat 128 (n + 6) == 4#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 6 n)) hf
      have hNe5 : (BitVec.ofNat 128 (n + 6) == 5#128) = false :=
        bv_beq_false_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 6 n)) hf
      have hTrunc : truncateBits .i32 (BitVec.ofNat 128 (n + 6)) = BitVec.ofNat 128 (n + 6) :=
        truncate_i32_of_lt (n + 6) hf
      have hSwitch : evalSwitchBranches .i32 (BitVec.ofNat 128 (n + 6)) 7
          [(0#128, 13), (1#128, 12), (2#128, 11), (3#128, 10), (4#128, 9), (5#128, 8)] = .ok 7 := by
        rw [evalSwitchBranches_cons_ne rfl hTrunc hNe0,
            evalSwitchBranches_cons_ne rfl hTrunc hNe1,
            evalSwitchBranches_cons_ne rfl hTrunc hNe2,
            evalSwitchBranches_cons_ne rfl hTrunc hNe3,
            evalSwitchBranches_cons_ne rfl hTrunc hNe4,
            evalSwitchBranches_cons_ne rfl hTrunc hNe5]
        rfl
      have hEvalSw : evalStep (entryProgForBody Captured.program 0) 0 sSw = .step sBB7 := by
        change (match evalSwitchBranches .i32 (BitVec.ofNat 128 (n + 6)) 7
            [(0#128, 13), (1#128, 12), (2#128, 11), (3#128, 10), (4#128, 9), (5#128, 8)] with
          | Except.error k => StepResult.fault k
          | Except.ok nextBlock =>
            StepResult.step {
              frames := [{
                defId := 0,
                blockIdx := nextBlock,
                stmtIdx := 0,
                locals := [
                  .immediate none,
                  .immediate (some (.bool false)),
                  .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (n + 6)⟩)),
                  .immediate none
                ]
              }],
              mem := entryMemory
            }) = StepResult.step sBB7
        rw [hSwitch]
      unfold execProg
      rw [hInit]
      dsimp only
      change execState (entryProgForBody Captured.program 0) 16 sSw
        (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 300⟩, ⟨[]⟩⟩)
      unfold execState execOutcomeState
      rw [Anneal.Framework.StepWp.execStepOutcome.eq_def, Anneal.Framework.StepWp.execStepPred_succ_iff, hEvalSw]
      rfl

private theorem exact_behavior (ht : Bool) (f : Nat) (hf : f < 2 ^ 32) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] }
    let target : TerminalOut := .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedCooldown ht f)⟩, ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = target) ∧
      (¬ Diverges entry call) ∧ Behavior entry call target := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] } 20
      (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedCooldown ht f)⟩, ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_for_nat ht f hf))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem extract_c {ht : Bool} {f c : Nat} (hf : f < 2 ^ 32) (hc : c < 2 ^ 64)
    (hBeh : Behavior (entryProgForBody Captured.program 0)
      { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] }
      (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 c⟩, ⟨[]⟩⟩)) :
    c = expectedCooldown ht f := by
  have hEq := (exact_behavior ht f hf).1.2 _ hBeh
  have hBv : BitVec.ofNat 128 c = BitVec.ofNat 128 (expectedCooldown ht f) := by
    injection hEq with hOut
    injection hOut with hVal
    injection hVal with hSc
    injection hSc
  have h := congrArg BitVec.toNat hBv
  rw [toNat_ofNat_128_of_lt (Nat.lt_trans hc (by decide)),
      toNat_ofNat_128_of_lt (Nat.lt_trans (expectedCooldown_lt ht f) (by decide))] at h
  exact h

private theorem cooldownContract_holds : Spec.cooldownContract Captured.program := by
  refine ⟨?_, ?_, ?_⟩
  · intro ht f hf
    have ⟨hPost, hTerm, hBeh⟩ := exact_behavior ht f hf
    refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
    · have hEq := hPost.2 out hOut
      exact ⟨expectedCooldown ht f, expectedCooldown_lt ht f, hEq, expectedCooldown_valid ht f⟩
    · exact ⟨.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedCooldown ht f)⟩, ⟨[]⟩⟩,
        hBeh, ⟨expectedCooldown ht f, expectedCooldown_lt ht f, rfl, expectedCooldown_valid ht f⟩⟩
  · intro ht f₁ f₂ c₁ c₂ hf₁ hf₂ hc₁ hc₂ hle hBeh₁ hBeh₂
    rw [extract_c hf₁ hc₁ hBeh₁, extract_c hf₂ hc₂ hBeh₂]
    exact expectedCooldown_mono ht hle
  · intro f c_ht c_def hf hc_ht hc_def hBeh_ht hBeh_def
    rw [extract_c hf hc_ht hBeh_ht, extract_c hf hc_def hBeh_def]
    exact expectedCooldown_strict_dom f

private theorem checkVal_not_bool {a : Val} (h : ∀ b, a ≠ .bool b) :
    checkVal a MirTy.bool = false := by
  cases a with
  | bool b => exact absurd rfl (h b)
  | scalar sv =>
    unfold checkVal Val.ty?
    dsimp only
    cases sv.wf <;> rfl
  | enumVal ety v =>
    unfold checkVal Val.ty?
    dsimp only
    cases (enumAdmitted ety && v.blt ety.discriminants.length) <;> rfl
  | tuple fs =>
    cases fs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => cases x <;> rfl
      | cons y ys =>
        cases ys with
        | cons _ _ => cases x <;> cases y <;> rfl
        | nil =>
          cases x with
          | scalar sv =>
            cases y with
            | bool _ =>
              unfold checkVal Val.ty?
              dsimp only
              cases sv.wf <;> rfl
            | _ => rfl
          | _ => rfl
  | _ => rfl

private theorem checkVal_not_i32 {a : Val} (h : ∀ sv, a ≠ .scalar sv) :
    checkVal a (.int .i32 false) = false := by
  cases a with
  | scalar sv => exact absurd rfl (h sv)
  | enumVal ety v =>
    unfold checkVal Val.ty?
    dsimp only
    cases (enumAdmitted ety && v.blt ety.discriminants.length) <;> rfl
  | tuple fs =>
    cases fs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => cases x <;> rfl
      | cons y ys =>
        cases ys with
        | cons _ _ => cases x <;> cases y <;> rfl
        | nil =>
          cases x with
          | scalar sv =>
            cases y with
            | bool _ =>
              unfold checkVal Val.ty?
              dsimp only
              cases sv.wf <;> rfl
            | _ => rfl
          | _ => rfl
  | _ => rfl

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, cooldownContract_holds⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.body_0 = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args hMatch _
    cases args with
    | nil => cases hMatch
    | cons a0 rest0 =>
      cases rest0 with
      | nil =>
        change (checkVal a0 MirTy.bool && false) = true at hMatch
        cases hC : checkVal a0 MirTy.bool <;> rw [hC] at hMatch <;> cases hMatch
      | cons a1 rest1 =>
        cases rest1 with
        | cons _ _ =>
          change (checkVal a0 MirTy.bool && (checkVal a1 (.int .i32 false) && false)) = true at hMatch
          cases hC0 : checkVal a0 MirTy.bool <;> rw [hC0] at hMatch
          · cases hMatch
          · cases hC1 : checkVal a1 (.int .i32 false) <;> rw [hC1] at hMatch <;> cases hMatch
        | nil =>
          change (checkVal a0 MirTy.bool && (checkVal a1 (.int .i32 false) && true)) = true at hMatch
          cases a0 with
          | bool ht =>
            cases a1 with
            | scalar sv =>
              cases sv with
              | mk w s bits =>
                unfold checkVal Val.ty? ScalarVal.wf at hMatch
                dsimp only at hMatch
                cases hW : (truncateBits w bits == bits)
                · rw [hW] at hMatch; cases hMatch
                · rw [hW] at hMatch
                  cases w with
                  | i32 =>
                    cases s with
                    | false =>
                      have hTrunc : truncateBits .i32 bits = bits := beq_iff_eq.mp hW
                      have hLt : bits.toNat < 2 ^ 32 := by
                        have h := congrArg BitVec.toNat hTrunc
                        rw [toNat_truncateBits] at h
                        rw [← h]
                        exact Nat.mod_lt _ (by decide)
                      have hBitsEq : bits = BitVec.ofNat 128 bits.toNat := by
                        apply bitVec_eq_of_toNat_eq
                        rw [toNat_ofNat_128_of_lt bits.isLt]
                      rw [hBitsEq]
                      exact (exact_behavior ht bits.toNat hLt).1.1
                    | true => cases hMatch
                  | _ => cases hMatch
            | _ =>
              rw [checkVal_not_i32 (fun _ h => by cases h)] at hMatch
              cases hMatch
          | _ =>
            rw [checkVal_not_bool (fun _ h => by cases h)] at hMatch
            cases hMatch
  | succ _ => cases found

end Proof
