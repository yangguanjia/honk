module
prelude
import Init.Data.BitVec.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Int.Order
import Spec
public import Expected
import Anneal.MirWp
import Anneal.MirWp.Scalars

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private def expectedStop (ht : Bool) (f : Nat) : Bool :=
  if ht then false else decide (10 ≤ f)

private theorem expectedStop_valid (ht : Bool) (f : Nat) :
    Spec.validStopFor ht f (expectedStop ht f) := by
  cases ht with
  | true =>
    exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  | false =>
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    unfold expectedStop
    exact decide_eq_true_iff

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

private theorem decode_i32_unsigned (f : Nat) (hlt : f < 2 ^ 32) :
    decodeScalar ⟨.i32, false, BitVec.ofNat 128 f⟩ = Int.ofNat f := by
  unfold decodeScalar
  dsimp only
  rw [truncate_i32_of_lt f hlt, toNat_ofNat_128_of_lt (Nat.lt_trans hlt (by decide))]
  rfl

private theorem exec_for_nat (ht : Bool) (f : Nat) (hf : f < 2 ^ 32) :
    execProg (entryProgForBody Captured.program 0) 20
      { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] }
      (fun out => out = .returned ⟨.bool (expectedStop ht f), ⟨[]⟩⟩) := by
  have hWf : ScalarVal.wf ⟨.i32, false, BitVec.ofNat 128 f⟩ = true := by
    unfold ScalarVal.wf
    rw [truncate_i32_of_lt f hf]
    exact beq_self_eq_true _
  have hCheck : checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩) (.int .i32 false) = true := by
    unfold checkVal Val.ty?
    dsimp only
    rw [hWf]
    rfl
  cases ht with
  | true =>
    have hInit :
        initState (entryProgForBody Captured.program 0)
          { args := [.bool true, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] } =
        .ok {
          frames := [{
            defId := 0, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.bool true)),
              .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩)),
              .dead, .dead
            ]
          }],
          mem := entryMemory
        } := by
      change (if (!(true && (checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩) (.int .i32 false) && true))) = true
        then Except.error FaultKind.unsupported
        else Except.ok _) = _
      rw [hCheck]
      rfl
    unfold execProg
    rw [hInit]
    rfl
  | false =>
    have hInit :
        initState (entryProgForBody Captured.program 0)
          { args := [.bool false, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] } =
        .ok {
          frames := [{
            defId := 0, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.bool false)),
              .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩)),
              .dead, .dead
            ]
          }],
          mem := entryMemory
        } := by
      change (if (!(true && (checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩) (.int .i32 false) && true))) = true
        then Except.error FaultKind.unsupported
        else Except.ok _) = _
      rw [hCheck]
      rfl
    have hDec : decodeScalar ⟨.i32, false, BitVec.ofNat 128 f⟩ = Int.ofNat f :=
      decode_i32_unsigned f hf
    have hDec10 : decodeScalar ⟨.i32, false, 10#128⟩ = Int.ofNat 10 := rfl
    have hDecideEq :
        decide (decodeScalar ⟨.i32, false, 10#128⟩ ≤ decodeScalar ⟨.i32, false, BitVec.ofNat 128 f⟩) =
        decide (10 ≤ f) := by
      rw [hDec, hDec10]
      cases h : decide (10 ≤ f)
      · exact decide_eq_false (fun hle => absurd (Int.ofNat_le.mp hle) (of_decide_eq_false h))
      · exact decide_eq_true (Int.ofNat_le.mpr (of_decide_eq_true h))
    have hGe : evalBinOp BinOp.ge (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩)
        (.scalar ⟨.i32, false, 10#128⟩) = .ok (.bool (decide (10 ≤ f))) := by
      change Except.ok (Val.bool (decide (decodeScalar ⟨.i32, false, 10#128⟩ ≤
          decodeScalar ⟨.i32, false, BitVec.ofNat 128 f⟩))) = _
      rw [hDecideEq]
    let s1 : State := {
      frames := [{
        defId := 0, blockIdx := 1, stmtIdx := 1,
        locals := [
          .immediate none,
          .immediate (some (.bool false)),
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩)),
          .immediate none,
          .immediate none
        ]
      }],
      mem := entryMemory
    }
    let s2 : State := {
      frames := [{
        defId := 0, blockIdx := 1, stmtIdx := 2,
        locals := [
          .immediate none,
          .immediate (some (.bool false)),
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩)),
          .immediate none,
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩))
        ]
      }],
      mem := entryMemory
    }
    let s3 : State := {
      frames := [{
        defId := 0, blockIdx := 1, stmtIdx := 3,
        locals := [
          .immediate (some (.bool (decide (10 ≤ f)))),
          .immediate (some (.bool false)),
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩)),
          .immediate none,
          .immediate none
        ]
      }],
      mem := entryMemory
    }
    have hEval1 : evalStep (entryProgForBody Captured.program 0) 0 s1 = .step s2 := by
      change (match (if (!checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩) (.int .i32 false)) = true
          then Except.error FaultKind.unsupported
          else Except.ok (
            [
              .immediate none,
              .immediate (some (.bool false)),
              .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩)),
              .immediate none,
              .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩))
            ],
            entryMemory
          )) with
        | Except.error k => StepResult.fault k
        | Except.ok (localsAfterWrite, memAfterWrite) =>
          StepResult.step {
            frames := [{ defId := 0, blockIdx := 1, stmtIdx := 2, locals := localsAfterWrite }],
            mem := memAfterWrite
          }) = StepResult.step s2
      rw [hCheck]
      rfl
    have hEval2 : evalStep (entryProgForBody Captured.program 0) 0 s2 = .step s3 := by
      change (match evalBinOp BinOp.ge (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩)
          (.scalar ⟨.i32, false, 10#128⟩) with
        | Except.ok v =>
          if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
          else StepResult.step {
            frames := [{
              defId := 0, blockIdx := 1, stmtIdx := 3,
              locals := [
                .immediate (some v),
                .immediate (some (.bool false)),
                .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 f⟩)),
                .immediate none,
                .immediate none
              ]
            }],
            mem := entryMemory
          }
        | Except.error k => StepResult.fault k) = StepResult.step s3
      rw [hGe]
      rfl
    unfold execProg
    rw [hInit]
    dsimp only
    change execState (entryProgForBody Captured.program 0) 16 s1
      (fun out => out = .returned ⟨.bool (decide (10 ≤ f)), ⟨[]⟩⟩)
    unfold execState execOutcomeState
    rw [Anneal.Framework.StepWp.execStepOutcome.eq_def,
        Anneal.Framework.StepWp.execStepPred_succ_iff, hEval1]
    dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hEval2]
    rfl

private theorem exact_behavior (ht : Bool) (f : Nat) (hf : f < 2 ^ 32) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] }
    let target : TerminalOut := .returned ⟨.bool (expectedStop ht f), ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = target) ∧
      (¬ Diverges entry call) ∧ Behavior entry call target := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [.bool ht, .scalar ⟨.i32, false, BitVec.ofNat 128 f⟩] } 20
      (fun out => out = .returned ⟨.bool (expectedStop ht f), ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_for_nat ht f hf))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem stopContract_holds : Spec.stopContract Captured.program := by
  intro ht f hf
  have ⟨hPost, hTerm, hBeh⟩ := exact_behavior ht f hf
  refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
  · exact ⟨expectedStop ht f, hPost.2 out hOut, expectedStop_valid ht f⟩
  · exact ⟨.returned ⟨.bool (expectedStop ht f), ⟨[]⟩⟩,
      hBeh, ⟨expectedStop ht f, rfl, expectedStop_valid ht f⟩⟩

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
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, stopContract_holds⟩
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
