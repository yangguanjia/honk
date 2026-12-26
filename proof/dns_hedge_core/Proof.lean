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

private def expectedDelay (ht : Bool) (a : Nat) : Nat :=
  if !ht then 0 else if a == 1 then 250 else if a == 2 then 500 else 0

private theorem expectedDelay_lt (ht : Bool) (a : Nat) : expectedDelay ht a < 2 ^ 64 := by
  cases ht with
  | false => change 0 < 2 ^ 64; decide
  | true =>
    match a with
    | 0 => change 0 < 2 ^ 64; decide
    | 1 => change 250 < 2 ^ 64; decide
    | 2 => change 500 < 2 ^ 64; decide
    | _ + 3 => change 0 < 2 ^ 64; decide

private theorem expectedDelay_valid (ht : Bool) (a : Nat) :
    Spec.validHedgeDelay ht a (expectedDelay ht a) := by
  cases ht with
  | false =>
    exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  | true =>
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    match a with
    | 0 => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => rfl)⟩
    | 1 => exact ⟨(fun _ => rfl), (fun h => by cases h), (fun h => absurd rfl h.1)⟩
    | 2 => exact ⟨(fun h => by cases h), (fun _ => rfl), (fun h => absurd rfl h.2)⟩
    | n + 3 =>
      refine ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => ?_)⟩
      unfold expectedDelay
      change (if false then 0 else if n + 3 == 1 then 250 else if n + 3 == 2 then 500 else 0) = 0
      have h1 : (n + 3 == 1) = false := by cases h : (n + 3 == 1) <;> simp_all
      have h2 : (n + 3 == 2) = false := by cases h : (n + 3 == 2) <;> simp_all
      rw [h1, h2]
      rfl

private theorem toNat_ofNat_128_of_lt {x : Nat} (hx : x < 2 ^ 128) :
    (BitVec.ofNat 128 x).toNat = x := by
  change x % 2 ^ 128 = x
  exact Nat.mod_eq_of_lt hx

private theorem truncate_i8_of_lt (a : Nat) (hlt : a < 2 ^ 8) :
    truncateBits .i8 (BitVec.ofNat 128 a) = BitVec.ofNat 128 a := by
  have hlt128 : a < 2 ^ 128 := Nat.lt_trans hlt (by decide)
  have hToNat : (BitVec.ofNat 128 a).toNat < intWidthModulus .i8 := by
    rw [toNat_ofNat_128_of_lt hlt128]
    exact hlt
  exact truncateBits_of_toNat_lt hToNat

private theorem exec_for_nat (ht : Bool) (a : Nat) (ha : a < 256) :
    execProg (entryProgForBody Captured.program 0) 24
      { args := [.bool ht, .scalar ⟨.i8, false, BitVec.ofNat 128 a⟩] }
      (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay ht a)⟩, ⟨[]⟩⟩) := by
  have hWf : ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 a⟩ = true := by
    unfold ScalarVal.wf
    rw [truncate_i8_of_lt a ha]
    exact beq_self_eq_true _
  have hCheck : checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 a⟩) (.int .i8 false) = true := by
    unfold checkVal Val.ty?
    dsimp only
    rw [hWf]
    rfl
  cases ht with
  | false =>
    have hInit :
        initState (entryProgForBody Captured.program 0)
          { args := [.bool false, .scalar ⟨.i8, false, BitVec.ofNat 128 a⟩] } =
        .ok {
          frames := [{
            defId := 0, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.bool false)),
              .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 a⟩)),
              .dead, .dead, .immediate none
            ]
          }],
          mem := entryMemory
        } := by
      change (if (!(true && (checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 a⟩) (.int .i8 false) && true))) = true
        then Except.error FaultKind.unsupported
        else Except.ok _) = _
      rw [hCheck]
      rfl
    unfold execProg
    rw [hInit]
    rfl
  | true =>
    match a with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 =>
      have hInit :
          initState (entryProgForBody Captured.program 0)
            { args := [.bool true, .scalar ⟨.i8, false, BitVec.ofNat 128 (n + 3)⟩] } =
          .ok {
            frames := [{
              defId := 0, blockIdx := 0, stmtIdx := 0,
              locals := [
                .immediate none,
                .immediate (some (.bool true)),
                .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 3)⟩)),
                .dead, .dead, .immediate none
              ]
            }],
            mem := entryMemory
          } := by
        change (if (!(true && (checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 3)⟩) (.int .i8 false) && true))) = true
          then Except.error FaultKind.unsupported
          else Except.ok _) = _
        rw [hCheck]
        rfl
      have hToNat : (BitVec.ofNat 128 (n + 3)).toNat = n + 3 :=
        toNat_ofNat_128_of_lt (Nat.lt_trans ha (by decide))
      have hTrunc : truncateBits .i8 (BitVec.ofNat 128 (n + 3)) = BitVec.ofNat 128 (n + 3) :=
        truncate_i8_of_lt (n + 3) ha
      have hNe1 : (BitVec.ofNat 128 (n + 3) == 1#128) = false := by
        cases h : (BitVec.ofNat 128 (n + 3) == 1#128)
        · rfl
        · have heq := beq_iff_eq.mp h
          have hnat := congrArg BitVec.toNat heq
          rw [hToNat] at hnat
          cases hnat
      have hNe2 : (BitVec.ofNat 128 (n + 3) == 2#128) = false := by
        cases h : (BitVec.ofNat 128 (n + 3) == 2#128)
        · rfl
        · have heq := beq_iff_eq.mp h
          have hnat := congrArg BitVec.toNat heq
          rw [hToNat] at hnat
          cases hnat
      have hExp : expectedDelay true (n + 3) = 0 := by
        unfold expectedDelay
        have h1 : (n + 3 == 1) = false := by cases h : (n + 3 == 1) <;> simp_all
        have h2 : (n + 3 == 2) = false := by cases h : (n + 3 == 2) <;> simp_all
        change (if false then 0 else if n + 3 == 1 then 250 else if n + 3 == 2 then 500 else 0) = 0
        rw [h1, h2]; rfl
      rw [hExp]
      let locs : List LocalSlot := [
        .immediate none,
        .immediate (some (.bool true)),
        .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 3)⟩)),
        .dead, .dead, .immediate none
      ]
      let sSwitch : State := {
        frames := [{ defId := 0, blockIdx := 2, stmtIdx := 4, locals := locs }],
        mem := entryMemory
      }
      let sBb3 : State := {
        frames := [{ defId := 0, blockIdx := 3, stmtIdx := 0, locals := locs }],
        mem := entryMemory
      }
      have hSw : evalSwitchBranches .i8 (BitVec.ofNat 128 (n + 3)) 3
          [(BitVec.ofNat 128 1, 5), (BitVec.ofNat 128 2, 4)] = .ok 3 := by
        unfold evalSwitchBranches
        rw [hTrunc]
        change (if (BitVec.ofNat 128 (n + 3) == 1#128) = true then Except.ok 5
          else evalSwitchBranches .i8 (BitVec.ofNat 128 (n + 3)) 3 [(BitVec.ofNat 128 2, 4)]) = Except.ok 3
        rw [hNe1]
        change evalSwitchBranches .i8 (BitVec.ofNat 128 (n + 3)) 3 [(BitVec.ofNat 128 2, 4)] = Except.ok 3
        unfold evalSwitchBranches
        rw [hTrunc]
        change (if (BitVec.ofNat 128 (n + 3) == 2#128) = true then Except.ok 4 else Except.ok 3) = Except.ok 3
        rw [hNe2]
        rfl
      have hEvalSwitch : evalStep (entryProgForBody Captured.program 0) 0 sSwitch = .step sBb3 := by
        change (match evalSwitchBranches .i8 (BitVec.ofNat 128 (n + 3)) 3
            [(BitVec.ofNat 128 1, 5), (BitVec.ofNat 128 2, 4)] with
          | .error k => StepResult.fault k
          | .ok target => StepResult.step { frames := [{ defId := 0, blockIdx := target, stmtIdx := 0, locals := locs }], mem := entryMemory }) = StepResult.step sBb3
        rw [hSw]
      unfold execProg
      rw [hInit]
      dsimp only
      change execState (entryProgForBody Captured.program 0) 16 sSwitch
        (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩, ⟨[]⟩⟩)
      unfold execState execOutcomeState
      rw [Anneal.Framework.StepWp.execStepOutcome.eq_def,
          Anneal.Framework.StepWp.execStepPred_succ_iff, hEvalSwitch]
      rfl

private theorem exact_behavior (ht : Bool) (a : Nat) (ha : a < 256) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := { args := [.bool ht, .scalar ⟨.i8, false, BitVec.ofNat 128 a⟩] }
    let target : TerminalOut := .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay ht a)⟩, ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = target) ∧
      (¬ Diverges entry call) ∧ Behavior entry call target := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [.bool ht, .scalar ⟨.i8, false, BitVec.ofNat 128 a⟩] } 24
      (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay ht a)⟩, ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_for_nat ht a ha))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem hedgeContract_holds : Spec.hedgeContract Captured.program := by
  intro ht a ha
  have ⟨hPost, hTerm, hBeh⟩ := exact_behavior ht a ha
  refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
  · exact ⟨expectedDelay ht a, expectedDelay_lt ht a, hPost.2 out hOut, expectedDelay_valid ht a⟩
  · exact ⟨.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay ht a)⟩, ⟨[]⟩⟩,
      hBeh, ⟨expectedDelay ht a, expectedDelay_lt ht a, rfl, expectedDelay_valid ht a⟩⟩

private theorem checkVal_not_bool {a : Val} (h : ∀ b, a ≠ .bool b) :
    checkVal a MirTy.bool = false := by
  cases a with
  | bool b => exact absurd rfl (h b)
  | scalar sv => unfold checkVal Val.ty?; dsimp only; cases sv.wf <;> rfl
  | enumVal ety v => unfold checkVal Val.ty?; dsimp only; cases (enumAdmitted ety && v.blt ety.discriminants.length) <;> rfl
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
            | bool _ => unfold checkVal Val.ty?; dsimp only; cases sv.wf <;> rfl
            | _ => rfl
          | _ => rfl
  | _ => rfl

private theorem checkVal_not_i8 {a : Val} (h : ∀ sv, a ≠ .scalar sv) :
    checkVal a (.int .i8 false) = false := by
  cases a with
  | scalar sv => exact absurd rfl (h sv)
  | enumVal ety v => unfold checkVal Val.ty?; dsimp only; cases (enumAdmitted ety && v.blt ety.discriminants.length) <;> rfl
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
            | bool _ => unfold checkVal Val.ty?; dsimp only; cases sv.wf <;> rfl
            | _ => rfl
          | _ => rfl
  | _ => rfl

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hedgeContract_holds⟩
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
          change (checkVal a0 MirTy.bool && (checkVal a1 (.int .i8 false) && false)) = true at hMatch
          cases hC0 : checkVal a0 MirTy.bool <;> rw [hC0] at hMatch
          · cases hMatch
          · cases hC1 : checkVal a1 (.int .i8 false) <;> rw [hC1] at hMatch <;> cases hMatch
        | nil =>
          change (checkVal a0 MirTy.bool && (checkVal a1 (.int .i8 false) && true)) = true at hMatch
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
                  | i8 =>
                    cases s with
                    | false =>
                      have hTrunc : truncateBits .i8 bits = bits := beq_iff_eq.mp hW
                      have hLt : bits.toNat < 2 ^ 8 := by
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
              rw [checkVal_not_i8 (fun _ h => by cases h)] at hMatch
              cases hMatch
          | _ =>
            rw [checkVal_not_bool (fun _ h => by cases h)] at hMatch
            cases hMatch
  | succ _ => cases found

end Proof
