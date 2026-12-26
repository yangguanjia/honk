module
prelude
import Init.Data.BitVec.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Int.Order
import Spec
public import Expected
import Anneal.MirWp
import Anneal.MirWp.Scalars

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private def expectedBypass (skb target mask : Nat) : Bool :=
  (mask != 0) && ((skb &&& mask) == (target &&& mask))

private theorem expectedBypass_valid (skb target mask : Nat) :
    Spec.validBypassMark skb target mask (expectedBypass skb target mask) := by
  unfold Spec.validBypassMark expectedBypass
  simp [bne_iff_ne]

private theorem toNat_ofNat_128_of_lt {x : Nat} (hx : x < 2 ^ 128) :
    (BitVec.ofNat 128 x).toNat = x := by
  change x % 2 ^ 128 = x
  exact Nat.mod_eq_of_lt hx

private theorem truncate_i32_of_lt (x : Nat) (hlt : x < 2 ^ 32) :
    truncateBits .i32 (BitVec.ofNat 128 x) = BitVec.ofNat 128 x := by
  have hlt128 : x < 2 ^ 128 := Nat.lt_trans hlt (by decide)
  have hToNat : (BitVec.ofNat 128 x).toNat < intWidthModulus .i32 := by
    rw [toNat_ofNat_128_of_lt hlt128]
    exact hlt
  exact truncateBits_of_toNat_lt hToNat

private theorem decode_i32_unsigned (x : Nat) (hlt : x < 2 ^ 32) :
    decodeScalar ⟨.i32, false, BitVec.ofNat 128 x⟩ = Int.ofNat x := by
  unfold decodeScalar
  dsimp only
  rw [truncate_i32_of_lt x hlt, toNat_ofNat_128_of_lt (Nat.lt_trans hlt (by decide))]
  rfl

private theorem checkVal_i32 (x : Nat) (hlt : x < 2 ^ 32) :
    checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 x⟩) (.int .i32 false) = true := by
  have hWf : ScalarVal.wf ⟨.i32, false, BitVec.ofNat 128 x⟩ = true := by
    unfold ScalarVal.wf
    rw [truncate_i32_of_lt x hlt]
    exact beq_self_eq_true _
  unfold checkVal Val.ty?
  dsimp only
  rw [hWf]
  rfl

private theorem bvAnd_ofNat_128 (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    bvAnd (BitVec.ofNat 128 x) (BitVec.ofNat 128 y) = BitVec.ofNat 128 (x &&& y) := by
  have hx128 : x < 2 ^ 128 := Nat.lt_trans hx (by decide)
  have hy128 : y < 2 ^ 128 := Nat.lt_trans hy (by decide)
  unfold bvAnd
  rw [toNat_ofNat_128_of_lt hx128, toNat_ofNat_128_of_lt hy128]
  rfl

private theorem exec_for_nat (skb target mask : Nat)
    (hs : skb < 2 ^ 32) (ht : target < 2 ^ 32) (hm : mask < 2 ^ 32) :
    execProg (entryProgForBody Captured.program 0) 40
      { args := [
          .scalar ⟨.i32, false, BitVec.ofNat 128 skb⟩,
          .scalar ⟨.i32, false, BitVec.ofNat 128 target⟩,
          .scalar ⟨.i32, false, BitVec.ofNat 128 mask⟩
        ] }
      (fun out => out = .returned ⟨.bool (expectedBypass skb target mask), ⟨[]⟩⟩) := by
  let vS : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 skb⟩
  let vT : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 target⟩
  let vM : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 mask⟩
  have hCS : checkVal vS (.int .i32 false) = true := checkVal_i32 skb hs
  have hCT : checkVal vT (.int .i32 false) = true := checkVal_i32 target ht
  have hCM : checkVal vM (.int .i32 false) = true := checkVal_i32 mask hm
  have hInit :
      initState (entryProgForBody Captured.program 0) { args := [vS, vT, vM] } =
      .ok {
        frames := [{
          defId := 0, blockIdx := 0, stmtIdx := 0,
          locals := [
            .immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
            .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
          ]
        }],
        mem := entryMemory
      } := by
    change (if (!(checkVal vS (.int .i32 false) && (checkVal vT (.int .i32 false) && (checkVal vM (.int .i32 false) && true)))) = true
      then Except.error FaultKind.unsupported
      else Except.ok _) = _
    rw [hCS, hCT, hCM]
    rfl
  let s02 : State := {
    frames := [{
      defId := 0, blockIdx := 0, stmtIdx := 2,
      locals := [
        .immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
        .immediate none, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead
      ]
    }],
    mem := entryMemory
  }
  let s03 : State := {
    frames := [{
      defId := 0, blockIdx := 0, stmtIdx := 3,
      locals := [
        .immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
        .immediate none, .immediate (some vM), .dead, .dead, .dead, .dead, .dead, .dead
      ]
    }],
    mem := entryMemory
  }
  have hE02 : evalStep (entryProgForBody Captured.program 0) 0 s02 = .step s03 := by
    change (match (if (!checkVal vM (.int .i32 false)) = true then Except.error FaultKind.unsupported
      else Except.ok ([.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
        .immediate none, .immediate (some vM), .dead, .dead, .dead, .dead, .dead, .dead], entryMemory)) with
      | Except.error k => StepResult.fault k
      | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := l }], mem := m }) = StepResult.step s03
    rw [hCM]; rfl
  have hNe : evalBinOp BinOp.ne vM (.scalar ⟨.i32, false, 0#128⟩) = .ok (.bool (mask != 0)) := by
    change Except.ok (Val.bool (decodeScalar ⟨.i32, false, BitVec.ofNat 128 mask⟩ != decodeScalar ⟨.i32, false, 0#128⟩)) = _
    rw [decode_i32_unsigned mask hm]
    have h0 : decodeScalar ⟨.i32, false, 0#128⟩ = Int.ofNat 0 := rfl
    rw [h0]
    cases mask <;> rfl
  let s04 : State := {
    frames := [{
      defId := 0, blockIdx := 0, stmtIdx := 4,
      locals := [
        .immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
        .immediate (some (.bool (mask != 0))), .immediate none, .dead, .dead, .dead, .dead, .dead, .dead
      ]
    }],
    mem := entryMemory
  }
  have hE03 : evalStep (entryProgForBody Captured.program 0) 0 s03 = .step s04 := by
    change (match evalBinOp BinOp.ne vM (.scalar ⟨.i32, false, 0#128⟩) with
      | Except.ok v =>
        if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
        else StepResult.step {
          frames := [{
            defId := 0, blockIdx := 0, stmtIdx := 4,
            locals := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
              .immediate (some v), .immediate none, .dead, .dead, .dead, .dead, .dead, .dead]
          }],
          mem := entryMemory
        }
      | Except.error k => StepResult.fault k) = StepResult.step s04
    rw [hNe]; rfl
  unfold execProg
  rw [hInit]
  dsimp only
  change execState (entryProgForBody Captured.program 0) 38 s02
    (fun out => out = .returned ⟨.bool (expectedBypass skb target mask), ⟨[]⟩⟩)
  unfold execState execOutcomeState
  rw [Anneal.Framework.StepWp.execStepOutcome.eq_def,
      Anneal.Framework.StepWp.execStepPred_succ_iff, hE02]
  dsimp only
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE03]
  dsimp only
  cases hMask : (mask != 0) with
  | false =>
    have hExpF : expectedBypass skb target mask = false := by
      unfold expectedBypass; rw [hMask]; rfl
    rw [hExpF]
    dsimp only [s04]
    rw [hMask]
    rfl
  | true =>
    have hExpT : expectedBypass skb target mask = ((skb &&& mask) == (target &&& mask)) := by
      unfold expectedBypass; rw [hMask]; rfl
    rw [hExpT]
    dsimp only [s04]
    rw [hMask]
    have hSM_lt : skb &&& mask < 2 ^ 32 := Nat.and_lt_two_pow skb hm
    have hTM_lt : target &&& mask < 2 ^ 32 := Nat.and_lt_two_pow target hm
    let vSM : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 (skb &&& mask)⟩
    let vTM : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 (target &&& mask)⟩
    have hCSM : checkVal vSM (.int .i32 false) = true := checkVal_i32 (skb &&& mask) hSM_lt
    have hCTM : checkVal vTM (.int .i32 false) = true := checkVal_i32 (target &&& mask) hTM_lt
    have hAnd1 : evalBinOp BinOp.bitAnd vS vM = .ok vSM := by
      change Except.ok (Val.scalar ⟨.i32, false, truncateBits .i32 (bvAnd (truncateBits .i32 (BitVec.ofNat 128 skb)) (truncateBits .i32 (BitVec.ofNat 128 mask)))⟩) = _
      rw [truncate_i32_of_lt skb hs, truncate_i32_of_lt mask hm, bvAnd_ofNat_128 skb mask hs hm, truncate_i32_of_lt (skb &&& mask) hSM_lt]
    have hAnd2 : evalBinOp BinOp.bitAnd vT vM = .ok vTM := by
      change Except.ok (Val.scalar ⟨.i32, false, truncateBits .i32 (bvAnd (truncateBits .i32 (BitVec.ofNat 128 target)) (truncateBits .i32 (BitVec.ofNat 128 mask)))⟩) = _
      rw [truncate_i32_of_lt target ht, truncate_i32_of_lt mask hm, bvAnd_ofNat_128 target mask ht hm, truncate_i32_of_lt (target &&& mask) hTM_lt]
    have hEq : evalBinOp BinOp.eq vSM vTM = .ok (.bool ((skb &&& mask) == (target &&& mask))) := by
      change Except.ok (Val.bool (decodeScalar ⟨.i32, false, BitVec.ofNat 128 (skb &&& mask)⟩ == decodeScalar ⟨.i32, false, BitVec.ofNat 128 (target &&& mask)⟩)) = _
      rw [decode_i32_unsigned (skb &&& mask) hSM_lt, decode_i32_unsigned (target &&& mask) hTM_lt]
      cases h : ((skb &&& mask) == (target &&& mask))
      · have hne : (skb &&& mask) ≠ (target &&& mask) := fun heq => by rw [heq, beq_self_eq_true] at h; cases h
        have hine : Int.ofNat (skb &&& mask) ≠ Int.ofNat (target &&& mask) := fun hi => hne (Int.ofNat.inj hi)
        cases hi : (Int.ofNat (skb &&& mask) == Int.ofNat (target &&& mask))
        · rfl
        · exact absurd (beq_iff_eq.mp hi) hine
      · rw [beq_iff_eq.mp h]; exact congrArg (fun b => Except.ok (Val.bool b)) (beq_self_eq_true _)
    let mkS (stmt : Nat) (ls : List LocalSlot) : State :=
      { frames := [{ defId := 0, blockIdx := 1, stmtIdx := stmt, locals := ls }], mem := entryMemory }
    let l13 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate none, .immediate none, .dead, .dead, .dead, .dead]
    let l14 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate none, .immediate (some vS), .dead, .dead, .dead, .dead]
    let l15 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate none, .immediate (some vS), .immediate none, .dead, .dead, .dead]
    let l16 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate none, .immediate (some vS), .immediate (some vM), .dead, .dead, .dead]
    let l17 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate (some vSM), .immediate none, .immediate none, .dead, .dead, .dead]
    let l111 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate (some vSM), .dead, .dead, .immediate none, .immediate none, .dead]
    let l112 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate (some vSM), .dead, .dead, .immediate none, .immediate (some vT), .dead]
    let l113 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate (some vSM), .dead, .dead, .immediate none, .immediate (some vT), .immediate none]
    let l114 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate (some vSM), .dead, .dead, .immediate none, .immediate (some vT), .immediate (some vM)]
    let l115 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate (some vSM), .dead, .dead, .immediate (some vTM), .immediate none, .immediate none]
    let l117 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate (some vSM), .dead, .dead, .immediate (some vTM), .dead, .dead]
    let l118 : List LocalSlot := [.immediate (some (.bool ((skb &&& mask) == (target &&& mask)))), .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate none, .dead, .dead, .immediate none, .dead, .dead]
    let s13 := mkS 3 l13
    let s14 := mkS 4 l14
    let s15 := mkS 5 l15
    let s16 := mkS 6 l16
    let s17 := mkS 7 l17
    let s111 := mkS 11 l111
    let s112 := mkS 12 l112
    let s113 := mkS 13 l113
    let s114 := mkS 14 l114
    let s115 := mkS 15 l115
    let s117 := mkS 17 l117
    let s118 := mkS 18 l118
    have hE13 : evalStep (entryProgForBody Captured.program 0) 0 s13 = .step s14 := by
      change (match (if (!checkVal vS (.int .i32 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l14, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 4, locals := l }], mem := m }) = StepResult.step s14
      rw [hCS]; rfl
    have hE15 : evalStep (entryProgForBody Captured.program 0) 0 s15 = .step s16 := by
      change (match (if (!checkVal vM (.int .i32 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l16, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 6, locals := l }], mem := m }) = StepResult.step s16
      rw [hCM]; rfl
    have hE16 : evalStep (entryProgForBody Captured.program 0) 0 s16 = .step s17 := by
      change (match evalBinOp BinOp.bitAnd vS vM with
        | Except.ok v =>
          match (if (!checkVal v (.int .i32 false)) = true then Except.error FaultKind.unsupported
            else Except.ok ([.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
              .immediate none, .dead, .immediate (some v), .immediate none, .immediate none, .dead, .dead, .dead], entryMemory)) with
          | Except.error k => StepResult.fault k
          | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 7, locals := l }], mem := m }
        | Except.error k => StepResult.fault k) = StepResult.step s17
      rw [hAnd1]; dsimp only; rw [hCSM]; rfl
    have hE111 : evalStep (entryProgForBody Captured.program 0) 0 s111 = .step s112 := by
      change (match (if (!checkVal vT (.int .i32 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l112, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 12, locals := l }], mem := m }) = StepResult.step s112
      rw [hCT]; rfl
    have hE113 : evalStep (entryProgForBody Captured.program 0) 0 s113 = .step s114 := by
      change (match (if (!checkVal vM (.int .i32 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l114, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 14, locals := l }], mem := m }) = StepResult.step s114
      rw [hCM]; rfl
    have hE114 : evalStep (entryProgForBody Captured.program 0) 0 s114 = .step s115 := by
      change (match evalBinOp BinOp.bitAnd vT vM with
        | Except.ok v =>
          match (if (!checkVal v (.int .i32 false)) = true then Except.error FaultKind.unsupported
            else Except.ok ([.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
              .immediate none, .dead, .immediate (some vSM), .dead, .dead, .immediate (some v), .immediate none, .immediate none], entryMemory)) with
          | Except.error k => StepResult.fault k
          | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 15, locals := l }], mem := m }
        | Except.error k => StepResult.fault k) = StepResult.step s115
      rw [hAnd2]; dsimp only; rw [hCTM]; rfl
    have hE117 : evalStep (entryProgForBody Captured.program 0) 0 s117 = .step s118 := by
      change (match evalBinOp BinOp.eq vSM vTM with
        | Except.ok v =>
          if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
          else StepResult.step {
            frames := [{
              defId := 0, blockIdx := 1, stmtIdx := 18,
              locals := [.immediate (some v), .immediate (some vS), .immediate (some vT), .immediate (some vM),
                .immediate none, .dead, .immediate none, .dead, .dead, .immediate none, .dead, .dead]
            }],
            mem := entryMemory
          }
        | Except.error k => StepResult.fault k) = StepResult.step s118
      rw [hEq]; rfl
    change Anneal.Framework.StepWp.execStepPred _ _ _ 32 s13
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE13]; dsimp only
    change Anneal.Framework.StepWp.execStepPred _ _ _ 30 s15
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE15]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE16]; dsimp only
    change Anneal.Framework.StepWp.execStepPred _ _ _ 24 s111
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE111]; dsimp only
    change Anneal.Framework.StepWp.execStepPred _ _ _ 22 s113
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE113]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE114]; dsimp only
    let l116 : List LocalSlot := [.immediate none, .immediate (some vS), .immediate (some vT), .immediate (some vM),
      .immediate none, .dead, .immediate (some vSM), .dead, .dead, .immediate (some vTM), .immediate none, .dead]
    let s116 := mkS 16 l116
    have hE115 : evalStep (entryProgForBody Captured.program 0) 0 s115 = .step s116 := rfl
    have hE116 : evalStep (entryProgForBody Captured.program 0) 0 s116 = .step s117 := rfl
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE115]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE116]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE117]; dsimp only
    rfl

private theorem exact_behavior (skb target mask : Nat)
    (hs : skb < 2 ^ 32) (ht : target < 2 ^ 32) (hm : mask < 2 ^ 32) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := { args := [
      .scalar ⟨.i32, false, BitVec.ofNat 128 skb⟩,
      .scalar ⟨.i32, false, BitVec.ofNat 128 target⟩,
      .scalar ⟨.i32, false, BitVec.ofNat 128 mask⟩
    ] }
    let targetOut : TerminalOut := .returned ⟨.bool (expectedBypass skb target mask), ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = targetOut) ∧
      (¬ Diverges entry call) ∧ Behavior entry call targetOut := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [
        .scalar ⟨.i32, false, BitVec.ofNat 128 skb⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 target⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 mask⟩
      ] } 40
      (fun out => out = .returned ⟨.bool (expectedBypass skb target mask), ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_for_nat skb target mask hs ht hm))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem bypassMarkContract_holds : Spec.bypassMarkContract Captured.program := by
  intro skb target mask hs ht hm
  have ⟨hPost, hTerm, hBeh⟩ := exact_behavior skb target mask hs ht hm
  refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
  · exact ⟨expectedBypass skb target mask, hPost.2 out hOut, expectedBypass_valid skb target mask⟩
  · exact ⟨.returned ⟨.bool (expectedBypass skb target mask), ⟨[]⟩⟩,
      hBeh, ⟨expectedBypass skb target mask, rfl, expectedBypass_valid skb target mask⟩⟩

private theorem checkVal_not_i32 {a : Val} (h : ∀ sv, a ≠ .scalar sv) :
    checkVal a (.int .i32 false) = false := by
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

private theorem u32_of_checkArgsMatch_cons {a : Val} {rest : List Val} {tys : List MirTy}
    (h : checkArgsMatch (a :: rest) ((.int .i32 false) :: tys) = true) :
    ∃ n : Nat, n < 2 ^ 32 ∧ a = .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩ ∧ checkArgsMatch rest tys = true := by
  change (checkVal a (.int .i32 false) && checkArgsMatch rest tys) = true at h
  cases a with
  | scalar sv =>
    cases sv with
    | mk w s bits =>
      unfold checkVal Val.ty? ScalarVal.wf at h
      dsimp only at h
      cases hW : (truncateBits w bits == bits)
      · rw [hW] at h; cases h
      · rw [hW] at h
        cases w with
        | i32 =>
          cases s with
          | false =>
            have hTrunc : truncateBits .i32 bits = bits := beq_iff_eq.mp hW
            have hLt : bits.toNat < 2 ^ 32 := by
              have h' := congrArg BitVec.toNat hTrunc
              rw [toNat_truncateBits] at h'
              rw [← h']
              exact Nat.mod_lt _ (by decide)
            have hBitsEq : bits = BitVec.ofNat 128 bits.toNat := by
              apply bitVec_eq_of_toNat_eq
              rw [toNat_ofNat_128_of_lt bits.isLt]
            exact ⟨bits.toNat, hLt, by rw [← hBitsEq], h⟩
          | true => cases h
        | _ => cases h
  | _ =>
    rw [checkVal_not_i32 (fun _ heq => by cases heq)] at h
    cases h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, bypassMarkContract_holds⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.body_0 = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args hMatch _
    change checkArgsMatch args [.int .i32 false, .int .i32 false, .int .i32 false] = true at hMatch
    cases args with
    | nil => cases hMatch
    | cons a0 r0 =>
      have ⟨n0, hn0, h0, hr0⟩ := u32_of_checkArgsMatch_cons hMatch
      subst h0
      cases r0 with
      | nil => cases hr0
      | cons a1 r1 =>
        have ⟨n1, hn1, h1, hr1⟩ := u32_of_checkArgsMatch_cons hr0
        subst h1
        cases r1 with
        | nil => cases hr1
        | cons a2 r2 =>
          have ⟨n2, hn2, h2, hr2⟩ := u32_of_checkArgsMatch_cons hr1
          subst h2
          cases r2 with
          | cons _ _ => cases hr2
          | nil => exact (exact_behavior n0 n1 n2 hn0 hn1 hn2).1.1
  | succ _ => cases found

end Proof
