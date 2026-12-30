module
prelude
import Init.Data.BitVec.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Int.Order
import Init.Data.Int.Lemmas
import Spec
public import Expected
import Anneal.MirWp
import Anneal.MirWp.Scalars

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private def expectedPick (inc : Bool) (v_p v_s : Nat) : Nat :=
  let vp := min v_p 1024
  let vs := min v_s 1024
  if inc then
    if decide (vs ≤ vp + 128) then 0 else 1
  else
    if decide (vp + 512 < vs) then 1 else 0

private theorem expectedPick_lt (inc : Bool) (v_p v_s : Nat) :
    expectedPick inc v_p v_s < 2 ^ 8 := by
  unfold expectedPick
  cases inc with
  | true => cases h : decide (min v_s 1024 ≤ min v_p 1024 + 128) <;> simp [h]
  | false => cases h : decide (min v_p 1024 + 512 < min v_s 1024) <;> simp [h]

private theorem expectedPick_valid (inc : Bool) (v_p v_s : Nat) :
    Spec.validPulseSelect inc v_p v_s (expectedPick inc v_p v_s) := by
  unfold Spec.validPulseSelect expectedPick
  cases inc with
  | true =>
    cases h : decide (min v_s 1024 ≤ min v_p 1024 + 128) with
    | true =>
      have hle : min v_s 1024 ≤ min v_p 1024 + 128 := of_decide_eq_true h
      simp [hle]
    | false =>
      have hnot : ¬ (min v_s 1024 ≤ min v_p 1024 + 128) := of_decide_eq_false h
      simp [hnot]
  | false =>
    cases h : decide (min v_p 1024 + 512 < min v_s 1024) with
    | true =>
      have hlt : min v_p 1024 + 512 < min v_s 1024 := of_decide_eq_true h
      simp [hlt]
    | false =>
      have hnot : ¬ (min v_p 1024 + 512 < min v_s 1024) := of_decide_eq_false h
      simp [hnot]

private theorem toNat_ofNat_128_of_lt {x : Nat} (hx : x < 2 ^ 128) :
    (BitVec.ofNat 128 x).toNat = x := by
  change x % 2 ^ 128 = x
  exact Nat.mod_eq_of_lt hx

private theorem truncate_i64_of_lt (x : Nat) (hlt : x < 2 ^ 64) :
    truncateBits .i64 (BitVec.ofNat 128 x) = BitVec.ofNat 128 x := by
  have hlt128 : x < 2 ^ 128 := Nat.lt_trans hlt (by decide)
  have hToNat : (BitVec.ofNat 128 x).toNat < intWidthModulus .i64 := by
    rw [toNat_ofNat_128_of_lt hlt128]; exact hlt
  exact truncateBits_of_toNat_lt hToNat

private theorem decode_i64_unsigned (x : Nat) (hlt : x < 2 ^ 64) :
    decodeScalar ⟨.i64, false, BitVec.ofNat 128 x⟩ = Int.ofNat x := by
  unfold decodeScalar; dsimp only
  rw [truncate_i64_of_lt x hlt, toNat_ofNat_128_of_lt (Nat.lt_trans hlt (by decide))]; rfl

private theorem checkVal_i64 (x : Nat) (hlt : x < 2 ^ 64) :
    checkVal (.scalar ⟨.i64, false, BitVec.ofNat 128 x⟩) (.int .i64 false) = true := by
  have hWf : ScalarVal.wf ⟨.i64, false, BitVec.ofNat 128 x⟩ = true := by
    unfold ScalarVal.wf; rw [truncate_i64_of_lt x hlt]; exact beq_self_eq_true _
  unfold checkVal Val.ty?; dsimp only; rw [hWf]; rfl

private theorem decide_int_ge (a b : Nat) :
    decide (Int.ofNat b ≤ Int.ofNat a) = decide (b ≤ a) := by
  cases h : decide (b ≤ a)
  · exact decide_eq_false (fun hle => absurd (Int.ofNat_le.mp hle) (of_decide_eq_false h))
  · exact decide_eq_true (Int.ofNat_le.mpr (of_decide_eq_true h))

private theorem decide_int_gt (a b : Nat) :
    decide (Int.ofNat b < Int.ofNat a) = decide (b < a) := by
  cases h : decide (b < a)
  · exact decide_eq_false (fun hlt => absurd (Int.ofNat_lt.mp hlt) (of_decide_eq_false h))
  · exact decide_eq_true (Int.ofNat_lt.mpr (of_decide_eq_true h))

private theorem bvOfInt_ofNat_128 (x : Nat) (hx : x < 2 ^ 128) :
    bvOfInt 128 (Int.ofNat x) = BitVec.ofNat 128 x := by
  unfold bvOfInt intEmod
  dsimp only
  change BitVec.ofNat 128 (x % 2 ^ 128) = BitVec.ofNat 128 x
  rw [Nat.mod_eq_of_lt hx]

private theorem evalAdd_u64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hsum : a + b < 2 ^ 64) :
    evalBinOp BinOp.add
      (.scalar ⟨.i64, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨.i64, false, BitVec.ofNat 128 b⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 (a + b)⟩) := by
  have hsum128 : a + b < 2 ^ 128 := Nat.lt_trans hsum (by decide)
  have hInt : Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) := rfl
  unfold evalBinOp; dsimp only
  rw [decode_i64_unsigned a ha, decode_i64_unsigned b hb]
  unfold evalArithOp; dsimp only
  rw [hInt]
  unfold truncateScalar; dsimp only
  rw [bvOfInt_ofNat_128 (a + b) hsum128, truncate_i64_of_lt (a + b) hsum]
  simp [BinOp.isShift, IntWidth.beq, BinOp.isUnchecked, BinOp.isOverflowing]

private theorem min_eq_left_of_le {a b : Nat} (h : a ≤ b) : min a b = a := by
  change (if a ≤ b then a else b) = a
  simp [h]

private theorem min_eq_right_of_le {a b : Nat} (h : b ≤ a) : min a b = b := by
  change (if a ≤ b then a else b) = b
  cases hle : decide (a ≤ b) with
  | true =>
    have hab : a ≤ b := of_decide_eq_true hle
    simp [Nat.le_antisymm hab h]
  | false =>
    have hnot : ¬ (a ≤ b) := of_decide_eq_false hle
    simp [hnot]

private noncomputable def mkS (b s : Nat) (locals : List LocalSlot) : State :=
  { frames := [{ defId := 0, blockIdx := b, stmtIdx := s, locals := locals }], mem := entryMemory }

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem exec_from_bb6 (inc : Bool) (v_p v_s vp vs : Nat)
    (hvp_le : vp ≤ 1024) (hvs_le : vs ≤ 1024)
    (hvp_eq : vp = min v_p 1024) (hvs_eq : vs = min v_s 1024) :
    let vP : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩
    let vS : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩
    let vVp : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 vp⟩
    let vVs : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 vs⟩
    let l6 : List LocalSlot := [
      .immediate none, .immediate (some (.bool inc)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .immediate none, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let outVal : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 (expectedPick inc v_p v_s)⟩
    execState (entryProgForBody Captured.program 0) 30 (mkS 6 0 l6)
      (fun o => o = .returned ⟨outVal, ⟨[]⟩⟩) := by
  intro vP vS vVp vVs l6 outVal
  have hvp_lt : vp < 2 ^ 64 := Nat.lt_of_le_of_lt hvp_le (by decide)
  have hvs_lt : vs < 2 ^ 64 := Nat.lt_of_le_of_lt hvs_le (by decide)
  have hCVp : checkVal vVp (.int .i64 false) = true := checkVal_i64 vp hvp_lt
  have hCVs : checkVal vVs (.int .i64 false) = true := checkVal_i64 vs hvs_lt
  unfold execState execOutcomeState
  rw [Anneal.Framework.StepWp.execStepOutcome.eq_def]
  cases inc with
  | true =>
    have hSumLt : vp + 128 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hvp_le 128) (by decide)
    let vSum : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 (vp + 128)⟩
    have hCSum : checkVal vSum (.int .i64 false) = true := checkVal_i64 (vp + 128) hSumLt
    have hAdd : evalBinOp BinOp.add vVp (.scalar ⟨.i64, false, BitVec.ofNat 128 128⟩) = .ok vSum :=
      evalAdd_u64 vp 128 hvp_lt (by decide) hSumLt
    have hGe : evalBinOp BinOp.ge vSum vVs = .ok (.bool (decide (vs ≤ vp + 128))) := by
      change Except.ok (Val.bool (decide (decodeScalar ⟨.i64, false, BitVec.ofNat 128 vs⟩ ≤
        decodeScalar ⟨.i64, false, BitVec.ofNat 128 (vp + 128)⟩))) = _
      rw [decode_i64_unsigned vs hvs_lt, decode_i64_unsigned (vp + 128) hSumLt, decide_int_ge]
    let l73 : List LocalSlot := [
      .immediate none, .immediate (some (.bool true)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .immediate none, .immediate none, .immediate none,
      .dead, .dead, .dead, .dead, .dead
    ]
    let l74 : List LocalSlot := [
      .immediate none, .immediate (some (.bool true)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .immediate none, .immediate none, .immediate (some vVp),
      .dead, .dead, .dead, .dead, .dead
    ]
    let l75 : List LocalSlot := [
      .immediate none, .immediate (some (.bool true)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .immediate none, .immediate (some vSum), .immediate none,
      .dead, .dead, .dead, .dead, .dead
    ]
    let l77 : List LocalSlot := [
      .immediate none, .immediate (some (.bool true)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .immediate none, .immediate (some vSum), .dead,
      .immediate none, .dead, .dead, .dead, .dead
    ]
    let l78 : List LocalSlot := [
      .immediate none, .immediate (some (.bool true)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .immediate none, .immediate (some vSum), .dead,
      .immediate (some vVs), .dead, .dead, .dead, .dead
    ]
    let l79 : List LocalSlot := [
      .immediate none, .immediate (some (.bool true)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .immediate (some (.bool (decide (vs ≤ vp + 128)))),
      .immediate none, .dead, .immediate none, .dead, .dead, .dead, .dead
    ]
    have hE73 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 7 3 l73) = .step (mkS 7 4 l74) := by
      change (match (if (!checkVal vVp (.int .i64 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l74, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 7, stmtIdx := 4, locals := l }], mem := m }) = StepResult.step (mkS 7 4 l74)
      rw [hCVp]; rfl
    let l74m : List LocalSlot := [
      .immediate none, .immediate (some (.bool true)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .immediate none, .immediate none, .immediate none,
      .dead, .dead, .dead, .dead, .dead
    ]
    have hRval74 : evalRvalue Captured.body_0.locals l74 entryMemory (.int .i64 false)
        (.binaryOp .add (.move ⟨13, []⟩) (.constant ⟨.int .i64 false, .scalar (BitVec.ofNat 128 128)⟩)) =
        .ok (vSum, l74m, entryMemory) := by
      change (match evalBinOp BinOp.add vVp (.scalar ⟨.i64, false, BitVec.ofNat 128 128⟩) with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, l74m, entryMemory)) = _
      rw [hAdd]
    have hE74 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 7 4 l74) = .step (mkS 7 5 l75) := by
      change (match evalRvalue Captured.body_0.locals l74 entryMemory (.int .i64 false)
          (.binaryOp .add (.move ⟨13, []⟩) (.constant ⟨.int .i64 false, .scalar (BitVec.ofNat 128 128)⟩)) with
        | Except.error k => StepResult.fault k
        | Except.ok (val, localsAfterRval, memAfterRval) =>
          match writePlace localsAfterRval memAfterRval 12 (.int .i64 false) val with
          | Except.error k => StepResult.fault k
          | Except.ok (l, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 7, stmtIdx := 5, locals := l }], mem := m } : State)) = _
      rw [hRval74]; dsimp only
      change (match (if (!checkVal vSum (.int .i64 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l75, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 7, stmtIdx := 5, locals := l }], mem := m } : State)) = _
      rw [hCSum]; rfl
    have hE77 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 7 7 l77) = .step (mkS 7 8 l78) := by
      change (match (if (!checkVal vVs (.int .i64 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l78, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 7, stmtIdx := 8, locals := l }], mem := m }) = StepResult.step (mkS 7 8 l78)
      rw [hCVs]; rfl
    have hE78 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 7 8 l78) = .step (mkS 7 9 l79) := by
      change (match evalBinOp BinOp.ge vSum vVs with
        | Except.ok v =>
          if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
          else StepResult.step (mkS 7 9 (((l78.set 11 (.immediate (some v))).set 12 (.immediate none)).set 14 (.immediate none)))
        | Except.error k => StepResult.fault k) = StepResult.step (mkS 7 9 l79)
      rw [hGe]; rfl
    change Anneal.Framework.StepWp.execStepPred _ _ _ 23 (mkS 7 3 l73)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE73]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE74]; dsimp only
    change Anneal.Framework.StepWp.execStepPred _ _ _ 19 (mkS 7 7 l77)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE77]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE78]; dsimp only
    cases hCmp : decide (vs ≤ vp + 128) with
    | true =>
      have hExp : expectedPick true v_p v_s = 0 := by unfold expectedPick; rw [← hvp_eq, ← hvs_eq]; simp [hCmp]
      dsimp only [outVal, l79]; rw [hExp, hCmp]; rfl
    | false =>
      have hExp : expectedPick true v_p v_s = 1 := by unfold expectedPick; rw [← hvp_eq, ← hvs_eq]; simp [hCmp]
      dsimp only [outVal, l79]; rw [hExp, hCmp]; rfl
  | false =>
    have hSumLt : vp + 512 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hvp_le 512) (by decide)
    let vSum : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 (vp + 512)⟩
    have hCSum : checkVal vSum (.int .i64 false) = true := checkVal_i64 (vp + 512) hSumLt
    have hAdd : evalBinOp BinOp.add vVp (.scalar ⟨.i64, false, BitVec.ofNat 128 512⟩) = .ok vSum :=
      evalAdd_u64 vp 512 hvp_lt (by decide) hSumLt
    have hGt : evalBinOp BinOp.gt vVs vSum = .ok (.bool (decide (vp + 512 < vs))) := by
      change Except.ok (Val.bool (decide (decodeScalar ⟨.i64, false, BitVec.ofNat 128 (vp + 512)⟩ <
        decodeScalar ⟨.i64, false, BitVec.ofNat 128 vs⟩))) = _
      rw [decode_i64_unsigned (vp + 512) hSumLt, decode_i64_unsigned vs hvs_lt, decide_int_gt]
    let l112 : List LocalSlot := [
      .immediate none, .immediate (some (.bool false)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead,
      .immediate none, .immediate none, .dead, .dead
    ]
    let l113 : List LocalSlot := [
      .immediate none, .immediate (some (.bool false)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead,
      .immediate none, .immediate (some vVs), .dead, .dead
    ]
    let l115 : List LocalSlot := [
      .immediate none, .immediate (some (.bool false)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead,
      .immediate none, .immediate (some vVs), .immediate none, .immediate none
    ]
    let l116 : List LocalSlot := [
      .immediate none, .immediate (some (.bool false)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead,
      .immediate none, .immediate (some vVs), .immediate none, .immediate (some vVp)
    ]
    let l117 : List LocalSlot := [
      .immediate none, .immediate (some (.bool false)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead,
      .immediate none, .immediate (some vVs), .immediate (some vSum), .immediate none
    ]
    let l118 : List LocalSlot := [
      .immediate none, .immediate (some (.bool false)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead,
      .immediate none, .immediate (some vVs), .immediate (some vSum), .dead
    ]
    let l119 : List LocalSlot := [
      .immediate none, .immediate (some (.bool false)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead,
      .immediate (some (.bool (decide (vp + 512 < vs)))), .immediate none, .immediate none, .dead
    ]
    have hE112 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 11 2 l112) = .step (mkS 11 3 l113) := by
      change (match (if (!checkVal vVs (.int .i64 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l113, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 11, stmtIdx := 3, locals := l }], mem := m }) = StepResult.step (mkS 11 3 l113)
      rw [hCVs]; rfl
    have hE115 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 11 5 l115) = .step (mkS 11 6 l116) := by
      change (match (if (!checkVal vVp (.int .i64 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l116, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 11, stmtIdx := 6, locals := l }], mem := m }) = StepResult.step (mkS 11 6 l116)
      rw [hCVp]; rfl
    let l116m : List LocalSlot := [
      .immediate none, .immediate (some (.bool false)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vVs), .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead,
      .immediate none, .immediate (some vVs), .immediate none, .immediate none
    ]
    have hRval116 : evalRvalue Captured.body_0.locals l116 entryMemory (.int .i64 false)
        (.binaryOp .add (.move ⟨18, []⟩) (.constant ⟨.int .i64 false, .scalar (BitVec.ofNat 128 512)⟩)) =
        .ok (vSum, l116m, entryMemory) := by
      change (match evalBinOp BinOp.add vVp (.scalar ⟨.i64, false, BitVec.ofNat 128 512⟩) with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, l116m, entryMemory)) = _
      rw [hAdd]
    have hE116 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 11 6 l116) = .step (mkS 11 7 l117) := by
      change (match evalRvalue Captured.body_0.locals l116 entryMemory (.int .i64 false)
          (.binaryOp .add (.move ⟨18, []⟩) (.constant ⟨.int .i64 false, .scalar (BitVec.ofNat 128 512)⟩)) with
        | Except.error k => StepResult.fault k
        | Except.ok (val, localsAfterRval, memAfterRval) =>
          match writePlace localsAfterRval memAfterRval 17 (.int .i64 false) val with
          | Except.error k => StepResult.fault k
          | Except.ok (l, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 11, stmtIdx := 7, locals := l }], mem := m } : State)) = _
      rw [hRval116]; dsimp only
      change (match (if (!checkVal vSum (.int .i64 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l117, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 11, stmtIdx := 7, locals := l }], mem := m } : State)) = _
      rw [hCSum]; rfl
    have hE117 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 11 7 l117) = .step (mkS 11 8 l118) := rfl
    have hE118 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 11 8 l118) = .step (mkS 11 9 l119) := by
      change (match evalBinOp BinOp.gt vVs vSum with
        | Except.ok v =>
          if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
          else StepResult.step (mkS 11 9 (((l118.set 15 (.immediate (some v))).set 16 (.immediate none)).set 17 (.immediate none)))
        | Except.error k => StepResult.fault k) = StepResult.step (mkS 11 9 l119)
      rw [hGt]; rfl
    change Anneal.Framework.StepWp.execStepPred _ _ _ 24 (mkS 11 2 l112)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE112]; dsimp only
    change Anneal.Framework.StepWp.execStepPred _ _ _ 21 (mkS 11 5 l115)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE115]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE116]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE117]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE118]; dsimp only
    cases hCmp : decide (vp + 512 < vs) with
    | true =>
      have hExp : expectedPick false v_p v_s = 1 := by unfold expectedPick; rw [← hvp_eq, ← hvs_eq]; simp [hCmp]
      dsimp only [outVal, l119]; rw [hExp, hCmp]; rfl
    | false =>
      have hExp : expectedPick false v_p v_s = 0 := by unfold expectedPick; rw [← hvp_eq, ← hvs_eq]; simp [hCmp]
      dsimp only [outVal, l119]; rw [hExp, hCmp]; rfl

set_option maxHeartbeats 1200000 in
private theorem exec_from_bb3 (inc : Bool) (v_p v_s vp : Nat)
    (hvs_lt : v_s < 2 ^ 64) (hvp_le : vp ≤ 1024) (hvp_eq : vp = min v_p 1024) :
    let vP : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩
    let vS : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩
    let vVp : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 vp⟩
    let l3 : List LocalSlot := [
      .immediate none, .immediate (some (.bool inc)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .immediate none, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let outVal : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 (expectedPick inc v_p v_s)⟩
    execState (entryProgForBody Captured.program 0) 40 (mkS 3 0 l3)
      (fun o => o = .returned ⟨outVal, ⟨[]⟩⟩) := by
  intro vP vS vVp l3 outVal
  have hCS : checkVal vS (.int .i64 false) = true := checkVal_i64 v_s hvs_lt
  have hGtS : evalBinOp BinOp.gt vS (.scalar ⟨.i64, false, BitVec.ofNat 128 1024⟩) = .ok (.bool (decide (1024 < v_s))) := by
    change Except.ok (Val.bool (decide (decodeScalar ⟨.i64, false, BitVec.ofNat 128 1024⟩ <
      decodeScalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩))) = _
    rw [decode_i64_unsigned 1024 (by decide), decode_i64_unsigned v_s hvs_lt, decide_int_gt]
  let l34 : List LocalSlot := [
    .immediate none, .immediate (some (.bool inc)),
    .immediate (some vP), .immediate (some vS),
    .immediate (some vVp), .dead, .dead,
    .immediate none, .immediate none, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  let l35 : List LocalSlot := [
    .immediate none, .immediate (some (.bool inc)),
    .immediate (some vP), .immediate (some vS),
    .immediate (some vVp), .dead, .dead,
    .immediate none, .immediate none, .immediate (some vS),
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  let l36 : List LocalSlot := [
    .immediate none, .immediate (some (.bool inc)),
    .immediate (some vP), .immediate (some vS),
    .immediate (some vVp), .dead, .dead,
    .immediate none, .immediate (some (.bool (decide (1024 < v_s)))), .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  have hE34 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 3 4 l34) = .step (mkS 3 5 l35) := by
    change (match (if (!checkVal vS (.int .i64 false)) = true then Except.error FaultKind.unsupported
      else Except.ok (l35, entryMemory)) with
      | Except.error k => StepResult.fault k
      | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 3, stmtIdx := 5, locals := l }], mem := m }) = StepResult.step (mkS 3 5 l35)
    rw [hCS]; rfl
  have hE35 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 3 5 l35) = .step (mkS 3 6 l36) := by
    change (match evalBinOp BinOp.gt vS (.scalar ⟨.i64, false, BitVec.ofNat 128 1024⟩) with
      | Except.ok v =>
        if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
        else StepResult.step (mkS 3 6 ((l35.set 8 (.immediate (some v))).set 9 (.immediate none)))
      | Except.error k => StepResult.fault k) = StepResult.step (mkS 3 6 l36)
    rw [hGtS]; rfl
  unfold execState execOutcomeState
  rw [Anneal.Framework.StepWp.execStepOutcome.eq_def]
  change Anneal.Framework.StepWp.execStepPred _ _ _ 36 (mkS 3 4 l34)
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE34]; dsimp only
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE35]; dsimp only
  cases hS : decide (1024 < v_s) with
  | true =>
    have hgt : 1024 < v_s := of_decide_eq_true hS
    have hmin : 1024 = min v_s 1024 := (min_eq_right_of_le (Nat.le_of_lt hgt)).symm
    dsimp only [l36]; rw [hS]
    have h6 := exec_from_bb6 inc v_p v_s vp 1024 hvp_le (Nat.le_refl 1024) hvp_eq hmin
    unfold execState execOutcomeState at h6
    rw [Anneal.Framework.StepWp.execStepOutcome.eq_def] at h6
    exact h6
  | false =>
    have hle : v_s ≤ 1024 := Nat.le_of_not_lt (of_decide_eq_false hS)
    have hmin : v_s = min v_s 1024 := (min_eq_left_of_le hle).symm
    dsimp only [l36]; rw [hS]
    let l51 : List LocalSlot := [
      .immediate none, .immediate (some (.bool inc)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate none, .immediate none, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l52 : List LocalSlot := [
      .immediate none, .immediate (some (.bool inc)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vVp), .dead, .dead,
      .immediate (some vS), .immediate none, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    have hE51 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 5 1 l51) = .step (mkS 5 2 l52) := by
      change (match (if (!checkVal vS (.int .i64 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l52, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 5, stmtIdx := 2, locals := l }], mem := m }) = StepResult.step (mkS 5 2 l52)
      rw [hCS]; rfl
    change Anneal.Framework.StepWp.execStepPred _ _ _ 32 (mkS 5 1 l51)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE51]; dsimp only
    have h6 := exec_from_bb6 inc v_p v_s vp v_s hvp_le hle hvp_eq hmin
    unfold execState execOutcomeState at h6
    rw [Anneal.Framework.StepWp.execStepOutcome.eq_def] at h6
    exact h6

set_option maxHeartbeats 1200000 in
private theorem exec_pulse_select (inc : Bool) (v_p v_s : Nat)
    (hvp_lt : v_p < 2 ^ 64) (hvs_lt : v_s < 2 ^ 64) :
    execProg (entryProgForBody Captured.program 0) 49
      { args := [
          .bool inc,
          .scalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩,
          .scalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩
        ] }
      (fun o => o = .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 (expectedPick inc v_p v_s)⟩, ⟨[]⟩⟩) := by
  let vP : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩
  let vS : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩
  have hCP : checkVal vP (.int .i64 false) = true := checkVal_i64 v_p hvp_lt
  have hCS : checkVal vS (.int .i64 false) = true := checkVal_i64 v_s hvs_lt
  have hGtP : evalBinOp BinOp.gt vP (.scalar ⟨.i64, false, BitVec.ofNat 128 1024⟩) = .ok (.bool (decide (1024 < v_p))) := by
    change Except.ok (Val.bool (decide (decodeScalar ⟨.i64, false, BitVec.ofNat 128 1024⟩ <
      decodeScalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩))) = _
    rw [decode_i64_unsigned 1024 (by decide), decode_i64_unsigned v_p hvp_lt, decide_int_gt]
  let baseLocs : List LocalSlot := [
    .immediate none, .immediate (some (.bool inc)),
    .immediate (some vP), .immediate (some vS),
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  have hInit :
      initState (entryProgForBody Captured.program 0) { args := [.bool inc, vP, vS] } =
      .ok (mkS 0 0 baseLocs) := by
    change (if (!(true && (checkVal vP (.int .i64 false) && (checkVal vS (.int .i64 false) && true)))) = true
      then Except.error FaultKind.unsupported
      else Except.ok _) = _
    rw [hCP, hCS]; rfl
  let l03 : List LocalSlot := [
    .immediate none, .immediate (some (.bool inc)),
    .immediate (some vP), .immediate (some vS),
    .immediate none, .immediate none, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  let l04 : List LocalSlot := [
    .immediate none, .immediate (some (.bool inc)),
    .immediate (some vP), .immediate (some vS),
    .immediate none, .immediate none, .immediate (some vP),
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  let l05 : List LocalSlot := [
    .immediate none, .immediate (some (.bool inc)),
    .immediate (some vP), .immediate (some vS),
    .immediate none, .immediate (some (.bool (decide (1024 < v_p)))), .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  have hE03 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 0 3 l03) = .step (mkS 0 4 l04) := by
    change (match (if (!checkVal vP (.int .i64 false)) = true then Except.error FaultKind.unsupported
      else Except.ok (l04, entryMemory)) with
      | Except.error k => StepResult.fault k
      | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := l }], mem := m }) = StepResult.step (mkS 0 4 l04)
    rw [hCP]; rfl
  have hE04 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 0 4 l04) = .step (mkS 0 5 l05) := by
    change (match evalBinOp BinOp.gt vP (.scalar ⟨.i64, false, BitVec.ofNat 128 1024⟩) with
      | Except.ok v =>
        if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
        else StepResult.step (mkS 0 5 ((l04.set 5 (.immediate (some v))).set 6 (.immediate none)))
      | Except.error k => StepResult.fault k) = StepResult.step (mkS 0 5 l05)
    rw [hGtP]; rfl
  unfold execProg; rw [hInit]; dsimp only
  unfold execState execOutcomeState
  rw [Anneal.Framework.StepWp.execStepOutcome.eq_def]
  change Anneal.Framework.StepWp.execStepPred _ _ _ 46 (mkS 0 3 l03)
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE03]; dsimp only
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE04]; dsimp only
  cases hP : decide (1024 < v_p) with
  | true =>
    have hgt : 1024 < v_p := of_decide_eq_true hP
    have hmin : 1024 = min v_p 1024 := (min_eq_right_of_le (Nat.le_of_lt hgt)).symm
    dsimp only [l05]; rw [hP]
    have h3 := exec_from_bb3 inc v_p v_s 1024 hvs_lt (Nat.le_refl 1024) hmin
    unfold execState execOutcomeState at h3
    rw [Anneal.Framework.StepWp.execStepOutcome.eq_def] at h3
    exact h3
  | false =>
    have hle : v_p ≤ 1024 := Nat.le_of_not_lt (of_decide_eq_false hP)
    have hmin : v_p = min v_p 1024 := (min_eq_left_of_le hle).symm
    dsimp only [l05]; rw [hP]
    let l21 : List LocalSlot := [
      .immediate none, .immediate (some (.bool inc)),
      .immediate (some vP), .immediate (some vS),
      .immediate none, .immediate none, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l22 : List LocalSlot := [
      .immediate none, .immediate (some (.bool inc)),
      .immediate (some vP), .immediate (some vS),
      .immediate (some vP), .immediate none, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    have hE21 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 1 l21) = .step (mkS 2 2 l22) := by
      change (match (if (!checkVal vP (.int .i64 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l22, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 2, locals := l }], mem := m }) = StepResult.step (mkS 2 2 l22)
      rw [hCP]; rfl
    change Anneal.Framework.StepWp.execStepPred _ _ _ 42 (mkS 2 1 l21)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE21]; dsimp only
    have h3 := exec_from_bb3 inc v_p v_s v_p hvs_lt hle hmin
    unfold execState execOutcomeState at h3
    rw [Anneal.Framework.StepWp.execStepOutcome.eq_def] at h3
    exact h3

private theorem exact_behavior (inc : Bool) (v_p v_s : Nat)
    (hvp_lt : v_p < 2 ^ 64) (hvs_lt : v_s < 2 ^ 64) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := {
      args := [
        .bool inc,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩
      ]
    }
    let targetOut : TerminalOut :=
      .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 (expectedPick inc v_p v_s)⟩, ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = targetOut) ∧
      (¬ Diverges entry call) ∧ Behavior entry call targetOut := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [
        .bool inc,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_p⟩,
        .scalar ⟨.i64, false, BitVec.ofNat 128 v_s⟩
      ] } 49
      (fun out => out = .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 (expectedPick inc v_p v_s)⟩, ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_pulse_select inc v_p v_s hvp_lt hvs_lt))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem pulseSelectContract_holds : Spec.pulseSelectContract Captured.program := by
  refine ⟨?_, ?_⟩
  · intro inc v_p v_s hvp hvs
    have ⟨hPost, hTerm, hBeh⟩ := exact_behavior inc v_p v_s hvp hvs
    refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
    · exact ⟨expectedPick inc v_p v_s, expectedPick_lt inc v_p v_s, hPost.2 out hOut, expectedPick_valid inc v_p v_s⟩
    · exact ⟨.returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 (expectedPick inc v_p v_s)⟩, ⟨[]⟩⟩,
        hBeh, ⟨expectedPick inc v_p v_s, expectedPick_lt inc v_p v_s, rfl, expectedPick_valid inc v_p v_s⟩⟩
  · intro v_p v_s p_fail p_ret hvp hvs hpf hpr hBehF hBehR ⟨hF1, hR0⟩
    have hPostF := (exact_behavior false v_p v_s hvp hvs).1.2 _ hBehF
    have hPostR := (exact_behavior true v_p v_s hvp hvs).1.2 _ hBehR
    have hValF : p_fail = expectedPick false v_p v_s := by
      have hBv := congrArg (fun o => match o with
        | .returned r => match r.ret with | .scalar sv => sv.bits.toNat | _ => 0
        | _ => 0) hPostF
      dsimp only at hBv
      rw [toNat_ofNat_128_of_lt (Nat.lt_trans hpf (by decide)),
          toNat_ofNat_128_of_lt (Nat.lt_trans (expectedPick_lt false v_p v_s) (by decide))] at hBv
      exact hBv
    have hValR : p_ret = expectedPick true v_p v_s := by
      have hBv := congrArg (fun o => match o with
        | .returned r => match r.ret with | .scalar sv => sv.bits.toNat | _ => 0
        | _ => 0) hPostR
      dsimp only at hBv
      rw [toNat_ofNat_128_of_lt (Nat.lt_trans hpr (by decide)),
          toNat_ofNat_128_of_lt (Nat.lt_trans (expectedPick_lt true v_p v_s) (by decide))] at hBv
      exact hBv
    have hValidF := (expectedPick_valid false v_p v_s).2
    have hValidR := (expectedPick_valid true v_p v_s).2
    rw [← hValF, hF1] at hValidF
    rw [← hValR, hR0] at hValidR
    have hGt : min v_p 1024 + 512 < min v_s 1024 := hValidF.mp rfl
    have hLe : min v_s 1024 ≤ min v_p 1024 + 128 := hValidR.mp rfl
    exact Nat.not_lt_of_ge (Nat.le_trans hLe (Nat.add_le_add_left (by decide) (min v_p 1024))) hGt

private theorem checkVal_not_bool {a : Val} (h : ∀ b, a ≠ .bool b) : checkVal a MirTy.bool = false := by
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
          | scalar sv => cases y with | bool _ => unfold checkVal Val.ty?; dsimp only; cases sv.wf <;> rfl | _ => rfl
          | _ => rfl
  | _ => rfl

private theorem checkVal_not_i64 {a : Val} (h : ∀ sv, a ≠ .scalar sv) : checkVal a (.int .i64 false) = false := by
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
          | scalar sv => cases y with | bool _ => unfold checkVal Val.ty?; dsimp only; cases sv.wf <;> rfl | _ => rfl
          | _ => rfl
  | _ => rfl

private theorem bool_of_cons {a : Val} {rest : List Val} {tys : List MirTy}
    (h : checkArgsMatch (a :: rest) (MirTy.bool :: tys) = true) :
    ∃ b : Bool, a = .bool b ∧ checkArgsMatch rest tys = true := by
  change (checkVal a MirTy.bool && checkArgsMatch rest tys) = true at h
  cases a with
  | bool b => exact ⟨b, rfl, h⟩
  | _ => rw [checkVal_not_bool (fun _ heq => by cases heq)] at h; cases h

private theorem u64_of_cons {a : Val} {rest : List Val} {tys : List MirTy}
    (h : checkArgsMatch (a :: rest) ((.int .i64 false) :: tys) = true) :
    ∃ n : Nat, n < 2 ^ 64 ∧ a = .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩ ∧ checkArgsMatch rest tys = true := by
  change (checkVal a (.int .i64 false) && checkArgsMatch rest tys) = true at h
  cases a with
  | scalar sv =>
    cases sv with
    | mk w s bits =>
      unfold checkVal Val.ty? ScalarVal.wf at h; dsimp only at h
      cases hW : (truncateBits w bits == bits)
      · rw [hW] at h; cases h
      · rw [hW] at h
        cases w with
        | i64 =>
          cases s with
          | false =>
            have hTrunc : truncateBits .i64 bits = bits := beq_iff_eq.mp hW
            have hLt : bits.toNat < 2 ^ 64 := by
              have h' := congrArg BitVec.toNat hTrunc; rw [toNat_truncateBits] at h'; rw [← h']; exact Nat.mod_lt _ (by decide)
            have hBitsEq : bits = BitVec.ofNat 128 bits.toNat := by
              apply bitVec_eq_of_toNat_eq; rw [toNat_ofNat_128_of_lt bits.isLt]
            exact ⟨bits.toNat, hLt, by rw [← hBitsEq], h⟩
          | true => cases h
        | _ => cases h
  | _ => rw [checkVal_not_i64 (fun _ heq => by cases heq)] at h; cases h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, pulseSelectContract_holds⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.body_0 = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args hMatch _
    change checkArgsMatch args [MirTy.bool, .int .i64 false, .int .i64 false] = true at hMatch
    cases args with
    | nil => cases hMatch
    | cons a0 r0 =>
      have ⟨b0, h0, hr0⟩ := bool_of_cons hMatch; subst h0
      cases r0 with
      | nil => cases hr0
      | cons a1 r1 =>
        have ⟨n1, hn1, h1, hr1⟩ := u64_of_cons hr0; subst h1
        cases r1 with
        | nil => cases hr1
        | cons a2 r2 =>
          have ⟨n2, hn2, h2, hr2⟩ := u64_of_cons hr1; subst h2
          cases r2 with
          | cons _ _ => cases hr2
          | nil => exact (exact_behavior b0 n1 n2 hn1 hn2).1.1
  | succ _ => cases found

end Proof
