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

private def expectedAdmit (isCrit : Bool) (ab ac tc rc : Nat) : Bool :=
  if decide (ab ≥ tc) then false
  else if decide (ac ≥ tc - ab) then false
  else if isCrit then true
  else if decide (rc ≥ tc) then false
  else decide (ab < tc - rc)

private theorem expectedAdmit_valid (isCrit : Bool) (ab ac tc rc : Nat) :
    Spec.validDialAdmit isCrit ab ac tc rc (expectedAdmit isCrit ab ac tc rc) := by
  unfold Spec.validDialAdmit expectedAdmit
  cases h1 : decide (ab ≥ tc) with
  | true =>
    have hge : tc ≤ ab := of_decide_eq_true h1
    have hnot : ¬ (ab + ac < tc) := Nat.not_lt_of_ge (Nat.le_trans hge (Nat.le_add_right ab ac))
    cases isCrit <;> simp [h1, hnot]
  | false =>
    have hlt1 : ab < tc := Nat.lt_of_not_le (of_decide_eq_false h1)
    cases h2 : decide (ac ≥ tc - ab) with
    | true =>
      have hge2 : tc - ab ≤ ac := of_decide_eq_true h2
      have hsum : tc ≤ ab + ac := by
        have := Nat.add_le_add_left hge2 ab
        rw [Nat.add_sub_cancel' (Nat.le_of_lt hlt1)] at this
        exact this
      have hnot : ¬ (ab + ac < tc) := Nat.not_lt_of_ge hsum
      cases isCrit <;> simp [h1, h2, hnot]
    | false =>
      have hlt2 : ac < tc - ab := Nat.lt_of_not_le (of_decide_eq_false h2)
      have hsum : ab + ac < tc := by
        have := Nat.add_lt_add_left hlt2 ab
        rw [Nat.add_sub_cancel' (Nat.le_of_lt hlt1)] at this
        exact this
      cases isCrit with
      | true => simp [h1, h2, hsum]
      | false =>
        cases h3 : decide (rc ≥ tc) with
        | true =>
          have hge3 : tc ≤ rc := of_decide_eq_true h3
          have hsub0 : tc - rc = 0 := Nat.sub_eq_zero_of_le hge3
          simp [h1, h2, h3, hsub0]
        | false =>
          cases h4 : decide (ab < tc - rc) with
          | true => simp [h1, h2, h3, h4, hsum, of_decide_eq_true h4]
          | false => simp [h1, h2, h3, h4, of_decide_eq_false h4]

private theorem toNat_ofNat_128_of_lt {x : Nat} (hx : x < 2 ^ 128) :
    (BitVec.ofNat 128 x).toNat = x := by
  change x % 2 ^ 128 = x
  exact Nat.mod_eq_of_lt hx

private theorem truncate_i32_of_lt (x : Nat) (hlt : x < 2 ^ 32) :
    truncateBits .i32 (BitVec.ofNat 128 x) = BitVec.ofNat 128 x := by
  have hlt128 : x < 2 ^ 128 := Nat.lt_trans hlt (by decide)
  have hToNat : (BitVec.ofNat 128 x).toNat < intWidthModulus .i32 := by
    rw [toNat_ofNat_128_of_lt hlt128]; exact hlt
  exact truncateBits_of_toNat_lt hToNat

private theorem decode_i32_unsigned (x : Nat) (hlt : x < 2 ^ 32) :
    decodeScalar ⟨.i32, false, BitVec.ofNat 128 x⟩ = Int.ofNat x := by
  unfold decodeScalar; dsimp only
  rw [truncate_i32_of_lt x hlt, toNat_ofNat_128_of_lt (Nat.lt_trans hlt (by decide))]; rfl

private theorem checkVal_i32 (x : Nat) (hlt : x < 2 ^ 32) :
    checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 x⟩) (.int .i32 false) = true := by
  have hWf : ScalarVal.wf ⟨.i32, false, BitVec.ofNat 128 x⟩ = true := by
    unfold ScalarVal.wf; rw [truncate_i32_of_lt x hlt]; exact beq_self_eq_true _
  unfold checkVal Val.ty?; dsimp only; rw [hWf]; rfl

private theorem decide_int_ge (a b : Nat) :
    decide (Int.ofNat b ≤ Int.ofNat a) = decide (b ≤ a) := by
  cases h : decide (b ≤ a)
  · exact decide_eq_false (fun hle => absurd (Int.ofNat_le.mp hle) (of_decide_eq_false h))
  · exact decide_eq_true (Int.ofNat_le.mpr (of_decide_eq_true h))

private theorem decide_int_lt (a b : Nat) :
    decide (Int.ofNat a < Int.ofNat b) = decide (a < b) := by
  cases h : decide (a < b)
  · exact decide_eq_false (fun hlt => absurd (Int.ofNat_lt.mp hlt) (of_decide_eq_false h))
  · exact decide_eq_true (Int.ofNat_lt.mpr (of_decide_eq_true h))

private theorem bvOfInt_ofNat_128 (x : Nat) (hx : x < 2 ^ 128) :
    bvOfInt 128 (Int.ofNat x) = BitVec.ofNat 128 x := by
  unfold bvOfInt intEmod
  dsimp only
  change BitVec.ofNat 128 (x % 2 ^ 128) = BitVec.ofNat 128 x
  rw [Nat.mod_eq_of_lt hx]

private theorem evalSub_u32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hle : b ≤ a) :
    evalBinOp BinOp.sub
      (.scalar ⟨.i32, false, BitVec.ofNat 128 a⟩)
      (.scalar ⟨.i32, false, BitVec.ofNat 128 b⟩) =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 (a - b)⟩) := by
  have hlt : a - b < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  have hlt128 : a - b < 2 ^ 128 := Nat.lt_trans hlt (by decide)
  have hInt : Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := (Int.ofNat_sub hle).symm
  unfold evalBinOp
  dsimp only
  rw [decode_i32_unsigned a ha, decode_i32_unsigned b hb]
  unfold evalArithOp
  dsimp only
  rw [hInt]
  unfold truncateScalar
  dsimp only
  rw [bvOfInt_ofNat_128 (a - b) hlt128, truncate_i32_of_lt (a - b) hlt]
  simp [BinOp.isShift, IntWidth.beq, BinOp.isUnchecked, BinOp.isOverflowing]

set_option maxHeartbeats 1200000 in
private theorem exec_for_nat (isCrit : Bool) (ab ac tc rc : Nat)
    (hab : ab < 2 ^ 32) (hac : ac < 2 ^ 32) (htc : tc < 2 ^ 32) (hrc : rc < 2 ^ 32) :
    execProg (entryProgForBody Captured.program 0) 80
      { args := [
          .bool isCrit,
          .scalar ⟨.i32, false, BitVec.ofNat 128 ab⟩,
          .scalar ⟨.i32, false, BitVec.ofNat 128 ac⟩,
          .scalar ⟨.i32, false, BitVec.ofNat 128 tc⟩,
          .scalar ⟨.i32, false, BitVec.ofNat 128 rc⟩
        ] }
      (fun out => out = .returned ⟨.bool (expectedAdmit isCrit ab ac tc rc), ⟨[]⟩⟩) := by
  let vAb : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 ab⟩
  let vAc : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 ac⟩
  let vTc : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 tc⟩
  let vRc : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 rc⟩
  have hCAb : checkVal vAb (.int .i32 false) = true := checkVal_i32 ab hab
  have hCAc : checkVal vAc (.int .i32 false) = true := checkVal_i32 ac hac
  have hCTc : checkVal vTc (.int .i32 false) = true := checkVal_i32 tc htc
  have hCRc : checkVal vRc (.int .i32 false) = true := checkVal_i32 rc hrc
  let baseLocs : List LocalSlot := [
    .immediate none, .immediate (some (.bool isCrit)),
    .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
    .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
    .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  let mkS (bb stmt : Nat) (ls : List LocalSlot) : State :=
    { frames := [{ defId := 0, blockIdx := bb, stmtIdx := stmt, locals := ls }], mem := entryMemory }
  have hInit :
      initState (entryProgForBody Captured.program 0) { args := [.bool isCrit, vAb, vAc, vTc, vRc] } =
      .ok (mkS 0 0 baseLocs) := by
    change (if (!(true && (checkVal vAb (.int .i32 false) && (checkVal vAc (.int .i32 false) &&
      (checkVal vTc (.int .i32 false) && (checkVal vRc (.int .i32 false) && true)))))) = true
      then Except.error FaultKind.unsupported
      else Except.ok _) = _
    rw [hCAb, hCAc, hCTc, hCRc]; rfl
  let l03 : List LocalSlot := [
    .immediate none, .immediate (some (.bool isCrit)),
    .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
    .immediate (some .unit), .immediate none, .immediate none, .dead, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  let l04 : List LocalSlot := [
    .immediate none, .immediate (some (.bool isCrit)),
    .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
    .immediate (some .unit), .immediate none, .immediate (some vAb), .dead, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  let l05 : List LocalSlot := [
    .immediate none, .immediate (some (.bool isCrit)),
    .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
    .immediate (some .unit), .immediate none, .immediate (some vAb), .immediate none, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  let l06 : List LocalSlot := [
    .immediate none, .immediate (some (.bool isCrit)),
    .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
    .immediate (some .unit), .immediate none, .immediate (some vAb), .immediate (some vTc), .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  let l07 : List LocalSlot := [
    .immediate none, .immediate (some (.bool isCrit)),
    .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
    .immediate (some .unit), .immediate (some (.bool (decide (ab ≥ tc)))), .immediate none, .immediate none, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
  ]
  have hE03 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 0 3 l03) = .step (mkS 0 4 l04) := by
    change (match (if (!checkVal vAb (.int .i32 false)) = true then Except.error FaultKind.unsupported
      else Except.ok (l04, entryMemory)) with
      | Except.error k => StepResult.fault k
      | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := l }], mem := m }) = StepResult.step (mkS 0 4 l04)
    rw [hCAb]; rfl
  have hE05 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 0 5 l05) = .step (mkS 0 6 l06) := by
    change (match (if (!checkVal vTc (.int .i32 false)) = true then Except.error FaultKind.unsupported
      else Except.ok (l06, entryMemory)) with
      | Except.error k => StepResult.fault k
      | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := l }], mem := m }) = StepResult.step (mkS 0 6 l06)
    rw [hCTc]; rfl
  have hGeAbTc : evalBinOp BinOp.ge vAb vTc = .ok (.bool (decide (ab ≥ tc))) := by
    change Except.ok (Val.bool (decide (decodeScalar ⟨.i32, false, BitVec.ofNat 128 tc⟩ ≤ decodeScalar ⟨.i32, false, BitVec.ofNat 128 ab⟩))) = _
    rw [decode_i32_unsigned tc htc, decode_i32_unsigned ab hab, decide_int_ge]
  have hE06 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 0 6 l06) = .step (mkS 0 7 l07) := by
    change (match evalBinOp BinOp.ge vAb vTc with
      | Except.ok v =>
        if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
        else StepResult.step (mkS 0 7 (((l06.set 7 (.immediate (some v))).set 8 (.immediate none)).set 9 (.immediate none)))
      | Except.error k => StepResult.fault k) = StepResult.step (mkS 0 7 l07)
    rw [hGeAbTc]; rfl
  unfold execProg; rw [hInit]; dsimp only
  unfold execState execOutcomeState
  rw [Anneal.Framework.StepWp.execStepOutcome.eq_def]
  change Anneal.Framework.StepWp.execStepPred _ _ _ 77 (mkS 0 3 l03)
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE03]; dsimp only
  change Anneal.Framework.StepWp.execStepPred _ _ _ 75 (mkS 0 5 l05)
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE05]; dsimp only
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE06]; dsimp only
  cases h1 : decide (ab ≥ tc) with
  | true =>
    have hExp : expectedAdmit isCrit ab ac tc rc = false := by unfold expectedAdmit; simp [h1]
    rw [hExp]; dsimp only [l07]; rw [h1]; rfl
  | false =>
    dsimp only [l07]; rw [h1]
    have hAbLtTc : ab < tc := Nat.lt_of_not_le (of_decide_eq_false h1)
    have hRemLt : tc - ab < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le tc ab) htc
    let vRem : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 (tc - ab)⟩
    have hCRem : checkVal vRem (.int .i32 false) = true := checkVal_i32 (tc - ab) hRemLt
    let l28 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none, .immediate none,
      .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l29 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none, .immediate (some vAc),
      .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l211 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none, .immediate (some vAc),
      .immediate none, .immediate none, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l212 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none, .immediate (some vAc),
      .immediate none, .immediate (some vTc), .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l213 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none, .immediate (some vAc),
      .immediate none, .immediate (some vTc), .immediate none, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l214 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none, .immediate (some vAc),
      .immediate none, .immediate (some vTc), .immediate (some vAb), .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l215 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none,
      .immediate (some vAc), .immediate (some vRem), .immediate none, .immediate none,
      .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l216 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none,
      .immediate (some vAc), .immediate (some vRem), .immediate none, .dead,
      .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l217 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none,
      .immediate (some vAc), .immediate (some vRem), .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    let l218 : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate (some (.bool (decide (ac ≥ tc - ab)))),
      .immediate none, .immediate none, .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    have hE28 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 8 l28) = .step (mkS 2 9 l29) := by
      change (match (if (!checkVal vAc (.int .i32 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l29, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 9, locals := l }], mem := m }) = StepResult.step (mkS 2 9 l29)
      rw [hCAc]; rfl
    have hE211 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 11 l211) = .step (mkS 2 12 l212) := by
      change (match (if (!checkVal vTc (.int .i32 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l212, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 12, locals := l }], mem := m }) = StepResult.step (mkS 2 12 l212)
      rw [hCTc]; rfl
    have hE213 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 13 l213) = .step (mkS 2 14 l214) := by
      change (match (if (!checkVal vAb (.int .i32 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l214, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 14, locals := l }], mem := m }) = StepResult.step (mkS 2 14 l214)
      rw [hCAb]; rfl
    have hSub1 : evalBinOp BinOp.sub vTc vAb = .ok vRem := evalSub_u32 tc ab htc hab (Nat.le_of_lt hAbLtTc)
    let l214m : List LocalSlot := [
      .immediate none, .immediate (some (.bool isCrit)),
      .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
      .dead, .dead, .dead, .dead, .immediate none, .immediate (some .unit), .immediate none, .immediate (some vAc),
      .immediate none, .immediate none, .immediate none, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead
    ]
    have hRval1 : evalRvalue Captured.body_0.locals l214 entryMemory (.int .i32 false)
        (.binaryOp .sub (.move ⟨15, []⟩) (.move ⟨16, []⟩)) = .ok (vRem, l214m, entryMemory) := by
      change (match evalBinOp BinOp.sub vTc vAb with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, l214m, entryMemory)) = _
      rw [hSub1]
    have hE214 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 14 l214) = .step (mkS 2 15 l215) := by
      change (match evalRvalue Captured.body_0.locals l214 entryMemory (.int .i32 false)
          (.binaryOp .sub (.move ⟨15, []⟩) (.move ⟨16, []⟩)) with
        | Except.error k => StepResult.fault k
        | Except.ok (val, localsAfterRval, memAfterRval) =>
          match writePlace localsAfterRval memAfterRval 14 (.int .i32 false) val with
          | Except.error k => StepResult.fault k
          | Except.ok (l, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 2, stmtIdx := 15, locals := l }], mem := m } : State)) = _
      rw [hRval1]; dsimp only
      change (match (if (!checkVal vRem (.int .i32 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l215, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 2, stmtIdx := 15, locals := l }], mem := m } : State)) = _
      rw [hCRem]; rfl
    have hE215 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 15 l215) = .step (mkS 2 16 l216) := rfl
    have hE216 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 16 l216) = .step (mkS 2 17 l217) := rfl
    have hGeAcRem : evalBinOp BinOp.ge vAc vRem = .ok (.bool (decide (ac ≥ tc - ab))) := by
      change Except.ok (Val.bool (decide (decodeScalar ⟨.i32, false, BitVec.ofNat 128 (tc - ab)⟩ ≤ decodeScalar ⟨.i32, false, BitVec.ofNat 128 ac⟩))) = _
      rw [decode_i32_unsigned (tc - ab) hRemLt, decode_i32_unsigned ac hac, decide_int_ge]
    have hE217 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 17 l217) = .step (mkS 2 18 l218) := by
      change (match evalBinOp BinOp.ge vAc vRem with
        | Except.ok v =>
          if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
          else StepResult.step (mkS 2 18 (((l217.set 12 (.immediate (some v))).set 13 (.immediate none)).set 14 (.immediate none)))
        | Except.error k => StepResult.fault k) = StepResult.step (mkS 2 18 l218)
      rw [hGeAcRem]; rfl
    change Anneal.Framework.StepWp.execStepPred _ _ _ 64 (mkS 2 8 l28)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE28]; dsimp only
    change Anneal.Framework.StepWp.execStepPred _ _ _ 61 (mkS 2 11 l211)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE211]; dsimp only
    change Anneal.Framework.StepWp.execStepPred _ _ _ 59 (mkS 2 13 l213)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE213]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE214]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE215]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE216]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE217]; dsimp only
    cases h2 : decide (ac ≥ tc - ab) with
    | true =>
      have hExp : expectedAdmit isCrit ab ac tc rc = false := by
        unfold expectedAdmit; rw [h1, h2]; rfl
      rw [hExp]; dsimp only [l218]; rw [h2]; rfl
    | false =>
      dsimp only [l218]; rw [h2]
      cases isCrit with
      | true =>
        have hExp : expectedAdmit true ab ac tc rc = true := by
          unfold expectedAdmit; rw [h1, h2]; rfl
        rw [hExp]; rfl
      | false =>
        let l62 : List LocalSlot := [
          .immediate none, .immediate (some (.bool false)),
          .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
          .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
          .dead, .immediate none, .immediate none, .immediate none, .immediate none, .dead,
          .dead, .dead, .dead, .dead
        ]
        let l63 : List LocalSlot := [
          .immediate none, .immediate (some (.bool false)),
          .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
          .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
          .dead, .immediate none, .immediate none, .immediate none, .immediate (some vRc), .dead,
          .dead, .dead, .dead, .dead
        ]
        let l64 : List LocalSlot := [
          .immediate none, .immediate (some (.bool false)),
          .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
          .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
          .dead, .immediate none, .immediate none, .immediate none, .immediate (some vRc), .immediate none,
          .dead, .dead, .dead, .dead
        ]
        let l65 : List LocalSlot := [
          .immediate none, .immediate (some (.bool false)),
          .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
          .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
          .dead, .immediate none, .immediate none, .immediate none, .immediate (some vRc), .immediate (some vTc),
          .dead, .dead, .dead, .dead
        ]
        let l66 : List LocalSlot := [
          .immediate none, .immediate (some (.bool false)),
          .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
          .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
          .dead, .immediate none, .immediate none, .immediate (some (.bool (decide (rc ≥ tc)))), .immediate none, .immediate none,
          .dead, .dead, .dead, .dead
        ]
        have hE62 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 6 2 l62) = .step (mkS 6 3 l63) := by
          change (match (if (!checkVal vRc (.int .i32 false)) = true then Except.error FaultKind.unsupported
            else Except.ok (l63, entryMemory)) with
            | Except.error k => StepResult.fault k
            | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 3, locals := l }], mem := m }) = StepResult.step (mkS 6 3 l63)
          rw [hCRc]; rfl
        have hE64 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 6 4 l64) = .step (mkS 6 5 l65) := by
          change (match (if (!checkVal vTc (.int .i32 false)) = true then Except.error FaultKind.unsupported
            else Except.ok (l65, entryMemory)) with
            | Except.error k => StepResult.fault k
            | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 5, locals := l }], mem := m }) = StepResult.step (mkS 6 5 l65)
          rw [hCTc]; rfl
        have hGeRcTc : evalBinOp BinOp.ge vRc vTc = .ok (.bool (decide (rc ≥ tc))) := by
          change Except.ok (Val.bool (decide (decodeScalar ⟨.i32, false, BitVec.ofNat 128 tc⟩ ≤ decodeScalar ⟨.i32, false, BitVec.ofNat 128 rc⟩))) = _
          rw [decode_i32_unsigned tc htc, decode_i32_unsigned rc hrc, decide_int_ge]
        have hE65 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 6 5 l65) = .step (mkS 6 6 l66) := by
          change (match evalBinOp BinOp.ge vRc vTc with
            | Except.ok v =>
              if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
              else StepResult.step (mkS 6 6 (((l65.set 19 (.immediate (some v))).set 20 (.immediate none)).set 21 (.immediate none)))
            | Except.error k => StepResult.fault k) = StepResult.step (mkS 6 6 l66)
          rw [hGeRcTc]; rfl
        change Anneal.Framework.StepWp.execStepPred _ _ _ 43 (mkS 6 2 l62)
        rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE62]; dsimp only
        change Anneal.Framework.StepWp.execStepPred _ _ _ 41 (mkS 6 4 l64)
        rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE64]; dsimp only
        rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE65]; dsimp only
        cases h3 : decide (rc ≥ tc) with
        | true =>
          have hExp : expectedAdmit false ab ac tc rc = false := by
            unfold expectedAdmit; rw [h1, h2, h3]; rfl
          rw [hExp]; dsimp only [l66]; rw [h3]; rfl
        | false =>
          have hExp : expectedAdmit false ab ac tc rc = decide (ab < tc - rc) := by
            unfold expectedAdmit; rw [h1, h2, h3]; rfl
          rw [hExp]; dsimp only [l66]; rw [h3]
          have hRcLtTc : rc < tc := Nat.lt_of_not_le (of_decide_eq_false h3)
          have hBulkLt : tc - rc < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le tc rc) htc
          let vBulk : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 (tc - rc)⟩
          have hCBulk : checkVal vBulk (.int .i32 false) = true := checkVal_i32 (tc - rc) hBulkLt
          let l83 : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate none, .dead, .dead, .dead
          ]
          let l84 : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate (some vAb), .dead, .dead, .dead
          ]
          let l86 : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate (some vAb), .immediate none, .immediate none, .dead
          ]
          let l87 : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate (some vAb), .immediate none, .immediate (some vTc), .dead
          ]
          let l88 : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate (some vAb), .immediate none, .immediate (some vTc), .immediate none
          ]
          let l89 : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate (some vAb), .immediate none, .immediate (some vTc), .immediate (some vRc)
          ]
          let l810 : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate (some vAb), .immediate (some vBulk), .immediate none, .immediate none
          ]
          let l812 : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate (some vAb), .immediate (some vBulk), .dead, .dead
          ]
          let l813 : List LocalSlot := [
            .immediate (some (.bool (decide (ab < tc - rc)))), .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate none, .immediate none, .dead, .dead
          ]
          have hE83 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 8 3 l83) = .step (mkS 8 4 l84) := by
            change (match (if (!checkVal vAb (.int .i32 false)) = true then Except.error FaultKind.unsupported
              else Except.ok (l84, entryMemory)) with
              | Except.error k => StepResult.fault k
              | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 8, stmtIdx := 4, locals := l }], mem := m }) = StepResult.step (mkS 8 4 l84)
            rw [hCAb]; rfl
          have hE86 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 8 6 l86) = .step (mkS 8 7 l87) := by
            change (match (if (!checkVal vTc (.int .i32 false)) = true then Except.error FaultKind.unsupported
              else Except.ok (l87, entryMemory)) with
              | Except.error k => StepResult.fault k
              | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 8, stmtIdx := 7, locals := l }], mem := m }) = StepResult.step (mkS 8 7 l87)
            rw [hCTc]; rfl
          have hE88 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 8 8 l88) = .step (mkS 8 9 l89) := by
            change (match (if (!checkVal vRc (.int .i32 false)) = true then Except.error FaultKind.unsupported
              else Except.ok (l89, entryMemory)) with
              | Except.error k => StepResult.fault k
              | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 8, stmtIdx := 9, locals := l }], mem := m }) = StepResult.step (mkS 8 9 l89)
            rw [hCRc]; rfl
          have hSub2 : evalBinOp BinOp.sub vTc vRc = .ok vBulk := evalSub_u32 tc rc htc hrc (Nat.le_of_lt hRcLtTc)
          let l89m : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate (some vAb), .immediate none, .immediate none, .immediate none
          ]
          have hRval2 : evalRvalue Captured.body_0.locals l89 entryMemory (.int .i32 false)
              (.binaryOp .sub (.move ⟨24, []⟩) (.move ⟨25, []⟩)) = .ok (vBulk, l89m, entryMemory) := by
            change (match evalBinOp BinOp.sub vTc vRc with
              | Except.error k => Except.error k
              | Except.ok res => Except.ok (res, l89m, entryMemory)) = _
            rw [hSub2]
          have hE89 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 8 9 l89) = .step (mkS 8 10 l810) := by
            change (match evalRvalue Captured.body_0.locals l89 entryMemory (.int .i32 false)
                (.binaryOp .sub (.move ⟨24, []⟩) (.move ⟨25, []⟩)) with
              | Except.error k => StepResult.fault k
              | Except.ok (val, localsAfterRval, memAfterRval) =>
                match writePlace localsAfterRval memAfterRval 23 (.int .i32 false) val with
                | Except.error k => StepResult.fault k
                | Except.ok (l, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 8, stmtIdx := 10, locals := l }], mem := m } : State)) = _
            rw [hRval2]; dsimp only
            change (match (if (!checkVal vBulk (.int .i32 false)) = true then Except.error FaultKind.unsupported
              else Except.ok (l810, entryMemory)) with
              | Except.error k => StepResult.fault k
              | Except.ok (l, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 8, stmtIdx := 10, locals := l }], mem := m } : State)) = _
            rw [hCBulk]; rfl
          have hLtAbBulk : evalBinOp BinOp.lt vAb vBulk = .ok (.bool (decide (ab < tc - rc))) := by
            change Except.ok (Val.bool (decide (decodeScalar ⟨.i32, false, BitVec.ofNat 128 ab⟩ < decodeScalar ⟨.i32, false, BitVec.ofNat 128 (tc - rc)⟩))) = _
            rw [decode_i32_unsigned ab hab, decode_i32_unsigned (tc - rc) hBulkLt, decide_int_lt]
          have hE812 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 8 12 l812) = .step (mkS 8 13 l813) := by
            change (match evalBinOp BinOp.lt vAb vBulk with
              | Except.ok v =>
                if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
                else StepResult.step (mkS 8 13 (((l812.set 0 (.immediate (some v))).set 22 (.immediate none)).set 23 (.immediate none)))
              | Except.error k => StepResult.fault k) = StepResult.step (mkS 8 13 l813)
            rw [hLtAbBulk]; rfl
          change Anneal.Framework.StepWp.execStepPred _ _ _ 35 (mkS 8 3 l83)
          rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE83]; dsimp only
          change Anneal.Framework.StepWp.execStepPred _ _ _ 32 (mkS 8 6 l86)
          rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE86]; dsimp only
          change Anneal.Framework.StepWp.execStepPred _ _ _ 30 (mkS 8 8 l88)
          rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE88]; dsimp only
          rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE89]; dsimp only
          let l811 : List LocalSlot := [
            .immediate none, .immediate (some (.bool false)),
            .immediate (some vAb), .immediate (some vAc), .immediate (some vTc), .immediate (some vRc),
            .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead,
            .dead, .immediate none, .immediate none, .immediate none, .dead, .dead,
            .immediate (some vAb), .immediate (some vBulk), .immediate none, .dead
          ]
          have hE810 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 8 10 l810) = .step (mkS 8 11 l811) := rfl
          have hE811 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 8 11 l811) = .step (mkS 8 12 l812) := rfl
          rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE810]; dsimp only
          rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE811]; dsimp only
          rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE812]; dsimp only
          rfl

private theorem exact_behavior (isCrit : Bool) (ab ac tc rc : Nat)
    (hab : ab < 2 ^ 32) (hac : ac < 2 ^ 32) (htc : tc < 2 ^ 32) (hrc : rc < 2 ^ 32) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := { args := [
      .bool isCrit,
      .scalar ⟨.i32, false, BitVec.ofNat 128 ab⟩,
      .scalar ⟨.i32, false, BitVec.ofNat 128 ac⟩,
      .scalar ⟨.i32, false, BitVec.ofNat 128 tc⟩,
      .scalar ⟨.i32, false, BitVec.ofNat 128 rc⟩
    ] }
    let targetOut : TerminalOut := .returned ⟨.bool (expectedAdmit isCrit ab ac tc rc), ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = targetOut) ∧
      (¬ Diverges entry call) ∧ Behavior entry call targetOut := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [
        .bool isCrit,
        .scalar ⟨.i32, false, BitVec.ofNat 128 ab⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 ac⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 tc⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 rc⟩
      ] } 80
      (fun out => out = .returned ⟨.bool (expectedAdmit isCrit ab ac tc rc), ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_for_nat isCrit ab ac tc rc hab hac htc hrc))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem dialBudgetContract_holds : Spec.dialBudgetContract Captured.program := by
  intro isCrit ab ac tc rc hab hac htc hrc
  have ⟨hPost, hTerm, hBeh⟩ := exact_behavior isCrit ab ac tc rc hab hac htc hrc
  refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
  · exact ⟨expectedAdmit isCrit ab ac tc rc, hPost.2 out hOut, expectedAdmit_valid isCrit ab ac tc rc⟩
  · exact ⟨.returned ⟨.bool (expectedAdmit isCrit ab ac tc rc), ⟨[]⟩⟩,
      hBeh, ⟨expectedAdmit isCrit ab ac tc rc, rfl, expectedAdmit_valid isCrit ab ac tc rc⟩⟩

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

private theorem checkVal_not_i32 {a : Val} (h : ∀ sv, a ≠ .scalar sv) : checkVal a (.int .i32 false) = false := by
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

private theorem u32_of_cons {a : Val} {rest : List Val} {tys : List MirTy}
    (h : checkArgsMatch (a :: rest) ((.int .i32 false) :: tys) = true) :
    ∃ n : Nat, n < 2 ^ 32 ∧ a = .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩ ∧ checkArgsMatch rest tys = true := by
  change (checkVal a (.int .i32 false) && checkArgsMatch rest tys) = true at h
  cases a with
  | scalar sv =>
    cases sv with
    | mk w s bits =>
      unfold checkVal Val.ty? ScalarVal.wf at h; dsimp only at h
      cases hW : (truncateBits w bits == bits)
      · rw [hW] at h; cases h
      · rw [hW] at h
        cases w with
        | i32 =>
          cases s with
          | false =>
            have hTrunc : truncateBits .i32 bits = bits := beq_iff_eq.mp hW
            have hLt : bits.toNat < 2 ^ 32 := by
              have h' := congrArg BitVec.toNat hTrunc; rw [toNat_truncateBits] at h'; rw [← h']; exact Nat.mod_lt _ (by decide)
            have hBitsEq : bits = BitVec.ofNat 128 bits.toNat := by
              apply bitVec_eq_of_toNat_eq; rw [toNat_ofNat_128_of_lt bits.isLt]
            exact ⟨bits.toNat, hLt, by rw [← hBitsEq], h⟩
          | true => cases h
        | _ => cases h
  | _ => rw [checkVal_not_i32 (fun _ heq => by cases heq)] at h; cases h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, dialBudgetContract_holds⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.body_0 = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args hMatch _
    change checkArgsMatch args [MirTy.bool, .int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false] = true at hMatch
    cases args with
    | nil => cases hMatch
    | cons a0 r0 =>
      have ⟨b0, h0, hr0⟩ := bool_of_cons hMatch; subst h0
      cases r0 with
      | nil => cases hr0
      | cons a1 r1 =>
        have ⟨n1, hn1, h1, hr1⟩ := u32_of_cons hr0; subst h1
        cases r1 with
        | nil => cases hr1
        | cons a2 r2 =>
          have ⟨n2, hn2, h2, hr2⟩ := u32_of_cons hr1; subst h2
          cases r2 with
          | nil => cases hr2
          | cons a3 r3 =>
            have ⟨n3, hn3, h3, hr3⟩ := u32_of_cons hr2; subst h3
            cases r3 with
            | nil => cases hr3
            | cons a4 r4 =>
              have ⟨n4, hn4, h4, hr4⟩ := u32_of_cons hr3; subst h4
              cases r4 with
              | cons _ _ => cases hr4
              | nil => exact (exact_behavior b0 n1 n2 n3 n4 hn1 hn2 hn3 hn4).1.1
  | succ _ => cases found

end Proof
