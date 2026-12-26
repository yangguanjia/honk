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

private def expectedEmit (ht : Bool) (ev maxLv : Nat) (isTrans : Bool) (elapsed minInt : Nat) : Bool :=
  if !ht then false
  else if decide (ev > 4) || decide (maxLv > 4) then false
  else if decide (ev > maxLv) then false
  else if isTrans then true
  else decide (minInt > 0) && decide (elapsed ≥ minInt)

private theorem expectedEmit_valid (ht : Bool) (ev maxLv : Nat) (isTrans : Bool) (elapsed minInt : Nat) :
    Spec.validEmitLog ht ev maxLv isTrans elapsed minInt (expectedEmit ht ev maxLv isTrans elapsed minInt) := by
  unfold Spec.validEmitLog expectedEmit
  cases ht with
  | false => simp
  | true =>
    cases h1 : decide (ev > 4) with
    | true =>
      have hgt : ev > 4 := of_decide_eq_true h1
      simp [h1]; intro hle; exact absurd hle (Nat.not_le_of_gt hgt)
    | false =>
      have hev : ev ≤ 4 := Nat.le_of_not_gt (of_decide_eq_false h1)
      cases h2 : decide (maxLv > 4) with
      | true =>
        have hgt : maxLv > 4 := of_decide_eq_true h2
        simp [h1, h2]; intro _ hle; exact absurd hle (Nat.not_le_of_gt hgt)
      | false =>
        have hmax : maxLv ≤ 4 := Nat.le_of_not_gt (of_decide_eq_false h2)
        cases h3 : decide (ev > maxLv) with
        | true =>
          have hgt : ev > maxLv := of_decide_eq_true h3
          simp [h1, h2, h3]; intro _ _ hle; exact absurd hle (Nat.not_le_of_gt hgt)
        | false =>
          have hle : ev ≤ maxLv := Nat.le_of_not_gt (of_decide_eq_false h3)
          cases isTrans with
          | true => simp [h1, h2, h3, hev, hmax, hle]
          | false =>
            cases h4 : decide (minInt > 0) with
            | false =>
              have hnp : ¬ (0 < minInt) := of_decide_eq_false h4
              simp [h1, h2, h3, h4]; intro _ _ _ hpos; exact absurd hpos hnp
            | true =>
              have hpos : 0 < minInt := of_decide_eq_true h4
              cases h5 : decide (elapsed ≥ minInt) with
              | true =>
                have hge : minInt ≤ elapsed := of_decide_eq_true h5
                simp [h1, h2, h3, h4, h5, hev, hmax, hle, hpos, hge]
              | false =>
                have hnge : ¬ (minInt ≤ elapsed) := of_decide_eq_false h5
                simp [h1, h2, h3, h4, h5]; intro _ _ _ _; exact Nat.lt_of_not_le hnge

private theorem toNat_ofNat_128_of_lt {x : Nat} (hx : x < 2 ^ 128) :
    (BitVec.ofNat 128 x).toNat = x := by
  change x % 2 ^ 128 = x
  exact Nat.mod_eq_of_lt hx

private theorem truncate_i8_of_lt (x : Nat) (hlt : x < 2 ^ 8) :
    truncateBits .i8 (BitVec.ofNat 128 x) = BitVec.ofNat 128 x := by
  have hlt128 : x < 2 ^ 128 := Nat.lt_trans hlt (by decide)
  have hToNat : (BitVec.ofNat 128 x).toNat < intWidthModulus .i8 := by
    rw [toNat_ofNat_128_of_lt hlt128]; exact hlt
  exact truncateBits_of_toNat_lt hToNat

private theorem truncate_i64_of_lt (x : Nat) (hlt : x < 2 ^ 64) :
    truncateBits .i64 (BitVec.ofNat 128 x) = BitVec.ofNat 128 x := by
  have hlt128 : x < 2 ^ 128 := Nat.lt_trans hlt (by decide)
  have hToNat : (BitVec.ofNat 128 x).toNat < intWidthModulus .i64 := by
    rw [toNat_ofNat_128_of_lt hlt128]; exact hlt
  exact truncateBits_of_toNat_lt hToNat

private theorem decode_i8_unsigned (x : Nat) (hlt : x < 2 ^ 8) :
    decodeScalar ⟨.i8, false, BitVec.ofNat 128 x⟩ = Int.ofNat x := by
  unfold decodeScalar; dsimp only
  rw [truncate_i8_of_lt x hlt, toNat_ofNat_128_of_lt (Nat.lt_trans hlt (by decide))]; rfl

private theorem decode_i64_unsigned (x : Nat) (hlt : x < 2 ^ 64) :
    decodeScalar ⟨.i64, false, BitVec.ofNat 128 x⟩ = Int.ofNat x := by
  unfold decodeScalar; dsimp only
  rw [truncate_i64_of_lt x hlt, toNat_ofNat_128_of_lt (Nat.lt_trans hlt (by decide))]; rfl

private theorem checkVal_i8 (x : Nat) (hlt : x < 2 ^ 8) :
    checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 x⟩) (.int .i8 false) = true := by
  have hWf : ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 x⟩ = true := by
    unfold ScalarVal.wf; rw [truncate_i8_of_lt x hlt]; exact beq_self_eq_true _
  unfold checkVal Val.ty?; dsimp only; rw [hWf]; rfl

private theorem checkVal_i64 (x : Nat) (hlt : x < 2 ^ 64) :
    checkVal (.scalar ⟨.i64, false, BitVec.ofNat 128 x⟩) (.int .i64 false) = true := by
  have hWf : ScalarVal.wf ⟨.i64, false, BitVec.ofNat 128 x⟩ = true := by
    unfold ScalarVal.wf; rw [truncate_i64_of_lt x hlt]; exact beq_self_eq_true _
  unfold checkVal Val.ty?; dsimp only; rw [hWf]; rfl

private theorem decide_int_gt (a b : Nat) :
    decide (Int.ofNat a > Int.ofNat b) = decide (a > b) := by
  cases h : decide (a > b)
  · exact decide_eq_false (fun hgt => absurd (Int.ofNat_lt.mp hgt) (of_decide_eq_false h))
  · exact decide_eq_true (Int.ofNat_lt.mpr (of_decide_eq_true h))

private theorem decide_int_ge (a b : Nat) :
    decide (Int.ofNat b ≤ Int.ofNat a) = decide (b ≤ a) := by
  cases h : decide (b ≤ a)
  · exact decide_eq_false (fun hle => absurd (Int.ofNat_le.mp hle) (of_decide_eq_false h))
  · exact decide_eq_true (Int.ofNat_le.mpr (of_decide_eq_true h))

set_option maxHeartbeats 800000 in
private theorem exec_for_nat (ht : Bool) (ev maxLv : Nat) (isTrans : Bool) (elapsed minInt : Nat)
    (hev : ev < 2 ^ 8) (hmax : maxLv < 2 ^ 8) (hel : elapsed < 2 ^ 64) (hmin : minInt < 2 ^ 64) :
    execProg (entryProgForBody Captured.program 0) 64
      { args := [
          .bool ht,
          .scalar ⟨.i8, false, BitVec.ofNat 128 ev⟩,
          .scalar ⟨.i8, false, BitVec.ofNat 128 maxLv⟩,
          .bool isTrans,
          .scalar ⟨.i64, false, BitVec.ofNat 128 elapsed⟩,
          .scalar ⟨.i64, false, BitVec.ofNat 128 minInt⟩
        ] }
      (fun out => out = .returned ⟨.bool (expectedEmit ht ev maxLv isTrans elapsed minInt), ⟨[]⟩⟩) := by
  let vEv : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 ev⟩
  let vMax : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 maxLv⟩
  let vEl : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 elapsed⟩
  let vMin : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 minInt⟩
  have hCEv : checkVal vEv (.int .i8 false) = true := checkVal_i8 ev hev
  have hCMax : checkVal vMax (.int .i8 false) = true := checkVal_i8 maxLv hmax
  have hCEl : checkVal vEl (.int .i64 false) = true := checkVal_i64 elapsed hel
  have hCMin : checkVal vMin (.int .i64 false) = true := checkVal_i64 minInt hmin
  let baseLocs (b : Bool) : List LocalSlot := [
    .immediate none, .immediate (some (.bool b)), .immediate (some vEv), .immediate (some vMax),
    .immediate (some (.bool isTrans)), .immediate (some vEl), .immediate (some vMin),
    .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .immediate none,
    .dead, .dead, .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead
  ]
  let mkS (bb stmt : Nat) (ls : List LocalSlot) : State :=
    { frames := [{ defId := 0, blockIdx := bb, stmtIdx := stmt, locals := ls }], mem := entryMemory }
  have hInit :
      initState (entryProgForBody Captured.program 0)
        { args := [.bool ht, vEv, vMax, .bool isTrans, vEl, vMin] } =
      .ok (mkS 0 0 (baseLocs ht)) := by
    change (if (!(true && (checkVal vEv (.int .i8 false) && (checkVal vMax (.int .i8 false) &&
      (true && (checkVal vEl (.int .i64 false) && (checkVal vMin (.int .i64 false) && true))))))) = true
      then Except.error FaultKind.unsupported
      else Except.ok _) = _
    rw [hCEv, hCMax, hCEl, hCMin]; rfl
  cases ht with
  | false =>
    unfold execProg; rw [hInit]; rfl
  | true =>
    have hGtEv4 : evalBinOp BinOp.gt vEv (.scalar ⟨.i8, false, 4#128⟩) = .ok (.bool (decide (ev > 4))) := by
      change Except.ok (Val.bool (decide (decodeScalar ⟨.i8, false, BitVec.ofNat 128 ev⟩ > decodeScalar ⟨.i8, false, 4#128⟩))) = _
      rw [decode_i8_unsigned ev hev]; change Except.ok (Val.bool (decide (Int.ofNat ev > Int.ofNat 4))) = _
      rw [decide_int_gt]
    let l26 := ((baseLocs true).set 10 (.immediate (some .unit))).set 11 (.immediate none) |>.set 12 (.immediate none)
    let l27 := l26.set 12 (.immediate (some vEv))
    let l28 := (l27.set 11 (.immediate (some (.bool (decide (ev > 4)))))).set 12 (.immediate none)
    have hE26 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 6 l26) = .step (mkS 2 7 l27) := by
      change (match (if (!checkVal vEv (.int .i8 false)) = true then Except.error FaultKind.unsupported
        else Except.ok (l27, entryMemory)) with
        | Except.error k => StepResult.fault k
        | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 7, locals := l }], mem := m }) = StepResult.step (mkS 2 7 l27)
      rw [hCEv]; rfl
    have hE27 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 2 7 l27) = .step (mkS 2 8 l28) := by
      change (match evalBinOp BinOp.gt vEv (.scalar ⟨.i8, false, 4#128⟩) with
        | Except.ok v =>
          if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
          else StepResult.step (mkS 2 8 ((l27.set 11 (.immediate (some v))).set 12 (.immediate none)))
        | Except.error k => StepResult.fault k) = StepResult.step (mkS 2 8 l28)
      rw [hGtEv4]; rfl
    unfold execProg; rw [hInit]; dsimp only
    unfold execState execOutcomeState
    rw [Anneal.Framework.StepWp.execStepOutcome.eq_def]
    change Anneal.Framework.StepWp.execStepPred _ _ _ 54 (mkS 2 6 l26)
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE26]; dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE27]; dsimp only
    cases hEv4 : decide (ev > 4) with
    | true =>
      have hExp : expectedEmit true ev maxLv isTrans elapsed minInt = false := by
        unfold expectedEmit; simp [hEv4]
      rw [hExp]; dsimp only [l28]; rw [hEv4]; rfl
    | false =>
      dsimp only [l28]; rw [hEv4]
      have hGtMax4 : evalBinOp BinOp.gt vMax (.scalar ⟨.i8, false, 4#128⟩) = .ok (.bool (decide (maxLv > 4))) := by
        change Except.ok (Val.bool (decide (decodeScalar ⟨.i8, false, BitVec.ofNat 128 maxLv⟩ > decodeScalar ⟨.i8, false, 4#128⟩))) = _
        rw [decode_i8_unsigned maxLv hmax]; change Except.ok (Val.bool (decide (Int.ofNat maxLv > Int.ofNat 4))) = _
        rw [decide_int_gt]
      let l43 := (((baseLocs true).set 10 (.immediate (some .unit))).set 11 (.immediate none)).set 13 (.immediate none) |>.set 14 (.immediate none)
      let l44 := l43.set 14 (.immediate (some vMax))
      let l45 := (l44.set 13 (.immediate (some (.bool (decide (maxLv > 4)))))).set 14 (.immediate none)
      have hE43 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 4 3 l43) = .step (mkS 4 4 l44) := by
        change (match (if (!checkVal vMax (.int .i8 false)) = true then Except.error FaultKind.unsupported
          else Except.ok (l44, entryMemory)) with
          | Except.error k => StepResult.fault k
          | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 4, stmtIdx := 4, locals := l }], mem := m }) = StepResult.step (mkS 4 4 l44)
        rw [hCMax]; rfl
      have hE44 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 4 4 l44) = .step (mkS 4 5 l45) := by
        change (match evalBinOp BinOp.gt vMax (.scalar ⟨.i8, false, 4#128⟩) with
          | Except.ok v =>
            if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
            else StepResult.step (mkS 4 5 ((l44.set 13 (.immediate (some v))).set 14 (.immediate none)))
          | Except.error k => StepResult.fault k) = StepResult.step (mkS 4 5 l45)
        rw [hGtMax4]; rfl
      change Anneal.Framework.StepWp.execStepPred _ _ _ 48 (mkS 4 3 l43)
      rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE43]; dsimp only
      rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE44]; dsimp only
      cases hMax4 : decide (maxLv > 4) with
      | true =>
        have hExp : expectedEmit true ev maxLv isTrans elapsed minInt = false := by
          unfold expectedEmit; simp [hEv4, hMax4]
        rw [hExp]; dsimp only [l45]; rw [hMax4]; rfl
      | false =>
        dsimp only [l45]; rw [hMax4]
        have hGtEvMax : evalBinOp BinOp.gt vEv vMax = .ok (.bool (decide (ev > maxLv))) := by
          change Except.ok (Val.bool (decide (decodeScalar ⟨.i8, false, BitVec.ofNat 128 ev⟩ > decodeScalar ⟨.i8, false, BitVec.ofNat 128 maxLv⟩))) = _
          rw [decode_i8_unsigned ev hev, decode_i8_unsigned maxLv hmax, decide_int_gt]
        let l68 := (((baseLocs true).set 16 (.immediate (some .unit))).set 17 (.immediate none)).set 18 (.immediate none)
        let l69 := l68.set 18 (.immediate (some vEv))
        let l610 := l69.set 19 (.immediate none)
        let l611 := l610.set 19 (.immediate (some vMax))
        let l612 := ((l611.set 17 (.immediate (some (.bool (decide (ev > maxLv)))))).set 18 (.immediate none)).set 19 (.immediate none)
        have hE68 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 6 8 l68) = .step (mkS 6 9 l69) := by
          change (match (if (!checkVal vEv (.int .i8 false)) = true then Except.error FaultKind.unsupported
            else Except.ok (l69, entryMemory)) with
            | Except.error k => StepResult.fault k
            | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 9, locals := l }], mem := m }) = StepResult.step (mkS 6 9 l69)
          rw [hCEv]; rfl
        have hE610 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 6 10 l610) = .step (mkS 6 11 l611) := by
          change (match (if (!checkVal vMax (.int .i8 false)) = true then Except.error FaultKind.unsupported
            else Except.ok (l611, entryMemory)) with
            | Except.error k => StepResult.fault k
            | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 11, locals := l }], mem := m }) = StepResult.step (mkS 6 11 l611)
          rw [hCMax]; rfl
        have hE611 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 6 11 l611) = .step (mkS 6 12 l612) := by
          change (match evalBinOp BinOp.gt vEv vMax with
            | Except.ok v =>
              if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
              else StepResult.step (mkS 6 12 (((l611.set 17 (.immediate (some v))).set 18 (.immediate none)).set 19 (.immediate none)))
            | Except.error k => StepResult.fault k) = StepResult.step (mkS 6 12 l612)
          rw [hGtEvMax]; rfl
        change Anneal.Framework.StepWp.execStepPred _ _ _ 37 (mkS 6 8 l68)
        rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE68]; dsimp only
        change Anneal.Framework.StepWp.execStepPred _ _ _ 35 (mkS 6 10 l610)
        rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE610]; dsimp only
        rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE611]; dsimp only
        cases hEvMax : decide (ev > maxLv) with
        | true =>
          have hExp : expectedEmit true ev maxLv isTrans elapsed minInt = false := by
            unfold expectedEmit; simp [hEv4, hMax4, hEvMax]
          rw [hExp]; dsimp only [l612]; rw [hEvMax]; rfl
        | false =>
          dsimp only [l612]; rw [hEvMax]
          cases isTrans with
          | true =>
            have hExp : expectedEmit true ev maxLv true elapsed minInt = true := by
              unfold expectedEmit; simp [hEv4, hMax4, hEvMax]
            rw [hExp]; rfl
          | false =>
            have hGtMin0 : evalBinOp BinOp.gt vMin (.scalar ⟨.i64, false, 0#128⟩) = .ok (.bool (decide (minInt > 0))) := by
              change Except.ok (Val.bool (decide (decodeScalar ⟨.i64, false, BitVec.ofNat 128 minInt⟩ > decodeScalar ⟨.i64, false, 0#128⟩))) = _
              rw [decode_i64_unsigned minInt hmin]; change Except.ok (Val.bool (decide (Int.ofNat minInt > Int.ofNat 0))) = _
              rw [decide_int_gt]
            let l112 := (((baseLocs true).set 21 (.immediate none)).set 22 (.immediate none)).set 23 (.immediate none)
            let l113 := l112.set 23 (.immediate (some vMin))
            let l114 := (l113.set 22 (.immediate (some (.bool (decide (minInt > 0)))))).set 23 (.immediate none)
            have hE112 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 11 2 l112) = .step (mkS 11 3 l113) := by
              change (match (if (!checkVal vMin (.int .i64 false)) = true then Except.error FaultKind.unsupported
                else Except.ok (l113, entryMemory)) with
                | Except.error k => StepResult.fault k
                | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 11, stmtIdx := 3, locals := l }], mem := m }) = StepResult.step (mkS 11 3 l113)
              rw [hCMin]; rfl
            have hE113 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 11 3 l113) = .step (mkS 11 4 l114) := by
              change (match evalBinOp BinOp.gt vMin (.scalar ⟨.i64, false, 0#128⟩) with
                | Except.ok v =>
                  if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
                  else StepResult.step (mkS 11 4 ((l113.set 22 (.immediate (some v))).set 23 (.immediate none)))
                | Except.error k => StepResult.fault k) = StepResult.step (mkS 11 4 l114)
              rw [hGtMin0]; rfl
            change Anneal.Framework.StepWp.execStepPred _ _ _ 22 (mkS 11 2 l112)
            rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE112]; dsimp only
            rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE113]; dsimp only
            cases hMin0 : decide (minInt > 0) with
            | false =>
              have hExp : expectedEmit true ev maxLv false elapsed minInt = false := by
                unfold expectedEmit; simp [hEv4, hMax4, hEvMax, hMin0]
              rw [hExp]; dsimp only [l114]; rw [hMin0]; rfl
            | true =>
              have hExp : expectedEmit true ev maxLv false elapsed minInt = decide (elapsed ≥ minInt) := by
                unfold expectedEmit; simp [hEv4, hMax4, hEvMax, hMin0]
              rw [hExp]; dsimp only [l114]; rw [hMin0]
              have hGeElMin : evalBinOp BinOp.ge vEl vMin = .ok (.bool (decide (minInt ≤ elapsed))) := by
                change Except.ok (Val.bool (decide (decodeScalar ⟨.i64, false, BitVec.ofNat 128 minInt⟩ ≤ decodeScalar ⟨.i64, false, BitVec.ofNat 128 elapsed⟩))) = _
                rw [decode_i64_unsigned elapsed hel, decode_i64_unsigned minInt hmin, decide_int_ge]
              let l122 := (((baseLocs true).set 21 (.immediate none)).set 22 (.immediate none)).set 24 (.immediate none)
              let l123 := l122.set 24 (.immediate (some vEl))
              let l124 := l123.set 25 (.immediate none)
              let l125 := l124.set 25 (.immediate (some vMin))
              let l126 : List LocalSlot := [
                .immediate (some (.bool (decide (minInt ≤ elapsed)))), .immediate (some (.bool true)),
                .immediate (some vEv), .immediate (some vMax), .immediate (some (.bool false)),
                .immediate (some vEl), .immediate (some vMin),
                .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .immediate none,
                .dead, .dead, .dead, .dead, .immediate none,
                .immediate none, .immediate none, .dead, .immediate none, .immediate none
              ]
              have hE122 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 12 2 l122) = .step (mkS 12 3 l123) := by
                change (match (if (!checkVal vEl (.int .i64 false)) = true then Except.error FaultKind.unsupported
                  else Except.ok (l123, entryMemory)) with
                  | Except.error k => StepResult.fault k
                  | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 12, stmtIdx := 3, locals := l }], mem := m }) = StepResult.step (mkS 12 3 l123)
                rw [hCEl]; rfl
              have hE124 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 12 4 l124) = .step (mkS 12 5 l125) := by
                change (match (if (!checkVal vMin (.int .i64 false)) = true then Except.error FaultKind.unsupported
                  else Except.ok (l125, entryMemory)) with
                  | Except.error k => StepResult.fault k
                  | Except.ok (l, m) => StepResult.step { frames := [{ defId := 0, blockIdx := 12, stmtIdx := 5, locals := l }], mem := m }) = StepResult.step (mkS 12 5 l125)
                rw [hCMin]; rfl
              have hE125 : evalStep (entryProgForBody Captured.program 0) 0 (mkS 12 5 l125) = .step (mkS 12 6 l126) := by
                change (match evalBinOp BinOp.ge vEl vMin with
                  | Except.ok v =>
                    if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
                    else StepResult.step (mkS 12 6 (((l125.set 0 (.immediate (some v))).set 24 (.immediate none)).set 25 (.immediate none)))
                  | Except.error k => StepResult.fault k) = StepResult.step (mkS 12 6 l126)
                rw [hGeElMin]; rfl
              change Anneal.Framework.StepWp.execStepPred _ _ _ 17 (mkS 12 2 l122)
              rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE122]; dsimp only
              change Anneal.Framework.StepWp.execStepPred _ _ _ 15 (mkS 12 4 l124)
              rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE124]; dsimp only
              rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hE125]; dsimp only
              rfl

private theorem exact_behavior (ht : Bool) (ev maxLv : Nat) (isTrans : Bool) (elapsed minInt : Nat)
    (hev : ev < 2 ^ 8) (hmax : maxLv < 2 ^ 8) (hel : elapsed < 2 ^ 64) (hmin : minInt < 2 ^ 64) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := { args := [
      .bool ht,
      .scalar ⟨.i8, false, BitVec.ofNat 128 ev⟩,
      .scalar ⟨.i8, false, BitVec.ofNat 128 maxLv⟩,
      .bool isTrans,
      .scalar ⟨.i64, false, BitVec.ofNat 128 elapsed⟩,
      .scalar ⟨.i64, false, BitVec.ofNat 128 minInt⟩
    ] }
    let targetOut : TerminalOut := .returned ⟨.bool (expectedEmit ht ev maxLv isTrans elapsed minInt), ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = targetOut) ∧
      (¬ Diverges entry call) ∧ Behavior entry call targetOut := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [
        .bool ht,
        .scalar ⟨.i8, false, BitVec.ofNat 128 ev⟩,
        .scalar ⟨.i8, false, BitVec.ofNat 128 maxLv⟩,
        .bool isTrans,
        .scalar ⟨.i64, false, BitVec.ofNat 128 elapsed⟩,
        .scalar ⟨.i64, false, BitVec.ofNat 128 minInt⟩
      ] } 64
      (fun out => out = .returned ⟨.bool (expectedEmit ht ev maxLv isTrans elapsed minInt), ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_for_nat ht ev maxLv isTrans elapsed minInt hev hmax hel hmin))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem observabilityContract_holds : Spec.observabilityContract Captured.program := by
  intro ht ev maxLv isTrans elapsed minInt hev hmax hel hmin
  have ⟨hPost, hTerm, hBeh⟩ := exact_behavior ht ev maxLv isTrans elapsed minInt hev hmax hel hmin
  refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
  · exact ⟨expectedEmit ht ev maxLv isTrans elapsed minInt, hPost.2 out hOut,
      expectedEmit_valid ht ev maxLv isTrans elapsed minInt⟩
  · exact ⟨.returned ⟨.bool (expectedEmit ht ev maxLv isTrans elapsed minInt), ⟨[]⟩⟩,
      hBeh, ⟨expectedEmit ht ev maxLv isTrans elapsed minInt, rfl,
      expectedEmit_valid ht ev maxLv isTrans elapsed minInt⟩⟩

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

private theorem checkVal_not_scalar {a : Val} {w : IntWidth} (h : ∀ sv, a ≠ .scalar sv) :
    checkVal a (.int w false) = false := by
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

private theorem u8_of_cons {a : Val} {rest : List Val} {tys : List MirTy}
    (h : checkArgsMatch (a :: rest) ((.int .i8 false) :: tys) = true) :
    ∃ n : Nat, n < 2 ^ 8 ∧ a = .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩ ∧ checkArgsMatch rest tys = true := by
  change (checkVal a (.int .i8 false) && checkArgsMatch rest tys) = true at h
  cases a with
  | scalar sv =>
    cases sv with
    | mk w s bits =>
      unfold checkVal Val.ty? ScalarVal.wf at h; dsimp only at h
      cases hW : (truncateBits w bits == bits)
      · rw [hW] at h; cases h
      · rw [hW] at h
        cases w with
        | i8 =>
          cases s with
          | false =>
            have hTrunc : truncateBits .i8 bits = bits := beq_iff_eq.mp hW
            have hLt : bits.toNat < 2 ^ 8 := by
              have h' := congrArg BitVec.toNat hTrunc; rw [toNat_truncateBits] at h'; rw [← h']; exact Nat.mod_lt _ (by decide)
            have hBitsEq : bits = BitVec.ofNat 128 bits.toNat := by
              apply bitVec_eq_of_toNat_eq; rw [toNat_ofNat_128_of_lt bits.isLt]
            exact ⟨bits.toNat, hLt, by rw [← hBitsEq], h⟩
          | true => cases h
        | _ => cases h
  | _ => rw [checkVal_not_scalar (fun _ heq => by cases heq)] at h; cases h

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
  | _ => rw [checkVal_not_scalar (fun _ heq => by cases heq)] at h; cases h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, observabilityContract_holds⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.body_0 = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args hMatch _
    change checkArgsMatch args [MirTy.bool, .int .i8 false, .int .i8 false, MirTy.bool, .int .i64 false, .int .i64 false] = true at hMatch
    cases args with
    | nil => cases hMatch
    | cons a0 r0 =>
      have ⟨b0, h0, hr0⟩ := bool_of_cons hMatch; subst h0
      cases r0 with
      | nil => cases hr0
      | cons a1 r1 =>
        have ⟨n1, hn1, h1, hr1⟩ := u8_of_cons hr0; subst h1
        cases r1 with
        | nil => cases hr1
        | cons a2 r2 =>
          have ⟨n2, hn2, h2, hr2⟩ := u8_of_cons hr1; subst h2
          cases r2 with
          | nil => cases hr2
          | cons a3 r3 =>
            have ⟨b3, h3, hr3⟩ := bool_of_cons hr2; subst h3
            cases r3 with
            | nil => cases hr3
            | cons a4 r4 =>
              have ⟨n4, hn4, h4, hr4⟩ := u64_of_cons hr3; subst h4
              cases r4 with
              | nil => cases hr4
              | cons a5 r5 =>
                have ⟨n5, hn5, h5, hr5⟩ := u64_of_cons hr4; subst h5
                cases r5 with
                | cons _ _ => cases hr5
                | nil => exact (exact_behavior b0 n1 n2 b3 n4 n5 hn1 hn2 hn4 hn5).1.1
  | succ _ => cases found

end Proof
