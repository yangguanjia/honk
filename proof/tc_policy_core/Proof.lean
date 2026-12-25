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

/-- Exact mathematical delay returned by `backoff_delay_ms(r)` for any `r : Nat`. -/
private def expectedDelay : Nat → Nat
  | 0 => 10
  | 1 => 50
  | 2 => 200
  | 3 => 1000
  | 4 => 1000
  | _ + 5 => 60000

private theorem expectedDelay_valid (r : Nat) : Spec.validDelayFor r (expectedDelay r) := by
  cases r with
  | zero => exact ⟨fun _ => ⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
  | succ r => cases r with
    | zero => exact ⟨fun _ => ⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
    | succ r => cases r with
      | zero => exact ⟨fun _ => ⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
      | succ r => cases r with
        | zero => exact ⟨fun _ => ⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
        | succ r => cases r with
          | zero => exact ⟨fun _ => ⟨by decide, by decide⟩, fun h => absurd h (by decide)⟩
          | succ n =>
            exact ⟨fun h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 n)), fun _ => rfl⟩

private theorem expectedDelay_lt (r : Nat) : expectedDelay r < 2 ^ 64 := by
  cases r with
  | zero => decide
  | succ r => cases r with
    | zero => decide
    | succ r => cases r with
      | zero => decide
      | succ r => cases r with
        | zero => decide
        | succ r => cases r with
          | zero => decide
          | succ _ => change 60000 < 2 ^ 64; decide

private theorem expectedDelay_mono {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    expectedDelay r₁ ≤ expectedDelay r₂ := by
  cases r₁ with
  | zero =>
    cases r₂ with
    | zero => decide
    | succ r₂ => cases r₂ with
      | zero => decide
      | succ r₂ => cases r₂ with
        | zero => decide
        | succ r₂ => cases r₂ with
          | zero => decide
          | succ r₂ => cases r₂ with
            | zero => decide
            | succ _ => change 10 ≤ 60000; decide
  | succ r₁ => cases r₁ with
    | zero =>
      cases r₂ with
      | zero => cases h
      | succ r₂ => cases r₂ with
        | zero => decide
        | succ r₂ => cases r₂ with
          | zero => decide
          | succ r₂ => cases r₂ with
            | zero => decide
            | succ r₂ => cases r₂ with
              | zero => decide
              | succ _ => change 50 ≤ 60000; decide
    | succ r₁ => cases r₁ with
      | zero =>
        cases r₂ with
        | zero => cases h
        | succ r₂ => cases r₂ with
          | zero => exact absurd h (by decide)
          | succ r₂ => cases r₂ with
            | zero => decide
            | succ r₂ => cases r₂ with
              | zero => decide
              | succ r₂ => cases r₂ with
                | zero => decide
                | succ _ => change 200 ≤ 60000; decide
      | succ r₁ => cases r₁ with
        | zero =>
          cases r₂ with
          | zero => exact absurd h (by decide)
          | succ r₂ => cases r₂ with
            | zero => exact absurd h (by decide)
            | succ r₂ => cases r₂ with
              | zero => exact absurd h (by decide)
              | succ r₂ => cases r₂ with
                | zero => decide
                | succ r₂ => cases r₂ with
                  | zero => decide
                  | succ _ => change 1000 ≤ 60000; decide
        | succ r₁ => cases r₁ with
          | zero =>
            cases r₂ with
            | zero => exact absurd h (by decide)
            | succ r₂ => cases r₂ with
              | zero => exact absurd h (by decide)
              | succ r₂ => cases r₂ with
                | zero => exact absurd h (by decide)
                | succ r₂ => cases r₂ with
                  | zero => exact absurd h (by decide)
                  | succ r₂ => cases r₂ with
                    | zero => decide
                    | succ _ => change 1000 ≤ 60000; decide
          | succ n₁ =>
            cases r₂ with
            | zero =>
              have h1 : 5 ≤ n₁ + 5 := Nat.le_add_left 5 n₁
              exact absurd (Nat.le_trans h1 h) (by decide)
            | succ r₂ => cases r₂ with
              | zero =>
                have h1 : 5 ≤ n₁ + 5 := Nat.le_add_left 5 n₁
                exact absurd (Nat.le_trans h1 h) (by decide)
              | succ r₂ => cases r₂ with
                | zero =>
                  have h1 : 5 ≤ n₁ + 5 := Nat.le_add_left 5 n₁
                  exact absurd (Nat.le_trans h1 h) (by decide)
                | succ r₂ => cases r₂ with
                  | zero =>
                    have h1 : 5 ≤ n₁ + 5 := Nat.le_add_left 5 n₁
                    exact absurd (Nat.le_trans h1 h) (by decide)
                  | succ r₂ => cases r₂ with
                    | zero =>
                      have h1 : 5 ≤ n₁ + 5 := Nat.le_add_left 5 n₁
                      exact absurd (Nat.le_trans h1 h) (by decide)
                    | succ _ => change 60000 ≤ 60000; decide

private theorem toNat_ofNat_128_of_lt {x : Nat} (hx : x < 2 ^ 128) :
    (BitVec.ofNat 128 x).toNat = x := by
  change x % 2 ^ 128 = x
  exact Nat.mod_eq_of_lt hx

private theorem truncate_i8_of_lt (r : Nat) (hlt : r < 256) :
    truncateBits .i8 (BitVec.ofNat 128 r) = BitVec.ofNat 128 r := by
  have hlt128 : r < 2 ^ 128 := Nat.lt_trans hlt (by decide)
  have hToNat : (BitVec.ofNat 128 r).toNat < intWidthModulus .i8 := by
    rw [toNat_ofNat_128_of_lt hlt128]
    exact hlt
  exact truncateBits_of_toNat_lt hToNat

private theorem decode_i8_unsigned (r : Nat) (hlt : r < 256) :
    decodeScalar ⟨.i8, false, BitVec.ofNat 128 r⟩ = Int.ofNat r := by
  unfold decodeScalar
  dsimp only
  rw [truncate_i8_of_lt r hlt, toNat_ofNat_128_of_lt (Nat.lt_trans hlt (by decide))]
  rfl

/-- Prove `execProg` for every `r < 256`: `r ∈ 0..4` by `rfl`, `5 ≤ r < 256` symbolically. -/
private theorem exec_for_nat :
    ∀ r : Nat, r < 256 →
      execProg (entryProgForBody Captured.program 0) 20
        { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 r⟩] }
        (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay r)⟩, ⟨[]⟩⟩) := by
  intro r hr
  match r with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 =>
    have hTrunc : truncateBits .i8 (BitVec.ofNat 128 (n + 5)) = BitVec.ofNat 128 (n + 5) :=
      truncate_i8_of_lt (n + 5) hr
    have hWf : ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩ = true := by
      unfold ScalarVal.wf
      rw [hTrunc]
      exact beq_self_eq_true _
    have hDec : decodeScalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩ = Int.ofNat (n + 5) :=
      decode_i8_unsigned (n + 5) hr
    have hDec5 : decodeScalar ⟨.i8, false, 5#128⟩ = Int.ofNat 5 := rfl
    have hLe : decide (decodeScalar ⟨.i8, false, 5#128⟩ ≤
        decodeScalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩) = true := by
      rw [hDec, hDec5]
      exact decide_eq_true (Int.ofNat_le.mpr (Nat.le_add_left 5 n))
    have hCheck : checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩) (.int .i8 false) = true := by
      unfold checkVal Val.ty?
      dsimp only
      rw [hWf]
      rfl
    unfold execProg
    have hInit :
        initState (entryProgForBody Captured.program 0)
          { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩] } =
        .ok {
          frames := [{
            defId := 0, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)),
              .dead, .dead, .dead, .immediate none
            ]
          }],
          mem := entryMemory
        } := by
      change (if (!(checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩) (.int .i8 false) && true)) = true
        then Except.error FaultKind.unsupported
        else Except.ok _) = _
      rw [hCheck]
      rfl
    have hGe : evalBinOp BinOp.ge (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)
        (.scalar ⟨.i8, false, 5#128⟩) = .ok (.bool true) := by
      change Except.ok (Val.bool (decide (decodeScalar ⟨.i8, false, 5#128⟩ ≤
          decodeScalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩))) = .ok (.bool true)
      rw [hLe]
    rw [hInit]
    dsimp only
    let s3 : State := {
      frames := [{
        defId := 0, blockIdx := 0, stmtIdx := 3,
        locals := [
          .immediate none,
          .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)),
          .immediate (some .unit),
          .immediate none,
          .immediate none,
          .immediate none
        ]
      }],
      mem := entryMemory
    }
    let s4 : State := {
      frames := [{
        defId := 0, blockIdx := 0, stmtIdx := 4,
        locals := [
          .immediate none,
          .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)),
          .immediate (some .unit),
          .immediate none,
          .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)),
          .immediate none
        ]
      }],
      mem := entryMemory
    }
    let s5 : State := {
      frames := [{
        defId := 0, blockIdx := 0, stmtIdx := 5,
        locals := [
          .immediate none,
          .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)),
          .immediate (some .unit),
          .immediate (some (.bool true)),
          .immediate none,
          .immediate none
        ]
      }],
      mem := entryMemory
    }
    have hEval3 : evalStep (entryProgForBody Captured.program 0) 0 s3 = .step s4 := by
      change (match (if (!checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩) (.int .i8 false)) = true
          then Except.error FaultKind.unsupported
          else Except.ok (
            [
              .immediate none,
              .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)),
              .immediate (some .unit),
              .immediate none,
              .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)),
              .immediate none
            ],
            entryMemory
          )) with
        | Except.error k => StepResult.fault k
        | Except.ok (localsAfterWrite, memAfterWrite) =>
          StepResult.step {
            frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := localsAfterWrite }],
            mem := memAfterWrite
          }) = StepResult.step s4
      rw [hCheck]
      rfl
    have hEval4 : evalStep (entryProgForBody Captured.program 0) 0 s4 = .step s5 := by
      change (match evalBinOp BinOp.ge (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)
          (.scalar ⟨.i8, false, 5#128⟩) with
        | Except.ok v =>
          if (!checkVal v MirTy.bool) = true then StepResult.fault FaultKind.unsupported
          else StepResult.step {
            frames := [{
              defId := 0, blockIdx := 0, stmtIdx := 5,
              locals := [
                .immediate none,
                .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (n + 5)⟩)),
                .immediate (some .unit),
                .immediate (some v),
                .immediate none,
                .immediate none
              ]
            }],
            mem := entryMemory
          }
        | Except.error k => StepResult.fault k) = StepResult.step s5
      rw [hGe]
      rfl
    change execState (entryProgForBody Captured.program 0) 17 s3
      (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay (n + 5))⟩, ⟨[]⟩⟩)
    unfold execState execOutcomeState
    rw [Anneal.Framework.StepWp.execStepOutcome.eq_def]
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hEval3]
    dsimp only
    rw [Anneal.Framework.StepWp.execStepPred_succ_iff, hEval4]
    rfl

private theorem exact_behavior (r : Nat) (hr : r < 256) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 r⟩] }
    let target : TerminalOut := .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay r)⟩, ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = target) ∧
      (¬ Diverges entry call) ∧ Behavior entry call target := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 r⟩] } 20
      (fun out => out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay r)⟩, ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_for_nat r hr))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem backoffContract_holds : Spec.backoffContract Captured.program := by
  refine ⟨?_, ?_⟩
  · intro r hr
    have ⟨hPost, hTerm, hBeh⟩ := exact_behavior r hr
    refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
    · have hEq : out = .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay r)⟩, ⟨[]⟩⟩ :=
        hPost.2 out hOut
      exact ⟨expectedDelay r, expectedDelay_lt r, hEq, expectedDelay_valid r⟩
    · exact ⟨.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (expectedDelay r)⟩, ⟨[]⟩⟩,
        hBeh, ⟨expectedDelay r, expectedDelay_lt r, rfl, expectedDelay_valid r⟩⟩
  · intro r₁ r₂ d₁ d₂ hr₁ hr₂ hd₁ hd₂ hle hBeh₁ hBeh₂
    have hEq₁ := (exact_behavior r₁ hr₁).1.2 _ hBeh₁
    have hEq₂ := (exact_behavior r₂ hr₂).1.2 _ hBeh₂
    have hBv₁ : BitVec.ofNat 128 d₁ = BitVec.ofNat 128 (expectedDelay r₁) := by
      injection hEq₁ with hOut₁
      injection hOut₁ with hVal₁
      injection hVal₁ with hSc₁
      injection hSc₁
    have hBv₂ : BitVec.ofNat 128 d₂ = BitVec.ofNat 128 (expectedDelay r₂) := by
      injection hEq₂ with hOut₂
      injection hOut₂ with hVal₂
      injection hVal₂ with hSc₂
      injection hSc₂
    have hMod₁ : d₁ = expectedDelay r₁ := by
      have h := congrArg BitVec.toNat hBv₁
      rw [toNat_ofNat_128_of_lt (Nat.lt_trans hd₁ (by decide)),
          toNat_ofNat_128_of_lt (Nat.lt_trans (expectedDelay_lt r₁) (by decide))] at h
      exact h
    have hMod₂ : d₂ = expectedDelay r₂ := by
      have h := congrArg BitVec.toNat hBv₂
      rw [toNat_ofNat_128_of_lt (Nat.lt_trans hd₂ (by decide)),
          toNat_ofNat_128_of_lt (Nat.lt_trans (expectedDelay_lt r₂) (by decide))] at h
      exact h
    rw [hMod₁, hMod₂]
    exact expectedDelay_mono hle

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, backoffContract_holds⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.body_0 = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args hMatch _
    cases args with
    | nil => cases hMatch
    | cons a rest =>
      cases rest with
      | cons b rest' =>
        change (checkVal a (.int .i8 false) && false) = true at hMatch
        cases hC : checkVal a (.int .i8 false) <;> rw [hC] at hMatch <;> cases hMatch
      | nil =>
        change (checkVal a (.int .i8 false) && true) = true at hMatch
        cases a with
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
                  have hLt : bits.toNat < 256 := by
                    have h := congrArg BitVec.toNat hTrunc
                    rw [toNat_truncateBits] at h
                    rw [← h]
                    exact Nat.mod_lt _ (by decide)
                  have hBitsEq : bits = BitVec.ofNat 128 bits.toNat := by
                    apply bitVec_eq_of_toNat_eq
                    rw [toNat_ofNat_128_of_lt bits.isLt]
                  rw [hBitsEq]
                  exact (exact_behavior bits.toNat hLt).1.1
                | true => cases hMatch
              | _ => cases hMatch
        | enumVal ety v =>
          unfold checkVal Val.ty? at hMatch
          dsimp only at hMatch
          cases hE : (enumAdmitted ety && v.blt ety.discriminants.length) <;> rw [hE] at hMatch <;> cases hMatch
        | tuple fs =>
          cases fs with
          | nil => cases hMatch
          | cons x xs =>
            cases xs with
            | nil => cases x <;> cases hMatch
            | cons y ys =>
              cases ys with
              | cons _ _ => cases x <;> cases y <;> cases hMatch
              | nil =>
                cases x with
                | scalar sv =>
                  cases y with
                  | bool _ =>
                    unfold checkVal Val.ty? at hMatch
                    dsimp only at hMatch
                    cases hW : sv.wf <;> rw [hW] at hMatch <;> cases hMatch
                  | _ => cases hMatch
                | _ => cases hMatch
        | _ =>
          unfold checkVal Val.ty? at hMatch
          cases hMatch
  | succ _ => cases found

end Proof
