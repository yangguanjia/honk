module
prelude
import Spec
public import Expected
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private def expectedEnroll (isSvc isShared isExcl commMatch : Bool) : Bool :=
  isSvc && !isShared && isExcl && commMatch

private theorem expectedEnroll_valid (isSvc isShared isExcl commMatch : Bool) :
    Spec.validEnroll isSvc isShared isExcl commMatch (expectedEnroll isSvc isShared isExcl commMatch) := by
  cases isSvc <;> cases isShared <;> cases isExcl <;> cases commMatch <;>
    unfold Spec.validEnroll expectedEnroll <;> decide

private theorem exec_all_16 (isSvc isShared isExcl commMatch : Bool) :
    execProg (entryProgForBody Captured.program 0) 32
      { args := [.bool isSvc, .bool isShared, .bool isExcl, .bool commMatch] }
      (fun out => out = .returned ⟨.bool (expectedEnroll isSvc isShared isExcl commMatch), ⟨[]⟩⟩) := by
  cases isSvc <;> cases isShared <;> cases isExcl <;> cases commMatch <;> rfl

private theorem exact_behavior (isSvc isShared isExcl commMatch : Bool) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := { args := [.bool isSvc, .bool isShared, .bool isExcl, .bool commMatch] }
    let target : TerminalOut := .returned ⟨.bool (expectedEnroll isSvc isShared isExcl commMatch), ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = target) ∧
      (¬ Diverges entry call) ∧ Behavior entry call target := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [.bool isSvc, .bool isShared, .bool isExcl, .bool commMatch] } 32
      (fun out => out = .returned ⟨.bool (expectedEnroll isSvc isShared isExcl commMatch), ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_all_16 isSvc isShared isExcl commMatch))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem enrollContract_holds : Spec.enrollContract Captured.program := by
  intro isSvc isShared isExcl commMatch
  have ⟨hPost, hTerm, hBeh⟩ := exact_behavior isSvc isShared isExcl commMatch
  refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
  · exact ⟨expectedEnroll isSvc isShared isExcl commMatch, hPost.2 out hOut,
      expectedEnroll_valid isSvc isShared isExcl commMatch⟩
  · exact ⟨.returned ⟨.bool (expectedEnroll isSvc isShared isExcl commMatch), ⟨[]⟩⟩,
      hBeh, ⟨expectedEnroll isSvc isShared isExcl commMatch, rfl,
      expectedEnroll_valid isSvc isShared isExcl commMatch⟩⟩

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

private theorem bool_of_checkArgsMatch_cons {a : Val} {rest : List Val} {tys : List MirTy}
    (h : checkArgsMatch (a :: rest) (MirTy.bool :: tys) = true) :
    ∃ b : Bool, a = .bool b ∧ checkArgsMatch rest tys = true := by
  change (checkVal a MirTy.bool && checkArgsMatch rest tys) = true at h
  cases a with
  | bool b => exact ⟨b, rfl, h⟩
  | _ =>
    rw [checkVal_not_bool (fun _ heq => by cases heq)] at h
    cases h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, enrollContract_holds⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.body_0 = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args hMatch _
    change checkArgsMatch args [MirTy.bool, MirTy.bool, MirTy.bool, MirTy.bool] = true at hMatch
    cases args with
    | nil => cases hMatch
    | cons a0 r0 =>
      have ⟨b0, h0, hr0⟩ := bool_of_checkArgsMatch_cons hMatch
      subst h0
      cases r0 with
      | nil => cases hr0
      | cons a1 r1 =>
        have ⟨b1, h1, hr1⟩ := bool_of_checkArgsMatch_cons hr0
        subst h1
        cases r1 with
        | nil => cases hr1
        | cons a2 r2 =>
          have ⟨b2, h2, hr2⟩ := bool_of_checkArgsMatch_cons hr1
          subst h2
          cases r2 with
          | nil => cases hr2
          | cons a3 r3 =>
            have ⟨b3, h3, hr3⟩ := bool_of_checkArgsMatch_cons hr2
            subst h3
            cases r3 with
            | cons _ _ => cases hr3
            | nil => exact (exact_behavior b0 b1 b2 b3).1.1
  | succ _ => cases found

end Proof
