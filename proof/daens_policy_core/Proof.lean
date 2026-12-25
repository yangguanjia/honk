module
prelude
import Spec
public import Expected
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private def expectedAction (p e v m pr mac : Bool) : Nat :=
  if p && e && v && m && pr && mac then 0 else 1

private theorem expectedAction_valid (p e v m pr mac : Bool) :
    Spec.validDae0Action p e v m pr mac (expectedAction p e v m pr mac) := by
  cases p <;> cases e <;> cases v <;> cases m <;> cases pr <;> cases mac <;>
    exact ⟨⟨fun h => by cases h; try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
            fun h => by
              try rfl
              try exact absurd h.1 (by decide)
              try exact absurd h.2.1 (by decide)
              try exact absurd h.2.2.1 (by decide)
              try exact absurd h.2.2.2.1 (by decide)
              try exact absurd h.2.2.2.2.1 (by decide)
              try exact absurd h.2.2.2.2.2 (by decide)⟩,
           by (try exact Or.inl rfl); (try exact Or.inr rfl)⟩

private theorem exec_all_64 (p e v m pr mac : Bool) :
    execProg (entryProgForBody Captured.program 0) 32
      { args := [.bool p, .bool e, .bool v, .bool m, .bool pr, .bool mac] }
      (fun out => out = .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 (expectedAction p e v m pr mac)⟩, ⟨[]⟩⟩) := by
  cases p <;> cases e <;> cases v <;> cases m <;> cases pr <;> cases mac <;> rfl

private theorem exact_behavior (p e v m pr mac : Bool) :
    let entry := entryProgForBody Captured.program 0
    let call : Query := { args := [.bool p, .bool e, .bool v, .bool m, .bool pr, .bool mac] }
    let target : TerminalOut := .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 (expectedAction p e v m pr mac)⟩, ⟨[]⟩⟩
    SatisfiesPost entry call (fun out => out = target) ∧
      (¬ Diverges entry call) ∧ Behavior entry call target := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [.bool p, .bool e, .bool v, .bool m, .bool pr, .bool mac] } 32
      (fun out => out = .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 (expectedAction p e v m pr mac)⟩, ⟨[]⟩⟩)
      (wpProg_of_execProg (exec_all_64 p e v m pr mac))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem dae0Contract_holds : Spec.dae0Contract Captured.program := by
  intro p e v m pr mac
  have ⟨hPost, hTerm, hBeh⟩ := exact_behavior p e v m pr mac
  refine ⟨⟨hPost.1, fun out hOut => ?_⟩, hTerm, ?_⟩
  · exact ⟨expectedAction p e v m pr mac, hPost.2 out hOut, expectedAction_valid p e v m pr mac⟩
  · exact ⟨.returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 (expectedAction p e v m pr mac)⟩, ⟨[]⟩⟩,
      hBeh, ⟨expectedAction p e v m pr mac, rfl, expectedAction_valid p e v m pr mac⟩⟩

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
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, dae0Contract_holds⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.body_0 = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args hMatch _
    change checkArgsMatch args [MirTy.bool, MirTy.bool, MirTy.bool, MirTy.bool, MirTy.bool, MirTy.bool] = true at hMatch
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
            | nil => cases hr3
            | cons a4 r4 =>
              have ⟨b4, h4, hr4⟩ := bool_of_checkArgsMatch_cons hr3
              subst h4
              cases r4 with
              | nil => cases hr4
              | cons a5 r5 =>
                have ⟨b5, h5, hr5⟩ := bool_of_checkArgsMatch_cons hr4
                subst h5
                cases r5 with
                | cons _ _ => cases hr5
                | nil => exact (exact_behavior b0 b1 b2 b3 b4 b5).1.1
  | succ _ => cases found

end Proof
