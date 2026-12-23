(* A finite witness for the three cuts. Only Some records a path.
   None includes insufficient fuel and is never a verdict. *)
From Stdlib Require Import List String ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeKernelProgram NativeKernelEncoding NativeKernelLogic
  NativeKernelChecker NativeKernelInterface NativeKernelDepth NativeKernelPublicTrace
  NativeObligations NativeUnrEntry NativeUnrGates NativeUnrCheck.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque kernel.

Definition pass_bit r :=
  match r with
  | RVal (VExp RUnit (RClass x) true _) => Pos.eqb x C_Rejection
  | _ => false
  end.

Lemma pass_bit_ok : forall r, pass_bit r = true -> passed r.
Proof.
  intros [w| |];try discriminate. destruct w;try discriminate.
  destruct t;try discriminate. destruct e;try discriminate. destruct good;try discriminate.
  cbn [pass_bit]. intros H. apply Pos.eqb_eq in H. subst. now eexists.
Qed.

Definition probe c us d : option (value * state) :=
  let '(s,ctx,q,k,lim) := prepare c us in
  let l := next s in
  match kernel (machine c) (check_function "validate_proposition" 0)
    [RLoc ctx; RLoc (at_cell l); RLoc q; RLoc lim; RVal (VInt (KI 32) 0)]
    d (State (local_frame (memory s) l 0) (S l)) with
  | Some (Returned t r) => if pass_bit r then
      let h := S (next t) in
      match start_second l t with
      | Some u =>
          match kernel (machine c) (check_function "check_under" 0)
            [RLoc ctx; RLoc (at_cell l); RLoc (at_cell h); RLoc q; RLoc k; RLoc lim;
             RVal (VInt (KI 32) 0)] d u with
          | Some (Returned a u') => if pass_bit u' then
              match kernel (machine c) (acceptance_function "Acceptance::constructor" 1)
                [RLoc ctx; RLoc q] d (State (memory a) (S (next a))) with
              | Some (Returned final (RVal v)) =>
                  option_map (fun after => (v,after)) (retire_body c h l final)
              | _ => None
              end else None
          | _ => None
          end
      | None => None
      end else None
  | _ => None
  end.

Lemma at_depth : forall E i args d s o, kernel E i args d s = Some o ->
  ends (kernel E i args) s o.
Proof. intros. exists d. intros. eapply kernel_deeper; eassumption. Qed.

Theorem probe_sound : forall c us d v t,
  probe c us d = Some (v,t) -> pieces c us v t.
Proof.
  intros c us d v t. unfold probe,pieces.
  destruct (prepare c us) as [[[[s ctx] q] k] lim].
  cbv zeta.
  destruct (kernel _ _ _ _ _) as [[a r| | |]|] eqn:First; try discriminate.
  destruct (pass_bit r) eqn:OK;[|discriminate].
  destruct (start_second _ _) as [u|] eqn:Init;[|discriminate].
  destruct (kernel _ (check_function "check_under" 0) _ _ u) as [[b y| | |]|] eqn:Second; try discriminate.
  destruct (pass_bit y) eqn:Yes;[|discriminate].
  destruct (kernel _ (acceptance_function "Acceptance::constructor" 1) _ _ _)
    as [[final [w| |]| | |]|] eqn:Copy; try discriminate.
  destruct (retire_body _ _ _ _) as [out|] eqn:Pop; [|discriminate].
  intros Eq. injection Eq as -> ->.
  exists (S (next a)),final. split;[|exact Pop].
  exists a,r,u,b,y. split;[exact (at_depth _ _ _ _ _ _ First)|].
  split;[exact (pass_bit_ok _ OK)|]. split;[exact Init|]. split;[reflexivity|].
  split;[exact (at_depth _ _ _ _ _ _ Second)|].
  exact (conj (pass_bit_ok _ Yes) (at_depth _ _ _ _ _ _ Copy)).
Qed.
