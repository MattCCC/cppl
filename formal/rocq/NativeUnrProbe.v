(* A finite witness for the four cuts. Only Some records a path.
   None includes insufficient fuel and is never a verdict. *)
From Stdlib Require Import List String ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxOperands NativeCxxSemantics
  NativeCxxLogic NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelEncoding NativeKernelLogic
  NativeKernelChecker NativeKernelInterface NativeKernelDepth NativeKernelPublicTrace
  NativeObligations NativeKernelGuardWalks NativeKernelGuardEntry NativeUnrEntry NativeUnrGates NativeUnrCheck.
From CppL Require NativeKernelGuardCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque kernel.

(* The block of the guard, run once: the number it ends at, if it goes on and
   leaves the store as it was. A run at one depth is the run at every larger
   one. *)
Definition inspect E M n ctx q k lim d : option nat :=
  match run_stmt E (arguments ctx q k lim) guard_block (fun _ => ret CNext) d (State M n) with
  | Some (Returned t CNext) => if heap_same (memory t) M && Nat.leb n (next t) then Some (next t) else None
  | _ => None
  end.
(* Unfolded before the run in it: a comparison of terms never runs the block. *)
Local Strategy expand [inspect].
Lemma inspect_sound : forall E M n ctx q k lim d w, inspect E M n ctx q k lim d = Some w -> inspected E M n w ctx q k lim.
Proof.
  intros E M n ctx q k lim d w H. unfold inspect in H.
  destruct (run_stmt E (arguments ctx q k lim) guard_block (fun _ => ret CNext) d (State M n)) as [[[M' m] [| | |r]|t x| |]|] eqn:R;
    try discriminate H.
  cbn [memory next] in H. destruct (heap_same M' M) eqn:Same; [|discriminate H]. apply heap_same_iff in Same. subst M'.
  destruct (Nat.leb_spec n m) as [Le|]; [|discriminate H]. injection H as <-. split; [exact Le|]. exists d. intros far Ld.
  assert (F : follows (fun _ => True) d far (run_stmt E (arguments ctx q k lim) guard_block (fun _ => ret CNext))
    (run_stmt E (arguments ctx q k lim) guard_block (fun _ => ret CNext))).
  { apply (NativeKernelGuardCalls.execution_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d far Ld) with (known := beside_checks).
    - intros i args _. exact (kernel_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d far i args Ld).
    - exact tables_beside.
    - exact (proj2 entry_beside).
    - unfold same_names, arguments. repeat constructor. }
  specialize (F (State M n)). rewrite R in F. exact F.
Qed.
(* From here on nothing looks into it: `discriminate` without a name would run
   the block in every hypothesis it tries. *)
Local Opaque inspect.
Local Ltac none := let E := fresh in intros E; discriminate E.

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
  match inspect (machine c) (memory s) (next s) ctx q k lim d with
  | None => None
  | Some l =>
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
  end
  end.

Lemma at_depth : forall E i args d s o, kernel E i args d s = Some o ->
  ends (kernel E i args) s o.
Proof. intros. exists d. intros. eapply kernel_deeper; eassumption. Qed.

Theorem probe_sound : forall c us d v t,
  probe c us d = Some (v,t) -> pieces c us v t.
Proof.
  intros c us d v t. unfold probe,pieces.
  destruct (prepare c us) as [[[[s ctx] q] k] lim].
  cbv zeta. destruct (inspect _ _ _ _ _ _ _ _) as [l|] eqn:Guard; [|none].
  destruct (kernel _ _ _ _ _) as [[a r| | |]|] eqn:First; try none.
  destruct (pass_bit r) eqn:OK;[|none].
  destruct (start_second _ _) as [u|] eqn:Init;[|none].
  destruct (kernel _ (check_function "check_under" 0) _ _ u) as [[b y| | |]|] eqn:Second; try none.
  destruct (pass_bit y) eqn:Yes;[|none].
  destruct (kernel _ (acceptance_function "Acceptance::constructor" 1) _ _ _)
    as [[final [w| |]| | |]|] eqn:Copy; try none.
  destruct (retire_body _ _ _ _) as [out|] eqn:Pop; [|none].
  intros Eq. injection Eq as -> ->.
  exists l,(S (next a)),final. split;[exact (inspect_sound _ _ _ _ _ _ _ _ _ Guard)|]. split;[|exact Pop].
  exists a,r,u,b,y. split;[exact (at_depth _ _ _ _ _ _ First)|].
  split;[exact (pass_bit_ok _ OK)|]. split;[exact Init|]. split;[reflexivity|].
  split;[exact (at_depth _ _ _ _ _ _ Second)|].
  exact (conj (pass_bit_ok _ Yes) (at_depth _ _ _ _ _ _ Copy)).
Qed.
