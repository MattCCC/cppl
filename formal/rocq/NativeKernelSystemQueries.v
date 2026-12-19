(* A linear fact can use another linear proof, including under binders.
   Read each live tag anew. Only its arithmetic_system call gets the
   additional choice, independently of validation and table dispatch. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxValue NativeCxxMachine
  NativeCxxLogic NativeKernelObjects NativeKernelEncoding NativeKernelEvidence
  NativeCxxOperandSelection NativeKernelChildCases NativeKernelNestedResults
  NativeKernelBranchEvidence NativeKernelNestedQueries NativeKernelSystemFrame
  NativeKernelRecursiveLin NativeKernelCheckRefinement NativeKernelRefutes.
Import ListNotations.
Local Open Scope nat_scope.

Definition linear_tag v :=
  match v with
  | VObj _ [(_, VAlt _ (VObj tag _))] => Pos.eqb tag C_LinearArithmetic
  | _ => false
  end.

Definition system_choice (order : option linear_order) (M : heap) (arg : rv) :=
  match order with
  | None => None
  | Some _ =>
      match (match arg with RLoc p => fetch M p | RVal v => Some v | RMove _ => None end) with
      | Some v => if linear_tag v then order else None
      | None => None
      end
  end.

Definition system_for (order : option linear_order) e :=
  if linear_tag (enc_evid e) then order else None.

Lemma live_system : forall order M arg e, gives M arg (enc_evid e) ->
  system_choice order M arg = system_for order e.
Proof.
  intros [pick|] M arg e H.
  - destruct arg as [v|p|p]; cbn [gives] in H; [subst v | | contradiction].
    + reflexivity.
    + unfold system_choice. rewrite H. reflexivity.
  - unfold system_for. destruct (linear_tag _); reflexivity.
Qed.

Lemma linear_tag_exact : forall e, linear_tag (enc_evid e) = true <->
  exists fs k, e = NELin fs k.
Proof.
  intros e. split.
  - destruct e; try discriminate. now eexists _, _.
  - intros (fs & k & ->). reflexivity.
Qed.

Example expired_system_argument : forall pick M p, fetch M p = None ->
  system_choice (Some pick) M (RLoc p) = None.
Proof. intros. unfold system_choice. now rewrite H. Qed.

Definition with_system E pick tables traversal child order active linear :=
  system_frame E pick child (nested_float_call E tables) (nested_int_call E tables)
    (Some traversal) order active linear.

Lemma system_case : forall E pick tables traversal choices queries order child h,
  child_cases child h -> forall e, native_evid_size e <= h ->
  frame_case (with_system E pick tables traversal child
    (choice_for choices e) (query_for queries e) (system_for order e)) e.
Proof.
  intros E pick tables traversal choices queries order child h IH e Size.
  unfold system_for, with_system. destruct (linear_tag (enc_evid e)) eqn:Tag.
  - apply linear_tag_exact in Tag as (fs & k & ->).
    exact (system_case_lin type_of_ok describe_kind_holds describe_in_context_holds
      arithmetic_system_ok refutes_spec pick E child _ _ _ _ _ order h IH fs k Size).
  - rewrite original_system_frame.
    exact (nested_case type_of_ok normalizer describe_kind_holds describe_in_context_holds
      arithmetic_system_ok refutes_spec E pick tables traversal choices queries child h IH e Size).
Qed.

Definition system_entry choices queries order
    (frame : option selection -> option selection -> option linear_order -> list rv -> exec rv)
    (args : list rv) : exec rv :=
  match args with
  | [_; _; _; _; e; _; _] =>
      fun d s => frame (branch_choice choices (memory s) e)
        (query_choice queries (memory s) e) (system_choice order (memory s) e) args d s
  | _ => undefined
  end.

Lemma enter_system : forall choices queries order frame e,
  frame_case (frame (choice_for choices e) (query_for queries e) (system_for order e)) e ->
  frame_case (system_entry choices queries order frame) e.
Proof.
  intros choices queries order frame e Case ds L G H pc pl pa b c pd depth P N n S Gb Fb Ab Gc Fc Ac D.
  destruct (Case ds L G H pc pl pa b c pd depth P N n S Gb Fb Ab Gc Fc Ac D)
    as (o & (d & Run) & Post).
  exists o. split; [|exact Post]. exists d. intros j Le.
  cbn [system_entry memory]. rewrite (live_choice _ _ _ _ Gc), (live_query _ _ _ _ Gc),
    (live_system _ _ _ _ Gc). exact (Run j Le).
Qed.

Fixpoint system_checks E pick tables traversal choices queries order height : list rv -> exec rv :=
  match height with
  | 0 => fun _ => diverge
  | S remaining =>
      system_entry choices queries order (with_system E pick tables traversal
        (system_checks E pick tables traversal choices queries order remaining))
  end.

Lemma original_system_checks : forall E pick tables traversal choices queries h,
  system_checks E pick tables traversal choices queries None h =
  nested_checks E pick tables traversal choices queries h.
Proof.
  intros E pick tables traversal choices queries h. induction h; [reflexivity|].
  cbn [system_checks nested_checks]. rewrite IHh. reflexivity.
Qed.

Theorem every_system_frame : forall E pick tables traversal choices queries order height,
  child_cases (system_checks E pick tables traversal choices queries order height) height.
Proof.
  intros E pick tables traversal choices queries order height.
  induction height as [|h IH]; intros e Size; [lia|].
  apply enter_system. exact (system_case E pick tables traversal choices queries order _ h IH e ltac:(lia)).
Qed.
