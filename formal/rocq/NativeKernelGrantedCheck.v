(* A platform that grants a run (NativeKernelRunRequests.grants), and one that
   does not. The run is the call of check on the goal 1 + 2 = 3 with a proof by
   reflexivity. meagre has storage for the operations at which this run asks for
   it and refuses every request of any other operation; it grants the run, and
   finite_granted speaks of it. short refuses the last of these operations as
   well, and does not grant the run. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget Syntax NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding NativeKernelProgram KernelEntry NativeObligations.
From CppL Require Import NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrRun NativeKernelRunRequests.
From CppL Require Import NativeKernelSubscriptAllocation NativeKernelDirectReplay NativeKernelDirectDepths NativeKernelFiniteReplay.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Storage for the operations ops alone. *)
Definition only_at (ops : list nat) : platform :=
  allocation_policy (choosing_as plain_platform) (fun op _ _ => negb (existsb (Nat.eqb op) ops)).
Lemma only_at_names_no_trial : forall ops, names_no_trial (only_at ops).
Proof. intros ops n. exact (tries_none plain_platform n). Qed.
Lemma only_at_refuses : forall ops op i r, existsb (Nat.eqb op) ops = false -> refuses (only_at ops) op i r = true.
Proof. intros ops op i r Out. change (negb (existsb (Nat.eqb op) ops) = true). rewrite Out. reflexivity. Qed.
(* The operations at which a run with the first pick everywhere asks. *)
Fixpoint asking (E : platform) (n : nat) (x : config) : list nat :=
  match n with
  | O => []
  | S n => match step E kernel_enter kernel_open 0 x with
           | Some (RequestAt op _ _, y) => op :: asking E n y
           | Some (_, y) => asking E n y
           | None => []
           end
  end.

(* A call of check from an empty store, its four arguments given as
   temporaries. *)
Definition sum_is_three : prop := PEq (TInt 8 false) (Prim AddWrap 8 false [Lit 8 false 1; Lit 8 false 2]) (Lit 8 false 3).
Definition caller_arguments : list rv :=
  [RVal (enc_context [] None); RVal (enc_of_prop sum_is_three); RVal (enc_evid NERefl); RVal (enc_limits declared_limits)].
Definition caller : state := State [] 0.
Definition check_text : L.prog rv := Text.call entry_point caller_arguments.
Definition needed : list nat := Eval vm_compute in asking (choosing_as plain_platform) 4000 (Running (check_text Return) [] caller).

Definition meagre : platform := only_at needed.
Theorem meagre_refuses : ~ refuses_nothing meagre.
Proof.
  intros None. pose proof (only_at_refuses needed 0 0 (characters 1) eq_refl) as R. fold meagre in R. rewrite None in R. discriminate R.
Qed.
(* meagre serves every request of the run, and the run comes to its end. *)
Lemma check_counted : counted meagre 4000 0 (Running (check_text Return) [] caller) = Some (List.length needed).
Proof. vm_cast_no_check (eq_refl (Some (List.length needed))). Qed.
Theorem check_granted : grants meagre check_text caller.
Proof. exact (counted_grants meagre check_text caller 4000 _ check_counted). Qed.
Lemma check_performed : forall ops, performs (only_at ops) (kernel (only_at ops) entry_point caller_arguments) check_text.
Proof. intros ops. exact (kernel_performed (only_at ops) (only_at_names_no_trial ops) entry_point 0%N caller_arguments). Qed.

Definition check_end : option (outcome state rv) := Eval vm_compute in kernel meagre entry_point caller_arguments 40 caller.
Lemma check_end_is : kernel meagre entry_point caller_arguments 40 caller = check_end.
Proof. vm_cast_no_check (eq_refl check_end). Qed.
Lemma check_end_publishes : match check_end with Some (Returned _ r) => verdict_of r | _ => Refuses end = Publishes (enc_of_prop sum_is_three).
Proof. vm_cast_no_check (eq_refl (Publishes (enc_of_prop sum_is_three))). Qed.
Lemma check_end_returned : exists t r, check_end = Some (Returned t r) /\ verdict_of r = Publishes (enc_of_prop sum_is_three).
Proof.
  pose proof check_end_publishes as Says. destruct check_end as [[t r|t e| |]|]; try discriminate Says. exists t, r. exact (conj eq_refl Says).
Qed.
(* One run that returned is a finite replay of itself. *)
Lemma run_replayed : forall E m s d t r, depths_valid E m -> m d s = Some (Returned t r) -> finite_replay E t r s m.
Proof.
  intros E m s d t r Valid Run. split; [exists d, (Returned t r); exact Run|]. intros h o Step.
  rewrite (depth_only_exit E m Valid s (Returned t r) (depth_result E m Valid _ _ _ Run) h o Step).
  split; [constructor; reflexivity | exact I].
Qed.
(* All the premises of finite_granted hold of this platform and this run, so the
   theorem speaks of them: at every depth at which the call comes to an end, it
   returns the verdict. *)
Theorem check_replayed : exists t r, verdict_of r = Publishes (enc_of_prop sum_is_three) /\
  performs meagre (kernel meagre entry_point caller_arguments) check_text /\ grants meagre check_text caller /\
  finite_replay meagre t r caller (kernel meagre entry_point caller_arguments).
Proof.
  destruct check_end_returned as (t & r & End & Says). exists t, r. split; [exact Says|].
  split; [exact (check_performed needed)|]. split; [exact check_granted|].
  exact (run_replayed meagre _ caller 40 t r (kernel_valid meagre entry_point caller_arguments) (eq_trans check_end_is End)).
Qed.
Theorem check_returns : exists t r, verdict_of r = Publishes (enc_of_prop sum_is_three) /\
  forall d o, kernel meagre entry_point caller_arguments d caller = Some o -> exists u, o = Returned u r /\ memory u = memory t.
Proof.
  destruct check_replayed as (t & r & Says & Runs & Grant & Replay). exists t, r. split; [exact Says|].
  exact (proj2 (finite_granted meagre t r caller _ check_text Runs Grant Replay)).
Qed.

(* Without storage at the last of the operations the same call ends in that
   failure, and the premise does not hold. *)
Definition short : platform := only_at (removelast needed).
Lemma short_ends : match kernel short entry_point caller_arguments 40 caller with Some (Raised _ AllocationFailure) => true | _ => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem short_not_granted : ~ grants short check_text caller.
Proof.
  intros Grant. pose proof (granted_outcome short (kernel short entry_point caller_arguments) check_text caller
    (check_performed (removelast needed)) Grant 40) as Safe.
  pose proof short_ends as End. destruct (kernel short entry_point caller_arguments 40 caller) as [[t r|t e| |]|]; try discriminate End.
  destruct e; try discriminate End. discriminate (Safe t AllocationFailure eq_refl).
Qed.
