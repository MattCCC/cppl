(* Contracts for the existing dispatch and call-machine models. Both normal
   and exceptional results are checked; a selected override cannot silently
   weaken the base contract. The local proof input must cover every possible
   target, not merely the one selected by a particular execution. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeExecution NativeMemoryAccess NativeDispatchExecution
  NativeCallMachine RefinementComputation.
Import ListNotations.

Module DispatchContracts.
Import DispatchExecution.
Section Contracts.
Context {A Arg Result : Type}.
Local Abbreviation state := (laid_memory A).
Record method_contract := MethodContract {
  pre : receiver -> state -> Arg -> Prop;
  normal : receiver -> state -> Arg -> state -> Result -> Prop;
  exceptional : receiver -> state -> Arg -> state -> exception_kind -> Prop;
  may_terminate : receiver -> state -> Arg -> Prop
}.
Definition satisfies (c : method_contract) (r : receiver) (s : state) (arg : Arg)
  (o : outcome state Result) : Prop :=
  match o with
  | Returned t v => laid_wf t /\ normal c r s arg t v
  | Raised t ex => laid_wf t /\ exceptional c r s arg t ex
  | Terminated => may_terminate c r s arg
  | Undefined => False end.
Definition body_valid (body : receiver -> Arg -> computation state Result) (c : method_contract) :=
  forall r s arg, laid_wf s -> pre c r s arg -> satisfies c r s arg (body r arg s).
Definition refines_contract (base derived : method_contract) (adjust : receiver -> receiver) :=
  (forall r s arg, pre base r s arg -> pre derived (adjust r) s arg) /\
  (forall r s arg t v, pre base r s arg -> normal derived (adjust r) s arg t v -> normal base r s arg t v) /\
  (forall r s arg t ex, pre base r s arg -> exceptional derived (adjust r) s arg t ex -> exceptional base r s arg t ex) /\
  (forall r s arg, pre base r s arg -> may_terminate derived (adjust r) s arg -> may_terminate base r s arg).
Theorem override_contract : forall base derived adjust body,
  refines_contract base derived adjust -> body_valid body derived ->
  body_valid (fun r arg => body (adjust r) arg) base.
Proof.
  intros base derived adjust body [P [N [E T]]] Valid r s arg W B.
  specialize (Valid (adjust r) s arg W (P r s arg B)).
  destruct (body (adjust r) arg s) as [t v|t ex| |]; simpl in *.
  - destruct Valid as [Wt V]. split; [exact Wt|eapply N; eauto].
  - destruct Valid as [Wt V]. split; [exact Wt|eapply E; eauto].
  - contradiction.
  - eapply T; eauto.
Qed.
Variable edges : list override_edge.
Variable rows : list dispatch_row.
Variable receiver_inventory : nat -> receiver -> bool.
Variable current_phase : nat -> lifetime_phase.
Variable method : nat.
Variable bodies : nat -> receiver -> Arg -> computation state Result.
Variable specification : dispatch_key -> method_contract.
Variable implementation_contract : nat -> method_contract.
Definition execute r arg : computation state Result := fun s =>
  match prepare edges rows receiver_inventory current_phase method r s with
  | Some (c, adjusted) => bodies (implementation c) adjusted arg s
  | None => Undefined end.
Definition runtime_key (s : state) (r : receiver) :=
  option_map (fun l => Key (object_type l) (base_identity r) method (current_phase (token r)))
             (laid_layout s (token r)).
Theorem execute_checked : forall r arg s k c adjusted,
  runtime_key s r = Some k ->
  prepare edges rows receiver_inventory current_phase method r s = Some (c, adjusted) ->
  laid_wf s -> pre (specification k) r s arg ->
  (forall row d, In row rows -> key row = k -> In d (candidates row) ->
    body_valid (bodies (implementation d)) (implementation_contract (implementation d)) /\
    refines_contract (specification k) (implementation_contract (implementation d)) (fun r => adjusted_receiver r d)) ->
  satisfies (specification k) r s arg (execute r arg s).
Proof.
  intros r arg s k c adjusted K P W Pre All.
  pose proof P as PE. apply prepare_exact in PE as [l [x [L [X [I [J [R [Adj Token]]]]]]]].
  unfold runtime_key in K. rewrite L in K. inversion K; subst k.
  apply resolve_exact in R as [row [Row [Key [Candidate Dominates]]]].
  destruct (All row c Row Key Candidate) as [Valid Refines].
  unfold execute. rewrite P,Adj.
  exact (override_contract _ _ _ _ Refines Valid r s arg W Pre).
Qed.
Theorem checked_call_no_undefined : forall r s arg k,
  satisfies (specification k) r s arg (execute r arg s) -> execute r arg s <> Undefined.
Proof. intros r s arg k E U. rewrite U in E. exact E. Qed.
End Contracts.
End DispatchContracts.
