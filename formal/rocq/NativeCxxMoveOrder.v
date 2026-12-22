(* A completed call got past every trial and store comparison. Remove
   these observations only in the direction from a normal return to an
   execution of the actual operands. Failed checks prove no result. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls
  NativeCxxSingleAction NativeCxxSparseOrder NativeCxxMoveNames NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma watched_return : forall u, passive_names u ->
  forall d s t r, watched u d s = Some (Returned t r) -> act u d s = Some (Returned t r).
Proof.
  intros u Obs d s t r H. unfold watched, chain, store_now in H.
  destruct (act u d s) as [[m a| | |]|] eqn:Step; try discriminate.
  destruct (places_named (spent u) d m) as [[v ps| | |]|] eqn:Names; try discriminate.
  rewrite (Obs _ _ _ _ Names) in H. unfold steady in H.
  destruct (without ps (memory s)), (without ps (memory m)); try discriminate.
  destruct (heap_same _ _); [now injection H as -> ->|discriminate].
Qed.

Lemma unwatch_turn : forall A us, Forall passive_names us ->
  forall (k : list rv -> exec A) d s t a,
    in_turn true us k d s = Some (Returned t a) ->
    in_turn false us k d s = Some (Returned t a).
Proof.
  intros A us H. induction H as [|u us Obs Tail IH]; intros k d s t a Run; [exact Run|].
  cbn [in_turn] in Run |- *. unfold chain in Run |- *.
  destruct (kind u).
  - destruct (act u d s) as [[m r| | |]|]; try discriminate. now apply IH.
  - destruct (act u d s) as [[m r| | |]|]; try discriminate. now apply IH.
  - destruct (watched u d s) as [[m r| | |]|] eqn:Check; try discriminate.
    rewrite (watched_return _ Obs _ _ _ _ Check). now apply IH.
Qed.

Lemma trial_return : forall A platform tests (m : exec A) d s t a,
  tried platform tests m d s = Some (Returned t a) -> m d s = Some (Returned t a).
Proof.
  intros A platform tests m d s t a H. unfold tried in H.
  destruct (nth_error tests (turn platform (next s))) as [[ms u]|]; [|exact H].
  destruct (attempt ms u d s) as [[]|]; try discriminate. exact H.
Qed.

Theorem raw_return : forall A platform us, Forall passive_names us ->
  forall (k : list rv -> exec A) d s t a,
    operands platform false us k d s = Some (Returned t a) ->
    if free false us
    then exists order run, arranged A us order run /\ run k d (begun us s) = Some (Returned t a)
    else in_turn false us k d s = Some (Returned t a).
Proof.
  intros A platform us Names k d s t a H. destruct (free false us) eqn:F.
  { destruct (operands_arranged A platform us k s (proj1 (free_unspent us) F)) as (order & run & Plan & Same).
    exists order, run. split; [exact Plan|]. rewrite <- Same. exact H. }
  unfold operands in H.
  destruct (interfere us); [|exact H]. unfold among in H. rewrite F in H. cbv beta iota zeta in H.
  apply trial_return in H.
  assert (Sequence : in_turn false us (spread us k) d s = Some (Returned t a)).
  { destruct (all_spent us); [exact H|now apply unwatch_turn]. }
  rewrite (turn_agrees _ _ _ k d s) in Sequence; [exact Sequence|].
  intros rs w Len. now rewrite (spread_applies _ _ _ _ (eq_sym Len)).
Qed.

(* One argument may spend or write anything. Every other argument
   denotes a fixed result, or fails independently of the store. *)
Fixpoint isolated (us : list operand) : Prop :=
  match us with
  | [] => True
  | u :: rest => (constant_operand u /\ isolated rest) \/ Forall constant_operand rest
  end.

Lemma isolated_action : forall us, isolated us ->
  Forall (fun u => ~invalid_operand u) us -> one_action us.
Proof.
  induction us as [|u us IH]; intros S Good; [exact I|].
  inversion Good as [|x xs G Tail]; subst.
  destruct S as [[[_ [_ [F|Bad]]] Rest]|Others].
  - left. split; [exact F|now apply IH].
  - contradiction.
  - right. apply Forall_forall. intros x I.
    apply Forall_forall with (x := x) in Others; [|exact I].
    apply Forall_forall with (x := x) in Tail; [|exact I]. unfold constant_operand in Others. tauto.
Qed.

Theorem isolated_returns : forall A platform us,
  Forall passive_names us -> isolated us ->
  forall (k : list rv -> exec A) d s t a,
  operands platform false us k d s = Some (Returned t a) ->
  forall order run, arranged A us order run ->
    run k d (if free false us then begun us s else s) = Some (Returned t a).
Proof.
  intros A platform us Names One k d s t a Run order run Plan.
  pose proof (raw_return _ _ _ Names _ _ _ _ _ Run) as Source. destruct (free false us).
  - destruct Source as (order' & run' & Plan' & Source).
    pose proof (no_invalid _ _ _ _ Plan' _ _ _ _ _ Source) as Good.
    rewrite (single_action_order _ _ _ _ Plan (isolated_action us One Good)).
    now rewrite <- (single_action_order _ _ _ _ Plan' (isolated_action us One Good)).
  - pose proof (no_invalid _ _ _ _ (source_order A us) _ _ _ _ _ Source) as Good.
    now rewrite (single_action_order _ _ _ _ Plan (isolated_action us One Good)).
Qed.

(* The converse fails even when every observation is passive. The
   references in the move checks must exist before a return counts. *)
Definition absent_source :=
  Operand Action (NativeCxxMachine.ret (RVal VUnit)) [NativeCxxMachine.ret (RLoc (at_cell 2))].
Definition other_name := Operand Name (NativeCxxMachine.ret (RLoc (at_cell 0))) [].

Example refused_observation : forall platform d,
  let us := [absent_source; other_name] in
  let s := State [(0, Cell 0 VUnit)] 1 in
  Forall passive_names us /\
  in_turn false us (@NativeCxxMachine.ret (list rv)) d s = Some (Returned s [RVal VUnit; RLoc (at_cell 0)]) /\
  operands platform false us (@NativeCxxMachine.ret (list rv)) d s = Some Undefined.
Proof.
  intros platform d us s. split.
  - constructor; [|constructor; [|constructor]]; apply observes_places.
    + constructor; [leaf_observation|constructor].
    + constructor.
  - split; [reflexivity|]. unfold operands, among, tried.
    cbv beta iota zeta delta [interfere concerned changing us absent_source other_name kind spent free all_spent joined].
    destruct (turn platform (next s)) as [|[|]]; reflexivity.
Qed.
