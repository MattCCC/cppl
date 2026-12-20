From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxSparseFailure NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
From CppL Require Import NativeKernelScheduleTree.
From CppL Require Import NativeKernelScheduleGate.
From CppL Require Import NativeKernelExactSlots.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Outside the simple read fragment, require that there is no move
   trial. One successful evaluation then eliminates the alternative
   of a constant argument that is invalid at every state. *)
Definition replayable f (p : site) :=
  simple_site p || (Nat.leb (changing_count f (snd p)) 1 && forallb no_move (snd p)).

Lemma replayable_gate : forall f p, replayable f p = true -> tree_gate f p = true.
Proof.
  intros * Test. apply orb_true_iff in Test as [Simple|Both];apply orb_true_iff.
  - now left.
  - right. exact (proj1 (proj1 (andb_true_iff _ _) Both)).
Qed.

Lemma no_move_spends : forall E call f env es, forallb no_move es = true ->
  Forall (fun u => spent u = []) (roles E call f env es).
Proof.
  intros E call f env es. unfold roles,entry_roles,call_roles.
  induction es as [|e es IH];[constructor|]. cbn [forallb roles_in].
  rewrite andb_true_iff. intros [Clean Rest].
  destruct (drops_self env e);[exact (IH Rest)|]. constructor;[|exact (IH Rest)].
  cbn [argument_role operand_of spent]. unfold no_move in Clean.
  destruct (moved_names e);[reflexivity|discriminate].
Qed.

Lemma sparse_isolated : forall us, isolated us -> Forall (fun u => spent u = []) us -> sparse us.
Proof.
  induction us as [|u us IH];intros One Free;[exact I|].
  inversion Free as [|x xs NoneHere Others];subst.
  destruct One as [[Fixed Rest]|Tail].
  - left. split;[exact Fixed|now apply IH].
  - right. now split.
Qed.

Lemma sparse_witness : forall A E us (k : list rv -> exec A),
  sparse us -> witnessed (operands E false us k) -> total_orders A (operands E false us k) us k.
Proof.
  intros * Few (d & s & t & v & End) order run Plan h q.
  rewrite (sparse_source _ _ _ _ Few) in End |- *.
  pose proof (no_invalid _ _ _ _ (source_order A us) _ _ _ _ _ End) as Good.
  symmetry. exact (single_action_order _ _ _ _ Plan (sparse_action us Few Good) _ _ _).
Qed.

Section Gates.
Variable E : platform.
Variable call : positive -> list rv -> exec rv.
Variable f : func.
Variable env : environment.

Definition tested_orders (test : may_permute) :=
  forall i es, test (i,es) = true ->
  witnessed (original E call f env (ECall (EFunction i) es)) ->
  total_orders rv (original E call f env (ECall (EFunction i) es)) (roles E call f env es) (call i).

Lemma simple_exact : tested_orders simple_site.
Proof.
  intros i es Simple Seen order run Plan d s.
  destruct (simple_call_order kernel_names kernel_global kernel_layout E kernel_tables call
    (scope_of f) env i es Simple order (arrangement_permutation _ _ _ _ Plan)) as [_ Same].
  symmetry. exact (Same _ Plan d s).
Qed.

Theorem replayable_orders : tested_orders (replayable f).
Proof.
  intros i es Eligible Seen. apply orb_true_iff in Eligible as [Read|Rest].
  - exact (simple_exact i es Read Seen).
  - apply andb_true_iff in Rest as [Count Free]. apply Nat.leb_le in Count.
    unfold original in Seen |- *. rewrite eval_function in Seen |- *.
    exact (sparse_witness rv E (roles E call f env es) (call i)
      (sparse_isolated _ (one_changing_expression _ _ _ _ _ Count)
        (no_move_spends _ _ _ _ _ Free)) Seen).
Qed.

Theorem tested_retains : forall test, tested_orders test -> permitted E call f env test.
Proof.
  intros * Orders i es Check order run Plan d s t v End.
  assert (Seen : witnessed (original E call f env (ECall (EFunction i) es))) by now exists d,s,t,v.
  rewrite <- (Orders _ _ Check Seen _ _ Plan d s). exact End.
Qed.

Theorem children_witnessed : forall i es,
  witnessed (original E call f env (ECall (EFunction i) es)) ->
  all_witnessed (roles E call f env es).
Proof.
  intros i es (d & s & t & v & End). apply (sequence_witnesses rv _ (call i)).
  exists d,s,t,v. exact (source_keeps_order E call f env i es _ _ _ _ End).
Qed.

Lemma witnessed_slots : forall child es j,
  (forall n e, In e es -> witnessed (original E call f env e) ->
    interchangeable (original E call f env e) (child n e)) ->
  all_witnessed (roles E call f env es) ->
  same_slots (roles E call f env es) (attach_children f env child j es).
Proof.
  intros child es. induction es as [|e es IH];intros j Step Seen;[constructor|].
  unfold roles,entry_roles,call_roles in Seen |- *. cbn [attach_children roles_in] in Seen |- *.
  destruct (drops_self env e).
  - apply IH;[|exact Seen]. intros n x Member. apply Step. now right.
  - inversion Seen as [|u us First Rest];subst. constructor.
    + exact (Step j e (or_introl eq_refl) First).
    + apply IH;[|exact Rest]. intros n x Member. apply Step. now right.
Qed.
End Gates.
