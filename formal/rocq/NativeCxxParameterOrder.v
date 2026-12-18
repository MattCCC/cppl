(* Bind a list of references and one value parameter in any order.
   No disjointness between reference arguments is needed. A defined
   source evaluation supplies all the required reference checks. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxBindingOrders NativeCxxParameterCell.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition parameter := (rty * place)%type.
Definition place_arg (p : parameter) := RLoc (snd p).
Definition ready_arg M (p : parameter) := binds (fst p) (snd p) M.

Section Bindings.
Variable E : platform.
Variable layout : sym -> option (list (sym * rty * option value)).

Fixpoint bind_places (ps : list parameter) (k : list rv -> exec rv) :=
  match ps with
  | [] => k []
  | (t,p) :: rest => bind_reference E layout t (RLoc p)
      (fun q => bind_places rest (fun rs => k (RLoc q :: rs)))
  end.

Lemma reference_pack : forall ps k d s,
  bind_places ps k d s <> Some Undefined ->
  Forall (ready_arg (memory s)) ps /\ bind_places ps k d s = k (map place_arg ps) d s.
Proof.
  induction ps as [|[t p] ps IH]; intros k d s Ok; [split; [constructor|reflexivity]|].
  cbn [bind_places] in *. pose proof (bind_required _ _ _ _ _ _ _ _ Ok) as Valid.
  rewrite bind_success in Ok |- * by exact Valid.
  destruct (IH _ _ _ Ok) as [Tail Run]. split; [now constructor|exact Run].
Qed.

Definition parameters_in_source ps v (k : list rv -> exec rv) :=
  bind_places ps (fun rs => with_cell v (fun p => k (rs ++ [RLoc p]))).

Definition entries ps v :=
  map (fun p => bind_slot E layout (fst p) (snd p)) ps ++ [add_slot v].

Fixpoint slot_values (ps : list parameter) (n : nat) :=
  match ps with
  | [] => [(RLoc (at_cell n), true)]
  | p :: ps => (place_arg p, false) :: slot_values ps n
  end.

Lemma slot_count : forall ps n, step_count (slot_values ps n) = 1.
Proof.
  induction ps as [|p ps IH]; intros n; [reflexivity|].
  exact (IH n).
Qed.

Lemma slot_positions : forall ps n,
  map fst (slot_values ps n) = map place_arg ps ++ [RLoc (at_cell n)].
Proof.
  induction ps as [|p ps IH]; intros n; [reflexivity|].
  cbn [map slot_values]. now rewrite IH.
Qed.

Lemma slots_ready : forall ps s v, below (next s) (memory s) ->
  Forall (ready_arg (memory s)) ps ->
  Forall2 (binding_step s (extended s v)) (entries ps v) (slot_values ps (next s)).
Proof.
  intros ps s v Bound Ready. induction Ready as [|[t p] ps One Tail IH].
  - constructor; [apply slot_step|constructor].
  - constructor; [apply reference_step; assumption|exact IH].
Qed.

Definition enter_in_order (pick : selection) ps v k : exec rv :=
  fun d s => selected pick (entries ps v) (fun rs => close_value (next s) (k rs)) d s.

Theorem parameter_order : forall ps v k d s, below (next s) (memory s) ->
  parameters_in_source ps v k d s <> Some Undefined ->
  forall pick, enter_in_order pick ps v k d s = parameters_in_source ps v k d s.
Proof.
  intros ps v k d s Bound Defined pick. unfold parameters_in_source in *.
  destruct (reference_pack _ _ _ _ Defined) as [Ready Done]. rewrite Done.
  unfold enter_in_order. destruct (selected_run pick (entries ps v)
    (fun rs => close_value (next s) (k rs)) s) as (order & run & Plan & Run).
  rewrite Run.
  pose proof (run_bindings _ _ _ _ Plan _ _ _ (slots_ready _ _ _ Bound Ready) 0
    (fun rs => close_value (next s) (k rs)) d ltac:(rewrite slot_count; apply le_n)) as Seq.
  rewrite slot_count, slot_positions in Seq. exact Seq.
Qed.
End Bindings.
