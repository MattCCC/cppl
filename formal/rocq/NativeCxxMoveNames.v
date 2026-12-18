(* Observing a move source can fail on a stale generation, an invalid
   pointer or a bad index. On success it changes no cell or counter. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls
  NativeCxxSingleAction NativeCxxSparseOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition observes {A} (m : exec A) :=
  forall d s t r, m d s = Some (Returned t r) -> t = s.

Lemma observes_chain : forall A B (m : exec A) (f : A -> exec B),
  observes m -> (forall r, observes (f r)) -> observes (chain m f).
Proof.
  intros A B m f M F d s t r H. unfold chain in H.
  destruct (m d s) as [[u a| | |]|] eqn:Step; try discriminate.
  rewrite (M _ _ _ _ Step) in H. exact (F _ _ _ _ _ H).
Qed.

Ltac leaf_observation :=
  let H := fresh in intros ? ? ? ? H; first [discriminate H|now injection H as -> _].

Lemma observes_load : forall p, observes (load p).
Proof.
  intros p d s t r H. unfold load in H.
  destruct (fetch (memory s) p) as [[]|]; try discriminate; now injection H as -> _.
Qed.

Lemma observes_part : forall p i, observes (part p i).
Proof.
  intros p i d s t r H. unfold part in H.
  destruct (lookup (root p) (memory s)) as [c|]; [|discriminate].
  destruct (current p c); [now injection H as -> _|discriminate].
Qed.

Lemma observes_read : forall a, observes (read a).
Proof. intros [v|p|p]; [leaf_observation|apply observes_load|apply observes_load]. Qed.

Lemma observes_pointee : forall a, observes (pointee a).
Proof.
  intros a. unfold pointee. apply observes_chain; [apply observes_read|].
  intros v. destruct v; try solve [leaf_observation].
  all: try solve [destruct a; repeat match goal with
    | |- context [match ?o with Some _ => _ | None => _ end] => destruct o
    | |- context [if ?b then _ else _] => destruct b
    end; first [apply observes_part|leaf_observation]].
  apply observes_chain; [apply observes_load|]. intros w. destruct w; try solve [leaf_observation].
  all: try match goal with |- context [if ?b then _ else _] => destruct b end;
    first [apply observes_part|leaf_observation].
Qed.

Ltac observe_index :=
  repeat match goal with
  | |- context [match String.get ?n ?s with _ => _ end] => destruct (String.get n s)
  | |- context [if ?b then _ else _] => destruct b
  end; first [apply observes_chain; [apply observes_part|intros; leaf_observation]|leaf_observation].

Lemma observes_subscript : forall a i, observes (subscript a i).
Proof.
  intros a i. unfold subscript. apply observes_chain.
  - destruct (index_value i); leaf_observation.
  - intros n. destruct a as [v|p|p].
    + destruct v; observe_index.
    + apply observes_chain; [apply observes_load|]. intros v. destruct v; observe_index.
    + apply observes_chain; [apply observes_load|]. intros v. destruct v; observe_index.
Qed.

Lemma observes_field : forall ref f a, observes (field_access ref f a).
Proof.
  intros ref f a d s t r H. destruct (inspect_field ref f a d s) as [[b Read]|Bad].
  - rewrite Read in H. now injection H as -> _.
  - rewrite Bad in H. discriminate.
Qed.

Lemma observes_name : forall N global T sc env x, observes (variable_named N global T sc env x).
Proof.
  intros N global T sc env x. unfold variable_named.
  destruct (assoc x env) as [[]|]; try solve [leaf_observation].
  destruct (existsb _ _).
  - destruct (this_place env), (intern N x); first [apply observes_field|leaf_observation].
  - destruct (enumerator N sc x); [leaf_observation|].
    destruct (scoped_lookup global sc x); leaf_observation.
Qed.

Lemma observes_source : forall N global T sc env e,
  observes (object_named N global T sc env e).
Proof.
  intros N global T sc env. fix IH 1. intros e. destruct e; cbn [object_named]; try solve [leaf_observation].
  - apply observes_name.
  - apply observes_chain; [apply IH|]. intros a. destruct (intern N s); [apply observes_field|leaf_observation].
  - destruct e2; try solve [leaf_observation]. apply observes_chain; [apply IH|]. intros a.
    apply observes_chain; [destruct (literal_value z l); leaf_observation|apply observes_subscript].
  - destruct u; try solve [leaf_observation]. apply observes_chain; [apply IH|]. intros a.
    apply observes_chain; [apply observes_pointee|intros; leaf_observation].
Qed.

Lemma observes_places : forall ms, Forall (@observes rv) ms -> observes (places_named ms).
Proof.
  intros ms H. induction H as [|m ms Obs Tail IH]; [leaf_observation|].
  cbn [places_named]. apply observes_chain; [exact Obs|]. intros [v|p|p]; [leaf_observation| |];
    apply observes_chain; [exact IH|intros; leaf_observation|exact IH|intros; leaf_observation].
Qed.

Definition passive_names (u : operand) := observes (places_named (spent u)).

Lemma passive_arguments : forall N global layout platform T call sc env es,
  Forall passive_names (call_roles N global layout platform T call sc env es).
Proof.
  intros N global layout platform T call sc env es. unfold call_roles.
  induction es as [|e es IH]; [constructor|]. cbn [roles_in]. destruct (drops_self env e); [exact IH|].
  constructor; [|exact IH]. apply observes_places. cbn [argument_role operand_of spent].
  apply Forall_forall. intros m Member. apply in_map_iff in Member as [a [<- _]]. apply observes_source.
Qed.

Example stale_move_source :
  let M := [(0, Cell 1 (VVec (RInt KBool) [VBool true]))] in
  let index := VInt (KI 32) 0 in
  subscript (RLoc (Place 0 (Some 0) [])) index 0 (State M 1) = Some Undefined /\
  subscript (RLoc (Place 0 (Some 1) [])) index 0 (State M 1) =
    Some (Returned (State M 1) (RLoc (Place 0 (Some 1) [PIdx 0]))).
Proof. split; reflexivity. Qed.
