(* A row update canonicalizes the labels of its pair. At a proper
   ancestor this has no effect, since the existing row already has these labels. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxOperands.
From CppL Require Import NativeKernelSlotReplacement.
From CppL Require Import NativeKernelSelectorReplacement.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint path_written path w :=
  match path with
  | [] => w
  | st::rest =>
      match rest with [] => projected_write st w | _ => path_written rest w end
  end.

Lemma path_write_parts : forall st rest w v changed,
  path_set (st::rest) w v = Some changed <->
  exists x y, step_get st v = Some x /\ path_set rest w x = Some y /\
    step_set st y v = Some changed.
Proof.
  intros. cbn [path_set]. split.
  - destruct (step_get st v) as [x|]; [|discriminate].
    destruct (path_set rest w x) as [y|] eqn:SetAt; [|discriminate]. intros. now exists x,y.
  - intros (x & y & -> & -> & At). exact At.
Qed.

Theorem updated_pair : forall rest w a b y,
  rest <> [] -> path_set rest w (VPair a b) = Some y -> exists u v, y = VPair u v.
Proof.
  intros [|st tail] w a b y Nonempty Run;[contradiction|].
  apply path_write_parts in Run as (x & z & _ & _ & SetAt).
  exact (selector_stable_pair _ _ _ _ _ SetAt).
Qed.

Theorem ancestor_write : forall st v x rest w y, rest <> [] ->
  step_get st v = Some x -> path_set rest w x = Some y -> projected_write st y = y.
Proof.
  intros * Nonempty Get SetAt. destruct st; try reflexivity.
  apply selector_row_shape in Get as (a & b & ->).
  destruct (updated_pair _ _ _ _ _ Nonempty SetAt) as (u & z & ->). reflexivity.
Qed.

Theorem written_child : forall st v x rest w y changed, rest <> [] ->
  step_get st v = Some x -> path_set rest w x = Some y -> step_set st y v = Some changed ->
  step_get st changed = Some y.
Proof.
  intros * Nonempty Get SetAt Write.
  now rewrite (selector_readback _ _ _ _ Write),(ancestor_write _ _ _ _ _ _ Nonempty Get SetAt).
Qed.

Theorem path_readback : forall p w v changed, path_set p w v = Some changed ->
  path_get p changed = Some (path_written p w).
Proof.
  induction p as [|st rest IH];intros w v changed Run.
  - injection Run as <-. reflexivity.
  - apply path_write_parts in Run as (x & y & Get & SetAt & Write).
    destruct rest as [|a tail].
    + injection SetAt as <-. cbn [path_get path_written].
      now rewrite (selector_readback _ _ _ _ Write).
    + assert (N : a::tail <> []) by discriminate.
      change (match step_get st changed with
              | Some z => path_get (a::tail) z | None => None end =
              Some (path_written (a::tail) w)).
      rewrite (written_child _ _ _ _ _ _ _ N Get SetAt Write).
      exact (IH _ _ _ SetAt).
Qed.

Theorem leaf_written : forall prefix st w,
  path_written (prefix ++ [st]) w = projected_write st w.
Proof.
  induction prefix as [|a rest IH];intros st w; [reflexivity|].
  destruct rest; [reflexivity|]. exact (IH st w).
Qed.

Theorem path_write_last : forall prefix st w v changed,
  path_set (prefix ++ [st]) w v = Some changed ->
  path_get (prefix ++ [st]) changed = Some (projected_write st w).
Proof.
  intros * Run. now rewrite (path_readback _ _ _ _ Run),leaf_written.
Qed.

Theorem canonical_path_write : forall p w,
  (forall i, projected_write (PRow i) w = w) -> path_written p w = w.
Proof.
  intros p w Canonical. destruct p using rev_ind; [reflexivity|].
  rewrite leaf_written. destruct x; [reflexivity|reflexivity|reflexivity|reflexivity|
    reflexivity|reflexivity|apply Canonical|reflexivity].
Qed.

Theorem pair_path_readback : forall p a b v changed,
  path_set p (VPair a b) v = Some changed ->
  path_get p changed = Some (VPair a b).
Proof.
  intros * Run. rewrite (path_readback _ _ _ _ Run). f_equal.
  apply canonical_path_write. reflexivity.
Qed.
