(* Key references taken from a second OrderedTable, as in the loop
   over rhs.terms in linear.cpp. A table object cannot also be a node.
   Disjoint node placement excludes common ownership. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Lemma table_not_node : forall dom ltb M a t b u,
  table_holds dom ltb M a t -> table_holds dom ltb M b u -> ~ In a (cells u).
Proof.
  intros dom ltb M a t b u A B Member.
  apply In_nth_error in Member as [i At].
  destruct (node_row _ _ _ _ _ (table_nodes _ _ _ _ _ B) At) as
    (g & row & _ & _ & k & v & l & r & p & h & L & _).
  destruct (table_object _ _ _ _ _ A) as [gen Own].
  rewrite Own in L. discriminate.
Qed.

Lemma owner_apart : forall E tk tv dom ltb M a t b u,
  table_holds dom ltb M a t -> table_holds dom ltb M b u ->
  placed_nodes E tk tv (cells t ++ cells u) -> a <> b ->
  forall z, In z (b :: cells u) -> ~ In z (a :: cells t).
Proof.
  intros E tk tv dom ltb M a t b u A B Placement D z [<-|Right] [Eq|Left].
  - contradiction.
  - exact (table_not_node _ _ _ _ _ _ _ B A Left).
  - subst z. exact (table_not_node _ _ _ _ _ _ _ A B Right).
  - exact (distinct_owners _ _ _ _ _ Placement _ Left Right).
Qed.

Definition node_key z := member (member (at_cell z) s_row) s_first.
Definition borrowed_keys u := List.combine (map node_key (cells u)) (map fst (rows u)).

Lemma key_sequence : forall u, map fst (borrowed_keys u) = map node_key (cells u) /\
  map snd (borrowed_keys u) = map fst (rows u).
Proof.
  intros u. unfold borrowed_keys.
  assert (Len : length (map node_key (cells u)) = length (map fst (rows u))) by
    (now rewrite !length_map, cells_length).
  generalize (map fst (rows u)), Len. generalize (map node_key (cells u)).
  intros ps. induction ps as [|p ps IH]; intros [|x xs] H; try discriminate; [now split|].
  injection H as H. destruct (IH _ H) as [L R]. cbn. now rewrite L, R.
Qed.

Lemma row_key : forall M u i z row,
  nodes_in M None u -> nth_error (cells u) i = Some z -> nth_error (rows u) i = Some row ->
  fetch M (node_key z) = Some (fst row).
Proof.
  intros M u i z [k v] Nodes At R.
  destruct (node_row _ _ _ _ _ Nodes At) as [g [actual [Eq [Read _]]]].
  rewrite R in Eq. injection Eq as <-. unfold node_key. eapply fetch_member; [exact Read|reflexivity].
Qed.

Lemma borrowed_external : forall tk dom ltb M a t b u,
  table_holds dom ltb M b u ->
  (forall z, In z (b :: cells u) -> ~ In z (a :: cells t)) ->
  (forall x, dom x -> native_key tk x) ->
  Forall (external_key tk dom M a t) (borrowed_keys u).
Proof.
  intros tk dom ltb M a t b u B Apart Typed.
  apply Forall_forall. intros [q x] I. apply In_nth_error in I as [i At].
  destruct (key_sequence u) as [Places Values].
  pose proof (nth_error_map (@fst place value) i (borrowed_keys u)) as P.
  pose proof (nth_error_map (@snd place value) i (borrowed_keys u)) as V.
  rewrite Places, nth_error_map, At in P. rewrite Values, nth_error_map, At in V.
  destruct (nth_error (cells u) i) as [z|] eqn:C; [|discriminate].
  destruct (nth_error (rows u) i) as [row|] eqn:R; [|discriminate].
  cbn [option_map fst snd] in P, V. injection P as <-. injection V as <-.
  pose proof (table_keys _ _ _ _ _ B) as Keys.
  apply Forall_forall with (x := row) in Keys; [|now apply nth_error_In in R].
  split; [exact (row_key _ _ _ _ _ (table_nodes _ _ _ _ _ B) C R)|].
  split; [apply (Apart z); right; now apply nth_error_In in C|].
  split; [exact Keys|now apply Typed].
Qed.
