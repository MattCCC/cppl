(* Cursor snapshot to the existing native statement syntax. The snapshot is
   produced by a read-only Clang inspection tool; it does not define C++
   execution. An expression is an opaque cursor ID with its complete child
   tree retained for later semantic validation. No implicit cast, call,
   cleanup, overloaded operator or other expression is declared sound here.
   Unsupported statement shapes return None. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeStatementExecution NativeLeafCoverage.
Import ListNotations.
Module ClangFragmentRefinement.
Inductive cursor_kind := CCompound | CIf | CWhile | CReturn | CBreak | CContinue
  | CNull | CExpression | CUnsupported.
Record cursor_node := mk_node { kind : cursor_kind; children : list nat }.
Definition snapshot := list cursor_node.
Definition fragment := statement nat nat nat.
Definition get_node (nodes : snapshot) id := nth_error nodes id.
Definition expression_at nodes id :=
  match get_node nodes id with Some (mk_node CExpression _) => true | _ => false end.
Definition combine_statements (a b : option fragment) : option fragment :=
  match a,b with Some x,Some y => Some (StSequence x y) | _,_ => None end.
Definition combine_many (xs : list (option fragment)) : option fragment :=
  fold_right combine_statements (Some StSkip) xs.
Fixpoint translate (fuel : nat) (nodes : snapshot) (id : nat) : option fragment :=
  match fuel with
  | O => None
  | S k => match get_node nodes id with
    | Some (mk_node CCompound cs) => combine_many (map (translate k nodes) cs)
    | Some (mk_node CIf [c;y;n]) => if expression_at nodes c then
        match translate k nodes y, translate k nodes n with
        | Some a,Some b => Some (StIf c a b) | _,_ => None end else None
    | Some (mk_node CIf [c;y]) => if expression_at nodes c then
        option_map (fun a => StIf c a StSkip) (translate k nodes y) else None
    | Some (mk_node CWhile [c;b]) => if expression_at nodes c then
        option_map (StWhile c) (translate k nodes b) else None
    | Some (mk_node CReturn [e]) => if expression_at nodes e then Some (StReturn e) else None
    | Some (mk_node CBreak []) => Some StBreak
    | Some (mk_node CContinue []) => Some StContinue
    | Some (mk_node CNull []) => Some StSkip
    | Some (mk_node CExpression _) => Some (StAction id)
    | _ => None
    end
  end.
Definition translate_root nodes root := translate (S (length nodes)) nodes root.

(* A candidate cannot have unbound expression, condition or action IDs.
   Stronger checks (value category, exact C++ operation and target ABI,
   exception/cleanup correspondence) belong to the semantic leaf validator. *)
Definition all_leaves_exist nodes (p : fragment) :=
  LeafCoverageRefinement.covered (expression_at nodes) (expression_at nodes) (expression_at nodes) p.
Lemma combine_many_covered : forall nodes xs p,
  Forall (fun q => forall s, q = Some s -> all_leaves_exist nodes s = true) xs ->
  combine_many xs = Some p -> all_leaves_exist nodes p = true.
Proof.
  intros nodes xs p H. revert p. induction H as [|q qs Q Rest IH]; intros p R.
  - cbn [combine_many fold_right] in R. inversion R. reflexivity.
  - cbn [combine_many fold_right] in R. fold (combine_many qs) in R.
    destruct q as [a|]; [|discriminate].
    destruct (combine_many qs) as [b|] eqn:B; cbn [combine_statements] in R; [|discriminate].
    inversion R; subst p. unfold all_leaves_exist. cbn [LeafCoverageRefinement.covered].
    apply andb_true_iff. split; [apply Q; reflexivity|apply IH; reflexivity].
Qed.
Theorem translation_leaves_exist : forall fuel nodes id p,
  translate fuel nodes id = Some p -> all_leaves_exist nodes p = true.
Proof.
  induction fuel as [|fuel IH]; intros nodes id p R; [discriminate|].
  unfold all_leaves_exist in IH. cbn [translate] in R. destruct (get_node nodes id) as [[tag cs]|] eqn:N; [|discriminate].
  destruct tag.
  - eapply combine_many_covered; [|exact R]. apply Forall_forall. intros q Q.
    apply in_map_iff in Q as [j [E _]]. subst q. intros s H. eapply IH; exact H.
  - destruct cs as [|c [|y [|n [|extra rest]]]]; try discriminate.
    + destruct (expression_at nodes c) eqn:C; [|discriminate].
      destruct (translate fuel nodes y) as [a|] eqn:A; cbn in R; [|discriminate].
      inversion R; subst p. unfold all_leaves_exist. cbn [LeafCoverageRefinement.covered].
      rewrite C, (IH nodes y a A). reflexivity.
    + destruct (expression_at nodes c) eqn:C; [|discriminate].
      destruct (translate fuel nodes y) as [a|] eqn:A; [|discriminate].
      destruct (translate fuel nodes n) as [b|] eqn:B; [|discriminate].
      inversion R; subst p. unfold all_leaves_exist. cbn [LeafCoverageRefinement.covered].
      rewrite C, (IH nodes y a A), (IH nodes n b B). reflexivity.
  - destruct cs as [|c [|b [|extra rest]]]; try discriminate.
    destruct (expression_at nodes c) eqn:C; [|discriminate].
    destruct (translate fuel nodes b) as [a|] eqn:A; cbn in R; [|discriminate].
    inversion R; subst p. unfold all_leaves_exist. cbn [LeafCoverageRefinement.covered].
    rewrite C, (IH nodes b a A). reflexivity.
  - destruct cs as [|e [|extra rest]]; try discriminate.
    destruct (expression_at nodes e) eqn:E; [|discriminate].
    inversion R; subst p. exact E.
  - destruct cs; [inversion R; reflexivity|discriminate].
  - destruct cs; [inversion R; reflexivity|discriminate].
  - destruct cs; [inversion R; reflexivity|discriminate].
  - inversion R; subst p. unfold all_leaves_exist, expression_at. cbn [LeafCoverageRefinement.covered]. now rewrite N.
  - discriminate.
Qed.
Theorem unsupported_root_refused : forall fuel nodes id cs,
  get_node nodes id = Some (mk_node CUnsupported cs) -> translate fuel nodes id = None.
Proof. intros [|fuel] nodes id cs N; [reflexivity|]. cbn [translate]. now rewrite N. Qed.
Theorem missing_root_refused : forall fuel nodes id,
  get_node nodes id = None -> translate fuel nodes id = None.
Proof. intros [|fuel] nodes id N; [reflexivity|]. cbn [translate]. now rewrite N. Qed.

(* Preorder integrity checks: no missing children, duplicate child references
   at one parent, backward edges or cycles. The extractor must separately
   prove that its inventory is the actual instantiated AST. *)
Fixpoint unique_ids (ids : list nat) :=
  match ids with [] => true | x::xs => negb (existsb (Nat.eqb x) xs) && unique_ids xs end.
Definition node_forward (total parent : nat) (n : cursor_node) :=
  unique_ids (children n) && forallb (fun child => (parent <? child) && (child <? total)) (children n).
Fixpoint forward_from total pos (nodes : snapshot) :=
  match nodes with [] => true | n::rest => node_forward total pos n && forward_from total (S pos) rest end.
Definition well_shaped nodes := forward_from (length nodes) 0 nodes.
Lemma forward_from_at : forall nodes total start offset n,
  forward_from total start nodes = true -> nth_error nodes offset = Some n ->
  node_forward total (start + offset) n = true.
Proof.
  induction nodes as [|head rest IH]; intros total start [|off] n W N; try discriminate.
  - cbn in N. inversion N; subst n. cbn in W. apply andb_true_iff in W as [H _].
    now rewrite Nat.add_0_r.
  - cbn in W,N. apply andb_true_iff in W as [_ R].
    replace (start + S off) with (S start + off) by lia. eapply IH; eauto.
Qed.
Theorem snapshot_child_bounds : forall nodes parent n child,
  well_shaped nodes = true -> get_node nodes parent = Some n -> In child (children n) ->
  parent < child /\ child < length nodes.
Proof.
  intros nodes parent n child W N I. unfold well_shaped in W.
  pose proof (forward_from_at nodes (length nodes) 0 parent n W N) as H.
  cbn in H. unfold node_forward in H. apply andb_true_iff in H as [_ B].
  apply forallb_forall with (x:=child) in B; [|exact I].
  apply andb_true_iff in B as [L U]. split; now apply Nat.ltb_lt.
Qed.
End ClangFragmentRefinement.
