(* Fresh reconstruction of term children: the source copies only metadata,
   reserves the output vector, and traverses the input vector in order.
   The prefix in this model denotes live logical entries, not byte addresses.
   On a returning error or exception it is retired; a child with undefined
   behavior or termination is NOT silently converted to a refusal. *)
From Stdlib Require Import List String Bool Arith.
From CppL Require Import Syntax Typing Normalize NativeExecution NativeSubstitutionExecution
  NativeNormalizerExecution CheckedSubstitution NativeBoxSource.
Import ListNotations.
Local Open Scope nat_scope.

Definition fresh_child_step := term -> outcome unit (option term).
Fixpoint fresh_children (step : fresh_child_step) (pending reversed : list term)
    {struct pending} : outcome (list term) bool :=
  match pending with
  | [] => Returned (rev reversed) true
  | x :: xs => match step x with
    | Returned _ (Some y) => fresh_children step xs (y :: reversed)
    | Returned _ None => Returned [] false
    | Raised _ ex => Raised [] ex
    | Undefined => Undefined
    | Terminated => Terminated end
  end.
Definition fresh_child_relation (step : fresh_child_step) x y :=
  step x = Returned tt (Some y).
Definition fresh_construct (step : fresh_child_step) (children : list term)
    (metadata_failure reserve_failure : option exception_kind) : outcome (list term) bool :=
  match metadata_failure with
  | Some ex => Raised [] ex
  | None => match reserve_failure with
    | Some ex => Raised [] ex
    | None => fresh_children step children [] end end.

Theorem fresh_children_success : forall step pending reversed out,
  fresh_children step pending reversed = Returned out true ->
  exists ys, Forall2 (fresh_child_relation step) pending ys /\ out = rev reversed ++ ys.
Proof.
  intros step pending. induction pending as [|x xs IH]; intros reversed out E.
  - cbn [fresh_children] in E. inversion E; subst out.
    exists []. split; [constructor|now rewrite app_nil_r].
  - cbn [fresh_children] in E.
    destruct (step x) as [u [y|]|u ex| |] eqn:X; try discriminate.
    destruct u. destruct (IH (y :: reversed) out E) as [ys [R ->]].
    exists (y :: ys). split.
    + constructor; [exact X|exact R].
    + simpl. now rewrite <- app_assoc.
Qed.
Theorem fresh_children_complete : forall step pending ys,
  Forall2 (fresh_child_relation step) pending ys -> forall reversed,
  fresh_children step pending reversed = Returned (rev reversed ++ ys) true.
Proof.
  intros step pending ys R. induction R as [|x y xs ys H R IH]; intros reversed.
  - simpl. now rewrite app_nil_r.
  - cbn [fresh_children]. unfold fresh_child_relation in H. rewrite H, IH.
    simpl. now rewrite <- app_assoc.
Qed.
Theorem fresh_children_refusal_cleanup : forall step pending reversed out,
  fresh_children step pending reversed = Returned out false -> out = [].
Proof.
  intros step pending. induction pending as [|x xs IH]; intros reversed out E;
    cbn [fresh_children] in E; [discriminate|].
  destruct (step x) as [u [y|]|u ex| |] eqn:X; try discriminate.
  - eapply IH; exact E.
  - now inversion E.
Qed.
Theorem fresh_children_exception_cleanup : forall step pending reversed out ex,
  fresh_children step pending reversed = Raised out ex -> out = [].
Proof.
  intros step pending. induction pending as [|x xs IH]; intros reversed out ex E;
    cbn [fresh_children] in E; [discriminate|].
  destruct (step x) as [u [y|]|u e| |] eqn:X; try discriminate.
  - eapply IH; exact E.
  - now inversion E.
Qed.
Theorem fresh_children_no_undefined : forall step pending reversed,
  (forall x, In x pending -> step x <> Undefined) ->
  fresh_children step pending reversed <> Undefined.
Proof.
  intros step pending. induction pending as [|x xs IH]; intros reversed Safe E;
    cbn [fresh_children] in E; [discriminate|].
  destruct (step x) as [u [y|]|u ex| |] eqn:X; try discriminate.
  - apply (IH (y :: reversed)); [intros z I; apply Safe; now right|exact E].
  - apply (Safe x); [now left|exact X].
Qed.
Theorem fresh_construct_success : forall step children mf rf out,
  fresh_construct step children mf rf = Returned out true ->
  mf = None /\ rf = None /\ Forall2 (fresh_child_relation step) children out.
Proof.
  intros step children [m|] [r|] out E; cbn [fresh_construct] in E; try discriminate.
  destruct (fresh_children_success _ _ _ _ E) as [ys [R ->]]. simpl. auto.
Qed.
Theorem fresh_construct_failure_atomic : forall step children mf rf out ex,
  fresh_construct step children mf rf = Raised out ex -> out = [].
Proof.
  intros step children [m|] [r|] out ex E; cbn [fresh_construct] in E;
    try solve [inversion E; reflexivity]. eapply fresh_children_exception_cleanup; eauto.
Qed.
Theorem fresh_construct_refusal_atomic : forall step children mf rf out,
  fresh_construct step children mf rf = Returned out false -> out = [].
Proof.
  intros step children [m|] [r|] out E; cbn [fresh_construct] in E; try discriminate.
  eapply fresh_children_refusal_cleanup; eauto.
Qed.
Theorem fresh_construct_no_undefined : forall step children mf rf,
  (forall x, In x children -> step x <> Undefined) ->
  fresh_construct step children mf rf <> Undefined.
Proof.
  intros step children [m|] [r|] Safe; cbn [fresh_construct]; try discriminate.
  now apply fresh_children_no_undefined.
Qed.

(* The no-exception branch of the prefix model is exactly the single-pass
   child loop actually called by definition_substitute in normalize_run. *)
Theorem fresh_children_definition_loop : forall (step : term -> option term) pending reversed,
  fresh_children (fun t => Returned tt (step t)) pending reversed =
  match substitute_children step pending with
  | Some ys => Returned (rev reversed ++ ys) true
  | None => Returned [] false end.
Proof.
  intros step pending. induction pending as [|x xs IH]; intros reversed;
    cbn [fresh_children substitute_children].
  - now rewrite app_nil_r.
  - destruct (step x) as [y|]; [|reflexivity]. rewrite IH.
    destruct (substitute_children step xs); [|reflexivity].
    simpl. now rewrite <- app_assoc.
Qed.
Theorem fresh_construct_definition_loop : forall (step : term -> option term) pending,
  fresh_construct (fun t => Returned tt (step t)) pending None None =
  match substitute_children step pending with
  | Some ys => Returned ys true | None => Returned [] false end.
Proof.
  intros. unfold fresh_construct. rewrite fresh_children_definition_loop.
  destruct (substitute_children step pending); reflexivity.
Qed.

(* Preserve all metadata fields explicitly. Projection and element use fixed
   logical arities; malformed native vectors are not logical inhabitants. *)
Inductive rebuild_head :=
| RebuildCall (d : nat)
| RebuildPrim (o : op) (w : nat) (s : bool)
| RebuildProjection (D : ty) (i : nat)
| RebuildElement (D : ty)
| RebuildFloat (o : fop) (T : ty).
Definition split_rebuild (t : term) : option (rebuild_head * list term) :=
  match t with
  | Call d ts => Some (RebuildCall d, ts)
  | Prim o w s ts => Some (RebuildPrim o w s, ts)
  | Proj D i u => Some (RebuildProjection D i, [u])
  | Elem D u x => Some (RebuildElement D, [u;x])
  | FPrim o T ts => Some (RebuildFloat o T, ts)
  | _ => None end.
Definition assemble_rebuild (h : rebuild_head) (children : list term) : option term :=
  match h with
  | RebuildCall d => Some (Call d children)
  | RebuildPrim o w s => Some (Prim o w s children)
  | RebuildProjection D i => match children with [u] => Some (Proj D i u) | _ => None end
  | RebuildElement D => match children with [u;x] => Some (Elem D u x) | _ => None end
  | RebuildFloat o T => Some (FPrim o T children) end.
Theorem rebuild_metadata_exact : forall t h xs,
  split_rebuild t = Some (h,xs) -> assemble_rebuild h xs = Some t.
Proof.
  intros t h xs E. destruct t; cbn [split_rebuild] in E; try discriminate;
    inversion E; reflexivity.
Qed.
Lemma fresh_relation_native_rows : forall step (leaf : nat -> term -> Prop) xs ys,
  (forall x y, fresh_child_relation step x y -> native_twalk leaf x y) ->
  Forall2 (fresh_child_relation step) xs ys -> native_trows leaf xs ys.
Proof.
  intros step leaf xs ys H R. induction R; constructor; auto.
Qed.
Theorem fresh_construct_native_rows : forall step (leaf : nat -> term -> Prop) xs mf rf ys,
  (forall x y, fresh_child_relation step x y -> native_twalk leaf x y) ->
  fresh_construct step xs mf rf = Returned ys true -> native_trows leaf xs ys.
Proof.
  intros step leaf xs mf rf ys H E.
  apply fresh_construct_success in E as [_ [_ R]]. eapply fresh_relation_native_rows; eauto.
Qed.
Theorem rebuild_from_native_rows : forall (leaf : nat -> term -> Prop) t h xs ys u,
  split_rebuild t = Some (h,xs) -> native_trows leaf xs ys ->
  assemble_rebuild h ys = Some u -> native_twalk leaf t u.
Proof.
  intros leaf t h xs ys u S R E.
  destruct t as [i|w s v|d ts|o w s ts|D i t|D t x|F bits|o T ts];
    cbn [split_rebuild] in S; try discriminate; inversion S; subst h xs; clear S.
  - cbn [assemble_rebuild] in E. inversion E; subst u. constructor. exact R.
  - cbn [assemble_rebuild] in E. inversion E; subst u. constructor. exact R.
  - inversion R; subst.
    match goal with H : native_trows _ [] _ |- _ => inversion H; subst end.
    cbn [assemble_rebuild] in E. inversion E; subst u. constructor. assumption.
  - inversion R; subst.
    match goal with H : native_trows _ [_] _ |- _ => inversion H; subst end.
    match goal with H : native_trows _ [] _ |- _ => inversion H; subst end.
    cbn [assemble_rebuild] in E. inversion E; subst u. constructor; assumption.
  - cbn [assemble_rebuild] in E. inversion E; subst u. constructor. exact R.
Qed.
Theorem fresh_rebuild_checked : forall step (leaf : nat -> term -> Prop) f t h xs ys u mf rf,
  (forall i r, leaf i r -> f i = Some r) ->
  (forall x y, fresh_child_relation step x y -> native_twalk leaf x y) ->
  split_rebuild t = Some (h,xs) -> fresh_construct step xs mf rf = Returned ys true ->
  assemble_rebuild h ys = Some u -> checked_tsubst f t = Some u.
Proof.
  intros. eapply native_walk_checked; [exact H|].
  eapply rebuild_from_native_rows; [exact H1| |exact H3].
  eapply fresh_construct_native_rows; eauto.
Qed.
Theorem fresh_definition_children_refine : forall step fuel args xs mf rf ys,
  (forall x y, fresh_child_relation step x y -> definition_substitute fuel args x = Some y) ->
  fresh_construct step xs mf rf = Returned ys true -> ys = map (tsubst (argsub args)) xs.
Proof.
  intros step fuel args xs mf rf ys H E. apply fresh_construct_success in E as [_ [_ R]].
  induction R as [|x y xs ys R Rest IH]; simpl; [reflexivity|].
  pose proof (H x y R) as V. apply definition_substitute_refines in V. now rewrite V, IH.
Qed.

(* Bind the helper's exact metadata-field constructors to the actual captured
   source. Source identity is separate from the represented execution model. *)
Local Open Scope string_scope.
Definition rebuild_source_lines : list string := [
  "#pragma once";
  "";
  "#include ""cppl/kernel/term.hpp""";
  "";
  "namespace cppl::kernel::detail {";
  "";
  "// Copy the node's metadata, never its recursively owned argument vector.";
  "// A new child is constructed only by the caller's checked traversal.";
  "[[nodiscard]] inline Call empty_term_node(const Call& node) {";
  "    return Call{node.callee, {}};";
  "}";
  "[[nodiscard]] inline Prim empty_term_node(const Prim& node) {";
  "    return Prim{node.op, node.type, {}};";
  "}";
  "[[nodiscard]] inline Projection empty_term_node(const Projection& node) {";
  "    return Projection{node.domain, node.index, {}};";
  "}";
  "[[nodiscard]] inline Element empty_term_node(const Element& node) {";
  "    return Element{node.domain, {}};";
  "}";
  "[[nodiscard]] inline FloatPrim empty_term_node(const FloatPrim& node) {";
  "    return FloatPrim{node.op, node.type, {}};";
  "}";
  "";
  "} // namespace cppl::kernel::detail"
].
Definition recognize_rebuild_source src := lines_eqb src rebuild_source_lines.
Theorem rebuild_source_exact : forall src,
  recognize_rebuild_source src = true <-> src = rebuild_source_lines.
Proof. intros. apply lines_eqb_exact. Qed.
