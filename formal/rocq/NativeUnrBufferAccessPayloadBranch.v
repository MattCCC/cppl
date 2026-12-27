(* A CDecl selector reads its parent's node, projects the chosen
   alternative and installs the pointer before testing it. Retain the
   actual Load and Begin along the same prefix for subsequent uses. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxLogic
  NativeCxxOperands NativeCxxParser NativeCxxTyping NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDirect
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms
  NativeUnrBufferAccessRoute NativeUnrBufferAccessPlans NativeUnrBufferAccessPayloadSnapshot
  NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses NativeUnrBufferAccessArithmetic
  NativeUnrBufferAccessSpecial.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition select_node name parent := ECall (EId "std::get_if" [TyName name []])
  [EUn UAddr (EMember (EId parent []) "node")].
Definition selected_test name parent x := CDecl pointer_type x (select_node name parent).

Definition selector_names env source name p :=
  assoc "std::get_if" env = None /\ assoc name env = None /\
  exists t, assoc source env = Some (LRef t p).

Definition selector_source x := x = "proof" \/ x = "proposition".

Lemma actual_node : forall env parent source name ty, selector_names env source name parent ->
  resolved kernel_names check_scope (TyName name []) = Some ty ->
  selector_source source -> evaluated check_scope env (select_node name source) =
    L.get_if ty (RVal (VPtr (Some (NativeCxxValue.member parent F_node)))).
Proof.
  intros * (Fun & TypeName & u & Bound) Resolved Source.
  unfold evaluated,select_node. cbn [Text.eval]. rewrite Fun.
  change (Text.type_arguments kernel_names check_scope env [TyName name []]
    (fun us => L.operands false
      (Text.roles_in (Text.drops_self env)
        (Text.rests kernel_names kernel_global kernel_layout kernel_tables check_scope env)
        (evaluated check_scope env)
        [EUn UAddr (EMember (EId source []) "node")])
      (Text.library_function kernel_layout "std::get_if" us)) = L.get_if ty
        (RVal (VPtr (Some (NativeCxxValue.member parent F_node))))).
  cbn [Text.type_arguments]. rewrite TypeName,Resolved.
  unfold evaluated,L.operands.
  cbn [Text.roles_in Text.drops_self L.in_turn L.act Text.operand_of Text.eval].
  unfold L.sequel,Text.variable_named. rewrite Bound. destruct Source as [->| ->]; reflexivity.
Qed.

Section Branch.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Variable path : path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation known := (locals z i a check_scope).
Local Abbreviation safe := (protects i a n).
Local Abbreviation at_heap := (on_heap i a n).
Local Abbreviation seen := (on_path path).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).

Lemma earlier : forall G sigma c K s, NativeUnrBufferDistance.pending i a n G sigma (Running c K s) ->
  (forall p, reads_writes c p -> root p <> a) -> seen (Running c K s).
Proof.
  intros * Try Plain. destruct (pending_edge path z i a n G sigma _ Try) as (after & Edge).
  - intro Hit. destruct (proj2 (current_access _ _ _ _ _ _ _ Hit)) as (p & Read & Eq).
    exact (Plain p Read Eq).
  - now exists G,sigma,after.
Qed.

Lemma install_selector : forall M K p name t q k s h j w,
  resolved kernel_names check_scope (TyName name []) = Some t ->
  seen (Running (Load (NativeCxxValue.member p F_node) k) K s) ->
  fetch M (NativeCxxValue.member p F_node) = Some (VAlt j w) -> M = memory s ->
  chosen_pointer M p t j w q -> permitted_value i a (VPtr q) -> guarded_pointer h ->
  (forall b, writes (at_cell b) -> from_node seen p b q ->
    safe (Automatic b::K) (h (at_cell b))) ->
  at_heap M K (Begin (VPtr q) h).
Proof.
  intros * Resolved Read Value -> Chosen Perm Guard Next b Eq G sigma Try.
  pose proof Try as (_ & _ & _ & _ & Run & _).
  pose proof (earlier _ _ _ _ _ Try (fun p H => match H with end)) as Start.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Perm)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  assert (Safe : writes (at_cell (next b))).
  { refine (ordinary_begin _ _ _ _ _ _ _ _ _ Pending G eq_refl Run _).
    intros (c & r & f & Bad & _). discriminate Bad. }
  assert (Node : from_node seen p (next b) q).
  { exists name,t,j,w,K,k,s,h. split; [exact Resolved|]. split; [exact Read|].
    split; [exact Value|]. split; [exact Chosen|]. exists b.
    exact (conj Eq (conj Start (conj eq_refl Guard))). }
  exact (Next _ Safe Node _ _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.

Lemma observe_load : forall K p k, reads p ->
  (forall s v, seen (Running (Load p k) K s) ->
    fetch (memory s) p = Some v -> at_heap (memory s) K (k v)) -> safe K (Load p k).
Proof.
  intros * Read Next s G sigma Try. pose proof Try as (Check & Ow & _ & _ & Run & _).
  assert (Seen : seen (Running (Load p k) K s)).
  { eapply earlier; [exact Try|]. intros q [-> Whole]. exact (proj2 Read Whole). }
  destruct (NativeUnrBufferDirect.read_next _ _ _ _ _ _ _ Check Ow Run) as (v & Fetch & _).
  exact (NativeUnrBufferAccessSpecial.known_load i a n K p k s v Read Fetch
    (Next s v Seen Fetch _ eq_refl) _ _ Try).
Qed.

Lemma selected_program : forall K p name t k h, visible i p ->
  resolved kernel_names check_scope (TyName name []) = Some t ->
  (forall q, k (RVal (VPtr q)) = Begin (VPtr q) h) -> guarded_pointer h ->
  (forall b q, writes (at_cell b) -> from_node seen p b q -> safe (Automatic b::K) (h (at_cell b))) ->
  safe K (L.get_if t (RVal (VPtr (Some (NativeCxxValue.member p F_node)))) k).
Proof.
  intros * Vis Resolved BeginAt Guard Next.
  pose proof (part_read i a p 0 (PField F_node) Vis) as Read.
  apply observe_load; [exact Read|]. intros s v Seen Get. destruct v; try apply heap_fault.
  assert (Install : forall q,
    chosen_pointer (memory s) p t i0 v q -> permitted_value i a (VPtr q) ->
    at_heap (memory s) K (k (RVal (VPtr q)))).
  { intros q Chosen Perm. rewrite BeginAt.
    refine (install_selector _ _ _ _ _ _ _ _ _ _ _ Resolved Seen Get eq_refl Chosen Perm Guard _).
    exact (fun b => Next b q). }
  change (at_heap (memory s) K
    ((if has_type t v then L.sequel (L.part (NativeCxxValue.member p F_node) (PAlt i0))
      (fun q => L.done (RVal (VPtr (Some q)))) else L.done (RVal (VPtr None))) k)).
  destruct (has_type t v) eqn:Test.
  - apply heap_part; [exact Read|]. intros q Here Right. apply Install.
    + unfold chosen_pointer. rewrite Test. unfold current_part in Here.
      destruct (lookup _ _) as [c|] eqn:Look; [|discriminate Here].
      injection Here as <-. exists c. split; reflexivity.
    + apply O.every_leaf; [reflexivity|exact Right].
  - apply Install.
    + unfold chosen_pointer. now rewrite Test.
    + apply O.every_leaf; [reflexivity|exact I].
Qed.

Definition selector_tail env x (k : links -> bool -> L.prog control) r :=
  Text.declare kernel_names kernel_layout marks check_scope pointer_type x r env
    (fun ls => match ls with
     | (_, (LObj _ p | LRef _ p)) :: _ =>
         L.sequel (Text.truth (casts kernel_tables) (RLoc p)) (k ls)
     | _ => L.fault (A:=control) Control
     end).
Definition selector_binding (env : links) x b := (x,LObj RPtr (at_cell b)) :: env.

Theorem selected_condition : forall K env p name source x t
  (k : links -> bool -> L.prog control) (ret : control -> command), known env -> catch K ->
  selector_names env source name p -> visible i p -> selector_source source ->
  resolved kernel_names check_scope (TyName name []) = Some t ->
  W.named check_scope x = false ->
  (forall b, let ls := selector_binding env x b in
    writes (at_cell b) -> known ls -> pointer_local seen p ls x ->
    forall bit, safe (Automatic b::K) (k ls bit (fun u => Leave (ret u)))) ->
  safe K (Text.test kernel_names kernel_global kernel_layout kernel_tables marks check_scope env
    (selected_test name source x) k ret).
Proof.
  intros * Known Catch Names Visible Source Resolved Ordinary Next.
  change (safe K (evaluated check_scope env (select_node name source)
     (fun r => selector_tail env x k r ret))).
  rewrite (actual_node _ _ _ _ _ Names Resolved Source).
  refine (selected_program K p name t (fun r => selector_tail env x k r ret)
    (fun b => Text.truth (casts kernel_tables) (RLoc b)
      (fun bit => k ((x,LObj RPtr b)::env) bit (fun u => Leave (ret u))))
    Visible Resolved (fun _ => eq_refl) (fun _ => eq_refl) _).
  intros b q Right Node.
  apply (NativeUnrBufferAccessArithmetic.truth_result i a n
    (RLoc (at_cell b)) (writable_read _ _ _ Right)); [now apply catch_automatic|].
  intros bit _. apply Next; [exact Right| |].
  - apply locals_cons; [exact Known|exact I|]. cbn [local_right]. now rewrite Ordinary.
  - exists b,q. split; [|exact Node]. cbn [selector_binding assoc]. now rewrite String.eqb_refl.
Qed.
End Branch.
