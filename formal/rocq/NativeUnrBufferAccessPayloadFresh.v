(* The current generation of a newly built goal is known before
   selection. A successful get_if freezes that generation on the
   alternative. A null result leaves the same heap after Leave. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrMarks
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessPrograms NativeUnrBufferBindings NativeUnrBufferAccessBinding
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessPlans NativeUnrBufferAccessContext
  NativeUnrBufferAccessRoles NativeUnrBufferAccessSyntax NativeUnrBufferAccessSelfReturn
  NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin
  NativeUnrBufferAccessPayloadAssembly NativeUnrBufferAccessPayloadSites NativeUnrBufferAccessPayloadParent
  NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation NativeUnrBufferAccessPayloadBranch NativeUnrBufferAccessPayloadScope
  NativeUnrBufferAccessPayloadSnapshot NativeUnrBufferAccessScopes NativeUnrBufferAccessControl
  NativeUnrBufferLexical NativeUnrBufferAccessSteps NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferAccessPayloadStamped NativeUnrBufferStructural NativeUnrBufferPrograms
  NativeUnrBufferClosures NativeUnrBufferGrants NativeUnrBufferAgreement.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses NativeUnrArgumentPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Module Args := NativeUnrArgumentPositions.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
#[local] Instance policy : reference_policy := SeparateMembers.

Local Abbreviation ordinary_scope := (@scoped stack_only unobserved).

Definition fresh_fields fs :=
  exists fields, fs = [(F_node,VAlt 0 (VObj C_Eq fields))] \/ fs = [(F_node,VAlt 6 (VObj C_Exists fields))].

Definition generated_at i a path b M := write_place i a (at_cell b) /\
  exists fs, lookup b M = Some (Cell 0 (VObj C_Proposition fs)) /\
    NativeUnrBufferLexical.installed (on_path path) (VObj C_Proposition fs) b /\
    local_data (VObj C_Proposition fs) /\ fresh_fields fs.

Definition fresh_reference i a path env M :=
  exists b t, generated_at i a path b M /\ assoc "proposition" env = Some (LRef t (at_cell b)).

Definition bound_on {focus : prefix_kind} i a n M {B} (p : L.prog B) (Q : B -> Prop) :=
  forall K k, NativeUnrBufferDistance.catches i a n K ->
    (forall v, Q v -> protects i a n K (k v)) ->
    (forall v, ordinary_scope K closed (k v)) -> on_heap i a n M K (p k).

Section Fresh.
Variable z : O.ghost * drawing.
Variable path : path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation known := (scoped_names z path i a check_scope).
Local Abbreviation safe := (protects i a n).
Local Abbreviation seen := (on_path path).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation at_heap := (on_heap i a n).

Definition fresh_body :=
  forall m, m < n -> forall f stmt kind env M,
    kernel_function 320 = Some f -> fn_body f = Some stmt ->
    kind_of kernel_names (scope_of f) (fn_return f) = Some kind ->
    W.statement (scope_of f) stmt = true -> walk (scope_of f) (fn_names 320 f) stmt = true ->
    parameters z i a (scope_of f) env -> matches z path i a (fn_names 320 f) env ->
    fresh_reference i a path env M ->
    bound_on i a m M (Text.body_in kernel_names kernel_global kernel_layout
      kernel_tables marks (scope_of f) kind stmt env) (kind_result i a kind).

Lemma fresh_selected : forall M b t j w q, checking i -> owed i -> linear i z path ->
  generated_at i a path b M -> chosen_pointer M (at_cell b) t j w q ->
  forall p, q = Some p -> validation_slot i a path p.
Proof.
  intros * Check Ow Whole (Write & fs & Here & Start & Data & _) Chosen p ->.
  unfold chosen_pointer in Chosen. destruct (has_type _ _); [|discriminate].
  destruct Chosen as (c & At & Eq).
  cbn [root at_cell] in At. rewrite Here in At. injection At as <-. injection Eq as ->.
  right. split.
  - apply (write_projection _ _ _ _ Write).
    split; [reflexivity|now exists [PField F_node;PAlt j]].
  - exact (stamped_projection z path i b C_Proposition fs [PAlt j] Check Ow Whole Start Data).
Qed.

Lemma fresh_install : forall M b K name t q k s h j w, linear i z path ->
  generated_at i a path b M ->
  resolved kernel_names check_scope (TyName name []) = Some t ->
  seen (Running (Load (NativeCxxValue.member (at_cell b) F_node) k) K s) ->
  fetch M (NativeCxxValue.member (at_cell b) F_node) = Some (VAlt j w) -> M = memory s ->
  chosen_pointer M (at_cell b) t j w q -> permitted_value i a (VPtr q) -> guarded_pointer h ->
  (forall d, write_place i a (at_cell d) -> from_node seen (at_cell b) d q ->
    (forall p, q = Some p -> validation_slot i a path p) ->
    at_heap ((d,Cell 0 (VPtr q))::M) (Automatic d::K) (h (at_cell d))) ->
  at_heap M K (Begin (VPtr q) h).
Proof.
  intros * Whole Parent Resolved Read Value -> Chosen Perm Guard Next u Eq G sigma Try.
  pose proof Try as (Check & Ow & _ & _ & Run & _).
  pose proof (earlier z path _ _ _ _ _ _ _ _ Try (fun p H => match H with end)) as Start.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Perm)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  assert (Safe : write_place i a (at_cell (next u))).
  { refine (ordinary_begin _ _ _ _ _ _ _ _ _ Pending G eq_refl Run _).
    intros (c & r & f & Bad & _). discriminate Bad. }
  assert (Node : from_node seen (at_cell b) (next u) q).
  { exists name,t,j,w,K,k,s,h. split; [exact Resolved|]. split; [exact Read|].
    split; [exact Value|]. split; [exact Chosen|]. exists u.
    exact (conj Eq (conj Start (conj eq_refl Guard))). }
  refine (Next _ Safe Node (fresh_selected _ _ _ _ _ _ Check Ow Whole Parent Chosen)
    (born (VPtr q) u) _ _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
  cbn [born memory]. now rewrite Eq.
Qed.

Lemma fresh_match : forall M b t j w p,
  generated_at i a path b M ->
  fetch M (NativeCxxValue.member (at_cell b) F_node) = Some (VAlt j w) ->
  chosen_pointer M (at_cell b) t j w (Some p) ->
  has_type t (VObj C_Eq []) = true \/ has_type t (VObj C_Exists []) = true.
Proof.
  intros * (_ & fs & Here & _ & _ & fields & Shape) Get Chosen.
  unfold chosen_pointer in Chosen. destruct (has_type t w) eqn:Test; [|discriminate].
  unfold fetch in Get. cbn [root NativeCxxValue.member at_cell] in Get. rewrite Here in Get.
  destruct Shape as [->| ->]; injection Get as <- <-.
  - left. destruct t; exact Test.
  - right. destruct t; exact Test.
Qed.

Theorem fresh_condition : forall M K ns env name x t
    (k : links -> bool -> L.prog control) (ret : control -> command), linear i z path ->
  known ns env -> catch K -> assoc "std::get_if" ns = None -> assoc name ns = None ->
  fresh_reference i a path env M ->
  resolved kernel_names check_scope (TyName name []) = Some t ->
  W.named check_scope x = false ->
  (forall p b, let ls := selector_binding env x b in
    known (tested_names (selected_test name "proposition" x) ns) ls ->
    validation_pointer i a path p ls x ->
    (has_type t (VObj C_Eq []) = true \/ has_type t (VObj C_Exists []) = true) ->
    safe (Automatic b::K) (k ls true (fun u => Leave (ret u)))) ->
  (forall b q, let ls := selector_binding env x b in
    at_heap ((b,Cell 0 (VPtr q))::M) (Automatic b::K) (k ls false (fun u => Leave (ret u)))) ->
  at_heap M K (Text.test kernel_names kernel_global kernel_layout kernel_tables marks check_scope env
    (selected_test name "proposition" x) k ret).
Proof.
  intros * Whole Scope Catch Fun Tag (b & u & Parent & Bound) Resolved Ordinary Yes No.
  assert (Names : selector_names env "proposition" name (at_cell b)).
  { split; [exact (locally_free z path i a _ _ _ Scope Fun)|].
    split; [exact (locally_free z path i a _ _ _ Scope Tag)|]. now exists u. }
  change (at_heap M K (evaluated check_scope env (select_node name "proposition")
     (fun r => selector_tail env x k r ret))).
  rewrite (actual_node _ _ _ _ _ Names Resolved (or_intror eq_refl)).
  pose proof (part_read i a (at_cell b) 0 (PField F_node) (proj1 (proj1 Parent))) as Read.
  intros s <- G sigma Try.
  pose proof (earlier z path i a n G sigma _ _ _ Try
    ltac:(intros q [-> Full]; exact (proj2 Read Full))) as Seen.
  refine (heap_load i a n (memory s) K (NativeCxxValue.member (at_cell b) F_node)
    _ Read _ s eq_refl _ _ Try).
  intros v Get _. destruct v; try apply heap_fault.
  set (h := fun d => Text.truth (casts kernel_tables) (RLoc d)
    (fun bit => k ((x,LObj RPtr d)::env) bit (fun u => Leave (ret u)))).
  assert (Install : forall q,
    chosen_pointer (memory s) (at_cell b) t i0 v q -> permitted_value i a (VPtr q) ->
    at_heap (memory s) K (Begin (VPtr q) h)).
  { intros q Chosen Perm.
    refine (fresh_install _ _ _ _ _ _ _ _ h _ _ Whole Parent Resolved Seen Get eq_refl Chosen Perm
      (fun _ => eq_refl) _).
    intros d Right Node Selection. apply heap_load; [now apply writable_read|].
    intros v0 Lookup _. assert (Front : fetch ((d,Cell 0 (VPtr q))::memory s) (at_cell d) = Some (VPtr q)).
    { unfold fetch. cbn [at_cell root lookup]. now rewrite Nat.eqb_refl. }
    rewrite Front in Lookup. injection Lookup as <-. destruct q as [p|].
    - intros state _. apply (Yes (at_cell b) d).
      + apply fresh_object; [exact Scope| |exact Right].
        apply locals_cons; [exact (proj1 Scope)|exact I|]. cbn [local_right]. now rewrite Ordinary.
      + exists d,(Some p). split; [|exact (conj Node Selection)].
        cbn [selector_binding assoc]. now rewrite String.eqb_refl.
      + exact (fresh_match _ _ _ _ _ _ Parent Get Chosen).
    - exact (No d None). }
  change (at_heap (memory s) K
    ((if has_type t v then L.sequel (L.part (NativeCxxValue.member (at_cell b) F_node) (PAlt i0))
      (fun q => L.done (RVal (VPtr (Some q)))) else L.done (RVal (VPtr None)))
      (fun r => selector_tail env x k r ret))).
  destruct (has_type t v) eqn:Test.
  - apply heap_part; [exact Read|]. intros q Here Right. refine (Install (Some q) _ _).
    + unfold chosen_pointer. rewrite Test. unfold current_part in Here.
      destruct (lookup _ _) as [c|] eqn:Look; [|discriminate Here].
      injection Here as <-. exists c. split; reflexivity.
    + apply O.every_leaf; [reflexivity|exact Right].
  - refine (Install None _ _).
    + unfold chosen_pointer. now rewrite Test.
    + apply O.every_leaf; [reflexivity|exact I].
Qed.
End Fresh.
