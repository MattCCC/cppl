(* The allocation of the by-value operand and its uses must lie on
   the same ordered execution. Reuse the linear prefixes that record
   recursive proof arguments and the common post-placement clock. *)
From Stdlib Require Import List Arith Bool ZArith Lia Relations.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxLogic
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrMarks NativeUnrBufferReview
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferBindings NativeUnrBufferStatements
  NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferInput NativeUnrBufferDecl NativeUnrBufferTableScope NativeUnrBufferPrograms NativeUnrBufferDispatch NativeUnrBufferExpressions
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect
  NativeUnrBufferCountOrigin NativeUnrBufferGeneration NativeUnrBufferPlacement
  NativeUnrBufferStoreSites NativeUnrBufferOperandOrigin NativeUnrBufferOperandHistory
  NativeUnrBufferContainerView NativeUnrBufferConstruction NativeUnrBufferExchangeParameter
  NativeUnrBufferFactSubject NativeUnrBufferRepairShape NativeUnrBufferMoveView NativeUnrBufferDamage.
From CppL Require NativeKernelGuardWalks NativeUnrBufferSelector NativeUnrBufferFields NativeUnrSource NativeUnrRun.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module Text := NativeUnrSource.

Section Roots.
Variable i : invocation.
Local Abbreviation base := (next (placed i)).
Local Instance post : monitor := AfterPlacement base.

Section Review.
Variable home : nat -> Prop.
Local Instance inspect : traversal := TraceExchange home.

Lemma checked_call : forall j f code args, kernel_function j = Some f ->
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros * Found.
  destruct (Pos.eqb_spec j 305) as [->|A].
  { exact (exchange_entry home base _ _ _ _ (or_introl eq_refl) Found). }
  destruct (Pos.eqb_spec j 367) as [->|B].
  { exact (exchange_entry home base _ _ _ _ (or_intror eq_refl) Found). }
  apply function_scope; [discriminate 1|]. apply (@pieces_from_body inspect post j f Found); [discriminate 1|].
  intros s Body. destruct (Pos.eqb_spec j 321) as [->|Other].
  - assert (Look : kernel_function 321 = Some NativeUnrBufferSelector.AtSelection.under_tree)
      by (vm_compute; reflexivity).
    rewrite Look in Found. injection Found as <-.
    refine (@body_with_test inspect post 321 _ s Look ltac:(discriminate 1) _ Body). vm_compute. reflexivity.
  - refine (@body_in_scope inspect post j f s Found _ Body).
    unfold body_selected, inspect.
    rewrite (proj2 (Pos.eqb_neq _ _) Other), (proj2 (Pos.eqb_neq _ _) A),
      (proj2 (Pos.eqb_neq _ _) B). reflexivity.
Qed.

Lemma checked_entry : forall x, @in_frames post inspect x -> @scoped_body inspect post x.
Proof.
  intros [c K s| |] Frames; try exact I. destruct c; try exact I.
  - apply (@body_checked inspect post), (@libraries_checked inspect post).
    intros f _ _ Look.
    exact (checked_call _ _ (snd (entry_of (mk_limit marks) i0)) args Look (Caller k :: K) Return
      (fun _ => I)).
  - apply (@body_checked inspect post), (@libraries_checked inspect post).
    destruct f as [self sc kind ps body env].
    destruct Frames as (G & _ & fresh & [A _] & _).
    inversion A as [self' sc' kind' ps' body' env' Test Links]; subst.
    change (unmarked_locals body && instructions body = true) in Test.
    apply andb_prop in Test as [Plain Pass].
    apply (@lambda_scope inspect post).
    + exact (closure_program inspect sc body ltac:(discriminate 1) Plain Pass).
    + intros _. exact A.
    + intro. exact I.
Qed.

Definition examined_on (path : path_edge) := forall x, on_path path x ->
  base <= clock_of x -> @reviewed_at inspect post x.

End Review.

(* Defer the choice of the set of addresses until the path is fixed.
   It can then include the container born earlier on that path without
   including a cell born on a different branch at the same clock. *)
Lemma inspected_prefix : forall G d, checking i -> owed i -> led i G d ->
  exists path, linear i (G,d) path /\ forall home, examined_on home path ->
    @AfterArguments.phase i (TraceExchange home) (snd d).
Proof.
  intros * Check Ow Run. induction Run as [sigma|G [sigma x] a e d Run IH Step].
  - exists (fun _ _ => False). split; [split; intros; contradiction|].
    intros home _. left.
    exact (checking_installation i _ Check Ow
      (@AfterArguments.opening_body i (TraceExchange home) eq_refl)).
  - destruct IH as (path & Whole & Prev).
    assert (Edge : advances i (G,(sigma,x)) (ghosted G x,d)).
    { split; [reflexivity|now exists a,e]. }
    eexists. split; [exact (extend_path _ _ _ _ Whole Run Edge)|].
    intros home Review.
    refine (@AfterArguments.phase_step i (TraceExchange home) _ _ _ _ _ _ Check Ow Run Step
      (checked_entry home x) (Review x _) (Prev home _)).
    + exists G,sigma,(ghosted G x,d). right. now split.
    + intros z (H & tau & y & There). apply Review. exists H,tau,y. now left.
Qed.

Definition owned_on path a :=
  base <= a /\ exists v k K s, container_value v /\
    on_path path (Running (Begin v k) K s) /\ next s = a /\ unmarked_start (k (at_cell a)).

Lemma checked_uses : forall target path, checking i -> owed i ->
  linear i target path -> examined_on (owned_on path) path.
Proof.
  intros * Check Ow Whole x Seen Clock. split.
  - intros v k K s ->. exact Clock.
  - split.
    + intros v k K s -> Tag Plain. split; [exact Clock|].
      exists v,k,K,s. exact (conj Tag (conj Seen (conj eq_refl Plain))).
    + intros a k K s v -> [_ (w & h & J & b & Tag & Birth & Time & _)] Read.
      destruct Seen as (G & sigma & y & Use).
      pose proof (born_before_read _ _ _ _ _ _ _ _ _ _ w h Check Ow Whole Use
        (ex_intro _ J (ex_intro _ b (conj Birth Time)))) as BirthAt.
      unfold fetch in Read. cbn [root at_cell] in Read.
      destruct (lookup a (memory s)) as [c|] eqn:Here; [|discriminate].
      injection Read as <-. exact (allocated_container _ _ _ _ _ Check Ow Tag BirthAt s c eq_refl Here).
Qed.

(* Both the first and the second exchange have the allocated parameter's
   root. Member initialization has an equally fresh receiver. *)
Theorem older_replacement : forall G sigma p w k K s N, checking i -> owed i ->
  led i G (sigma,Running (Write false p w k) K s) ->
  root p < base -> assign false (memory s) p w = Some N -> ~ extends (memory s) N ->
  exists old, fetch (memory s) p = Some old /\ changed old false w.
Proof.
  intros * Check Ow Run Low Put Diff.
  destruct (inspected_prefix _ _ Check Ow Run) as (path & Whole & Prev).
  specialize (Prev _ (checked_uses _ _ Check Ow Whole)).
  destruct (@AfterArguments.changed_store i (TraceExchange (owned_on path))
    _ _ _ _ _ _ _ _ Ow Run Put Diff Prev) as (H & _ & fresh & Code & _ & _ & Read & _).
  assert (Foreign : forall q, root q < base ->
    ~ @swap_target (TraceExchange (owned_on path)) q).
  { intros q Small Here. destruct (proj2 (Here eq_refl)) as [Large _]. lia. }
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret)].
  - remember false as flag eqn:Flag in Site.
    destruct Site as [p w TypeOf|p f w Fresh _|b p old w Seen Op _|q x Seen Index].
    + discriminate.
    + apply proj1 in Fresh. change (base <= root p) in Fresh. change (root p < base) in Low. lia.
    + exists old. split; [exact (Read _ _ Seen)|now rewrite <- Flag].
    + contradiction (Foreign _ Low Index).
  - contradiction (Foreign _ Low Index).
Qed.

Theorem argument_preserved : forall G sigma p w k K s N q P,
  checking i -> owed i -> led i G (sigma,Running (Write false p w k) K s) ->
  root p = root q -> argument_slot i q -> test P ->
  assign false (memory s) p w = Some N -> qualifies P (fetch (memory s) q) = true ->
  qualifies P (fetch N q) = true.
Proof.
  intros * Check Ow Run Root Slot Which Put Before.
  destruct (qualifies P (fetch N q)) eqn:Bad; [reflexivity|].
  assert (Diff : ~ extends (memory s) N).
  { intro Ext. unfold assign in Put. destruct (lookup _ _) as [old|] eqn:Here; [|discriminate].
    unfold fetch in Before,Bad. rewrite <- Root, Here in Before.
    rewrite <- Root, (Ext _ _ Here) in Bad. congruence. }
  assert (Low : root p < base) by (rewrite Root; exact (argument_clock _ _ Check Ow Slot)).
  destruct (older_replacement _ _ _ _ _ _ _ _ Check Ow Run Low Put Diff) as (old & Read & Op).
  destruct (nonstructural _ _ Op) as [[Leaf Same]|[_ ->]].
  - rewrite (leaf_qualifies q _ _ _ _ _ _ Which Read Put Leaf Same) in Before. congruence.
  - pose proof (move_preserves _ _ _ _ _ Which Read Put q Before). congruence.
Qed.

Theorem reserve_selector : forall G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists y path parent x after, linear i y path /\ argument_slot i parent /\
    path x after /\ selector_write i path parent x.
Proof.
  intros * Check Ow Target.
  destruct (reserve_damage_prefix _ _ _ _ _ _ _ _ Check Ow Target)
    as (y & path & parent & x & after & Whole & Slot & Here & [Select|(q & P & Arg & Test & Loss)]).
  - exists y,path,parent,x,after. exact (conj Whole (conj Slot (conj Here Select))).
  - destruct Loss as (H & tau & c & J & D & sig & r & w & h & L & t & N &
      _ & _ & Run & Root & Put & Before & Bad & _).
    pose proof (argument_preserved _ _ _ _ _ _ _ _ _ _ Check Ow Run Root Arg Test Put Before).
    congruence.
Qed.

End Roots.
