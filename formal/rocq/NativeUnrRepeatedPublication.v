(* Several checks may publish different propositions on the same
   revision. Trace each remaining claim to its own call, even across
   copies, moves, retirements, refusals and unwinding. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Linear EvidenceReplay ContextAdmission NativeExecution
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxTokens
  NativeKernelObjects NativeKernelEncoding NativeKernelProgram NativeKernelSoundness
  NativeSourceOctets KernelEntry NativeObligations NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine
  NativeKernelLentCheck NativeKernelReachedTokens NativeKernelCapabilityMembers
  NativeUnrCheck NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrContexts NativeUnrContextPlace
  NativeUnrLocation NativeUnrRevisionHistory NativeUnrLentPublication NativeUnrMemberHistory
  NativeUnrOwnedPublication NativeUnrPublicationHistory.
From CppL Require NativeKernelAdmittedContexts NativeKernelTokens NativeKernelCallPoints
  NativeUnrReturnMoves NativeUnrValueMoves NativeUnrCapabilityMove NativeUnrBufferMachine NativeUnrSpecialGoals.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition wrapped_acceptance w := VExp (RClass C_Acceptance) (RClass C_Rejection) true w.
Definition accepted_result w := RVal (wrapped_acceptance w).

(* The parameter occupies one automatic cell. The caller either
   discards the result or retains it as a new object. *)
Definition after_return t a g x (keep : bool) :=
  let M := update a (Cell g (moved_from x)) (memory t) in
  let u := State M (S (next t)) in
  if keep then born x u else u.

(* In either case the log contains the trace of the caller that actually
   ran. A host trace need not have the same events as the source machine. *)
Definition ran_check c es o :=
  (exists p h beyond, reads_at c p h /\
    runs (machine c) kernel_enter kernel_open (check_start beyond c) es (Stopped o)) \/
  exists H im a b, universal_native_refinement H /\
    start H source_octets entry_point a /\ observe_arguments H a = Some (Check c im) /\
    NativeUnrTarget.path H a es b /\ observe_exit H b = Some o.

Lemma checked_result : forall c es o t, ran_check c es o -> ends_on o t ->
  (memory t = memory (before c) /\ next (before c) <= next t) /\
  forall w, o = Returned t (accepted_result w) ->
    exists P, w = acceptance_object (enc_of_prop P) (revision c) true /\
      (admitted (rows_of (definitions c)) -> publication c (accepted_result w) (enc_of_prop P)).
Proof.
  intros c es o t [(p & h & beyond & Read & Run)|(H & im & a & b & M & Begin & Arg & Run & Exit)] End.
  - destruct (check_at_location beyond _ _ _ Read) as (out & Steps).
    destruct (leads_ends _ _ _ _ _ _ Steps _ _ Run) as [-> [Facts [_ Accept]]].
    destruct out as [u r|u e| |]; try contradiction; cbn [ends_on] in End; subst u;
      (split; [exact (proj1 Facts)|]); [|discriminate].
    intros w Eq. injection Eq as ->.
    destruct (proj2 Facts) as [(cap & P & k & Eq & Acc & _)|(v & Bad)]; [|discriminate].
    injection Eq as <-. unfold accepted in Acc. subst w. exists P. split; [reflexivity|exact (proj2 (Accept _ eq_refl))].
  - destruct (proj2 (M _ (or_introl eq_refl)) _ Begin) as (i & A & _ & _ & _ & Done).
    rewrite Arg in A. injection A as <-.
    destruct (Done _ _ Run) as [_ Post]. rewrite Exit in Post.
    destruct Post as [_ [_ [Exact Accept]]].
    destruct o as [u r|u e| |]; try contradiction; cbn [ends_on] in End; subst u.
    + destruct Exact as [Verdict [Mem [Le _]]]. split; [exact (conj Mem Le)|].
      intros w Eq. injection Eq as ->.
      destruct Verdict as [(P & Eq & _)|(v & Bad)]; [|discriminate].
      injection Eq as ->. exists P. split; [reflexivity|].
      destruct Accept as (_ & _ & _ & _ & Pub). intros _. exact (Pub _ eq_refl).
    + destruct Exact as [[Mem [Le _]] _]. split; [exact (conj Mem Le)|discriminate].
Qed.

(* The by-value argument may be a saved copy whose source has since
   been moved or retired. Check its revision against the actual owners
   at the start of this history or at this call. A default Context has
   no revision to account for. *)
Definition context_source s c :=
  forall n, revision c = Some n ->
    exists v q h, (In v (NativeKernelStackOwners.cell_values (memory s)) \/
      In v (NativeKernelStackOwners.cell_values (memory (before c)))) /\
      path_get q v = Some (under h (enc_context (definitions c) (Some n))).

Lemma supplied_at : forall s c p h,
  fetch (memory (before c)) p = Some (under h (context_held c)) -> context_source s c.
Proof.
  intros s c p h F n Eq. unfold fetch, context_held in F.
  destruct (lookup (root p) _) as [obj|] eqn:L; [|discriminate].
  destruct (current p obj); [|discriminate].
  exists (contents obj), (NativeCxxValue.path p), h.
  split; [right; exact (NativeKernelStackOwners.present_owner _ _ _ L)|now rewrite <- Eq].
Qed.

(* Recording an exit does not require the caller to keep its result. *)
Inductive checked_since (s : state) : list (call * list event * outcome state rv) -> state -> Prop :=
| Start : checked_since s [] s
| Members seen t u : checked_since s seen t -> member_history t u -> checked_since s seen u
| Forward seen t a g x keep :
    checked_since s seen t -> lookup a (memory t) = Some (Cell g x) ->
    checked_since s seen (after_return t a g x keep)
| CopyLocal seen t a g x M E n failure keep :
    checked_since s seen t -> lookup a (memory t) = Some (Cell g x) ->
    NativeUnrCapabilityMove.moved_at t (at_cell a) x M ->
    let d := State M (next t) in
    (forall depth, NativeCxxMachine.copy E x depth d = Some (copied_to d x n failure)) ->
    next t <= n -> (keep = true -> failure = None) ->
    checked_since s seen (after_copy d x n keep)
| Logged seen c es o t u :
    checked_since s seen (before c) -> ran_check c es o -> ends_on o t ->
    (u = t \/ exists w, o = Returned t (accepted_result w) /\
      (u = born w t \/ u = born (wrapped_acceptance w) t) /\
      context_source s c) ->
    checked_since s ((c,es,o) :: seen) u.

(* The caller may have loaned the Context to the check. The original
   place still names the value whose revision the caller keeps. *)
Lemma Checked : forall s seen c p h beyond es o t u,
  checked_since s seen (before c) -> reads_at c p h ->
  runs (machine c) kernel_enter kernel_open (check_start beyond c) es (Stopped o) -> ends_on o t ->
  (u = t \/ exists w, o = Returned t (accepted_result w) /\ u = born w t) ->
  checked_since s ((c,es,o) :: seen) u.
Proof.
  intros s seen c p h beyond es o t u Past Read Run End Keep.
  apply (Logged _ _ _ _ _ t _ Past); [left; now exists p,h,beyond|exact End|].
  destruct Keep as [->|(w & Eq & ->)]; [now left|].
  right. exists w. exact (conj Eq (conj (or_introl eq_refl)
    (supplied_at _ _ _ _ (proj1 (reads_value _ _ _ Read))))).
Qed.

(* Realize the history step at the same place and clock as the
   caller's return. The written constructor keeps the same blocks. *)
Theorem record_return : forall s seen t a g x h l w points cells ty,
  checked_since s seen t -> lookup a (memory t) = Some (Cell g x) ->
  NativeUnrValueMoves.value_shape ty x w ->
  NativeUnrSpecialGoals.settled_at h l w ->
  NativeUnrSpecialGoals.stands points (memory (NativeUnrBufferMachine.blocks h)) x w cells ->
  NativeUnrSpecialGoals.movable x = true -> NoDup cells ->
  NativeUnrReturnMoves.written_return x h l w (NativeUnrSpecialGoals.left_by w) points cells ty /\
  exists M, NativeUnrCapabilityMove.moved_at t (at_cell a) x M /\
    NativeUnrReturnMoves.returned_parameter t (at_cell a) x ty M /\
    let u := State M (S (next t)) in
    checked_since s seen u /\ checked_since s seen (born x u).
Proof.
  intros s seen t a g x h l w points cells ty Earlier L Shape Here Rep Mov Unique.
  assert (F : fetch (memory t) (at_cell a) = Some x).
  { unfold fetch. cbn [root at_cell]. now rewrite L. }
  destruct (NativeUnrReturnMoves.stored_return t _ _ _ _ _ _ _ _ Shape F Here Rep Mov Unique)
    as [(M & Move & Ret) Run].
  split; [exact Run|]. exists M. split; [exact Move|]. split; [exact Ret|].
  pose proof (proj1 Move) as Put. unfold assign in Put. cbn [root at_cell] in Put.
  rewrite L in Put. injection Put as <-.
  split; [exact (Forward _ _ _ _ _ _ false Earlier L)|exact (Forward _ _ _ _ _ _ true Earlier L)].
Qed.

Definition published ds token seen w v :=
  exists c (es : list event) t, let r := accepted_result w in
    In (c,es,Returned t r) seen /\ definitions c = ds /\ revision c = Some token /\
    publication c r v /\ owned c r v t /\ NativeUnrReturnMoves.publication_returns c r v /\
    ran_check c es (Returned t r).

Definition identifies ds token w :=
  forall q h ds', path_get q w = Some (under h (enc_context ds' (Some token))) -> ds' = ds.

Section Paths.
Variable observes : list NativeCxxValue.step -> Prop.

Definition provenance ds token seen w :=
  identifies ds token w /\
  forall q p, observes q ->
    path_get q w = Some (acceptance_object p (Some token) true) ->
    published ds token seen (acceptance_object p (Some token) true) p.

Definition linked_at ds token seen M :=
  forall a obj, lookup a M = Some obj -> provenance ds token seen (contents obj).

Lemma visible_links : forall ds token seen t,
  stored_values (provenance ds token seen) t -> linked_at ds token seen (memory t).
Proof. intros ds token seen t Store a c L. exact (proj2 (stored_read _ _ Store _ _ L)). Qed.

Lemma context_bound : forall n f ds token,
  value_under n (under f (enc_context ds (Some token))) -> token < n.
Proof.
  intros n f ds token Bound. apply Bound. rewrite <- NativeKernelTokens.carries_same.
  cbn [enc_context under carries]. rewrite Nat.eqb_refl, Bool.orb_true_r. reflexivity.
Qed.

Lemma nested_context : forall f ds r q h other k,
  path_get q (under f (enc_context ds r)) = Some (under h (enc_context other k)) ->
  other = ds.
Proof.
  intros f ds r [|st q] h other k Read.
  - cbn [path_get] in Read. apply some_same, same_context in Read. symmetry.
    exact (NativeKernelAdmittedContexts.context_definitions_unique _ _ _ _ Read).
  - cbn [path_get] in Read. destruct (step_get st _) as [u|] eqn:Step; [|discriminate].
    destruct st; try discriminate Step. cbn [under enc_context step_get] in Step.
    apply field_get_in in Step. exfalso.
    assert (Found : exists a, path_get (PField a :: q) (enc_context ds r) = Some (under h (enc_context other k))).
    { destruct Step as [S|[S|[]]]; injection S as _ <-.
      - exists F_definitions. exact Read.
      - exists F_revision. exact Read. }
    destruct Found as [a F]. pose proof (inside_context ds r (PField a :: q) _ ltac:(discriminate) F) as Bad.
    discriminate Bad.
Qed.

(* Other cells, including siblings in the same holder, cannot contain
   the newly issued revision. No two Contexts contain one another. *)
Lemma installed_unique : forall s p h ds token M N,
  heap_under (next s) M -> next s <= token ->
  assign false M p (under h (enc_context ds (Some token))) = Some N ->
  fetch N p = Some (under h (enc_context ds (Some token))) ->
  forall q f other, fetch N q = Some (under f (enc_context other (Some token))) -> other = ds.
Proof.
  intros s p h ds token M N R Lo SetAt F q f other Q.
  destruct (part_of_it p q) as [(rest & Same & Ext)|Out].
  - exact (nested_context _ _ _ _ _ _ _ (path_read _ _ _ _ _ _ F Q Same Ext)).
  - destruct (part_of_it q p) as [(rest & Same & Ext)|NotIn].
    + symmetry. exact (nested_context _ _ _ _ _ _ _ (path_read _ _ _ _ _ _ Q F Same Ext)).
    + rewrite (apart_reads_as_before _ _ _ _ _ SetAt
        (fun Same => conj (Out Same) (NotIn (eq_sym Same)))) in Q.
      pose proof (fetch_under _ _ _ _ Q R) as Bound.
      pose proof (context_bound _ _ _ _ Bound) as Old. cbn [next] in Old. lia.
Qed.

Lemma linked_read : forall ds token seen M p h other,
  linked_at ds token seen M -> fetch M p = Some (under h (enc_context other (Some token))) -> other = ds.
Proof.
  intros ds token seen M p h other Link F. unfold fetch in F.
  destruct (lookup (root p) M) as [obj|] eqn:L; [|discriminate].
  destruct (current p obj); [|discriminate]. exact (proj1 (Link _ _ L) _ _ _ F).
Qed.

Lemma moved_free : forall x, value_under 0 (moved_from x).
Proof.
  intros x. apply under_free. intros k. revert x. fix IH 1.
  intros [| | |c fs|t xs|t [x|]|t e g x|x|i x|[x|]|[j|]|o a b rs| | | | | |xs| | |];
    cbn [moved_from is_scalar]; try reflexivity; try exact (IH x).
  destruct (Pos.eqb c s_pair); [|reflexivity]. rewrite mentions_obj.
  induction fs as [|[f x] fs Rest]; [reflexivity|].
  cbn [existsb snd]. rewrite IH, Rest. reflexivity.
Qed.

Lemma linked_free : forall ds token seen x, value_under token x -> provenance ds token seen x.
Proof.
  intros ds token seen x Free. split.
  - intros q h other Read. pose proof (context_bound _ _ _ _ (under_path_get _ _ _ _ Read Free)). lia.
  - intros q p _ Read. exfalso. exact (no_live_payload _ _ _ _ Free Read).
Qed.

Lemma linked_transfer : forall ds token seen t a g x keep n M,
  stored_values (provenance ds token seen) t -> lookup a (memory t) = Some (Cell g x) ->
  assign false (memory t) (at_cell a) (moved_from x) = Some M -> next t <= n ->
  preserves_store (provenance ds token seen) t (after_copy (State M (next t)) x n keep).
Proof.
  intros ds token seen t a g x keep n M Store L W Later.
  assert (Next : later t (State M n)).
  { split; [|exact (conj Later (frame_assign _ _ _ _ _ W))].
    exact (heap_assign _ _ _ _ _ _ W (heap_mono _ _ _ Later (stored_under _ _ Store))
      (under_zero _ _ (moved_free x))). }
  assert (Step : preserves_store (provenance ds token seen) t (State M n)).
  { refine (stored_later _ _ _ _ Store Next (fun _ H => H) _).
    unfold assign in W. cbn [at_cell root] in W. rewrite L in W. injection W as <-.
    intros b obj F. destruct (lookup_update_cases _ _ _ _ _ F) as [[_ ->]|Old].
    - apply linked_free, under_zero, moved_free.
    - exact (visible_links _ _ _ _ Store _ _ Old). }
  destruct keep; [|exact Step]. destruct (stored_read _ _ Store _ _ L) as [B V].
  exact (stored_born _ _ _ x Step (under_mono _ _ _ Later B) V).
Qed.

Lemma linked_return : forall ds token seen t a g x keep,
  stored_values (provenance ds token seen) t -> lookup a (memory t) = Some (Cell g x) ->
  preserves_store (provenance ds token seen) t (after_return t a g x keep).
Proof.
  intros ds token seen t a g x keep Store L.
  refine (linked_transfer ds token seen t a g x keep (S (next t))
    (update a (Cell g (moved_from x)) (memory t)) Store L _ (Nat.le_succ_diag_r _)).
  unfold assign. cbn [at_cell root]. now rewrite L.
Qed.

Lemma linked_members : forall ds token seen s t,
  stored_values (provenance ds token seen) s -> member_history s t ->
  preserves_store (provenance ds token seen) s t.
Proof.
  intros ds token seen s t Store H. refine (stored_members _ _ _ Store _ _ H);
    apply linked_free, under_free; reflexivity.
Qed.

Lemma payload_part : forall P r st q w,
  path_get (st :: q) (acceptance_object (enc_of_prop P) r true) = Some w ->
  value_under 0 w \/ w = VShared r.
Proof.
  intros P r st q w Read. cbn [path_get] in Read.
  destruct (step_get st _) as [u|] eqn:Step; [|discriminate].
  destruct st; try discriminate Step. cbn [acceptance_object step_get] in Step.
  apply field_get_in in Step. destruct Step as [S|[S|[S|[]]]]; injection S as _ <-.
  - left. refine (under_path_get _ _ _ _ Read _).
    apply under_free. intro k. rewrite <- NativeKernelTokens.carries_same. apply prop_carries.
  - destruct q as [|[] q]; try discriminate. right. now injection Read.
  - left. refine (under_path_get _ _ _ _ Read _). apply under_free. reflexivity.
Qed.

Lemma payload_context : forall ds token P r, identifies ds token (acceptance_object (enc_of_prop P) r true).
Proof.
  intros ds token P r [|st q] h other Read; [discriminate|].
  destruct (payload_part _ _ _ _ _ Read) as [Free|Bad]; [|discriminate].
  pose proof (context_bound _ _ _ _ Free). lia.
Qed.

Lemma link_more : forall ds token seen e w,
  provenance ds token seen w -> provenance ds token (e :: seen) w.
Proof.
  intros ds token seen e w [Id Prior]. split; [exact Id|].
  intros q v At Claim. destruct (Prior _ _ At Claim) as (c & es & t & Old & Rest).
  exists c, es, t. exact (conj (or_intror Old) Rest).
Qed.

(* The caller can keep std::expected itself. Its active value is
   reached by PSome and has precisely the origin of the extracted value. *)
Lemma stored_result : forall ds token seen s t u w,
  preserves_store (provenance ds token seen) s t ->
  (u = born w t \/ u = born (wrapped_acceptance w) t) ->
  value_under (next t) w -> identifies ds token w ->
  (forall q p, path_get q w = Some (acceptance_object p (Some token) true) ->
    published ds token seen (acceptance_object p (Some token) true) p) ->
  preserves_store (provenance ds token seen) s u.
Proof.
  intros ds token seen s t u w Kept [-> | ->] B Id Claims.
  - refine (stored_born _ _ _ _ Kept B (conj Id _)).
    intros q p _. exact (Claims _ _).
  - refine (stored_born _ _ _ (wrapped_acceptance w) Kept B _). split.
    + intros [|[] q] h other Read; try discriminate. exact (Id q h other Read).
    + intros [|[] q] p _ Read; try discriminate. exact (Claims q p Read).
Qed.

Lemma supplied_revision : forall s c ds token seen,
  stored_values (provenance ds token []) s ->
  preserves_store (provenance ds token seen) s (before c) ->
  context_source s c -> forall n, revision c = Some n ->
  n < next (before c) /\ (n = token -> definitions c = ds).
Proof.
  intros s c ds token seen [_ Initial] [[_ Current] [Time _]] From n Rev.
  destruct (From n Rev) as (v & q & h & Owner & Read).
  assert (Origin : value_under (next (before c)) v /\ identifies ds token v).
  { destruct Owner as [Old|Now].
    - destruct (proj1 (Forall_forall _ _) Initial _ Old) as [B [Id _]].
      exact (conj (under_mono _ _ _ Time B) Id).
    - destruct (proj1 (Forall_forall _ _) Current _ Now) as [B [Id _]]. exact (conj B Id). }
  destruct Origin as [B Id]. split.
  - exact (context_bound _ h _ _ (under_path_get _ _ _ _ Read B)).
  - intros ->. exact (Id q h _ Read).
Qed.

Theorem stored_checks : forall s ds token,
  admitted (rows_of ds) -> stored_values (provenance ds token []) s ->
  forall seen u, checked_since s seen u -> preserves_store (provenance ds token seen) s u.
Proof.
  intros s ds token Rows Initial seen u History.
  induction History as [|seen t u _ Step MembersRun|
    seen t a g x keep _ Step L|seen t a g x M E n failure keep _ Step L Move d Run Later Save|
    seen c es o t u _ Step Run End Kept].
  - exact (conj Initial (conj (le_n _) (fun H => H))).
  - exact (stored_then _ _ _ _ _ Step (linked_members _ _ _ _ _ (proj1 Step) MembersRun)).
  - exact (stored_then _ _ _ _ _ Step (linked_return _ _ _ _ _ _ _ keep (proj1 Step) L)).
  - exact (stored_then _ _ _ _ _ Step (linked_transfer _ _ _ _ _ _ _ keep n M (proj1 Step) L (proj1 Move) Later)).
  - destruct (checked_result _ _ _ _ Run End) as [[Mem Le] Accept].
    pose proof (stored_unchanged _ _ _ _ (proj1 Step) Mem Le (link_more ds token seen (c,es,o))) as Check.
    refine (stored_then _ _ _ _ _ Step _).
    destruct Kept as [->|(w & Eq & Save & Source)]; [exact Check|].
    pose proof (supplied_revision _ _ _ _ _ Initial Step Source) as Earlier.
    destruct (Accept _ Eq) as [P [-> Pub]]. subst o.
    set (v := enc_of_prop P).
    refine (stored_result _ _ _ _ _ _ _ Check Save _ (payload_context _ _ _ _) _).
    + intros j Carr. rewrite <- NativeKernelTokens.carries_same in Carr.
      change (carries j (acceptance_object (enc_of_prop P) (revision c) true) = true) in Carr.
      unfold acceptance_object, enc_of_prop in Carr. cbn [carries] in Carr.
      rewrite prop_carries, !Bool.orb_false_r in Carr.
      refine (Nat.lt_le_trans _ _ _ _ Le).
      destruct (revision c) as [k|] eqn:Rev; [|discriminate].
      cbn [carries] in Carr. apply Nat.eqb_eq in Carr. subst. exact (proj1 (Earlier _ eq_refl)).
    + intros [|st q] z Claim.
      2: { destruct (payload_part _ _ _ _ _ Claim) as [Free|Bad]; [|discriminate].
           exfalso. exact (no_live_payload [] z token _ (under_zero _ _ Free) eq_refl). }
      change (Some (acceptance_object v (revision c) true) =
        Some (acceptance_object z (Some token) true)) in Claim.
      injection Claim as <- Rev.
      pose proof (proj2 (Earlier _ Rev) eq_refl) as Same.
      assert (A : admitted (rows_of (definitions c))) by now rewrite Same.
      specialize (Pub A). rewrite <- Rev.
      exists c, es, t. split; [now left|]. split; [exact Same|]. split; [exact Rev|].
      exact (conj Pub (conj (publication_owned _ _ _ Pub t)
        (conj (NativeUnrReturnMoves.publication_return _ _ _ Pub) Run))).
Qed.

Lemma initial_links : forall s p h ds token M N,
  heap_under (next s) M -> next s <= token ->
  assign false M p (under h (enc_context ds (Some token))) = Some N ->
  fetch N p = Some (under h (enc_context ds (Some token))) ->
  linked_at ds token [] N.
Proof.
  intros s p h ds token M N Prior Lo Put Read a [j w] L. split.
  - intros q f other Q.
    apply (installed_unique s _ _ _ _ _ _ Prior Lo Put Read (Place a None q) f other).
    unfold fetch. cbn [root]. rewrite L. exact Q.
  - intros q v At Claim. exfalso.
    apply (no_claim_at s _ _ _ _ _ _ Lo Prior Put Read (Place a None q) v).
    unfold fetch. cbn [root]. rewrite L. exact Claim.
Qed.

End Paths.

Definition linked := linked_at (fun q => q = []).

Lemma subsequent_checks : forall s ds token,
  admitted (rows_of ds) -> reached s -> linked ds token [] (memory s) ->
  forall seen u, checked_since s seen u -> reached u /\ linked ds token seen (memory u).
Proof.
  intros s ds token Rows R Link seen u History.
  destruct (stored_checks _ s ds token Rows (stored_reached _ _ R Link) seen u History) as (All & _ & Reach).
  exact (conj (Reach R) (visible_links _ _ _ _ _ All)).
Qed.

Definition publication_history x g t :=
  exists d h token,
    let ds := context_definitions x ++ [d] in
    denoted x d /\
    fetch (memory t) (reached_by x g) = Some (under h (enc_context ds (Some token))) /\
    fresh_for_history (store_before x) t token /\
    forall seen u, checked_since t seen u -> reached u /\ linked ds token seen (memory u).

Lemma installed_history : forall x g f t, reached (store_before x) -> lendable x g f ->
  installed x g f t -> revision_exit x g t -> publication_history x g t.
Proof.
  intros x g f t R H (d & token & h & M & D & A & [_ Prior] & As & F & Bound) (Rt & _ & Fresh & _).
  exists d, h, token. split; [exact D|]. split; [exact F|]. split; [exact (Fresh h d token F)|].
  apply subsequent_checks; [|exact Rt|].
  - unfold rows_of. rewrite map_app. exact (admitted_more _ _ (proj1 (proj2 (proj2 H))) A).
  - exact (initial_links _ (store_before x) _ _ _ _ _ _
      (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ (Prior R))) Bound As F).
Qed.

Theorem repeated_publication : forall beyond x g f es t,
  past_names kernel_names beyond -> reached (store_before x) -> lendable x g f -> f <> F_revision ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped (Returned t success)) ->
  publication_history x g t.
Proof.
  intros beyond x g f es t Past R H Name Steps.
  exact (installed_history _ _ _ _ R H (successful_write _ _ _ _ _ _ Past H Name Steps)
    (define_run_history _ _ _ _ _ _ _ R H Name Steps eq_refl)).
Qed.

(* The positive branch identifies an actual check in the history.
   No uniqueness of a proposition for a given revision is needed. *)
Theorem matching_history_reads : forall observes ds token seen u E a p r valid b f other,
  below (next u) (memory u) -> linked_at observes ds token seen (memory u) ->
  observes (NativeCxxValue.path a) ->
  fetch (memory u) a = Some (acceptance_object p r valid) ->
  fetch (memory u) b = Some (under f (enc_context other (Some token))) -> f <> F_revision ->
  other = ds /\
  exists z ok, comes E kernel_enter kernel_open
    (member_start u (acceptance_member "Acceptance::matches_context" 0)
      [RLoc a; RLoc b]) (Stopped (Returned z (RVal (VBool ok)))) /\
    memory z = memory u /\ next u <= next z /\ (ok = true ->
      published ds token seen (acceptance_object p r valid) p /\ reads_at_place E z a p).
Proof.
  intros observes ds token seen u E a p r valid b f other Low Link At L Ctx Name.
  split; [exact (linked_read _ _ _ _ _ _ _ _ Link Ctx)|].
  assert (Origin : claim (acceptance_object p r valid) = Some (p,Some token) ->
    published ds token seen (acceptance_object p r valid) p).
  { intros Claim. rewrite claim_acceptance in Claim. destruct valid; [|discriminate].
    injection Claim as ->. unfold fetch in L.
    destruct (lookup (root a) (memory u)) as [obj|] eqn:O; [|discriminate].
    destruct (current a obj); [|discriminate]. exact (proj2 (Link _ _ O) _ _ At L). }
  assert (Object : claim (acceptance_object p r valid) = Some (p,Some token) -> proposition_object p).
  { intro C. destruct (Origin C) as (c & es & t & _ & _ & _ & Pub & _).
    destruct Pub as (P & k & cap & _ & _ & -> & _). apply encoded_proposition_object. }
  destruct (matching_places _ E _ _ _ _ _ _ _ _ Low Object L Ctx Name) as (z & ok & Run & M & Le & Read).
  exists z, ok. split; [exact Run|]. split; [exact M|]. split; [exact Le|].
  intro Yes. destruct (Read Yes) as [C Get]. exact (conj (Origin C) Get).
Qed.
