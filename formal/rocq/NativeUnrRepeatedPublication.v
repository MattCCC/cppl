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

Definition accepted_result w :=
  RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true w).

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
    (u = t \/ exists w p h, o = Returned t (accepted_result w) /\ u = born w t /\
      fetch (memory (before c)) p = Some (under h (context_held c))) ->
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
  right. exists w,p,h. exact (conj Eq (conj eq_refl (proj1 (reads_value _ _ _ Read)))).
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

Definition linked ds token seen M :=
  forall a obj, lookup a M = Some obj ->
    identifies ds token (contents obj) /\
    forall v, claim (contents obj) = Some (v,Some token) -> published ds token seen (contents obj) v.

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
  reached (State M (next s)) -> next s <= token ->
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
      pose proof (fetch_under _ _ _ _ Q
        (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ R))) as Bound.
      pose proof (context_bound _ _ _ _ Bound) as Old. cbn [next] in Old. lia.
Qed.

Lemma linked_read : forall ds token seen M p h other,
  linked ds token seen M -> fetch M p = Some (under h (enc_context other (Some token))) -> other = ds.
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

Lemma linked_free : forall ds token seen x, value_under 0 x ->
  identifies ds token x /\
  forall v, claim x = Some (v,Some token) -> published ds token seen x v.
Proof.
  intros ds token seen x Free. split.
  - intros q h other Read. pose proof (context_bound _ _ _ _ (under_path_get _ _ _ _ Read Free)). lia.
  - intros v Claim. apply claim_shape in Claim. rewrite Claim in Free.
    exfalso. apply (Nat.nlt_0_r token). apply Free. rewrite <- NativeKernelTokens.carries_same.
    cbn [acceptance_object carries]. rewrite Nat.eqb_refl, Bool.orb_true_r. reflexivity.
Qed.

Lemma linked_transfer : forall ds token seen t a g x keep n M,
  reached t -> linked ds token seen (memory t) -> lookup a (memory t) = Some (Cell g x) ->
  assign false (memory t) (at_cell a) (moved_from x) = Some M -> next t <= n ->
  let u := after_copy (State M (next t)) x n keep in reached u /\ linked ds token seen (memory u).
Proof.
  intros ds token seen t a g x keep n M R Link L W Later.
  assert (Rt : reached (State M n)).
  { apply (NativeKernelCallPoints.reached_later_counter (State M (next t))); [|exact Later].
    refine (reached_assign _ _ _ _ _ R _ W).
    intros k. rewrite NativeKernelTokens.carries_same. exact (under_zero _ _ (moved_free x) k). }
  unfold assign in W. cbn [at_cell root] in W. rewrite L in W. injection W as <-.
  set (M := update a (Cell g (moved_from x)) (memory t)) in *.
  assert (New : linked ds token seen M).
  { intros b obj F. destruct (lookup_update_cases _ _ _ _ _ F) as [[_ ->]|Old].
    - apply linked_free, moved_free.
    - exact (Link _ _ Old). }
  destruct keep; [|exact (conj Rt New)]. split.
  - apply reached_keep; [exact Rt|]. intros k C. exact (Nat.lt_le_trans _ _ _ (reached_below _ R _ _ L k C) Later).
  - intros b obj F. cbn [after_copy born memory lookup next] in F.
    destruct (Nat.eqb b n); [injection F as <-; exact (Link _ _ L)|exact (New _ _ F)].
Qed.

Lemma linked_return : forall ds token seen t a g x keep,
  reached t -> linked ds token seen (memory t) -> lookup a (memory t) = Some (Cell g x) ->
  let u := after_return t a g x keep in reached u /\ linked ds token seen (memory u).
Proof.
  intros ds token seen t a g x keep R Link L.
  refine (linked_transfer ds token seen t a g x keep (S (next t))
    (update a (Cell g (moved_from x)) (memory t)) R Link L _ (Nat.le_succ_diag_r _)).
  unfold assign. cbn [at_cell root]. now rewrite L.
Qed.

Lemma linked_members : forall ds token seen s t,
  reached s -> linked ds token seen (memory s) -> member_history s t ->
  reached t /\ linked ds token seen (memory t).
Proof.
  intros ds token seen s t R Link H.
  destruct (members_preserve _ _ R H) as (Rt & _ & Cells). split; [exact Rt|].
  intros a obj F. pose proof (Cells _ _ F) as Origin.
  assert (Empty : origin [] (contents obj) \/
    exists b j, lookup b (memory s) = Some (Cell j (contents obj))).
  { destruct Origin as [E|[E|Old]]; [left; now left|left; right; now left|now right]. }
  destruct Empty as [Empty|(b & j & Old)]; [|exact (Link _ _ Old)].
  apply linked_free. intros k. rewrite <- NativeKernelTokens.carries_same.
  exact (origin_passes _ _ reached_start Empty k).
Qed.

Lemma payload_context : forall ds token P r, identifies ds token (acceptance_object (enc_of_prop P) r true).
Proof.
  intros ds token P r [|st q] h other Read; [discriminate|].
  cbn [path_get] in Read. destruct (step_get st _) as [u|] eqn:Step; [|discriminate].
  destruct st; try discriminate Step. cbn [acceptance_object step_get] in Step.
  apply field_get_in in Step. destruct Step as [S|[S|[S|[]]]]; injection S as _ <-.
  - assert (Free : value_under 0 (enc_of_prop P)).
    { apply under_free. intro k. rewrite <- NativeKernelTokens.carries_same. apply prop_carries. }
    pose proof (context_bound _ _ _ _ (under_path_get _ _ _ _ Read Free)). lia.
  - destruct q as [|[] q]; discriminate.
  - destruct q as [|[] q]; discriminate.
Qed.

Lemma link_more : forall ds token seen M e,
  linked ds token seen M -> linked ds token (e :: seen) M.
Proof.
  intros ds token seen M e Link a obj L. destruct (Link _ _ L) as [Id Prior].
  split; [exact Id|]. intros v Claim. destruct (Prior _ Claim) as (c & es & t & Old & Rest).
  exists c, es, t. exact (conj (or_intror Old) Rest).
Qed.

Lemma subsequent_checks : forall s ds token,
  admitted (rows_of ds) -> reached s -> linked ds token [] (memory s) ->
  forall seen u, checked_since s seen u -> reached u /\ linked ds token seen (memory u).
Proof.
  intros s ds token Rows R Link seen u History.
  induction History as [|seen t u _ [Rt Old] MembersRun|
    seen t a g x keep _ [Rt Old] L|seen t a g x M E n failure keep _ [Rt Old] L Move d Run Later Save|
    seen c es o t u _ [Rc Old] Run End Kept].
  - exact (conj R Link).
  - exact (linked_members _ _ _ _ _ Rt Old MembersRun).
  - exact (linked_return _ _ _ _ _ _ _ keep Rt Old L).
  - exact (linked_transfer _ _ _ _ _ _ _ keep n M Rt Old L (proj1 Move) Later).
  - destruct (checked_result _ _ _ _ Run End) as [[Mem Le] Accept].
    pose proof (proj1 (resume_unchanged _ _ Rc Mem Le)) as Rt.
    destruct Kept as [->|(w & p & h & Eq & -> & F)].
    + split; [exact Rt|]. rewrite Mem. now apply link_more.
    + destruct (Accept _ Eq) as [P [-> Pub]]. subst o.
      set (v := enc_of_prop P). unfold context_held in F.
      split.
      * apply reached_keep; [exact Rt|]. intros j Carr.
        change (carries j (acceptance_object (enc_of_prop P) (revision c) true) = true) in Carr.
        unfold acceptance_object, enc_of_prop in Carr. cbn [carries] in Carr.
        rewrite prop_carries, !Bool.orb_false_r in Carr.
        refine (Nat.lt_le_trans _ _ _ _ Le).
        pose proof (fetch_under _ _ _ _ F (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ Rc))) as B.
        apply B. rewrite <- NativeKernelTokens.carries_same.
        cbn [enc_context under carries]. rewrite Bool.orb_false_r, Bool.orb_true_iff. now right.
      * intros a obj L. cbn [born memory lookup] in L.
        destruct (Nat.eqb a (next t)).
        2: { rewrite Mem in L. exact (link_more _ _ _ _ _ Old _ _ L). }
        injection L as <-. split; [apply payload_context|].
        intros z Claim. change (claim (acceptance_object v (revision c) true) = Some (z, Some token)) in Claim.
        rewrite claim_acceptance in Claim. injection Claim as <- Rev.
        rewrite Rev in F. pose proof (linked_read _ _ _ _ _ _ _ Old F) as Same.
        assert (A : admitted (rows_of (definitions c))) by now rewrite Same.
        specialize (Pub A).
        exists c, es, t. split; [now left|]. split; [exact Same|]. split; [exact Rev|].
        exact (conj Pub (conj (publication_owned _ _ _ Pub t)
          (conj (NativeUnrReturnMoves.publication_return _ _ _ Pub) Run))).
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
  - intros a [j w] L. split.
    + intros q f' other Q.
      apply (installed_unique (store_before x) _ _ _ _ _ _ (Prior R) Bound As F (Place a None q) f' other).
      unfold fetch. cbn [root]. rewrite L. exact Q.
    + intros v Claim. exfalso.
      refine (no_matching_claim (store_before x) _ _ _ _ _ _ Bound _ As F a _ v L Claim).
      exists (State M (next (store_before x))). exact (conj (Prior R) (conj eq_refl eq_refl)).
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
Theorem matching_history_reads : forall ds token seen u E a g p r valid b j other,
  reached u -> linked ds token seen (memory u) ->
  lookup a (memory u) = Some (Cell g (acceptance_object p r valid)) ->
  lookup b (memory u) = Some (Cell j (enc_context other (Some token))) ->
  other = ds /\
  exists z ok, comes E kernel_enter kernel_open
    (member_start u (acceptance_member "Acceptance::matches_context" 0)
      [RLoc (at_cell a); RLoc (at_cell b)]) (Stopped (Returned z (RVal (VBool ok)))) /\
    memory z = memory u /\ next u <= next z /\ (ok = true ->
      published ds token seen (acceptance_object p r valid) p /\ reads_publication E z a p).
Proof.
  intros ds token seen u E a g p r valid b j other R Link L Ctx.
  split; [exact (proj1 (Link _ _ Ctx) [] F_definitions other eq_refl)|].
  pose proof (proj2 (Link _ _ L) p) as Origin.
  assert (Object : claim (acceptance_object p r valid) = Some (p,Some token) -> proposition_object p).
  { intro C. destruct (Origin C) as (c & es & t & _ & _ & _ & Pub & _).
    destruct Pub as (P & k & cap & _ & _ & -> & _). apply encoded_proposition_object. }
  destruct (matching_reads _ E _ _ _ _ _ _ _ _ _ R Object L Ctx) as (z & ok & Run & M & Le & Read).
  exists z, ok. split; [exact Run|]. split; [exact M|]. split; [exact Le|].
  intro Yes. destruct (Read Yes) as [C Get]. exact (conj (Origin C) Get).
Qed.
