(* Dispatch of Context::define in an executing caller. The depth of
   that caller, the depth left at the call and the order in which the
   caller reaches it are independent. *)
From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxSemantics NativeCxxTokens NativeCxxCallPoints
  NativeKernelObjects NativeKernelEncoding NativeKernelProgram KernelEntry NativeObligations
  NativeKernelCallPoints NativeKernelReachedTokens NativeKernelLent NativeKernelLentPlaces
  NativeKernelLentCalls NativeKernelLentDefine NativeKernelLentCallers
  NativeUnrInPlace NativeUnrInPlaceHost NativeUnrLentMachine NativeUnrLocation
  NativeUnrRevisionHistory NativeUnrNestedHistory NativeUnrRepeatedPublication NativeUnrPublicationHistory.
From CppL Require Import NativeUnrContextPlace NativeUnrTarget NativeUnrMachine.
From CppL Require Import NativeKernelLentCheck NativeKernelDefinitionRefinement
  NativeKernelOpenObjects NativeKernelOpenDefinitionRefusal NativeUnrInPlaceGap.
From CppL Require NativeKernelSoundness.
Import ListNotations.
Local Open Scope nat_scope.

(* The frame includes hidden cells, even on a heap with shadowing. *)
Section ImportedTokens.
Context {basis : token_basis}.
Lemma field_later : forall M p h t N, state_under t ->
  expose_field M p h (memory t) = Some N -> later t (State N (next t)).
Proof.
  intros M p h t N Bound Put. unfold expose_field in Put.
  destruct (fetch (memory t) (local_place p)) as [v|] eqn:F; [|discriminate].
  unfold write_field in Put. destruct (stamp M (root p)) as [j|]; [|discriminate].
  destruct (lookup (root p) (memory t)) as [c|] eqn:L; [|discriminate].
  destruct (path_set _ _ _) as [w|] eqn:W; [|discriminate]. injection Put as <-.
  split.
  - exact (heap_update _ _ (Cell j w) _ Bound (under_path_set _ _ _ _ _ W (Bound _ _ L)
      (under_named _ h _ (fetch_under _ _ _ _ F Bound)))).
  - split; [reflexivity|]. apply shadows_update. intros [].
Qed.

Lemma resume_kept : forall beyond M p f s o, kept rv_under s o ->
  kept rv_under s (resume beyond M p f o).
Proof.
  intros beyond M p f s [t r|t e| |] Kept; try exact I.
  - destruct Kept as [Lt R]. unfold resume, finish_at. cbn zeta.
    destruct (expose_field _ _ _ _) as [N|] eqn:Put; [|exact I].
    exact (conj (later_trans _ _ _ Lt (field_later _ _ _ _ _ (proj1 Lt) Put)) R).
  - unfold resume, finish_at. destruct (expose_field _ _ _ _) as [N|] eqn:Put; [|exact I].
    exact (later_trans _ _ _ Kept (field_later _ _ _ _ _ (proj1 Kept) Put)).
Qed.

Lemma checked_keeps : forall beyond call n p arg, keep_tokens call -> rv_under n arg ->
  keeps_from n rv_under (define_at beyond call p arg).
Proof.
  intros beyond call n p arg Safe Given d s o Le Bound Run. unfold define_at in Run.
  destruct (fetch (memory s) p) as [v|] eqn:F; [|injection Run as <-; exact I].
  destruct (kept_under v) as [f|]; [|injection Run as <-; exact I].
  destruct (assign false _ _ _) as [N|] eqn:A; [|injection Run as <-; exact I].
  set (a := local_argument (memory s) p f arg) in *.
  set (t := State N (next s)) in *.
  assert (Lt : later s t).
  { split; [exact (heap_assign _ _ _ _ _ _ A Bound (under_named _ _ _ (fetch_under _ _ _ _ F Bound)))|].
    exact (conj (le_n _) (frame_assign _ _ _ _ _ A)). }
  assert (Args : rvs_under n [RLoc (local_place p); a]).
  { constructor; [exact I|]. constructor; [unfold a; destruct arg; exact Given|constructor]. }
  destruct (call _ _ _ _) as [inner|] eqn:E; [|discriminate]. injection Run as <-.
  apply resume_kept. eapply kept_later; [exact Lt|].
  exact (Safe _ _ _ Args d t _ Le (proj1 Lt) E).
Qed.

End ImportedTokens.

(* The unqualified member takes its implicit object by location. An
   xvalue receiver is still the same object. Only the Definition
   argument can transfer ownership at parameter initialization. *)
Definition object_at (moving : bool) p := if moving then RMove p else RLoc p.

Lemma same_object : forall E k moving p r,
  kernel_at E k define_point [object_at moving p; r] =
  kernel_at E k define_point [RLoc p; r].
Proof. intros E [|k] [] p r; reflexivity. Qed.

Definition member_call E k p r : exec rv := fun d s =>
  match fetch (memory s) p with
  | None => Some Undefined
  | Some v => if is_lent p v then define_at kernel_beyond (kernel_at E k) p r d s
      else lent_kernel kernel_beyond E k define_point [RLoc p; r] d s
  end.

Definition dispatch E k i args : exec rv :=
  match Pos.eqb i define_point, args with
  | true, [RLoc p; r] | true, [RMove p; r] => member_call E k p r
  | _, _ => lent_kernel kernel_beyond E k i args
  end.

Lemma member_dispatch : forall E k moving p r,
  dispatch E k define_point [object_at moving p; r] = member_call E k p r.
Proof. intros E k [] p r; reflexivity. Qed.

Theorem dispatch_expired : forall E k moving p r d s, fetch (memory s) p = None ->
  dispatch E k define_point [object_at moving p; r] d s = Some Undefined.
Proof. intros. rewrite member_dispatch. unfold member_call. now rewrite H. Qed.

Section ImportedTokens.
Context {basis : token_basis}.
Theorem dispatch_keeps : forall E k, keep_tokens (dispatch E k).
Proof.
  intros E k i n args B.
  pose proof (lent_kernel_keeps kernel_beyond E k i n args B) as Other.
  unfold dispatch. destruct (Pos.eqb i define_point); [|exact Other].
  destruct args as [|[v|p|p] [|r [|z rest]]]; try exact Other.
  all: pose proof (Forall_inv (Forall_inv_tail B)) as Arg;
    intros d s o Le S Run; unfold member_call in Run;
    destruct (fetch (memory s) p) as [v|]; [|injection Run as <-; exact I];
    destruct (is_lent p v).
  all: try exact (checked_keeps _ _ n p r (kernel_keeps E k) Arg d s o Le S Run).
  all: refine (lent_kernel_keeps kernel_beyond E k define_point n [RLoc p; r] _ d s o Le S Run);
    constructor; [exact I|exact (Forall_inv_tail B)].
Qed.

End ImportedTokens.

(* The same dispatcher serves the outermost call and nested calls.
   Direct calls have no reachability or prior-token premise. *)
Definition evaluate E i args : exec rv := fun d => dispatch E d i args d.

Theorem evaluate_define : forall moving x g f, lendable x g f -> f <> F_revision ->
  let call := evaluate (host x) define_point [object_at moving (reached_by x g); definition_argument x] in
  (exists d, forall more, call (d + more) (store_before x) <> None) /\
  if is_lent (reached_by x g) (under f (context_before x))
  then extends_in_place kernel_beyond x g f (call (host_depth x) (store_before x))
  else extends_well x (call (host_depth x) (store_before x)).
Proof.
  intros moving x g f H Name call.
  assert (Eq : forall d, call d (store_before x) =
    if is_lent (reached_by x g) (under f (context_before x))
    then define_at kernel_beyond (kernel (host x)) (reached_by x g) (definition_argument x) d (store_before x)
    else kernel (host x) define_point [RLoc (context_place x); definition_argument x] d (store_before x)).
  { intros d. unfold call, evaluate. rewrite member_dispatch. unfold member_call.
    rewrite (proj1 (proj2 H)). destruct (is_lent _ _) eqn:L; [reflexivity|].
    destruct (lent_or_plain kernel_beyond x g f Name) as [Loan|(P & _ & Plain)].
    - unfold is_loan in Loan. congruence.
    - rewrite P. exact (plain_define_is x _ _ d (proj1 (Plain H))). }
  destruct (lent_or_plain kernel_beyond x g f Name) as [Loan|(P & -> & Plain)].
  - unfold is_loan in Loan. rewrite Loan. split.
    + destruct (define_terminates kernel_beyond _ _ _ H Name) as [d Ends].
      exists d. intro more. rewrite Eq, Loan. apply Ends.
    + rewrite Eq, Loan. exact (define_refines kernel_beyond _ _ _ H Name).
  - assert (L : is_lent (reached_by x g) (under F_definitions (context_before x)) = false)
      by (rewrite P; reflexivity).
    rewrite L. destruct (Plain H) as [Ready _]. split.
    + destruct (NativeKernelDefinitionRefinement.source_definition_terminates _ Ready) as [d Ends].
      exists d. intro more. rewrite Eq, L. apply Ends.
    + rewrite Eq, L. exact (NativeKernelDefinitionRefinement.source_definition_refinement _ Ready).
Qed.

Lemma dispatch_reply : forall x g f k e reply,
  reached (store_before x) -> lendable x g f -> f <> F_revision ->
  dispatch (host x) k define_point [RLoc (reached_by x g);definition_argument x] e
    (store_before x) = Some reply ->
  exists t, ends_on reply t /\
  define_result kernel_beyond x g f reply /\ revision_exit x g t.
Proof.
  intros x g f k e reply R H Name Answer.
  pose proof (proj1 (proj2 H)) as F.
  change (member_call (host x) k (reached_by x g) (definition_argument x) e (store_before x) = Some reply) in Answer.
  unfold member_call in Answer. rewrite F in Answer.
  destruct (is_lent (reached_by x g) (under f (context_before x))) eqn:Loan.
  2: { destruct (reply_outcome _ _ _ _ _ _ _ R H Name Answer) as [W (t & End & History)].
       exists t. exact (conj End (conj W History)). }
  destruct (entered kernel_beyond _ _ _ H Name) as (N & A & Ready & _).
  unfold define_at in Answer. rewrite F, (context_named _ _ Name) in Answer.
  change (under F_definitions (under f (context_before x))) with (context_before x) in Answer.
  rewrite A in Answer. set (y := in_cell x g f N).
  assert (Ry : reached (store_before y)).
  { exact (reached_assign _ false _ _ _ R
      (projected_bound _ _ _ F_definitions R F) A). }
  destruct (kernel_at _ _ _ _ _ _) as [o|] eqn:Run; [|discriminate]. injection Answer as <-.
  assert (Inner : lent_kernel kernel_beyond (host y) k define_point
    [RLoc (context_place y);definition_argument y] e (store_before y) = Some o).
  { unfold lent_kernel. rewrite (plain_define_is y _ _ _ Ready). exact Run. }
  destruct (reply_outcome kernel_beyond y None F_definitions k e _ Ry Ready
    ltac:(discriminate) Inner) as [W (u & At & Hist)].
  change (extends_well y (Some o)) in W.
  pose proof (resume_refines kernel_beyond _ _ _ _ _ H A W) as Well.
  assert (Finish : exists t, ends_on (resume kernel_beyond (memory (store_before x))
    (reached_by x g) f o) t).
  { destruct (resume _ _ _ _ _); try contradiction Well; eexists; reflexivity. }
  destruct Finish as [t End]. exists t. split; [exact End|].
  split; [unfold define_result; now rewrite Loan|].
  exact (resumed_history x g f N o u W Hist At t End).
Qed.

(* The argument may contain a gap. In either dispatch arm preserve
   the actual refusal, including a failure to allocate the error. *)
Lemma dispatch_gap : forall E k e s p f ds r arg d reply,
  below (next s) (memory s) -> fetch (memory s) p = Some (under f (enc_context ds r)) ->
  f <> F_revision -> argument_is s (enc_any_definition d) arg ->
  (forall q, arg = RMove q -> apart q p) -> fits_index (any_id d) -> walk_definition d = false ->
  member_call E k p arg e s = Some reply ->
  refused_at E s p f ds r arg d reply.
Proof.
  intros E k e s p f ds r arg d reply B F Name Arg Ap Fits Gap Run.
  unfold member_call in Run. rewrite F in Run.
  destruct (is_lent p (under f (enc_context ds r))) eqn:Loan.
  - destruct (define_gap_refines kernel_beyond E _ _ _ _ _ _ _ B F Name Arg Ap Fits Gap)
      as (result & _ & Unique & Refused).
    assert (Done : define_at kernel_beyond (kernel E) p arg (Nat.max k e) s = Some reply).
    { unfold define_at in *. rewrite F in *. destruct (kept_under _) as [h|]; [|exact Run].
      destruct (assign false _ _ _) as [N|]; [|exact Run].
      destruct (kernel_at _ _ _ _ _ _) as [o|] eqn:Call; [|discriminate].
      now rewrite (kernel_at_level _ _ _ _ _ _ _ _ Call (Nat.le_max_l k e) (Nat.le_max_r k e)). }
    now rewrite (Unique _ _ Done).
  - unfold lent_kernel in Run.
    assert (No : loans (memory s) [RLoc p;arg] = []).
    { cbn [loans]. rewrite F, Loan. exact (none_lent _ _ _ [] Arg eq_refl). }
    rewrite (lent_nothing _ _ _ _ _ _ No) in Run.
    2: { constructor; [exact I|]. constructor; [|constructor].
         destruct arg; try exact I. specialize (Arg 0). injection Arg as ->. intros name Bad. discriminate. }
    unfold is_lent in Loan. rewrite (kept_renamed (enc_context ds r) F_definitions _ eq_refl Name) in Loan.
    destruct (Pos.eqb_spec f F_definitions) as [->|]; [|discriminate].
    assert (Stay : forall M, NativeKernelDefine.passed (memory s) arg M -> fetch M p = Some (enc_context ds r)).
    { intros M Pass. destruct arg as [w|q|q]; cbn [NativeKernelDefine.passed] in Pass; try (subst M; exact F).
      rewrite (apart_reads_as_before _ _ _ _ _ Pass); [exact F|].
      intro Eq. destruct (Ap q eq_refl (eq_sym Eq)) as [X Y]. exact (conj Y X). }
    destruct (definition_gap_refused E p arg d ds r _ _ B (argument_passes _ _ _ Arg) Fits Stay Gap)
      as (o & [D Ends] & Post).
    pose proof (kernel_at_level _ _ _ _ _ _ _ (Nat.max k (Nat.max e D)) Run
      (Nat.le_max_l _ _) (Nat.le_trans _ _ _ (Nat.le_max_l _ _) (Nat.le_max_r _ _))) as Deep.
    replace (State (memory s) (next s)) with s in Ends by (destruct s; reflexivity).
    rewrite (Ends _ (Nat.le_trans _ _ _ (Nat.le_max_r e D) (Nat.le_max_r k _))) in Deep.
    injection Deep as <-.
    destruct o as [t a|t x| |]; try contradiction Post; destruct Post as [Ans [Time Pass]].
    all: split; [exact Pass|]; split; [exact (Stay _ Pass)|]; split; [exact Time|];
      split; [intro R; exact (proj1 (resume_frame s t R (passed_frame s t arg Pass Time)))|].
    + exact Ans.
    + exact (conj Ans (NativeKernelSoundness.failure_caused _ _ _ _ _ _ _ (Ends D (le_n D)) Ans)).
Qed.

Definition response (s : state) (call program : option (outcome state rv))
    (P : outcome state rv -> state -> Prop) :=
  (call = None /\ program = None) \/
  exists reply t, call = Some reply /\ ends_on reply t /\ later s t /\ P reply t.

Definition gap_input x g f d :=
  fetch (memory (store_before x)) (reached_by x g) = Some (under f (context_before x)) /\
  argument_is (store_before x) (enc_any_definition d) (definition_argument x) /\
  (forall q, definition_argument x = RMove q -> apart q (reached_by x g)) /\
  fits_index (any_id d) /\ walk_definition d = false.

Definition rejected_at x g f d reply (_ : state) :=
  refused_at (host x) (store_before x) (reached_by x g) f (context_definitions x) (context_revision x)
    (definition_argument x) d reply.

(* A later halt of the caller cannot hide a completed definition.
   Only exhausted depth can interrupt a well-formed member call. *)
Theorem nested_member : forall moving x g f N global layout T functions above i args d s k e,
  functions define_point = None -> tables_at (next s) N global layout ->
  reached s -> Forall (passes_below (next s)) args ->
  let E := host x in let route := dispatch E in
  let run := caller_at E N global layout T functions route in
  let bs := [object_at moving (reached_by x g); definition_argument x] in
  makes_call (fun call => caller_above E N global layout T functions route
    (S k) call above i args d s) (run (S k)) define_point bs e (store_before x) ->
  reached (store_before x) /\ next s <= next (store_before x) /\
  (forall o u, run (above + S k) i args d s = Some o -> ends_on o u ->
    (reached u /\ later s u) /\ forall v, o = Returned u v -> rv_under (next u) v) /\
  let program := run (above + S k) i args d s in
  let result := response (store_before x) (route k define_point bs e (store_before x)) program in
  (fetch (memory (store_before x)) (reached_by x g) = None -> program = Some Undefined) /\
  (lendable x g f -> f <> F_revision ->
   result (fun reply t => define_result kernel_beyond x g f reply /\ revision_exit x g t /\
     (reply = Returned t success -> issued kernel_beyond x g f t /\ publication_history x g t))) /\
  (forall bad, gap_input x g f bad -> f <> F_revision -> result (rejected_at x g f bad)).
Proof.
  intros moving x g f N global layout T functions above i args d s k e
    External Free R A E route run bs Call.
  destruct (@reserved_prefix E N global layout T functions route (Reserved (next s)) Free
    (@dispatch_keeps (Reserved (next s)) E) _ _ _ _ _ _ _ _ _ _ (le_n _) R A Call)
    as (Rx & Time & Outer & Answer).
  split; [exact Rx|]. split; [exact Time|]. split; [exact Outer|].
  assert (Outside : run (S k) define_point bs = route k define_point bs).
  { change (match functions define_point with
      | Some fn => run_function N global layout E T (run k) fn bs
      | None => route k define_point bs end = route k define_point bs).
    now rewrite External. }
  unfold run in Outside. rewrite Outside in Answer.
  intros program result.
  split.
  { intro Expired. unfold route, bs in Answer. rewrite (dispatch_expired _ _ _ _ _ _ _ Expired) in Answer.
    destruct Answer as [([| |] & Stop & Halt)|(reply & t & Eq & End & _)];
      try discriminate; [exact Halt|injection Eq as <-; contradiction]. }
  assert (Respond : forall P : outcome state rv -> state -> Prop,
    (forall reply, member_call E k (reached_by x g) (definition_argument x) e (store_before x) = Some reply ->
      exists t, ends_on reply t /\ P reply t) -> result P).
  { intros P Good. unfold result, response. unfold route, bs in Answer |- *. rewrite member_dispatch in Answer |- *.
    destruct Answer as [([| |] & Stop & Halt)|(reply & t & Called & End & _ & Inner)].
    - left. exact (conj Stop Halt).
    - destruct (Good _ Stop) as [u [Bad _]]. contradiction.
    - destruct (Good _ Stop) as [u [Bad _]]. contradiction.
    - right. exists reply,t. split; [exact Called|]. split; [exact End|]. split; [exact Inner|].
      destruct (Good _ Called) as (u & Exit & Post).
      assert (u = t) by (destruct reply; try contradiction End; exact (eq_trans (eq_sym Exit) End)).
      now subst u. }
  split.
  - intros H Name. apply Respond. intros reply Called.
    destruct (dispatch_reply x g f k e _ Rx H Name Called) as (t & End & W & History).
    exists t. split; [exact End|]. split; [exact W|]. split; [exact History|]. intros ->.
    split; [exact (commit_issued _ _ _ _ _ kernel_beyond_past H Name History W)|].
    exact (installed_history _ _ _ _ Rx H (installed_reply _ _ _ _ _ H Name W) History).
  - intros bad (F & Arg & Ap & Fits & Gap) Name. apply Respond. intros reply Called.
    pose proof (dispatch_gap E k e _ _ f (context_definitions x) (context_revision x) _ bad _
      (reached_cells_below _ Rx) F Name Arg Ap Fits Gap Called) as Refused.
    destruct reply; try contradiction Refused; eexists; now split.
Qed.

Theorem nested_in_place : forall x g f N global layout T functions above i args d s k e o u,
  functions define_point = None -> token_free N global layout ->
  reached s -> Forall (passes_below (next s)) args ->
  let E := host x in let route := dispatch E in
  let run := caller_at E N global layout T functions route in
  let bs := [RLoc (reached_by x g); definition_argument x] in
  makes_call (fun call => caller_above E N global layout T functions route
    (S k) call above i args d s) (run (S k)) define_point bs e (store_before x) ->
  run (above + S k) i args d s = Some o -> ends_on o u ->
  (below (next (store_before x)) (memory (store_before x)) -> lendable x g f) -> f <> F_revision ->
  reached u /\ later s u /\ reached (store_before x) /\ next s <= next (store_before x) /\
  exists reply t, route k define_point bs e (store_before x) = Some reply /\
    ends_on reply t /\ later (store_before x) t /\ define_result kernel_beyond x g f reply /\ revision_exit x g t /\
    (reply = Returned t success -> issued kernel_beyond x g f t /\ publication_history x g t).
Proof.
  intros x g f N global layout T functions above i args d s k e o u External Free.
  intros R A E route run bs Call Done End H Name.
  destruct (nested_member false x g f N global layout T functions above i args d s k e External
    (tables_later 0 _ _ _ _ (Nat.le_0_l _) Free) R A Call)
    as (Rx & Time & Outer & _ & Whole & _).
  destruct (Whole (H (reached_cells_below _ Rx)) Name) as [[_ Halt]|Answer].
  - discriminate (eq_trans (eq_sym Done) Halt).
  - destruct (Outer o u Done End) as [[Ru Later] _].
    exact (conj Ru (conj Later (conj Rx (conj Time Answer)))).
Qed.

(* The successful append has already obtained its token and space.
   Reconstruct both writes from the live receiver and the one new
   element. In particular the second write uses exactly the incoming
   version, even inside a versioned container. *)
Definition append_writes p d token k :=
  Peek p (fun v =>
    match kept_under v, v with
    | Some f, VObj c [(_, VVec t ds); rev] =>
        let grown := VObj c [(renewed kernel_beyond f, VVec t (ds ++ [d])); rev] in
        Write false p grown (Write false (member p F_revision) (VShared (Some token)) k)
    | _, _ => Stuck Access
    end).

Theorem evaluated_writes : forall moving x g f t,
  lendable x (Some g) f -> f <> F_revision ->
  let p := reached_by x (Some g) in
  evaluate (host x) define_point [object_at moving p; definition_argument x]
    (host_depth x) (store_before x) = Some (Returned t success) ->
  exists M d token,
    let ds := context_definitions x ++ [d] in
    let grown := under (renewed kernel_beyond f) (enc_context ds (context_revision x)) in
    let final := under (renewed kernel_beyond f) (enc_context ds (Some token)) in
    handed_over x M /\ denoted x d /\
    fetch (memory t) p = Some final /\ retained M (memory t) p f final /\
    forall enter open k K,
      leads (host x) enter open
        (fun es => es = [Action Access; ChangeCell false p grown;
          ChangeCell false (member p F_revision) (VShared (Some token))])
        (Running (append_writes p (enc_definition d) token k) K (State M (next t)))
        (Running k K t).
Proof.
  intros moving x g f t H Name p Run.
  assert (Loan : is_loan x (Some g) f).
  { unfold is_loan, is_lent. rewrite (context_named _ _ Name). apply Bool.orb_true_r. }
  pose proof (proj2 (evaluate_define moving _ _ _ H Name)) as W.
  unfold is_loan in Loan. fold p in W, Loan. rewrite Loan, Run in W.
  destruct (commit_in_place _ _ _ _ _ kernel_beyond_past H Loan W)
    as (M & L & d & token & Given & D & Grow & _ & _ & Rev & F & Keep & _).
  exists M, d, token. split; [exact Given|]. split; [exact D|].
  split; [exact F|]. split; [exact Keep|].
  intros enter open k K.
  pose proof (proj1 (handed_memory _ _ _ _ H Given)) as Old. fold p in Old, Grow, Rev.
  eapply leads_next.
  - intros pick. cbn [step perform append_writes memory]. rewrite Old. reflexivity.
  - rewrite (context_named _ _ Name).
    eapply leads_next.
    + intros pick. cbn [step perform memory under context_before enc_context] in Grow |- *.
      rewrite map_app in Grow. match goal with |- context [assign false M p ?v] =>
        change (assign false M p v = Some L) in Grow end.
      rewrite Grow. reflexivity.
    + eapply leads_one; [|cbn [under enc_context]; rewrite map_app; reflexivity]. intros pick. cbn [step perform memory next].
      rewrite Rev. now destruct t.
Qed.
