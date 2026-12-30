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
Import ListNotations.
Local Open Scope nat_scope.

(* The frame includes hidden cells, even on a heap with shadowing. *)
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

(* Other entries keep their existing dispatch, including loans for
   check. A stale receiver cannot fall through to a bare call. *)
Definition dispatch E k i args : exec rv :=
  let other := lent_kernel kernel_beyond E k i args in
  match Pos.eqb i define_point, args with
  | true, [RLoc p; r] => fun d s =>
      match fetch (memory s) p with
      | None => Some Undefined
      | Some v => if is_lent p v then define_at kernel_beyond (kernel_at E k) p r d s else other d s
      end
  | _, _ => other
  end.

Theorem dispatch_keeps : forall E k, keep_tokens (dispatch E k).
Proof.
  intros E k i n args B.
  pose proof (lent_kernel_keeps kernel_beyond E k i n args B) as Other.
  unfold dispatch. destruct (Pos.eqb i define_point); [|exact Other].
  destruct args as [|[v|p|q] [|r [|z rest]]]; try exact Other.
  intros d s o Le S Run. destruct (fetch (memory s) p) as [v|];
    [|injection Run as <-; exact I].
  destruct (is_lent p v); [|exact (Other d s o Le S Run)].
  exact (checked_keeps _ _ n p r (kernel_keeps E k)
    (Forall_inv (Forall_inv_tail B)) d s o Le S Run).
Qed.

Lemma dispatch_reply : forall x g f k e reply t,
  reached (store_before x) -> lendable x g f -> f <> F_revision ->
  dispatch (host x) k define_point [RLoc (reached_by x g);definition_argument x] e
    (store_before x) = Some reply -> ends_on reply t ->
  define_result kernel_beyond x g f reply /\ revision_exit x g t.
Proof.
  intros x g f k e reply t R H Name Answer End.
  pose proof (proj1 (proj2 H)) as F.
  unfold dispatch in Answer. rewrite Pos.eqb_refl, F in Answer.
  destruct (is_lent (reached_by x g) (under f (context_before x))) eqn:Loan.
  2: exact (reply_at_depth _ _ _ _ _ _ _ _ R H Name Answer End).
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
  assert (Finish : exists u, ends_on o u).
  { destruct o; try contradiction End; eexists; reflexivity. }
  destruct Finish as [u At].
  destruct (reply_at_depth kernel_beyond y None F_definitions k e _ _ Ry Ready
    ltac:(discriminate) Inner At) as [W Hist].
  change (extends_well y (Some o)) in W.
  pose proof (resume_refines kernel_beyond _ _ _ _ _ H A W) as Well.
  split; [unfold define_result; now rewrite Loan|].
  exact (resumed_history x g f N o u W Hist At t End).
Qed.

(* Recover the call from the outer run, including a refusal or
   exception. No second evaluation or clock premise at the call. *)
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
  reached u /\ reached (store_before x) /\ next s <= next (store_before x) /\
  exists reply t, route k define_point bs e (store_before x) = Some reply /\
    ends_on reply t /\ define_result kernel_beyond x g f reply /\ revision_exit x g t /\
    (reply = Returned t success -> issued kernel_beyond x g f t /\ publication_history x g t).
Proof.
  intros x g f N global layout T functions above i args d s k e o u
    External Free R A E route run bs Call Done End H Name.
  destruct (nested_answer _ _ _ _ _ _ _ Free (dispatch_keeps E) _ _ _ _ _ _ _ _ _ _ _ _ R A Call Done End)
    as (Rx & Time & reply & t & Answer & Ended & _).
  specialize (H (reached_cells_below _ Rx)).
  split.
  { exact (proj1 (resumes _ _ _ _ _ _ _ (caller_keeps _ _ _ _ _ _ _ Free (dispatch_keeps E) _)
      R (proj1 (passed_under _ _) A) Done End)). }
  split; [exact Rx|]. split; [exact Time|].
  change (match functions define_point with
    | Some fn => run_function N global layout E T (run k) fn bs
    | None => route k define_point bs end e (store_before x) = Some reply) in Answer.
  rewrite External in Answer.
  exists reply, t. split; [exact Answer|]. split; [exact Ended|].
  destruct (dispatch_reply x g f k e _ _ Rx H Name Answer Ended) as [W History].
  split; [exact W|]. split; [exact History|]. intros ->.
  split; [exact (commit_issued _ _ _ _ _ kernel_beyond_past H Name History W)|].
  exact (installed_history _ _ _ _ Rx H (installed_reply _ _ _ _ _ H Name W) History).
Qed.
