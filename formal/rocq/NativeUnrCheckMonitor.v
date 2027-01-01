(* Test an actual call site without changing its argument evaluation,
   allocation history, picks, stack or clock. An unmatched invocation
   takes one administrative step and enters the original body. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxSemantics NativeCxxDepth NativeKernelProgram NativeKernelGuardCalls
  NativeKernelCheckTargets NativeKernelSourceDispatch KernelEntry
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrRealize.
From CppL Require NativeCxxCallPoints NativeUnrRun NativeUnrLibrary NativeUnrSource
  NativeUnrMarks NativeUnrProgram NativeUnrCalls NativeKernelGuardWalks NativeKernelSelectedGuard.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module R := NativeUnrRun.
Module X := NativeUnrProgram.
Module Text := NativeUnrSource.
Module Marks := NativeUnrMarks.
Local Abbreviation marks := R.kernel_marks.
Local Opaque kernel_names kernel_layout kernel_tables kernel_functions.

Definition index j := fst (Marks.entry_of (Marks.mk_limit marks) j).
Definition found M j args i xs N :=
  NativeCxxCallPoints.is_call (index j) args 0 (State M 0) i xs 0 (State N 0).
Lemma found_exact : forall M j args i xs N, found M j args i xs N = true <->
  i = index j /\ xs = args /\ N = M.
Proof.
  intros. unfold found. rewrite NativeCxxCallPoints.is_call_iff.
  split.
  - intros (-> & -> & _ & Eq). injection Eq as ->. auto.
  - intros (-> & -> & ->). auto.
Qed.
Definition stopped_at M j args E i xs : exec rv :=
  fun d s => if found M j args i xs (memory s) then Some Undefined else kernel E i xs d s.


Definition linear i := Pos.eqb i 465 || Pos.eqb i 318.
Definition regular i := negb (Pos.eqb i entry_point || Pos.eqb i 321).
Definition ordinary i := regular i && negb (linear i).
Definition allowed i x := negb (Pos.eqb x entry_point) &&
  (Pos.eqb i entry_point || Pos.eqb i 321 || negb (Pos.eqb x 321)) &&
  (Pos.eqb i 321 || negb (linear x)).
Local Lemma dispatch_sites :
  forallb (fun row => at_heap_level (snd row) || kept_function (allowed (fst row)) kernel_names (snd row))
    kernel_functions = true /\
  forall i, kept_tables (allowed i) kernel_tables = true.
Proof.
  split.
  - vm_compute. reflexivity.
  - intros i. unfold allowed. destruct (Pos.eqb i entry_point), (Pos.eqb i 321);vm_compute;reflexivity.
Qed.
Local Lemma callable_body : forall i f, kernel_function i = Some f ->
  kept_function (allowed i) kernel_names f = true.
Proof.
  intros i f Eq. unfold kernel_function in Eq.
  destruct (table_lookup i kernel_functions) as [g|] eqn:Found;[|discriminate].
  destruct (at_heap_level g) eqn:High;[discriminate|]. injection Eq as ->.
  pose proof (proj1 (forallb_forall _ _) (proj1 dispatch_sites) _
    (Marks.lookup_in _ _ _ _ Found)) as Kept. cbn [fst snd] in Kept.
  now rewrite High in Kept.
Qed.
Local Lemma ordinary_calls : forall i x, regular i = true -> allowed i x = true -> ordinary x = true.
Proof.
  intros i x R. unfold regular in R. apply negb_true_iff,orb_false_elim in R as [Top Under].
  unfold allowed,ordinary,regular. rewrite Top,Under,negb_orb. exact (fun h => h).
Qed.

Section Monitor.
Variable M : NativeCxxLogic.heap.
Variable j : positive.
Variable args : list rv.

Definition watched i xs :=
  match Marks.mark_at marks i, Marks.table_at marks i with
  | None,None => Remember (fun N =>
      if found M j args (index i) xs N then Stuck Control else R.kernel_enter i xs)
  | _,_ => R.kernel_enter i xs
  end.
Local Lemma marked : forall i mk xs, Marks.mark_at marks i = Some mk ->
  watched i xs = Text.member_program kernel_layout kernel_tables marks i mk xs Return.
Proof.
  intros * Entry. unfold watched. rewrite Entry. exact (R.kernel_marked i mk xs Entry).
Qed.
Local Lemma tabled : forall i u xs, Marks.table_at marks i = Some u ->
  watched i xs = Text.table_program kernel_layout kernel_tables marks i u xs Return.
Proof.
  intros * Entry. unfold watched. rewrite Entry. destruct (Marks.mark_at marks i);
    exact (R.kernel_tabled i u xs Entry).
Qed.

Local Abbreviation realizes E d := (NativeUnrRealize.realizes E watched R.kernel_open d).
Local Abbreviation invoke i code xs :=
  (Text.call (Marks.variant (Marks.mk_limit marks) i code) xs).
Local Abbreviation body code f xs :=
  (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f xs).

Local Lemma invocation : forall E d i code f xs m,
  kernel_function i = Some f -> realizes E d m (body code f xs) ->
  realizes E d (fun fuel s => if found M j args i xs (memory s) then Some Undefined else m fuel s)
    (invoke i code xs).
Proof.
  intros * F Run. destruct (R.kernel_function_entry i f code F) as [Un En].
  apply (X.realizes_invoke E watched kernel_names kernel_global kernel_layout kernel_tables marks d _ _ xs
    (fun k => Remember (fun N => if found M j args i xs N then Stuck Control else body code f xs k))).
  2: { unfold watched,index. rewrite Un, (R.kernel_entry_untabled i f code F), En.
       cbn [fst]. unfold R.kernel_enter,Text.function_body,Text.function_program.
       rewrite Un, (R.kernel_entry_untabled i f code F), En. cbn [fst snd]. now rewrite F. }
  intros s. destruct (found M j args i xs (memory s)) eqn:Here;[exact I|].
  specialize (Run s). destruct (m d s) as [[t r|t e| |]|];try exact I;intros k K.
  - eapply comes_step;[|exact (Run k K)]. intros pick. cbn [Remember step perform]. now rewrite Here.
  - eapply leads_step;[apply paid_lasting| |exact (Run k K)]. intros pick.
    cbn [Remember step perform]. now rewrite Here.
Qed.

Local Lemma entered : forall E d i code f xs m,
  kernel_function i = Some f -> i <> index j -> realizes E d m (body code f xs) ->
  realizes E d m (invoke i code xs).
Proof.
  intros * F Other Run s. pose proof (invocation E d i code f xs m F Run s) as Result.
  cbv beta in Result. destruct (found M j args i xs (memory s)) eqn:Hit;[|exact Result].
  exfalso. apply found_exact in Hit. exact (Other (proj1 Hit)).
Qed.

Definition limited i (call : positive -> list rv -> exec rv) x ys :=
  if allowed i x then call x ys else undefined.
Local Lemma executes : forall E d i code f xs call,
  kernel_function i = Some f ->
  (forall x a ys, allowed i x = true -> realizes E d (call x ys) (invoke x a ys)) ->
  realizes E d (kernel_body (R.choosing_as E) call i xs) (body code f xs).
Proof.
  intros * F Calls.
  assert (All : forall x a ys, realizes E d (limited i call x ys) (invoke x a ys)).
  { intros *; unfold limited. destruct (allowed i x) eqn:Ok;
      [exact (Calls x a ys Ok)|apply realizes_undefined]. }
  intros s. pose proof (X.realizes_run_function E (R.choosing_as E) (R.answers_alike E) R.widest
    ltac:(unfold R.widest;lia) (R.tries_none E) (R.orders_alike E)
    watched kernel_names kernel_global kernel_layout kernel_tables marks d _ All marked tabled code f xs
    (R.kernel_function_plain i f F) s) as Run.
  assert (Pres : forall x ys, allowed i x = true -> follows (fun _ => True) d d
    (call x ys) (limited i call x ys)).
  { intros x ys Ok. unfold limited. rewrite Ok. intro st. destruct (call x ys d st) as [[| | |]|];
      try reflexivity. exact (conj eq_refl I). }
  pose proof (kept_run_function (R.choosing_as E) (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I)
    _ _ (le_n d) _ kernel_global kernel_layout _ _ _ _ Pres (proj2 dispatch_sites i)
    f xs (callable_body i f F) s) as Transfer.
  unfold kernel_body. rewrite F.
  destruct (run_function kernel_names kernel_global kernel_layout (R.choosing_as E) kernel_tables call f xs d s)
    as [[t r|t e| |]|];try exact I.
  - rewrite Transfer in Run. exact Run.
  - rewrite (proj1 Transfer) in Run. exact Run.
Qed.

Local Lemma helper : linear (index j) = true ->
  forall E d depth i code xs, ordinary i = true ->
  realizes E d (kernel_at (R.choosing_as E) depth i xs) (invoke i code xs).
Proof.
  intros Match E d depth. induction depth as [|depth IH];intros i code xs Here;[apply realizes_diverge|].
  apply andb_true_iff in Here as [Reg Out].
  destruct (kernel_function i) as [f|] eqn:F.
  - refine (entered E d i code f xs _ F _ (executes E d i code f xs _ F _)).
    + intros ->. rewrite Match in Out. discriminate.
    + intros x a ys Allowed. exact (IH x a ys (ordinary_calls i x Reg Allowed)).
  - cbn [kernel_at]. unfold kernel_body. rewrite F. apply realizes_undefined.
Qed.

Local Lemma arithmetic : linear (index j) = true ->
  forall E d i code xs, regular i = true ->
  realizes E d (stopped_at M j args (R.choosing_as E) i xs) (invoke i code xs).
Proof.
  intros Match E d i code xs Reg. destruct d as [|d].
  - intros s. unfold stopped_at,kernel. destruct (found M j args i xs (memory s));exact I.
  - destruct (kernel_function i) as [f|] eqn:F.
    + intros s. unfold stopped_at,kernel. cbn [kernel_at].
      exact (invocation E (S d) i code f xs _ F
        (executes E (S d) i code f xs _ F (fun x a ys Ok =>
          helper Match E (S d) d x a ys (ordinary_calls i x Reg Ok))) s).
    + intros s. unfold stopped_at,kernel. cbn [kernel_at]. unfold kernel_body. rewrite F.
      destruct (found M j args i xs (memory s));exact I.
Qed.

Definition checked_child E (child : list rv -> exec rv) :=
  forall d code xs, realizes E d (child xs) (invoke 321 code xs).
Local Lemma ordinary_here : linear (index j) = true ->
  forall E d i code xs, ordinary i = true ->
  realizes E d (kernel (R.choosing_as E) i xs) (invoke i code xs).
Proof. intros Match E d i code xs Free s. exact (helper Match E d d i code xs Free s). Qed.

Theorem checking_step : linear (index j) = true ->
  forall E child, checked_child E child ->
  checked_child E (checking_body (R.choosing_as E) child (stopped_at M j args)).
Proof.
  intros Match E child Child d code xs.
  assert (Diff : 321%positive <> index j) by (intros Eq;rewrite <- Eq in Match;discriminate).
  unfold checking_body.
  destruct (kernel_function 321) as [f|] eqn:F.
  2: { unfold kernel_body. rewrite F. apply realizes_undefined. }
  refine (entered E d 321 code f xs _ F Diff (executes E d 321 code f xs _ F _)).
  intros x a ys Ok. unfold allowed in Ok.
  apply andb_true_iff in Ok as [Ok _]. apply andb_true_iff in Ok as [Ok _].
  unfold selected_call. destruct (Pos.eqb x 321) eqn:Test;[apply Pos.eqb_eq in Test;subst x;apply Child|].
  assert (Reg : regular x = true) by (unfold regular;rewrite Test,orb_false_r;exact Ok).
  destruct (Pos.eqb x 465 || Pos.eqb x 318) eqn:Hit.
  - exact (arithmetic Match E d x a ys Reg).
  - apply (ordinary_here Match). unfold ordinary,linear. now rewrite Reg,Hit.
Qed.

Definition as_guard (child : list rv -> exec rv) a b c d e f g := child [a;b;c;d;e;f;g].
Local Lemma real_entry : linear (index j) = true ->
  forall E child, checked_child E child ->
  forall d xs, realizes E d
    (kernel_body (R.choosing_as E) (NativeKernelSelectedGuard.with_guard (R.choosing_as E) (as_guard child))
      entry_point xs)
    (invoke entry_point 0%N xs).
Proof.
  intros Match E child Child d xs.
  assert (Diff : entry_point <> index j) by (intros Eq;rewrite <- Eq in Match;discriminate).
  pose proof NativeKernelGuardWalks.check_tree_is as F.
  refine (entered E d _ _ _ xs _ F Diff (executes E d _ _ _ xs _ F _)).
  intros x a ys Ok. unfold allowed in Ok.
  apply andb_true_iff in Ok as [Ok Free]. apply andb_true_iff in Ok as [Ok _].
  change (negb (linear x) = true) in Free.
  unfold NativeKernelSelectedGuard.with_guard.
  destruct (Pos.eqb x 321) eqn:Test.
  - apply Pos.eqb_eq in Test. subst x.
    destruct ys as [|u [|v [|w [|r [|p [|q [|s [|t rest]]]]]]]];try apply realizes_undefined.
    apply Child.
  - apply (ordinary_here Match). unfold ordinary,regular. rewrite Test,orb_false_r,Ok,Free. reflexivity.
Qed.

Definition clean E x :=
  exists o, comes E watched R.kernel_open x (Stopped o) /\ o <> Undefined.

Theorem entry_clean : linear (index j) = true ->
  forall E child, checked_child E child ->
  forall s xs P X,
  pure (kernel_body (R.choosing_as E) (NativeKernelSelectedGuard.with_guard (R.choosing_as E) (as_guard child))
    entry_point xs) (memory s) (next s) P X ->
  clean E (Running (Invoke entry_point xs Return) [] s).
Proof.
  intros Match E child Child [N n] xs P X (o & (d & End) & Post).
  pose proof (real_entry Match E child Child d xs (State N n)) as Run.
  specialize (End d (le_n _)). cbn [memory next] in End. rewrite End in Run.
  exists o. split;[|destruct o;[discriminate|discriminate|contradiction|discriminate]].
  destruct o as [t r|t e| |];try contradiction.
  - eapply comes_trans;[exact (Run Return [])|]. eapply comes_one. intros pick. reflexivity.
  - eapply comes_trans;[exact (leads_comes _ _ _ _ _ _ (Run Return []))|].
    eapply comes_one. intros pick. reflexivity.
Qed.

Local Lemma advance : forall E pick x e y,
  clean E x -> step E watched R.kernel_open pick x = Some (e,y) -> clean E y.
Proof.
  intros * (o & Path & Safe) Step. exists o. split;[|exact Safe].
  inversion Path as [|? ? ? _ More];subst;[discriminate|].
  exact (More pick e _ Step).
Qed.

Local Lemma enter_call : forall E i xs k K s,
  clean E (Running (Invoke i xs k) K s) ->
  clean E (Running (R.kernel_enter i xs) (Caller k :: K) s) /\
  (Marks.mark_at marks i = None -> Marks.table_at marks i = None ->
   found M j args (index i) xs (memory s) = false).
Proof.
  intros * Good. pose proof (advance E 0 _ _ _ Good eq_refl) as At.
  change (clean E (Running (watched i xs) (Caller k :: K) s)) in At.
  unfold watched in At. destruct (Marks.mark_at marks i), (Marks.table_at marks i);
    try (split;[exact At|intros;discriminate]).
  pose proof (advance E 0 _ _ _ At eq_refl) as After.
  cbn [Remember step perform] in After.
  destruct (found M j args (index i) xs (memory s)) eqn:Here.
  - destruct (advance E 0 _ _ _ After eq_refl) as (o & Stop & Safe).
    pose proof (stopped_leads _ _ _ _ _ _ Stop) as End.
    injection End as ->. contradiction.
  - exact (conj After (fun _ _ => eq_refl)).
Qed.

Theorem not_sampled : forall E k K s,
  Marks.mark_at marks j = None -> Marks.table_at marks j = None ->
  memory s = M -> ~ clean E (Running (Invoke j args k) K s).
Proof.
  intros * Plain Free Exact Good.
  pose proof (proj2 (enter_call _ _ _ _ _ _ Good) Plain Free) as Off.
  assert (Hit : found M j args (index j) args (memory s) = true)
    by (apply found_exact;auto). congruence.
Qed.

Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Lemma actual_step : forall E pick x e y,
  clean E x -> step E enter open pick x = Some (e,y) -> clean E y.
Proof.
  intros * Good Step. rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened in Step.
  destruct x as [c K s| |];try exact (advance E pick _ _ _ Good Step).
  destruct c;try exact (advance E pick _ _ _ Good Step).
  cbn [step perform] in Step. injection Step as _ <-. exact (proj1 (enter_call _ _ _ _ _ _ Good)).
Qed.

Theorem reachable_clean : forall i init pi d,
  NativeUnrAdaptive.reaches drawing reply event count (stepping i) pi (begun i init) d ->
  clean (replying (environment i) pi) (launched i (symbol i)) ->
  clean (replying (environment i) pi) (snd d).
Proof.
  intros * Past. induction Past as [|x e y Path IH Step];[trivial|].
  intro Start.
  pose proof (course_runs (environment i) enter open pi x [e] y
    (NativeUnrAdaptive.Go _ _ _ _ _ _ _ _ _ _ _ Step (NativeUnrAdaptive.Still _ _ _ _ _ _ _))) as Run.
  inversion Run as [|pick start ev mid tail last One Rest];subst.
  inversion Rest;subst. exact (actual_step _ _ _ _ _ (IH Start) One).
Qed.
End Monitor.
