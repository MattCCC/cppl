(* Builder::variable, from the variable table insertion through
   Builder::bound to the actual division entry. Follow every mark
   policy and allocator response of the captured kernel. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearConstraints.
From CppL Require NativeCxxHeapLogic NativeUnrRun NativeUnrRealize.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.

(* Hold every field of Builder and ArithmeticSystem fixed except the
   vector of constraints. No relation to a solver state is required. *)
Record surroundings := Surroundings {
  saved_context : value;
  saved_locals : value;
  saved_limits : value;
  saved_fuel : value;
  saved_variables : value;
  system_tail : list (sym * value);
  builder_tail : list (sym * value)
}.

Definition around (h : surroundings) (cs : list value) :=
  VObj C_Builder
   ((F_context_,saved_context h) :: (F_locals_,saved_locals h) ::
    (F_limits_,saved_limits h) :: (F_fuel_,saved_fuel h) ::
    (F_system_, VObj C_ArithmeticSystem
      ((F_variables,saved_variables h) :: (F_constraints,VVec (RClass C_LinearConstraint) cs) ::
       system_tail h)) :: builder_tail h).

Definition completed a h M n (u : state) :=
  exists g cs, memory u = update a (Cell g (around h cs)) M /\ n <= next u.
Definition accepted v := RVal (VExp RUnit (RClass C_CoreError) true v).
Definition rejected v := RVal (VExp RUnit (RClass C_CoreError) false v).
Definition guarded_call a h M n (m : exec rv) :=
  wp m (fun u r => completed a h M n u /\
         (r = accepted VUnit \/ exists v, r = rejected v /\ core_error v))
       (fun u e => completed a h M n u /\ only_allocation e)
       (State M n).

Local Ltac done_frame :=
  lazymatch goal with
  | |- completed _ _ _ _ _ /\ _ =>
      split;
      [unfold completed; cbn [memory next] in *; rewrite ?update_update;
       do 2 eexists; split; [first [reflexivity | symmetry; apply update_self; eassumption]|lia]
      |first [assumption | reflexivity | left;reflexivity |
         right; eexists; split; [reflexivity|do 2 eexists; refine (conj _ eq_refl); first [assumption|lia]]]]
  end.

Lemma constrain_frame : forall M n a h cs g p rows k extra l x refuse,
  below n M -> a < n -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M p = Some (enc_expression rows k) -> rows_fit rows -> fits_wide k ->
  gives M extra (VInt l x) -> fits_wide x ->
  guarded_call a h M n (kernel refuse (here "Builder::constrain" 0)
    [RLoc (at_cell a); RLoc p; extra]).
Proof.
  intros M n a h cs g p rows k extra l x refuse Low A Old Read Fits Small B Wide.
  unfold around in Old. unfold guarded_call. enter. unfold located. cbv beta iota.
  destruct extra as [v|q|q]; cbn [gives] in B; [subst v | | destruct B].
  all: go.
  all: rewrite ?wide_wrap by exact Wide.
  all: go.
  all: try done_frame.
  all: destruct Y as [(cc & -> & Ec & Fc) | (ee & -> & kk & ss & Hk & ->)]; go.
  all: done_frame.
Qed.

Local Ltac frame_return :=
  intros [newmem time] result [(newg & newrows & Eq & More) Outcome];
  cbn [memory next] in Eq, More; subst newmem; rewrite ?update_cons in * by lia; rewrite ?update_update in *.

Lemma bound_frame : forall M n a h cs g p rows k ty w s refuse,
  below n M -> a < n -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M p = Some (enc_expression rows k) -> rows_fit rows -> increasing rows -> fits_wide k ->
  root p <> a -> fetch M ty = Some (enc_int w (sign_number s)) -> root ty <> a ->
  int_ty_ok w s = true ->
  guarded_call a h M n (kernel refuse (here "Builder::bound" 0)
    [RLoc (at_cell a); RLoc p; RLoc ty]).
Proof.
  intros M n a h cs g p rows k ty w s refuse Low A Old Read Fits Inc Small Ap Ty Apart OK.
  pose proof (type_width w s OK) as Width.
  pose proof (fetch_root_below _ _ _ _ Low Read) as P.
  pose proof (fetch_root_below _ _ _ _ Low Ty) as T.
  unfold guarded_call. enter. unfold located. cbv beta iota.
  destruct w as [|w].
  - go. all: done_frame.
  - pose proof (type_machine (S w) s OK ltac:(lia)) as W.
    pose proof (bounds_wide (S w) s W) as Bw.
    assert (Mt : machine (S w) (sign_number s) = true).
    { unfold machine_width in W. unfold machine, int_ok. apply andb_true_iff. split; [|destruct s; reflexivity].
      apply andb_true_iff. split; apply Nat.leb_le; lia. }
    go. all: try done_frame.
    all: rewrite Mt.
    all: go.
    all: try done_frame.
    all: destruct Y as [(d & -> & Ed & Ek & RD & KD) | (ee & -> & kk & ss & Hk & ->)]; go.
    all: try done_frame.
    all: eapply wp_mono; [eapply (constrain_frame _ _ a h cs g _ (fst d) (snd d) _ _ (min_int (S w) s));
      first [below_tac | lia | lookup_tac
            | unfold extend, at_cell; cbn [root version path List.app is_dynamic]; fetch_tac
            | exact RD | exact KD | reflexivity | unfold fits_wide; lia]| |].
    all: frame_return.
    2: { go. done_frame. }
    destruct Outcome as [->|(err & -> & code & text & Range & ->)].
    all: unfold accepted, rejected.
    all: kept_args.
    all: assert (Tf : in_kind (KI 128) (max_int (S w) s * -1) = true)
      by (apply wide_in_kind; unfold fits_wide; lia).
    all: repeat (rewrite ?Tf, ?(convert_in_kind _ _ Tf); step).
    all: try done_frame.
    all: assert (New := NativeCxxHeapLogic.lookup_update_same a (Cell newg (around h newrows)) M _ Old).
    all: eapply wp_mono;
      [eapply (constrain_frame _ _ a h newrows newg p rows k _ (KI 128) (max_int (S w) s * -1));
       first [below_tac | lia | lookup_tac | gives_arg | fetch_tac | exact Fits | exact Small |
             unfold fits_wide; lia]| |].
    all: intros [Nu m] r [(g' & cs' & Eq & More') Result].
    all: cbn [memory next] in Eq, More'; subst Nu; rewrite ?update_cons by lia; rewrite ?update_update.
    2: { go. done_frame. }
    destruct Result as [->|(err & -> & code & text & Range & ->)].
    all: unfold accepted, rejected; go; done_frame.
Qed.

From CppL Require Import NativeCxxPlatform NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrPlatforms NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableStored NativeUnrTableLogic NativeUnrTableAgreement NativeUnrTableSearch
  NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks NativeUnrTableBuilder
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow.
From CppL Require NativeUnrSource NativeKernelOrderedTable NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeUnrBufferAgreement NativeUnrBufferEvidence NativeUnrBufferClosures.
Local Open Scope list_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).

Definition guarded_result E (r : ending rv) es :=
  match r with
  | Normal value => value = accepted VUnit \/ exists v, value = rejected v /\ core_error v
  | Thrown e => only_allocation e /\ caused E es e
  end.

(* Lift the existing evaluator proof through the marked function
   dispatch. In particular this follows every machine operand pick. *)
Lemma marked_frame : forall i base sigma M n K a h code args k,
  let pi := table_reply i base in
  let E := replying (environment i) pi in
  let start := (sigma,Running (Invoke code args k) K (State M n)) in
  guarded_call a h M n (kernel (NativeUnrRun.choosing_as E) code args) ->
  exists es tau u r,
    completed a h M n u /\ guarded_result (actual i) r es /\
    source i pi start es (tau,ends k K u r).
Proof.
  intros * ([u r|u e| |] & (d & Stop) & Post); try contradiction.
  - pose proof (NativeUnrRun.kernel_realized E d d code args (State M n)) as Run.
    specialize (Stop d (le_n d)). unfold kernel in Stop. rewrite Stop in Run.
    destruct (leads_course i pi _ _ _ (Run k K) sigma) as (es & tau & Path & _).
    exists es,tau,u,(Normal r). exact (conj (proj1 Post) (conj (proj2 Post) Path)).
  - pose proof (NativeUnrRun.kernel_realized E d d code args (State M n)) as Run.
    specialize (Stop d (le_n d)). unfold kernel in Stop. rewrite Stop in Run.
    destruct (leads_course i pi _ _ _ (Run k K) sigma) as (es & tau & Path & Paid).
    exists es,tau,u,(Thrown e).
    exact (conj (proj1 Post) (conj (conj (proj2 Post) (Paid (proj2 Post))) Path)).
Qed.

Definition bound_view a M N :=
  (forall p, root p <> a -> fetch N p = fetch M p) /\
  fetch N (variables_at a) = fetch M (variables_at a) /\
  fetch N (divisions_field a) = fetch M (divisions_field a) /\
  fetch N (fuel_place a) = fetch M (fuel_place a) /\
  (exists fs, fetch N (at_cell a) = Some (VObj C_Builder fs)).

Lemma completed_view : forall a h g cs M n u,
  lookup a M = Some (Cell g (around h cs)) ->
  completed a h M n u -> bound_view a M (memory u).
Proof.
  intros * Old (g' & cs' & Eq & More). rewrite Eq.
  pose proof (NativeCxxHeapLogic.lookup_update_same a (Cell g' (around h cs')) M _ Old) as New.
  split; [intros p Apart; exact (fetch_update_away _ _ _ _ _ Old Apart)|].
  unfold fetch. change (root (variables_at a)) with a.
  change (root (divisions_field a)) with a. change (root (fuel_place a)) with a.
  change (root (at_cell a)) with a. rewrite New, Old.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. eexists. reflexivity.
Qed.

Lemma viewed_retained : forall a M N tree pending b v,
  bound_view a M N -> b <> a -> retained a tree pending b v M ->
  retained a tree pending b v N.
Proof.
  intros * (Away & Vars & Div & _) Apart ((xs & Read & Count) & Term & Map).
  split; [exists xs; now rewrite Vars|].
  split; [rewrite Away; [exact Term|exact Apart]|now rewrite Div].
Qed.

Local Abbreviation row_need T := ([Row (NativeUnrTableMachine.i_key T) (NativeUnrTableMachine.i_value T)]).
Local Abbreviation saved_single n ix M :=
  ((n,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M).
Local Abbreviation active n ix M :=
  (State (saved_single n ix M) (S (S (S n)))).

(* The single-term Expression is fresh. Its owner is live during both
   calls of constrain. A refusal is traced to the responsible request. *)
Theorem invoke_bound : forall i base sigma M f K a h cs g k ty w s ix,
  below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  int_ty_ok w s = true -> fits_index ix ->
  let d := (sigma,Running (bound_code a ty f k) K (active f ix M)) in
  exists es tau u r,
    completed a h (saved_single f ix M) (S (S (S f))) u /\
    guarded_result (actual i) r es /\ source i (table_reply i base) d es (tau,ends k K u r).
Proof.
  intros * Low Old Ty Apart OK Fit d.
  pose proof (Low _ _ Old) as A.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Low) as T.
  eapply marked_frame. eapply (bound_frame _ _ a h cs g _ [(ix,1%Z)] 0%Z ty w s).
  - apply below_cons; [eapply below_later; [exact Low|lia]|lia].
  - lia.
  - rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Old|lia].
  - exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  - split; [split; [exact Fit|cbn [snd];unfold fits_wide;lia]|exact I].
  - constructor; constructor.
  - unfold fits_wide; lia.
  - change (f <> a). lia.
  - rewrite NativeCxxLogic.fetch_there; [exact Ty|lia].
  - exact Apart.
  - exact OK.
Qed.

Local Ltac next_command :=
  lazymatch goal with |- goes ?E ?enter ?open ?rs (Running ?cmd ?K ?s) ?z =>
    let cmd := eval hnf in cmd in change (goes E enter open rs (Running cmd K s) z)
  end.

Definition bound_error :=
  SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
         [ECall (EMember (EId "bounded" []) "error") []]))).

Definition handle_error a index key frame t ty factors kind cur tail cont ret b f m :=
  let env := selector_inputs a index key frame t ty factors (at_cell b) (at_cell f) in
  let typ := declared_type kernel_names kernel_global kernel_tables division_scope
    (NativeUnrSource.declared env) RAny
    (IEq (ECall (EMethod EThis true 89 455) [EId "single" []; EId "type" []])) in
  run_statement kind cur (("bounded",LObj typ (at_cell m)) :: env) bound_error
    (fun _ => done CNext)
    (fun c => Leave ((match c with
      | CNext => run_statement kind cur env tail cont
      | _ => done c
      end) (fun u => Leave (Leave (ret u))))).

Lemma bound_continuation : forall E a index key frame t ty factors kind cur conversion result yes no
    rest cont ret b f K M n fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f in
  let dest := select_code a index key frame t ty factors (at_cell b) (at_cell f) kind cur
    conversion result yes no (fun env => run_statement kind cur env rest cont) (fun c => Leave (Leave (ret c))) in
  exists k,
    goes E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open [] (Running c K (State M n))
      (Running (bound_code a ty f k) K (State M n)) /\
    (forall M' m,
      goes E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open []
        (Running (k (accepted VUnit)) K (State M' m)) (Running dest K (State M' (S m)))) /\
    forall M' m err, core_error err ->
      let v := VExp RUnit (RClass C_CoreError) false err in
      let failure := handle_error a index key frame t ty factors kind cur tail cont ret b f m in
      goes E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open []
        (Running (k (rejected err)) K (State M' m))
        (Running failure (Automatic m :: K) (born v (State M' m))).
Proof.
  intros * Builder tail c dest.
  eexists. split.
  - next_command. refine (goes_step _ _ _ _ (Action Access) _ _ [] _ (goes_here _ _ _ _)).
    intros. cbn [step NativeUnrMachine.perform memory]. rewrite Builder. reflexivity.
  - split.
    + intros M' m. next_command. apply goes_begin. next_command.
      eapply goes_load;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|].
      next_command. apply goes_leave. apply goes_here.
    + intros M' m err Error v failure. next_command. apply goes_begin. next_command.
      eapply goes_load;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|].
      apply goes_here.
Qed.

(* The earlier theorem projects the continuation of bound existentially.
   A later prefix of the same deterministic course recovers the exact
   continuation without imposing a functional equality on the caller. *)
Lemma compare_paths : forall i pi d es y, source i pi d es y ->
  forall fs z, source i pi d fs z -> exists rest,
   (fs = es ++ rest /\ source i pi y rest z) \/ (es = fs ++ rest /\ source i pi z rest y).
Proof.
  intros i pi d es y Course. induction Course as [d|d e m es y Head First Tail]; intros fs z Other.
  - exists fs. left. now split.
  - inversion Other as [|? e' m' gs ? Next Rest]; subst.
    + exists (e :: es). right. split; [reflexivity|]. econstructor; eassumption.
    + rewrite Head in Next. injection Next as <- <-.
      destruct (Tail _ _ Rest) as (rest & [(-> & Path)|(-> & Path)]);
        exists rest; [left|right]; now split.
Qed.

Lemma close_after : forall i pi d es y fs z, source i pi d es y -> source i pi d fs z ->
  ~lost y -> count y < count z -> exists rest, source i pi y rest z.
Proof.
  intros * One Both Live Newer.
  destruct (compare_paths _ _ _ _ _ One _ _ Both) as (rest & [[_ Path]|[_ Reverse]]); [eauto|].
  pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Reverse Live))). lia.
Qed.

Lemma no_denial : forall E trace n ds,
  requests trace = [(n,0,ds)] -> serve E n 0 ds = None -> forall e, ~caused E trace e.
Proof.
  intros * Paid Serve e (op & j & ns & Ask & Refused).
  assert (In : List.In (op,j,ns) (requests trace)).
  { unfold requests. apply in_flat_map. exists (RequestAt op j ns). split; [exact Ask|now left]. }
  rewrite Paid in In. destruct In as [Eq|[]]. injection Eq as <- <- <-. congruence.
Qed.

Lemma refused_after : forall i pi d es y fs z E e, source i pi d es y -> source i pi d fs z ->
  ~caused E es e -> caused E fs e -> exists rest, source i pi y rest z /\ caused E rest e.
Proof.
  intros * One Both Safe (op & j & ds & In & Fail).
  destruct (compare_paths _ _ _ _ _ One _ _ Both) as (rest & [[-> Path]|[-> _]]).
  - apply in_app_or in In. destruct In as [Here|There].
    + exfalso. apply Safe. exists op,j,ds. now split.
    + exists rest. split; [exact Path|]. exists op,j,ds. now split.
  - exfalso. apply Safe. exists op,j,ds. split; [apply in_or_app; now left|exact Fail].
Qed.

(* Follow the state reached by registration_to_bound through the
   successful return, error statement or allocation exception. *)
Theorem bound_run : forall i base sigma M f K a h cs g ty w s index ix key frame t factors kind cur
    conversion result yes no rest cont ret b fs rho k,
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let returned := (sigma,Running c K (State M f)) in
  let F := Automatic f :: K in
  let z := (rho,Running (bound_code a ty f k) F (active f ix M)) in
  let selected := select_code a index key frame t ty factors (at_cell b) (at_cell f) kind cur
    conversion result yes no (fun env => run_statement kind cur env rest cont) (fun u => Leave (Leave (ret u))) in
  below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> int_ty_ok w s = true ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  serve (actual i) (S (S f)) 0 (row_need T_terms) = None ->
  requests fs = [(S (S f),0,row_need T_terms)] -> source i pi returned fs z ->
  exists gap tau H d,
    completed a h (saved_single f ix M) (S (S (S f))) (State H d) /\
    ((exists e, source i pi z gap (tau,Unwound e F (State H d)) /\
         only_allocation e /\ caused (actual i) gap e) \/
     (exists err, core_error err /\
         let v := VExp RUnit (RClass C_CoreError) false err in
         let failure := handle_error a index key frame t ty factors kind cur tail cont ret b f d in
         source i pi z gap (tau,Running failure (Automatic d :: F) (born v (State H d)))) \/
     source i pi z gap (tau,Running selected F (State H (S d)))).
Proof.
  intros i base sigma M f K a h cs g ty w s index ix key frame t factors kind cur
    conversion result yes no rest cont ret b fs rho k pi tail c returned F z selected
    Low Old Ty Apart OK Index Fit Serve Paid Before.
  set (E := replying (environment i) pi).
  pose proof (NativeCxxHeapLogic.lookup_cons_ne a f (Cell 1 (enc_expression [(ix,1%Z)] 0)) M
    (Nat.lt_neq _ _ (Low _ _ Old))) as Lookup.
  rewrite Old in Lookup.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Lookup) as Builder.
  destruct (bound_continuation E a index key frame t ty factors kind cur conversion result yes no rest
    cont ret b f F (saved_single f ix M) (S (S (S f))) _ Builder) as (resume & Head & Success & Failure).
  pose proof (fill_single E f ix M index Low Index Fit) as Fill.
  cbv zeta in Fill. change (serve E (S (S f)) 0 (row_need T_terms)) with
    (serve (actual i) (S (S f)) 0 (row_need T_terms)) in Fill. rewrite Serve in Fill.
  set (run := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f).
  pose proof (goes_on _ _ _ _ _ _ _ _ (single_emplace E a index key frame t ty factors kind cur tail
    cont ret (at_cell b) K M f) (goes_on _ _ _ _ _ _ _ _ (Fill (fun _ => run) F) Head)) as First.
  destruct (leads_course i pi _ _ _ First sigma) as (prefix & picked & Begin & _).
  destruct (invoke_bound i base picked M f F a h cs g resume ty w s ix Low Old Ty Apart OK Fit)
    as (es & tau & [H d] & r & End & Result & Body).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Begin Body) as Bound.
  pose proof End as (_ & _ & _ & Time).
  change (S (S (S f)) <= d) in Time.
  assert (Live : ~lost z) by (intros [Bad|Bad]; discriminate).
  destruct r as [value|e].
  - destruct Result as [->|(err & -> & Error)].
    + destruct (leads_course i pi _ _ _ (Success H d) tau) as (last & current & Exit & _).
      pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Bound Exit) as Whole.
      destruct (close_after _ _ _ _ _ _ _ Before Whole Live ltac:(change (S (S (S f)) < S d); lia))
        as (gap & Done).
      exists gap,current,H,d. split; [exact End|right;right;exact Done].
    + destruct (leads_course i pi _ _ _ (Failure H d err Error) tau) as (last & current & Exit & _).
      pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Bound Exit) as Whole.
      destruct (close_after _ _ _ _ _ _ _ Before Whole Live ltac:(change (S (S (S f)) < S d); lia))
        as (gap & Done).
      exists gap,current,H,d. split; [exact End|right;left;exists err;now split].
  - destruct Result as [Alloc Cause].
    assert (Full : caused (actual i) (prefix ++ es) e).
    { pose proof (NativeUnrRealize.caused_within _ _ prefix es [] Cause) as All.
      now rewrite app_nil_r in All. }
    destruct (refused_after _ _ _ _ _ _ _ _ _ Before Bound (no_denial _ _ _ _ Paid Serve e) Full)
      as (gap & Done & Fault).
    exists gap,tau,H,d. split; [exact End|left;exists e;auto].
Qed.

(* The copy prefix of registration_input projects away the exact
   successful append. Recover it from registration_flow and the fact
   that a Begin command consumes a fresh clock before continuing. *)
Lemma begin_once : forall i pi sigma own saved v live K M n es N,
  let c := Begin v live in let here := (sigma,Running c K (State M n)) in
  client_at i (at_host i sigma own saved c K) here ->
  source i pi here es (sigma,Running c K (State N n)) -> M = N.
Proof.
  intros * At Path.
  destruct (declares_cell _ _ _ _ _ _ _ _ _ At) as (_ & Tick & _).
  inversion Path as [|? e z rest ? First Tail]; subst; [reflexivity|].
  unfold on in First. rewrite Tick in First. injection First as <- <-.
  pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Tail
    ltac:(intros [Bad|Bad]; discriminate)))) as Time.
  change (S n <= n) in Time. lia.
Qed.

Lemma registration_copy_heap : forall i origin pre base sigma own saved M n K a index addr frame t ty factors
    kind cur cont ret xs w s op x y cq A B method j gq tree dt pending f value qs held N trace,
  let key := at_cell addr in
  let k := fun _ : rv => after_register a index key frame t ty factors kind cur cont ret in
  let u := Syntax.Prim op w s [x;y] in
  let v := enc_of_term u in
  let live := term_live a index key frame t ty factors cont ret in
  let c := Begin v live in let here := (sigma,Running c K (State N (S f))) in
  registration_flow i origin pre base sigma own saved M n K a index key frame t ty factors k
    xs w s op x y cq A B method j gq tree dt pending ->
  fetch M (NativeCxxValue.member key F_term) = Some v -> NativeKernelTrees.term_fits u ->
  registration_result i n xs u = (f,Normal value,qs) ->
  serve (actual i) f 0 (term_cost u) = None ->
  client_at i (at_host i sigma own held c K) here ->
  source i (table_reply i base) origin trace here ->
  assign true M (variables_at a) (appended xs (variable_fields w s u)) = Some N.
Proof.
  intros * Flow Read Fit Result Granted At Path.
  unfold registration_flow in Flow. fold u in Flow. rewrite Result in Flow.
  destruct Flow as (es & P & entry & g & _ & _ & Through & Old & _ & Put & _).
  assert (Term : fetch P (NativeCxxValue.member key F_term) = Some v).
  { unfold key. rewrite (registered_key _ _ _ addr _ Put). exact Read. }
  destruct (copying_term a index key frame t ty factors kind cur cont ret op w s x y Fit)
    as (get & Load & Copy).
  assert (Start : paired (k value) K (State P f) (Acquire (term_cost u) c) K (State P f)).
  { unfold k. rewrite Load. eapply paired_load; [exact Term|reflexivity|intros; discriminate|].
    unfold v, u. rewrite Copy. apply paired_rest. }
  destruct (Start i sigma own entry Old) as (fs & host & _ & _ & Steps & First).
  destruct (paying_copy _ _ _ _ _ _ _ _ _ First) as (_ & Source & Ready).
  assert (Real : source i (table_reply i base) origin
    ((pre ++ es) ++ fs ++ [RequestAt f 0 (term_cost u)])
    (sigma,Running c K (State P (S f)))).
  { eapply course_app; [exact (proj1 Through)|]. eapply course_app; [exact (Steps _)|].
    specialize (Source base). unfold granted in Source. rewrite Granted in Source.
    econstructor; [exact Source|constructor]. }
  unfold granted in Ready. rewrite Granted in Ready.
  assert (Same : P = N).
  { destruct (compare_paths _ _ _ _ _ Real _ _ Path) as (rest & [[_ Next]|[_ Prior]]).
    - eapply begin_once; [exact Ready|exact Next].
    - symmetry. eapply begin_once; [exact At|exact Prior]. }
  now subst N.
Qed.

(* The ordinary solver representation just before the registration
   append supplies this layout, even before its new key is installed. *)
Lemma registered_layout : forall P a ds L G fuel St M v,
  builder_at P a ds L G fuel St -> assign true P (variables_at a) v = Some M ->
  (exists g h cs, lookup a M = Some (Cell g (around h cs))) /\
  fetch M (fuel_place a) = Some (enc_fuel fuel) /\ (Z.of_nat fuel < 4294967296)%Z.
Proof.
  intros P a ds L G fuel St M v
    (g & b & pc & pl & lv & rev & q & first & t & before & after & Old & Of & _) Put.
  destruct Of as (hints & vt & xt & dt & rt & _ & -> & _ & _ & _ & _ & _ & _ & _ & Small).
  set (h := Surroundings (VRef pc) lv (VRef pl) (enc_fuel fuel) v
    [(F_disjunctions,VVec (RVec (RClass C_LinearConstraint))
         (map enc_disjunction (map canonical_pair (sdisj St))))]
    [(F_variables_,map_value T_variables (map var_row vt));
     (F_values_,map_value T_values (map value_row xt));
     (F_divisions_,map_value T_divisions (map division_row dt));
     (F_ranges_,map_value T_ranges (map range_row rt))]).
  set (cs := map enc_constraint (map canonical (scons St))).
  unfold assign in Put. change (root (variables_at a)) with a in Put. rewrite Old in Put.
  change (Some (update a (Cell (S g) (around h cs)) P) = Some M) in Put.
  injection Put as <-.
  pose proof (NativeCxxHeapLogic.lookup_update_same a (Cell (S g) (around h cs)) P _ Old) as New.
  split; [exists (S g),h,cs; exact New|]. split.
  - unfold fetch. change (root (fuel_place a)) with a. rewrite New. reflexivity.
  - unfold fuel_bound in Small. lia.
Qed.

(* Registration updates a separate map in Builder. Preserve the
   constraints and every reference outside the two updated roots. *)
Lemma recorded_view : forall M N a addr t kv ix c g h cs,
  below c M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M (at_cell addr) = Some (VObj C_TypedTerm kv) ->
  recorded a addr t (VObj C_TypedTerm kv) ix M N ->
  below c N /\ (exists g' h', lookup a N = Some (Cell g' (around h' cs))) /\
  fetch N (fuel_place a) = fetch M (fuel_place a) /\
  forall p, root p <> a -> root p <> addr -> fetch N p = fetch M p.
Proof.
  intros * Low Old Key Put.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old) as Builder.
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Put Low Builder Key) as (Bound & _ & _ & Other).
  split; [exact Bound|].
  destruct Put as [->|(P & j & Move & Write)].
  - split; [exists g,h; exact Old|]. split; reflexivity.
  - assert (Apart : a <> addr).
    { intros ->. rewrite Builder in Key. discriminate. }
    pose proof (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ a Move Apart) as Same.
    rewrite Old in Same. split.
    2: { split; [apply Other; reflexivity|]. intros p A B. unfold fetch.
         rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Write A).
         now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Move B). }
    unfold assign in Write. change (root (vars a)) with a in Write. rewrite Same in Write.
    change (NativeCxxValue.path (vars a)) with [PField F_variables_] in Write.
    cbn [current vars at_cell NativeCxxValue.member version extend path_set step_get step_set
      generation contents around field_set field_get Pos.eqb] in Write.
    destruct (field_get _ _) as [old|]; [|discriminate].
    destruct (field_set _ _ _) as [tail|]; [|discriminate]. injection Write as <-.
    exists (S g), (Surroundings (saved_context h) (saved_locals h) (saved_limits h)
      (saved_fuel h) (saved_variables h) (system_tail h) tail).
    exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Same).
Qed.

(* Read the result and clock returned by registration_to_bound directly.
   The original type and factors may be references to subobjects. *)
Lemma recorded_arguments : forall i pi sigma own saved v live K M b a addr idx g h cs
    kv ix t vg res d extra N f r es tau k,
  let c := Begin v live in let L := (b,Cell 0 v) :: M in
  let start := (sigma,Running (live (at_cell b)) (Automatic b :: K) (State L (S b))) in
  client_at i (at_host i sigma own saved c K) (sigma,Running c K (State M b)) ->
  lookup a M = Some (Cell g (around h cs)) ->
  fetch M (at_cell addr) = Some (VObj C_TypedTerm kv) ->
  fetch M (at_cell idx) = Some (V_index ix) ->
  variable_result (actual i) L a addr t (VObj C_TypedTerm kv) ix vg res d extra N f r ->
  source i pi start es (tau,ends k (Automatic b :: K) (State N f) r) ->
  below f N /\ (exists g' h', lookup a N = Some (Cell g' (around h' cs))) /\
  fetch N (at_cell idx) = Some (V_index ix) /\ fetch N (fuel_place a) = fetch M (fuel_place a) /\
  forall p val, root p <> a -> root p <> addr -> fetch M p = Some val -> fetch N p = Some val.
Proof.
  intros * Client Old Key Index Result Path.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  pose proof (Low _ _ Old) as A.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old) as Builder.
  assert (Safe : forall p val, fetch M p = Some val -> fetch L p = Some val).
  { intros p val Get. unfold L. rewrite NativeCxxLogic.fetch_there; [exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Low)). }
  assert (Fresh : below (S b) L) by (apply below_cons; [eapply below_later; [exact Low|lia]|lia]).
  assert (New : lookup a L = Some (Cell g (around h cs)))
    by (unfold L; rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Old|lia]).
  destruct (recorded_view _ _ _ _ _ _ _ _ _ _ _ Fresh New (Safe _ _ Key)
    (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Result)) as (Bound & Layout & Fuel & Away).
  split.
  { eapply below_later; [exact Bound|].
    pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Path
      ltac:(destruct r; intros [Bad|Bad]; discriminate)))) as Time.
    destruct r; exact Time. }
  split; [exact Layout|]. split.
  - rewrite Away; [exact (Safe _ _ Index)| |].
    + change (idx <> a). intros ->. rewrite Builder in Index. discriminate.
    + change (idx <> addr). intros ->. rewrite Key in Index. discriminate.
  - split.
    + rewrite Fuel. unfold L. apply NativeCxxLogic.fetch_there. exact (Nat.lt_neq _ _ A).
    + intros p val Other Diff Read. rewrite Away by assumption. exact (Safe _ _ Read).
Qed.

(* The selected term, its registration and the physical division table
   survive bound. The only possible change inside Builder was to the
   constraints. No exclusion of interfering traces is required here. *)
Theorem bound_to_selection : forall i origin pre base sigma M f K a h cs g ty w s index ix key frame t
    factors factor fuel kind cur conversion result yes no rest cont ret b fs rho k
    op x y cq A B method j gq tree dt pending,
  let pi := table_reply i base in
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let area := Site (divisions_field a) cq A B method j in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let returned := (sigma,Running c K (State M f)) in
  let F := Automatic f :: K in
  let z := (rho,Running (bound_code a ty f k) F (active f ix M)) in
  let selected := select_code a index key frame t ty factors (at_cell b) (at_cell f) kind cur
    conversion result yes no (fun env => run_statement kind cur env rest cont) (fun u => Leave (Leave (ret u))) in
  below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> int_ty_ok w s = true ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a ->
  fetch M (fuel_place a) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  serve (actual i) (S (S f)) 0 (row_need T_terms) = None ->
  requests fs = [(S (S f),0,row_need T_terms)] -> source i pi returned fs z ->
  through_call i origin pi pre z -> retained a tree pending b v (saved_single f ix M) ->
  bound_input i origin pre base z b a op w s x y cq A B method j gq tree dt pending ->
  exists gap tau H d,
    let selecting := (tau,Running selected F (State H (S d))) in
    completed a h (saved_single f ix M) (S (S (S f))) (State H d) /\
    below d H /\ retained a tree pending b v H /\
    ((exists e, through_call i origin pi (pre ++ gap) (tau,Unwound e F (State H d)) /\
        only_allocation e /\ caused (actual i) gap e) \/
     (exists err, core_error err /\
        let errval := VExp RUnit (RClass C_CoreError) false err in
        let failure := handle_error a index key frame t ty factors kind cur tail cont ret b f d in
        retained a tree pending b v (memory (born errval (State H d))) /\
        through_call i origin pi (pre ++ gap)
          (tau,Running failure (Automatic d :: F) (born errval (State H d)))) \/
     through_call i origin pi (pre ++ gap) selecting /\
     (forall old gen own saved, linked area old gq tree dt gen ->
        client_at i (at_host i tau own saved selected F) selecting ->
        exists gen', linked area saved gq tree dt gen') /\
     exists cl k' es tau',
       let p := prim_at (at_cell b) (generation cl) in
       let N := (S d,Cell 0 (VPtr (Some p))) :: H in
       let n := selector_clock (S d) op in
       let L := Automatic (S d) :: F in
       let call := division_entry a p k' in
       let entry := (tau',Running call L (State N n)) in
       let trace := pre ++ (gap ++ es) in
       lookup b H = Some cl /\ fetch N p = Some (NativeKernelLinear.enc_prim op w s [x;y]) /\
       requests es = [] /\ source i pi selecting es entry /\ through_call i origin pi trace entry /\
       forall own saved, client_at i (at_host i tau' own saved call L) entry ->
       exists gen, division_use i origin trace base tau' own saved N n L a p k' fuel w s x y
         cq A B method j gq tree dt gen pending).
Proof.
  intros i origin pre base sigma M f K a h cs g ty w s index ix key frame t
    factors factor fuel kind cur conversion result yes no rest cont ret b fs rho k
    op x y cq A B method j gq tree dt pending pi v area tail c returned F z selected
    Low Old Ty Apart OK Index Fits Factors Away Fuel Small Serve Paid Before Reached Keep Input.
  destruct (bound_run i base sigma M f K a h cs g ty w s index ix key frame t factors kind cur
    conversion result yes no rest cont ret b fs rho k Low Old Ty Apart OK Index Fits Serve Paid Before)
      as (gap & tau & H & d & End & Paths).
  pose proof (Low _ _ Old) as Builder.
  assert (Prev : lookup a (saved_single f ix M) = Some (Cell g (around h cs)))
    by (rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Old|lia]).
  assert (Diff : b <> a).
  { intros ->. pose proof (proj1 (proj2 Keep)) as Term.
    rewrite (NativeCxxHeapLogic.fetch_cell _ _ _ _ Prev) in Term. discriminate. }
  assert (Bound : below d H).
  { destruct End as (new & rows & Eq & Time). cbn [memory next] in Eq, Time. subst H.
    apply NativeCxxHeapLogic.below_update. apply below_cons; [eapply below_later; [exact Low|lia]|lia]. }
  pose proof (completed_view _ _ _ _ _ _ _ Prev End) as View.
  pose proof (viewed_retained _ _ _ _ _ _ _ View Diff Keep) as Good.
  exists gap,tau,H,d. split; [exact End|]. split; [exact Bound|]. split; [exact Good|].
  destruct Paths as [(e & Path & Alloc & Cause)|[(err & Error & Path)|Path]].
  - left. exists e. split; [|now split].
    apply keep_course; [eapply course_app; [exact (proj1 Reached)|exact Path]|intros [Bad|Bad]; discriminate].
  - right. left. exists err. split; [exact Error|]. split.
    + exact (retained_fresh _ _ _ _ _ _ _ _ Bound Good).
    + apply keep_course; [eapply course_app; [exact (proj1 Reached)|exact Path]|intros [Bad|Bad]; discriminate].
  - right. right. split.
    { apply keep_course; [eapply course_app; [exact (proj1 Reached)|exact Path]|intros [Bad|Bad]; discriminate]. }
    split.
    { intros old gen own saved Link At. eapply retained_link; [reflexivity|exact Link|exact Good|exact At]. }
    destruct View as (Others & _ & _ & Current & fields & New).
    cbn [memory] in Others, Current, New.
    assert (Factors' : fetch H factors = Some (VVec (RClass C_Term) [factor])).
    { rewrite Others by exact Away. rewrite NativeCxxLogic.fetch_there; [exact Factors|].
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Factors Low)). }
    assert (Ty' : fetch H ty = Some (type_value w s)).
    { rewrite Others by exact Apart. rewrite NativeCxxLogic.fetch_there; [exact Ty|].
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Low)). }
    rewrite NativeCxxLogic.fetch_there in Current by exact (Nat.lt_neq _ _ Builder).
    rewrite Fuel in Current.
    destruct Good as (Reg & Term & Map).
    destruct (Input gap tau H (S d) F index key frame t ty factors (at_cell f) kind cur
      conversion result yes no (fun env => run_statement kind cur env rest cont)
      (fun u => Leave (Leave (ret u))) fields factor fuel Path Factors' Ty' New Current Small)
      as [[[Lost _] _]|(cl & k' & es & tau' & Look & Prim & Cost & Next & Through & Out)].
    + contradiction.
    + exists cl,k',es,tau'. split; [exact Look|]. split; [exact Prim|]. split; [exact Cost|].
      split; [exact Next|]. split; [exact Through|].
      intros own saved At. destruct (Out own saved At) as [[Damaged _]|[[Changed _]|Use]];
        [contradiction|contradiction|exact Use].
Qed.
