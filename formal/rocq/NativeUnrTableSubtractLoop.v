From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTableLoan.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation term_need := ([Row (i_key T_terms) (i_value T_terms)]).

Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).

Definition loop_text := Eval vm_compute in
  match kernel_function 462 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq (SForRange _ _ _ a) _))) => a
    | _ => SSkip end
  | None => SSkip end.
Definition loop_suffix := Eval vm_compute in
  match loop_text with SBlock (SSeq _ after) => after | _ => SSkip end.

Definition result_terms a := NativeCxxValue.member (at_cell a) F_terms.
Definition variable_field row := NativeCxxValue.member row F_first.
Definition coefficient_field row := NativeCxxValue.member row F_second.
Definition result_env a env := (("result",LObj (RClass C_Expression) (at_cell a)) :: env).
Definition row_env a env donor :=
  [("coefficient",LRef RAny (coefficient_field donor));("variable",LRef RAny (variable_field donor))] ++
    result_env a env.
Definition term_iteration a env donor kind cur :=
  NativeUnrSource.declare_names kernel_layout division_scope (TyRef (TyConst TyAuto))
    ["variable";"coefficient"] (RLoc donor) (result_env a env)
    (fun scope => run_statement kind cur scope loop_text (fun _ => done CNext)).
Definition after_subscript a env donor kind cur ret r :=
  then_ (NativeUnrSource.declare kernel_names kernel_layout kernel_marks division_scope
    (TyRef (TyName "Wide" [])) "entry" r (row_env a env donor)
    (fun scope => run_statement kind cur scope loop_suffix (fun _ => done CNext))) (done CNext) ret.

Lemma iteration_site : exists f rest,
  kernel_function 462 = Some f /\ scope_of f = division_scope /\
  fn_body f = Some (SBlock (SSeq (SDecl (TyName "Expression" []) "result" (IEq (EId "lhs" [])))
    (SSeq (SForRange (TyRef (TyConst TyAuto)) ["variable";"coefficient"]
      (EMember (EId "rhs" []) "terms") loop_text) rest))).
Proof.
  let decl := eval vm_compute in (kernel_function 462) in
  let code := match decl with Some ?f => f end in
  exists code. eexists. split; [vm_compute; reflexivity|]. split; reflexivity.
Qed.

Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry.
Lemma to_subscript : forall E M n a env donor kind cur ret K ix y,
  fetch M donor = Some (VPair (V_index ix) (V_wide y)) ->
  passage E [] (Running (term_iteration a env donor kind cur ret) K (State M n))
    (Running (Invoke 138 [RLoc (result_terms a); RLoc (variable_field donor)]
      (after_subscript a env donor kind cur ret)) K (State M n)).
Proof.
  intros * Pair. expose_source. eapply pass_load; [exact Pair|reflexivity|reflexivity|].
  expose_source. rewrite (proj1 (proj2 range_marks)). expose_source.
  lazymatch goal with |- context [NativeUnrSource.forms ?rs] => change (NativeUnrSource.forms rs) with [false] end.
  rewrite (proj1 subtract_entries). apply resting.
Qed.

Local Abbreviation converted x y := (NativeCxxInteger.convert (KI 128) (x-y)).
Local Abbreviation fits x y := (NativeCxxInteger.in_kind (KI 128) (x-y)).
Definition overflow_text := "an arithmetic coefficient overflows the core's integers".
Definition next_term a donor (ret : control -> command) (ok : bool) z failure :=
  if ok then
    if Z.eqb z 0 then Invoke 139 [RLoc (result_terms a); RLoc (variable_field donor)] (fun _ => ret CNext)
    else ret CNext
  else Acquire [Text (String.length overflow_text)] failure.

Definition coefficient_failure kind ret :=
  Invoke 426 [RVal (VStr overflow_text)] (fun r =>
    NativeUnrSource.finish kernel_layout kind r ret).

Local Opaque NativeCxxInteger.convert.
Lemma subtraction_steps : forall {D : Type} (ask : nat -> nat -> list need -> list D)
    (write : bool -> place -> NativeCxxValue.value -> list D) E M n a env donor kind cur ret K j g x y N,
  let p := referenced_term (result_terms a) g j in
  fetch M p = Some (V_wide x) -> fetch M (coefficient_field donor) = Some (V_wide y) ->
  fits_wide y ->
  let writes := write false p (V_wide (converted x y)) in
  (forall k F, @following ClientOnly D ask write E writes
    (Running (Invoke 427 [RLoc p;RVal (V_wide y)] k) F (State M (S n)))
    (ends k F (State N (S (S (S n)))) (Normal (RVal (VBool (fits x y)))))) ->
  fetch N p = Some (V_wide (converted x y)) ->
  exists failure, (forall t, kind = ByValue t -> failure = coefficient_failure kind ret) /\
  @following ClientOnly D ask write E writes (Running (after_subscript a env donor kind cur ret (RLoc p)) K (State M n))
    (Running (next_term a donor ret (fits x y) (converted x y) failure) K (State N (S (S (S n))))).
Proof.
  intros * Dest Coeff Fit writes Sub Last.
  eexists. split.
  2: { expose_source. eapply (seen_pass_peek ask write); [exact Dest|reflexivity|].
  expose_source. apply (seen_pass_order ask write). intro digit. cbv beta. binary_arguments.
  expose_source. eapply (seen_pass_load ask write); [exact Coeff|reflexivity|reflexivity|].
  expose_source.
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Fit)).
  lazymatch goal with |- following _ _ _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 427%positive end.
  rewrite <- (app_nil_r writes). eapply (seen_passage_join ask write _ _ _ _ [] _ (Sub _ _)).
  cbn [ends]. destruct (fits x y) eqn:Safe.
  2: { expose_source. apply (seen_resting ask write). }
  expose_source. eapply (seen_pass_load ask write); [exact Last|reflexivity|reflexivity|].
  expose_source.
  change (Z.max 128 32) with 128%Z.
  assert (Zero : NativeCxxInteger.convert (KI 128) 0 = 0%Z)
    by (apply NativeCxxInteger.convert_in_kind; reflexivity).
  rewrite Zero, !(NativeCxxInteger.convert_in_kind _ _ Safe).
  cbn [next_term]. destruct (Z.eqb (x-y) 0) eqn:Decision.
  2: { expose_source. apply (seen_resting ask write). }
  expose_source. rewrite (proj1 (proj2 range_marks)). expose_source.
  lazymatch goal with |- context [NativeUnrSource.forms ?rs] => change (NativeUnrSource.forms rs) with [false] end.
  rewrite (proj2 subtract_entries). apply (seen_resting ask write). }
  intros t Eq. subst kind. reflexivity.
Qed.

Lemma after_reference : forall E M n a env donor kind cur ret K j g x y N,
  let p := referenced_term (result_terms a) g j in
  fetch M p = Some (V_wide x) -> fetch M (coefficient_field donor) = Some (V_wide y) ->
  fits_wide y ->
  table_path E 427 [RLoc p;RVal (V_wide y)] (State M (S n)) [] (State N (S (S (S n))))
    (Normal (RVal (VBool (fits x y)))) ->
  fetch N p = Some (V_wide (converted x y)) ->
  exists failure, (forall t, kind = ByValue t -> failure = coefficient_failure kind ret) /\
  passage E [] (Running (after_subscript a env donor kind cur ret (RLoc p)) K (State M n))
    (Running (next_term a donor ret (fits x y) (converted x y) failure) K (State N (S (S (S n))))).
Proof. exact (subtraction_steps (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).

(* Before a loop turn the donor is a row of rhs. Its root predates
   the local copy of lhs, even if lhs and rhs refer to one object. *)
Lemma donor_before : forall M a p c rs g j ix y,
  NativeCxxLogic.below a M -> map_at T_terms rs g (State M c) p ->
  nth_error rs j = Some (V_index ix,V_wide y) ->
  let donor := row_at (stamped g p) j in
  root donor <> a /\ fetch M donor = Some (VPair (V_index ix) (V_wide y)).
Proof.
  intros * Low Map Row donor. pose proof (map_row _ _ _ _ _ _ _ _ Map Row) as Read.
  split; [exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Low))|exact Read].
Qed.

Lemma retained_donor : forall own h saved M N a g g' t' donor ix y,
  term_saved own h saved M N (result_terms a) g g' t' -> root donor <> a ->
  fetch M donor = Some (VPair (V_index ix) (V_wide y)) ->
  fetch N donor = Some (VPair (V_index ix) (V_wide y)).
Proof.
  intros * Store Other Read. unfold term_saved, row_saved in Store. destruct (Nat.eqb g' g).
  - now rewrite (proj2 Store).
  - unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ (proj2 Store) Other).
    exact Read.
Qed.


Definition erased_iteration i u A sigma own h k K M c cq gq t keys g a donor ix y j b full origin pre :=
  let p := result_terms a in let q := variable_field donor in
  let cmd := Invoke 139 [RLoc p;RLoc q] (fun _ => k CNext) in
  let site H := Site p cq A (blocks H) (operation H) (asked H) in
  exists final es fs saved N t' keys',
    let ready := at_host i sigma own (at_clock saved c) (k CNext) K in
    let target := (sigma,Running (k CNext) K (State N c)) in
    walk segment event segment_step (AtSite (site full) (at_host i sigma own h cmd K)) fs
      (AtClient (site final) ready) /\
    Forall defined fs /\ requests es = [] /\ requests fs = [] /\
    through_call i origin (table_reply i u) (pre ++ es) target /\ client_at i ready target /\
    natural_table T_terms final cq gq t' keys' /\ map_at T_terms (rows t') (S g) (State N c) p /\
    term_saved own h saved M N p g (S g) t' /\
    term_change (actual i) c p g t keys ix true c t' keys' (S g)
      (Normal (HVal (VBool true))) (Normal (RVal (VSize 1))) [] /\
    rows t' = remove_at j (rows t) /\ ~ In b (cells t') /\
    fetch N donor = Some (VPair (V_index ix) (V_wide y)) /\
    fetch N (referenced_term p g j) = None /\
    forall w, assign false N (referenced_term p g j) w = None.

Lemma erase_loop : forall i u A sigma own h k K M c cq gq t keys g a donor ix y j b full origin pre rs,
  let p := result_terms a in let q := variable_field donor in
  let cmd := Invoke 139 [RLoc p;RLoc q] (fun _ => k CNext) in
  let start := (sigma,Running cmd K (State M c)) in
  natural_table T_terms full cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  rows t = enc_terms rs -> stands keys ix j true -> nth_error (cells t) j = Some b ->
  root donor <> a -> fetch M donor = Some (VPair (V_index ix) (V_wide y)) -> fits_index ix ->
  through_call i origin (table_reply i u) pre start ->
  client_at i (at_host i sigma own h cmd K) start ->
  erased_iteration i u A sigma own h k K M c cq gq t keys g a donor ix y j b full origin pre.
Proof.
  intros i u A sigma own h k K M c cq gq t keys g a donor ix y j b [C D [B m] op part]
    origin pre rs p q cmd start Table Map Rows Rank Here Other Pair Fit Before At.
  assert (Own : own_object p) by (split; [reflexivity|constructor; [eexists; reflexivity|constructor]]).
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index ix) Pair eq_refl) as Key.
  pose proof (natural_blocks _ _ (HStore (State [] c) (State M c) (State B m) op part) _ _ _ _
    eq_refl Table) as Ready.
  destruct (term_segment i u A sigma own h (fun _ => k CNext) K M c B m op part cq gq t keys g p q ix true
    Ready Map Own Key Fit (fun _ => terms_inert (actual i) t rs Rows) At)
    as (full & physical & es & fs & saved & N & f & r & t' & keys' & g' &
        Seg & Safe & Same & Alike & Autos & Later & Op & Part & Clock & Time & Cost & Through & Back &
        Tbl & Last & Store & Change).
  assert (Unique : NoDup (cells t)).
  { destruct Table as (_ & _ & (_ & _ & Unique & _) & _). now inversion Unique. }
  destruct (erased_reference _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Rank Here Unique Last)
    as (TimeEq & Fresh & Outcome & Removed & Dead & Old & Blocked).
  clear Clock. subst f g' r.
  assert (Ended : physical = Normal (HVal (VBool true)) /\ requests fs = []).
  { inversion Change; split; reflexivity. }
  destruct Ended as [-> Free]. rewrite Free in Change, Same.
  exists full,es,fs,saved,N,t',keys'.
  split; [exact Seg|]. split; [exact Safe|]. split; [exact Same|]. split; [exact Free|].
  split.
  { apply keep_course; [eapply course_app; [exact (proj1 Before)|exact (proj1 Through)]
    |intros [Bad|Bad]; discriminate]. }
  split; [exact Back|]. split; [exact Tbl|]. split; [exact Last|]. split; [exact Store|].
  split; [exact Change|]. split; [exact Removed|]. split; [exact Dead|]. split; [|exact (conj Old Blocked)].
  exact (retained_donor _ _ _ _ _ _ _ _ _ _ _ _ Store Other Pair).
Qed.

(* The post-subscript client reaches an overflow report, the next
   iteration, or the actual erase invocation with the same donor. *)
Definition completed_adjust i u A sigma own h K a env donor kind cur ret v f t' keys' g'
    physical entry_value full cq gq M y origin pre :=
  let p := result_terms a in let cont := after_subscript a env donor kind cur ret in
  exists j b x rs' saved N failure es events after,
    let z := converted x y in let adjusted := remapped b (V_wide z) t' in
    let cmd := next_term a donor ret (fits x y) z failure in
    let target := (sigma,Running cmd K (State N (S (S (S f))))) in
    entry_value = RLoc (referenced_term p g' j) /\ physical = Normal (HLoc (mapped_spot b)) /\
    nth_error (rows t') j = Some (V_index v,V_wide x) /\
    requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h (cont entry_value) K) events (at_host i sigma own after cmd K) /\
    walk (bool * segment)%type event loan_step
      (true,AtClient (loan_site p cq A full) (at_host i sigma own h (cont entry_value) K))
      events (false,AtClient (loan_site p cq A saved) (at_host i sigma own after cmd K)) /\
    through_call i origin (table_reply i u) (pre ++ es) target /\
    client_at i (at_host i sigma own after cmd K) target /\
    spot_assign false full (mapped_spot b) (V_wide z) = Some saved /\
    natural_table T_terms saved cq gq adjusted keys' /\
    map_at T_terms (rows adjusted) g' (State N (S (S (S f)))) p /\
    (forall t, kind = ByValue t -> failure = coefficient_failure kind ret) /\
    assign false M (referenced_term p g' j) (V_wide z) = Some N /\
    rows t' = enc_terms rs' /\
    rows adjusted = enc_terms (NativeCxxMaps.replace_at j (v,z) rs') /\
    nth_error (cells adjusted) j = Some b /\ stands keys' v j true /\
    fetch N donor = Some (VPair (V_index v) (V_wide y)) /\
    spot_fetch saved (mapped_spot b) = Some (V_wide z) /\
    fetch N (referenced_term p g' j) = Some (V_wide z) /\
    (fits x y = true -> Z.eqb z 0 = true ->
     erased_iteration i u A sigma own after ret K N (S (S (S f))) cq gq adjusted keys' g'
       a donor v y j b saved origin (pre ++ es)).

Theorem loop_adjust : forall i u A sigma own h K c a env donor kind cur ret g t keys v f t' keys' g'
    physical entry_value reqs rs full cq gq M y origin pre,
  let p := result_terms a in let cont := after_subscript a env donor kind cur ret in
  let start := (sigma,Running (cont entry_value) K (State M f)) in
  term_change (actual i) c p g t keys v false f t' keys' g' physical (Normal entry_value) reqs ->
  indexed t keys -> rows t = enc_terms rs ->
  natural_table T_terms full cq gq t' keys' -> map_at T_terms (rows t') g' (State M f) p ->
  root donor <> a -> fetch M donor = Some (VPair (V_index v) (V_wide y)) -> fits_wide y ->
  fits_index v -> through_call i origin (table_reply i u) pre start ->
  client_at i (at_host i sigma own h (cont entry_value) K) start ->
  completed_adjust i u A sigma own h K a env donor kind cur ret v f t' keys' g'
    physical entry_value full cq gq M y origin pre.
Proof.
  intros i u A sigma own h K c a env donor kind cur ret g t keys v f t' keys' g'
    physical entry_value reqs rs full cq gq M y origin pre p cont start Change Index Rows Table Map Other Pair Fit FitIx Before At.
  assert (Own : own_object p) by (split; [reflexivity|constructor; [eexists; reflexivity|constructor]]).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (held_subtraction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Index Rows Table Map Own Low)
    as (j & b & x & rs' & Entry & Eq & Slot & Rank & Enc & Row & Phys & Read & Sub).
  destruct (Sub (RVal (V_wide y)) y eq_refl Fit) as
    (saved & N & _ & Put & Write & Tbl & Updated & Written & Here & Live & ReadBack).
  destruct (term_container _ _ _ _ _ Map Own) as (obj & Root & Plain).
  pose proof (arithmetic_write true (actual i) M (S f) (referenced_term p g' j) obj x
    (RVal (V_wide y)) y N (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _))
    Root Plain Read eq_refl Fit Write) as Ordered.
  pose proof (map_clock _ _ _ _ _ (S (S (S f))) Updated) as NewMap.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide y) Pair eq_refl) as Coeff.
  destruct (subtraction_steps ask_event write_event (actual i) M f a env donor kind cur ret K j g' x y N Read Coeff Fit Ordered ReadBack)
    as (failure & Report & Pass).
  set (cmd := next_term a donor ret (fits x y) (converted x y) failure).
  unfold p in Entry. rewrite <- Entry in Pass.
  destruct (Pass u) as (es & Tail & Paid).
  destruct (Pass (turn (actual i))) as (events & Run & Bill).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Run
    by (generalize (actual i);intros [];reflexivity).
  destruct (NativeUnrTablePathSingleton.trace_client i sigma own h _ _ _ Run I At)
    as (after & Walk & _ & Back).
  assert (Through : through_call i origin (table_reply i u) (pre ++ es)
       (sigma,Running cmd K (State N (S (S (S f)))))).
  { apply keep_course;[eapply course_app;[exact (proj1 Before)|exact (trace_course _ _ _ _ _ Tail sigma)]
    |intros [Bad|Bad];discriminate]. }
  assert (WriteBack : write_through (loan_site p cq A full) (referenced_term p g' j)
        (V_wide (converted x y)) = Some (loan_site p cq A saved)).
  { exact (write_through_exact _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 Table))) Slot Put). }
  pose proof (loan_store _ _ _ _ _ _ _ Walk Bill WriteBack) as Loan.
  exists j,b,x,rs',saved,N,failure,es,events,after.
  split; [exact Entry|]. split; [exact Eq|]. split; [exact Row|].
  split; [rewrite <- (effect_requests es);unfold effects;now rewrite Paid|].
  split; [rewrite <- (effect_requests events);unfold effects;now rewrite Bill|].
  split; [exact Walk|]. split;[exact Loan|]. split; [exact Through|]. split; [exact Back|].
  split; [exact Put|]. split; [exact Tbl|]. split; [exact NewMap|].
  split; [exact Report|]. split; [exact Write|]. split; [exact Enc|]. split; [exact Written|].
  split; [exact Here|]. split; [exact Rank|].
  assert (Kept : fetch N donor = Some (VPair (V_index v) (V_wide y))).
  { unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Write Other).
    exact Pair. }
  split; [exact Kept|]. split; [exact Live|]. split; [exact ReadBack|].
  intros Ok Zero.
  unfold cmd, next_term in Through, Back. rewrite Ok, Zero in Through, Back.
  exact (erase_loop _ _ A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tbl NewMap Written
    Rank Here Other Kept FitIx Through Back).
Qed.

(* One complete term update of #462. The client starts at the
   structured binding selected by the range. On allocation refusal
   the source is already unwinding. Otherwise the source reaches the
   following iteration or the request for the overflow diagnostic. *)
Theorem subtract_turn : forall i u A sigma own h K M c B m op part cq gq t keys g rs
    a env donor kind cur ret v y,
  let stored := HStore (State [] c) (State M c) (State B m) op part in
  let p := result_terms a in let q := variable_field donor in
  let body := term_iteration a env donor kind cur ret in
  let cont := after_subscript a env donor kind cur ret in
  let call := Invoke 138 [RLoc p;RLoc q] cont in
  let origin := (sigma,Running body K (State M c)) in
  natural_table T_terms stored cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  rows t = enc_terms rs -> root donor <> a -> fetch M donor = Some (VPair (V_index v) (V_wide y)) ->
  fits_index v -> fits_wide y -> client_at i (at_host i sigma own h body K) origin ->
  exists front first prefix full physical es fs saved N f r t' keys' g',
    let before := Site p cq A (State B m) op part in
    let after := Site p cq A (blocks full) (operation full) (asked full) in
    let ready := response_point (actual i) sigma own (at_clock saved f) cont K r 0 in
    let target := (sigma,ends cont K (State N f) r) in
    host_walk (at_host i sigma own h body K) first (at_host i sigma own front call K) /\
    requests first = [] /\ requests prefix = [] /\
    walk segment event segment_step (AtSite before (at_host i sigma own front call K)) fs (AtClient after ready) /\
    Forall defined fs /\ requests es = requests fs /\
    NativeUnrTableStack.charged (actual i) r (requests fs) /\
    through_call i origin (table_reply i u) (prefix ++ es) target /\ client_at i ready target /\
    natural_table T_terms full cq gq t' keys' /\ map_at T_terms (rows t') g' (State N f) p /\
    term_saved own front saved M N p g g' t' /\
    term_change (actual i) c p g t keys v false f t' keys' g' physical r (requests fs) /\
    match r with
    | Thrown e => serve (actual i) c 0 term_need = Some e /\ N = M
    | Normal a' => completed_adjust i u A sigma own (at_clock saved f) K a env donor kind cur ret v f
        t' keys' g' physical a' full cq gq N y origin (prefix ++ es)
    end.
Proof.
  intros i u A sigma own h K M c B m op part cq gq t keys g rs a env donor kind cur ret v y
    stored p q body cont call origin Table Map Rows Other Pair Fit FitY At.
  assert (Before : through_call i origin (table_reply i u) [] origin).
  { apply keep_course; [constructor|intros [Bad|Bad]; discriminate]. }
  destruct (client_progress i origin [] u sigma own h body K M c (fun _ => call) K (State M c)
      (Normal (RVal VUnit)) [] Before At
      (to_subscript (actual i) M c a env donor kind cur ret K v y Pair))
    as (prefix & first & front & Free & FFree & Open & Pre & Next).
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index v) Pair eq_refl) as Key.
  assert (Own : own_object p) by (split; [reflexivity|constructor; [eexists; reflexivity|constructor]]).
  destruct (term_segment i u A sigma own front cont K M c B m op part cq gq t keys g p q v false
    Table Map Own Key Fit ltac:(discriminate) Next)
    as (full & physical & es & fs & saved & N & f & r & t' & keys' & g' &
        Seg & Safe & Same & Alike & Autos & Later & Op & Part & Clock & Time & Cost & Through & Back &
        Tbl & Last & Store & Change).
  assert (Joined : through_call i origin (table_reply i u) (prefix ++ es) (sigma,ends cont K (State N f) r)).
  { apply keep_course; [eapply course_app; [exact (proj1 Pre)|exact (proj1 Through)]
    |intros [Bad|Bad]; destruct r; discriminate]. }
  exists front,first,prefix,full,physical,es,fs,saved,N,f,r,t',keys',g'.
  split; [exact Open|]. split; [exact FFree|]. split; [exact Free|].
  split; [exact Seg|]. split; [exact Safe|]. split; [exact Same|]. split; [exact Cost|].
  split; [exact Joined|]. split; [exact Back|]. split; [exact Tbl|]. split; [exact Last|].
  split; [exact Store|]. split; [exact Change|].
  destruct r as [value|e].
  - assert (Index : indexed t keys) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Table))))).
    pose proof (retained_donor _ _ _ _ _ _ _ _ _ _ _ _ Store Other Pair) as Kept.
    exact (loop_adjust i u A sigma own (at_clock saved f) K c a env donor kind cur ret g t keys v f
      t' keys' g' physical value _ rs full cq gq N y origin (prefix ++ es)
      Change Index Rows Tbl Last Other Kept FitY Fit Joined Back).
  - assert (Refused : serve (actual i) c 0 term_need = Some e /\ g' = g)
      by (inversion Change; split; [assumption|reflexivity]).
    destruct Refused as [Denied ->]. split; [exact Denied|].
    unfold term_saved, row_saved in Store. rewrite Nat.eqb_refl in Store. exact (proj2 Store).
Qed.
