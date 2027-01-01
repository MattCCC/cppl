From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Definition translation_tail := Eval vm_compute in match kernel_function 465 with
  | Some f => match fn_body f with
    | Some (STry (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq _ (SSeq _ body)))))) _) => body
    | _ => SSkip end
  | _ => SSkip end.

From CppL Require NativeKernelLinearSystemMain.
Local Abbreviation scope := NativeUnrTableBuilder.builder_scope.
Local Abbreviation body kind env :=
  (NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks scope kind None env).

Definition fact_block := Eval vm_compute in match translation_tail with
  | SSeq (SForRange _ _ _ a) _ => a | _ => SSkip end.
Definition goal_block := Eval vm_compute in match translation_tail with
  | SSeq _ a => a | _ => SSkip end.
Definition after_builder kind env := body kind env translation_tail (fun _ => done CNext).
Definition in_builder pc pl ps goal facts a :=
  ("builder",LObj (RClass C_Builder) (at_cell a)) :: builder_env pc pl ps goal facts.
Definition add_fact kind env p :=
  NativeUnrSource.declare kernel_names kernel_layout NativeUnrRun.kernel_marks scope
    (TyRef (TyConst (TyName "Proposition" []))) "fact" (RLoc p) env
    (fun env' => body kind env' fact_block (fun _ => done CNext)).
Definition visit_facts kind env places :=
  then_ (for_each places (add_fact kind env)) (body kind env goal_block (fun _ => done CNext)).

Lemma fact_locations : forall E K M n sp before vs after v t (use : list place -> command),
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before vs after ->
  exists places,
    List.length places = List.length vs /\
    (forall i p x, nth_error places i = Some p -> nth_error vs i = Some x ->
      (exists g j, p = extend g sp (PIdx j)) /\ fetch M p = Some x) /\
    passage E [] (Running (NativeUnrLibrary.span_places sp (List.length before) (List.length vs) use) K (State M n))
      (Running (use places) K (State M n)).
Proof.
  intros * Origin Window.
  destruct Window as [->|(_ & -> & -> & ->)].
  2: { exists []. split;[reflexivity|]. split;[intros [|] p x Bad;discriminate|].
       apply resting. }
  destruct Origin as [Back|[_ Bad]];[|discriminate Bad]. unfold fetch in Back.
  destruct (lookup (root sp) M) as [c|] eqn:Base;[|discriminate Back].
  destruct (current sp c) eqn:Valid;[|discriminate Back].
  set (addr := fun i => Place (root sp) (version (extend (generation c) sp (PIdx 0)))
    (NativeCxxValue.path sp ++ [PIdx i])).
  exists (map addr (seq (List.length before) (List.length vs))). split;[now rewrite length_map,length_seq|].
  split.
  - intros i p x N Get. rewrite nth_error_map, nth_error_seq in N.
    destruct (Nat.ltb_spec i (List.length vs));[|discriminate N]. injection N as <-.
    split;[exists (generation c),(List.length before + i);reflexivity|].
    exact (NativeKernelLinearSystemMain.fetch_window _ _ _ _ _ _ _ _ _ _
      Base Valid Back Get eq_refl).
  - unfold NativeUnrLibrary.span_places.
    destruct (NativeCxxValue.path sp) as [|st tail] eqn:Parts.
    + eapply pass_part;[exact Base|exact Valid|apply resting].
    + destruct st;try (eapply pass_part;[exact Base|exact Valid|apply resting]).
      destruct (contents c); discriminate Back.
Qed.

Lemma fact_addresses : forall E K M n sp before vs after v t (use : list place -> command),
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before vs after ->
  exists places,
    List.length places = List.length vs /\
    (forall i p x, nth_error places i = Some p -> nth_error vs i = Some x ->
      root p = root sp /\ fetch M p = Some x) /\
    passage E [] (Running (NativeUnrLibrary.span_places sp (List.length before) (List.length vs) use) K (State M n))
      (Running (use places) K (State M n)).
Proof.
  intros * Origin Window.
  destruct (fact_locations E K M n sp before vs after v t use Origin Window)
    as (places & Len & Access & Steps).
  exists places. split;[exact Len|]. split;[|exact Steps].
  intros i p x Nth Row. destruct (Access i p x Nth Row) as [(gen & j & ->) Read].
  now split.
Qed.

Lemma enter_facts : forall E pc pl ps goal facts a kind ret K M n sp before vs after v t,
  let run := builder_live pc pl ps goal facts (after_builder kind) ret (at_cell a) in
  let env := in_builder pc pl ps goal facts a in
  fetch M facts = Some (VSpan sp (List.length before) (List.length vs)) ->
  NativeKernelLinearSystemMain.fact_origin M sp v -> NativeKernelLinearSystemMain.fact_window True sp v t before vs after ->
  exists places,
    List.length places = List.length vs /\
    (forall i p x, nth_error places i = Some p -> nth_error vs i = Some x ->
      root p = root sp /\ fetch M p = Some x) /\
    passage E [] (Running run K (State M n))
      (Running (visit_facts kind env places (fun u => Leave (ret u))) K (State M n)).
Proof.
  intros * Span Origin Window.
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks scope (EId "facts" []) = false)
    by (vm_compute;reflexivity).
  pose proof Span as Read. unfold fetch in Read.
  destruct (lookup (root facts) M) as [cl|] eqn:Here; [|discriminate Read].
  destruct (current facts cl) eqn:Live; [|discriminate Read].
  assert (Open : forall dest, passage E [] (Running (NativeUnrLibrary.span_places sp
      (List.length before) (List.length vs) (fun places =>
        visit_facts kind env places (fun u => Leave (ret u)))) K (State M n)) dest ->
      passage E [] (Running run K (State M n)) dest).
  { intros dest Step. expose_source. rewrite Mark. expose_source.
    eapply pass_load;[exact Span|reflexivity|reflexivity|expose_source].
    eapply pass_part;[exact Here|exact Live|exact Step]. }
  destruct (fact_addresses E K M n sp before vs after v t
    (fun places => visit_facts kind env places (fun u => Leave (ret u))) Origin Window)
    as (places & Count & Get & Step).
  exists places. exact (conj Count (conj Get (Open _ Step))).
Qed.

From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableCompared NativeUnrTableBuildUnknown.
Definition arithmetic_kind := ByValue (RExp (RClass C_ArithmeticSystem) (RClass C_CoreError)).
Definition builder_request (a : nat) (goal : place) (places : list place) :=
  match places with
  | [] => Invoke 436 [RLoc (at_cell a);RLoc goal]
  | p :: _ => Invoke 435 [RLoc (at_cell a);RLoc p]
  end.
Definition final_value (a : nat) (ret : control -> command) :=
  Invoke 437 [RLoc (at_cell a)] (fun x => NativeUnrSource.finish kernel_layout arithmetic_kind x
    (fun c => then_ (done c) (done CNext) ret)).
Definition request_done a env places ret :=
  match places with
  | [] => final_value a ret
  | _ :: rest => visit_facts arithmetic_kind env rest ret
  end.

Definition translation_failure E c v :=
  match refusal E v (S c) with
  | Some e => Thrown e
  | None => Normal (RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) false v))
  end.
Local Ltac error_of name :=
  let Plain := fresh "Plain" in let Off := fresh "Off" in
  assert (Plain : NativeUnrMarks.declared_class NativeUnrRun.kernel_marks scope name = None)
    by (vm_compute;reflexivity);
  assert (Off : NativeUnrMarks.table_here NativeUnrRun.kernel_marks scope (EId name []) = false)
    by (vm_compute;reflexivity);
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    lazymatch cmd with context [NativeUnrSource.object_class _ _ ?links ?e] =>
      change (NativeUnrSource.object_class NativeUnrRun.kernel_marks scope links e)
        with (NativeUnrMarks.declared_class NativeUnrRun.kernel_marks scope name)
    end end;
  rewrite Plain;expose_source;rewrite Off;expose_source.
Ltac to_error_read name :=
  bounds_declare; error_of name;
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
  eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
Ltac translation_rejected name :=
  let err := fresh "err" in let j := fresh "j" in let s := fresh "s" in
  let B := fresh "B" in
  intros ? ? ? ? ? (j & s & B & ->);
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind j);(F_detail,VStr s)]);
  to_error_read name;
  eapply pass_load with (v:=err);[unfold fetch;cbn [born memory next root extend at_cell];
         rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|reflexivity|reflexivity|];
  unfold copy_request,after,translation_failure,refusal;destruct s;expose_source;cbn [err owns_storage orb];
  try solve [apply pass_leave;apply resting];
  apply pass_acquire; cbn [born memory next];
  lazymatch goal with |- (match serve ?platform ?stamp 0 ?needs with _ => _ end) =>
    destruct (serve platform stamp 0 needs)
  end; [apply pass_drop;apply resting|expose_source;apply pass_leave;apply resting].


Definition builder_answer a env places ret (k : rv -> command) :=
  (forall R F L c v obj,
    fetch L (at_cell a) = Some (VObj C_Builder obj) ->
    passage R [] (Running (k (accepted v)) F (State L c))
      (Running (request_done a env places ret) F (State L (S c)))) /\
  forall R F L c err,
    core_error err ->
    passage R (copy_request err (S c)) (Running (k (rejected err)) F (State L c))
      (ends (fun v => ret (CReturn v)) F (State L (after err (S c))) (translation_failure R c err)).

(* The request emitted on a rejected fact or goal reads the error itself
   at the clock of the new result cell. *)
Definition error_source (k : rv -> command) :=
  forall E F M d err, core_error err ->
    match k (rejected err) with Acquire _ _ => False | _ => True end /\
    (copy_request err (S d) = [] \/
     exists q f K s fees resume,
       passage E [] (Running (k (rejected err)) F (State M d)) (Running (Load q f) K s) /\
       fetch (memory s) q = Some err /\ NativeCxxLogic.proper err = true /\
       f err = Acquire fees resume /\ copy_request err (S d) = requests [RequestAt (next s) 0 fees]).

Local Ltac error_source_at name :=
  intros E0 F0 M0 d0 err0 (tag & detail & B & ->);
  split;[exact I|];
  destruct detail as [|ch msg];[left;reflexivity|];
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind tag);(F_detail,VStr (String.String ch msg))]);
  right;do 6 eexists;split;
  [to_error_read name; apply resting|];
  split;[unfold fetch;cbn [born memory next root extend at_cell];
    rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|];
  split;[reflexivity|];split;
  [lazymatch goal with |- ?lhs = ?rhs => let hd := eval hnf in lhs in change (hd = rhs) end;reflexivity|reflexivity].

Lemma reporting_turn : forall E pc pl ps goal facts a places ret K M n fields,
  let env := in_builder pc pl ps goal facts a in
  let cmd := visit_facts arithmetic_kind env places ret in
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  (forall p rest, places = p :: rest -> exists fs, fetch M p = Some (VObj C_Proposition fs)) ->
  exists k,
    passage E [] (Running cmd K (State M n))
      (Running (builder_request a goal places k) K (State M n)) /\
    builder_answer a env places ret k /\ error_source k.
Proof.
  intros * Builder Bound.
  destruct places as [|p places]; eexists;split.
  3: { destruct (Bound p places eq_refl) as (fs & Read).
       expose_source. eapply pass_peek;[exact Read|reflexivity|expose_source].
       eapply pass_peek;[exact Builder|reflexivity|apply resting]. }
  1: expose_source; eapply pass_peek;[exact Builder|reflexivity|apply resting].
  all: split.
  2: error_source_at "negated".
  3: error_source_at "added".
  all: split.
  1,3: intros R F L c v obj Read; bounds_declare; apply pass_leave; expose_source;
    first [apply resting | eapply pass_peek;[exact Read|reflexivity|apply resting]].
  - translation_rejected "negated".
  - translation_rejected "added".
Qed.

Lemma builder_turn : forall E pc pl ps goal facts a places ret K M n fields,
  let env := in_builder pc pl ps goal facts a in
  let cmd := visit_facts arithmetic_kind env places ret in
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  (forall p rest, places = p :: rest -> exists fs, fetch M p = Some (VObj C_Proposition fs)) ->
  exists k,
    passage E [] (Running cmd K (State M n))
      (Running (builder_request a goal places k) K (State M n)) /\
    builder_answer a env places ret k.
Proof.
  intros * Builder Bound.
  destruct (reporting_turn E pc pl ps goal facts a places ret K M n fields Builder Bound)
    as (k & Dispatch & Reply & _).
  exists k. now split.
Qed.

From CppL Require Import NativeUnrTableBuildStart NativeUnrTableExecution NativeUnrTableBuildOperand
  NativeUnrTableBuildLinks.
Local Abbreviation reached i := (reaches drawing reply event count (stepping i)).

Theorem dispatch_with_source : forall i init old plan sigma own h ret K M c pc pl ps goal facts
    q first count ds L G sp before Fs rest v t,
  let run := declaring_builder pc pl ps goal facts arithmetic_kind None (after_builder arithmetic_kind) ret in
  let start := (sigma,Running run K (State M c)) in
  let initial := at_host i sigma own h run K in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i init) start ->
  client_at i initial start ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) L -> locals_at M (RLoc ps) G ->
  fetch M ps = Some (VSpan q first count) ->
  fetch M facts = Some (VSpan sp (List.length before) (List.length Fs)) ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  let a := S (S (S (S c))) in
  let N := memory (born (empty_builder pc pl q first count) (State M a)) in
  let F := Automatic a :: K in
  let env := in_builder pc pl ps goal facts a in
  NativeKernelLinear.builder_at N a ds L G fuel_bound Linear.empty /\
  builder_links a N 1 0 0 0 2 0 3 0 /\
  exists places k es held,
    let cmd := builder_request a goal places k in
    let site := (sigma,Running cmd F (State N (S a))) in
    let final := at_host i sigma own held cmd F in
    List.length places = List.length Fs /\
    (forall j p P, nth_error places j = Some p -> nth_error Fs j = Some P ->
      root p = root sp /\ root p < a /\ fetch M p = Some (enc_of_prop P)) /\
    builder_answer a env places (fun u => Leave (ret u)) k /\
    error_source k /\
    resumed_execution i init old start initial plan es sigma own held (fun _ => cmd) F N (S a)
      (Normal (RVal VUnit)) /\
    through_call i start (table_reply i plan) es site /\ client_at i final site /\
    exists route, walk NativeUnrBufferEndpoint.point event non_table_step initial route final.
Proof.
  intros i init old plan sigma own h ret K M c pc pl ps goal facts q first count ds L G
    sp before Fs rest v t run start initial Ready Ow Fit Past Client Context Limits Locals Span
    Read Origin Window a N F env.
  destruct (builder_tables_created i init old sigma own h (after_builder arithmetic_kind) ret K M c
    pc pl ps goal facts arithmetic_kind None q first count ds L G
    Ready Ow Fit Past Client Context Limits Locals Span)
    as (Builder & Links & _ & pre & entry & At & First & Live).
  split;[exact Builder|]. split;[exact Links|].
  destruct (Live plan) as (Before & events & pi & Walk & _ & _ & Cost & Cause & _).
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  assert (Fresh : NativeCxxLogic.below a M).
  { apply (NativeCxxLogic.below_later _ a _ Low). unfold a. lia. }
  assert (Back : root sp < a).
  { eapply NativeKernelLinearSystemMain.origin_below;[exact Fresh|unfold a;lia|exact Origin]. }
  assert (SpanAt : fetch N facts = Some (VSpan sp (List.length before) (List.length (map enc_of_prop Fs)))).
  { rewrite length_map. unfold N. cbn [born memory next]. rewrite NativeCxxLogic.fetch_there;[exact Read|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Fresh)). }
  assert (OriginAt : NativeKernelLinearSystemMain.fact_origin N sp v).
  { destruct Origin as [Get|Empty];[left|now right]. unfold N. cbn [born memory next].
    rewrite NativeCxxLogic.fetch_there by lia. exact Get. }
  destruct (enter_facts (actual i) pc pl ps goal facts a arithmetic_kind ret F N (S a)
    sp before (map enc_of_prop Fs) rest v t SpanAt OriginAt Window) as (places & Size & Get & Text).
  rewrite length_map in Size.
  assert (Points : forall j p P, nth_error places j = Some p -> nth_error Fs j = Some P ->
      root p = root sp /\ root p < a /\ fetch M p = Some (enc_of_prop P)).
  { intros j p P Here Value.
    destruct (Get j p (enc_of_prop P) Here ltac:(now rewrite nth_error_map,Value)) as (Eq & Access).
    unfold N in Access. cbn [born memory next] in Access. rewrite NativeCxxLogic.fetch_there in Access by lia.
    exact (conj Eq (conj (eq_ind_r (fun x => x < a) Back Eq) Access)). }
  assert (Typed : forall p rest, places = p :: rest -> exists fs, fetch N p = Some (VObj C_Proposition fs)).
  { intros p tail Head.
    destruct Fs as [|P Fs];[rewrite Head in Size;discriminate Size|].
    destruct (Get 0 p (enc_of_prop P) ltac:(rewrite Head;reflexivity) eq_refl) as (_ & ReadAt).
    eexists. exact ReadAt. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  destruct (reporting_turn (actual i) pc pl ps goal facts a places (fun u => Leave (ret u))
    F N (S a) fields Obj Typed) as (k & Dispatch & Reply & Paid).
  set (cmd := builder_request a goal places k).
  destruct (client_progress i start pre plan sigma own entry _ F N (S a)
    (fun _ => cmd) F (State N (S a)) (Normal (RVal VUnit)) [] Before At
    (passage_join _ _ _ _ _ _ Text Dispatch))
    as (es & out & held & Free & Charge & Steps & End & Seen).
  exists places,k,(pre ++ es),held. split;[exact Size|]. split;[exact Points|]. split;[exact Reply|].
  split;[exact Paid|]. split;[|exact (conj End (conj Seen (ex_intro _ _ (walks_together _ _ _ First _ _ Steps))))].
  eapply resume_copy;[exact Ready|exact Ow|exact Fit|exact Past| |exact End|exact Seen|intros e Bad;discriminate Bad].
  eapply copy_join;[exists events;exact (conj Walk (conj Cost Cause))|].
  apply followed_copy. exists out. exact (conj (physical_client _ _ _ Steps) (eq_trans Charge (eq_sym Free))).
Qed.

Theorem dispatch_builder : forall i init old plan sigma own h ret K M c pc pl ps goal facts
    q first count ds L G sp before Fs rest v t,
  let run := declaring_builder pc pl ps goal facts arithmetic_kind None (after_builder arithmetic_kind) ret in
  let start := (sigma,Running run K (State M c)) in
  let initial := at_host i sigma own h run K in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i init) start ->
  client_at i initial start ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) L -> locals_at M (RLoc ps) G ->
  fetch M ps = Some (VSpan q first count) ->
  fetch M facts = Some (VSpan sp (List.length before) (List.length Fs)) ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  let a := S (S (S (S c))) in
  let N := memory (born (empty_builder pc pl q first count) (State M a)) in
  let F := Automatic a :: K in
  let env := in_builder pc pl ps goal facts a in
  NativeKernelLinear.builder_at N a ds L G fuel_bound Linear.empty /\
  builder_links a N 1 0 0 0 2 0 3 0 /\
  exists places k es held,
    let cmd := builder_request a goal places k in
    let site := (sigma,Running cmd F (State N (S a))) in
    let final := at_host i sigma own held cmd F in
    List.length places = List.length Fs /\
    (forall j p P, nth_error places j = Some p -> nth_error Fs j = Some P ->
      root p = root sp /\ root p < a /\ fetch M p = Some (enc_of_prop P)) /\
    builder_answer a env places (fun u => Leave (ret u)) k /\
    resumed_execution i init old start initial plan es sigma own held (fun _ => cmd) F N (S a)
      (Normal (RVal VUnit)) /\
    through_call i start (table_reply i plan) es site /\ client_at i final site /\
    exists route, walk NativeUnrBufferEndpoint.point event non_table_step initial route final.
Proof.
  intros i init old plan sigma own h ret K M c pc pl ps goal facts q first count ds L G
    sp before Fs rest v t run start initial Ready Ow Fit Past Client Context Limits Locals Span
    Read Origin Window a N F env.
  destruct (dispatch_with_source i init old plan sigma own h ret K M c pc pl ps goal facts
    q first count ds L G sp before Fs rest v t Ready Ow Fit Past Client Context Limits Locals Span
    Read Origin Window) as (Builder & Links & places & k & es & held & Size & Points & Reply & _ & Run).
  split;[exact Builder|]. split;[exact Links|]. exists places,k,es,held.
  exact (conj Size (conj Points (conj Reply Run))).
Qed.
