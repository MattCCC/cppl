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
  NativeUnrTableBirth NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableCoefficients NativeUnrTableSubtractReference NativeUnrTableLoan
  NativeUnrTableStorage NativeUnrTableRouting.
From CppL Require NativeUnrTablePathSingleton NativeUnrTableSubtractLoop NativeUnrTableCopyReceipt.
From CppL Require Import NativeUnrTableRangeSteps NativeUnrTableSubtractDispatch NativeUnrTableOwnership
  NativeUnrTableOrigin NativeUnrTableReceivers NativeUnrTableRegionUpdate.
From CppL Require NativeUnrTableRecorded.
Local Abbreviation body := (walk segment event segment_step).
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,H.PRunning cmd K own h)) : B.point).
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation converted op x y := (NativeCxxInteger.convert (KI 128) (arithmetic op x y)).
Module S := NativeUnrTableSubtractLoop.

(* The request and write projection drops constructor events. Keep just
   the prefix needed to know that the physical loan survives them. *)
Definition passive e :=
  match e with
  | Action _ | Tick => True
  | BeginCell v => exists z, v = V_wide z
  | _ => False
  end.

Definition before_store E x last :=
  exists es z, client_trace E x (es ++ [last]) z /\ Forall passive es /\ live_client z.

Lemma passive_step : forall E x e y last, passive e ->
  @client_command_in ClientOnly x ->
  (forall pick, step E entry opening pick x = Some (e,y)) ->
  before_store E y last -> before_store E x last.
Proof.
  intros * Idle Plain First (es & z & Tail & Safe & Live). exists (e :: es),z.
  split;[econstructor;eassumption|]. split;[now constructor|exact Live].
Qed.

Lemma scalar_read : forall (is_load : bool) E p x k K s last,
  fetch (memory s) p = Some (V_wide x) ->
  before_store E (Running (k (V_wide x)) K s) last ->
  before_store E (Running (if is_load then Load p k else Peek p k) K s) last.
Proof.
  intros * Read Tail. refine (passive_step _ _ (Action Access) _ _ I _ _ Tail).
  - destruct is_load;split;try reflexivity.
    all: intros own Mark;split;[exact I|];eapply reads_value;[exact Mark|exact Read|intros c xs Bad;discriminate].
  - intros. destruct is_load;cbn [step NativeUnrMachine.perform];now rewrite Read.
Qed.

Lemma choose_step : forall E k K s last,
  (forall n, before_store E (Running (k n) K (tick s)) last) ->
  before_store E (Running (Choose k) K s) last.
Proof.
  intros * Tail. refine (passive_step _ _ Tick _ _ I _ _ (Tail (turn E (next s))));
    [split;[reflexivity|intros;exact (conj I eq_refl)]|intros;reflexivity].
Qed.

Lemma call_step : forall E j args k K s last,
  (NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j,table_member j) = (None,false) ->
  before_store E (Running (entry j args) (Caller k :: K) s) last ->
  before_store E (Running (Invoke j args k) K s) last.
Proof.
  intros * Both Tail. injection Both as Missing Outside.
  refine (passive_step _ _ (Action Control) _ _ I _ _ Tail).
  - split;[unfold local_step,permitted,reserved_call;rewrite Outside,andb_false_r;exact I|intros own _].
    split;[apply outside_number;assumption|].
    cbn [H.strayb]. now rewrite (outside_number j Missing).
  - intros;reflexivity.
Qed.

Lemma begin_wide : forall E y k K s last,
  before_store E (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born (V_wide y) s)) last ->
  before_store E (Running (Begin (V_wide y) k) K s) last.
Proof.
  intros * Tail. refine (passive_step _ _ (BeginCell (V_wide y)) _ _ (ex_intro _ y eq_refl) _ _ Tail);
    [split;[reflexivity|intros;exact (conj I eq_refl)]|intros;reflexivity].
Qed.

Lemma store_now : forall E p v k K s w M,
  fetch (memory s) (at_cell (root p)) = Some w -> nonvector w = true ->
  assign false (memory s) p v = Some M ->
  before_store E (Running (Write false p v k) K s) (ChangeCell false p v).
Proof.
  intros * Read Plain Assign. exists [],(Running k K (State M (next s))).
  split;[|split;[constructor|exact I]]. refine (More _ _ _ _ _ _ _ _ (Hold _ _)).
  - split;[reflexivity|intros own Mark]. split;[exact I|].
    pose proof (reads_value _ _ _ _ Mark Read ltac:(intros c xs ->;discriminate)) as Not.
    change (own (root p) && true = false) in Not. now rewrite andb_true_r in Not.
  - intros. cbn [step NativeUnrMachine.perform]. now rewrite Assign.
Qed.

Lemma helper_prefix : forall subtract E M n a root_value x y N,
  NativeCxxLogic.below n M -> fetch M (at_cell (root a)) = Some root_value ->
  nonvector root_value = true -> fetch M a = Some (V_wide x) -> fits_wide y ->
  assign false M a (V_wide (converted subtract x y)) = Some N ->
  forall k K, before_store E
    (Running (Invoke (helper subtract) [RLoc a;RVal (V_wide y)] k) K (State M n))
    (ChangeCell false a (V_wide (converted subtract x y))).
Proof.
  intros * Low Root Plain Read Fit Put k K.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as Below.
  pose proof (proj2 (NativeKernelLinear.wide_in_kind y) Fit) as Wide.
  assert (Other : root a <> n) by lia.
  destruct subtract;cbn [helper arithmetic] in *.
  all: apply call_step;[vm_compute;reflexivity|source_body].
  all: expose_source; eapply (scalar_read false);[exact Read|].
  all: expose_source; rewrite (NativeCxxInteger.convert_in_kind _ _ Wide);apply begin_wide.
  all: expose_source; apply choose_step; intro digit;cbv beta;triple_arguments.
  all: expose_source; eapply (scalar_read true);
    [cbn [tick born memory next];rewrite NativeCxxLogic.fetch_there by exact Other;exact Read|].
  all: expose_source; eapply (scalar_read true);[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|].
  all: expose_source; eapply (scalar_read false);
    [cbn [tick born memory next];rewrite NativeCxxLogic.fetch_there by exact Other;exact Read|].
  all: expose_source; eapply store_now;
    [cbn [tick born memory next];rewrite NativeCxxLogic.fetch_there by exact Other;exact Root
    |exact Plain|exact (NativeCxxLogic.assign_there _ _ _ _ _ _ _ Other Put)].
Qed.

Definition guarded p := exists es l v q,
  walk B.point event non_table_step p (es ++ [ChangeCell false l v]) q /\ Forall passive es.

Lemma guarded_client : forall i sigma own h k K M c l v,
  let x := Running k K (State M c) in
  B.client_at i (at_host i sigma own h k K) (sigma,x) ->
  before_store (actual i) x (ChangeCell false l v) ->
  guarded (at_host i sigma own h k K).
Proof.
  intros * View (es & z & Steps & Quiet & Alive).
  destruct (NativeUnrTablePathSingleton.trace_client i sigma own h x _ _ Steps Alive View)
    as (after & Run & _). do 4 eexists. exact (conj Run Quiet).
Qed.

Lemma to_write : forall E gap l v x z,
  client_trace E x (gap ++ [ChangeCell false l v]) z -> live_client z ->
  exists k K s, client_trace E x gap (Running (Write false l v k) K s) /\
    client_trace E (Running (Write false l v k) K s) [ChangeCell false l v] z.
Proof.
  intros E gap l v. induction gap as [|e gap IH]; intros x z Run Alive;
    inversion Run as [|? ? y ? ? Plain Step Tail];subst.
  - inversion Tail;subst.
    pose proof (trace_alive _ _ _ _ Run Alive) as Live.
    assert (X : exists s, NativeUnrOpaque.store_of x = Some s) by (destruct x;try contradiction; eexists;reflexivity).
    assert (Z : exists t, NativeUnrOpaque.store_of z = Some t) by (destruct z;try contradiction; eexists;reflexivity).
    destruct X as [s X], Z as [t Z].
    specialize (Step 0). rewrite <- NativeUnrCalls.same_entered, <- NativeUnrCalls.same_opened in Step.
    destruct (NativeUnrTableStable.change_command _ _ _ _ _ _ _ _ _ Step X Z) as (k & K & -> & _).
    exists k,K,s. split;[constructor|exact Run].
  - destruct (IH _ _ Tail Alive) as (k & K & s & Pre & Last).
    exists k,K,s. split;[econstructor;eassumption|exact Last].
Qed.

Definition payment_due i out back :=
  exists gap tau own h K k g j v z,
  let l := referenced_term (receiver out) g j in
  let before := at_host i tau own h (Write false l v k) K in
  walk B.point event non_table_step back gap before /\
  Forall passive gap /\ non_table_step before = Some (ChangeCell false l v,z).

Lemma due_client : forall i sigma own h k K M c out g j v,
  let x := Running k K (State M c) in
  let l := referenced_term (receiver out) g j in
  B.client_at i (at_host i sigma own h k K) (sigma,x) ->
  before_store (actual i) x (ChangeCell false l v) ->
  payment_due i out (at_host i sigma own h k K).
Proof.
  intros * View (es & z & Steps & Quiet & Alive).
  destruct (to_write _ _ _ _ _ _ Steps Alive) as (cont & J & s & Head & Tail).
  destruct (NativeUnrTablePathSingleton.trace_client i sigma own h x _ _ Head I View)
    as (middle & Run & _ & Visible).
  destruct (NativeUnrTablePathSingleton.trace_client i sigma own middle _ _ _ Tail Alive Visible)
    as (after & Last & _).
  inversion Last as [|? ? next' ? ? One Done]. exists es,sigma,own,middle,J,cont,g,j,v.
  exists next'. exact (conj Run (conj Quiet One)).
Qed.

Lemma coefficient_prefix : forall E M n kind cur env ret K d s x y N base,
  NativeCxxLogic.below n M -> fetch M (at_cell (root d)) = Some base -> nonvector base = true ->
  fetch M d = Some (V_wide x) -> fetch M s = Some (V_wide y) -> fits_wide y ->
  assign false M d (V_wide (converted false x y)) = Some N ->
  before_store E
    (Running (after_coefficient kind cur (with_scaled env s) (fun _ => done CNext) ret (RLoc d)) K (State M n))
    (ChangeCell false d (V_wide (converted false x y))).
Proof.
  intros * Low Root Plain Dest Coeff Fit Write.
  expose_source. eapply (scalar_read false);[exact Dest|].
  expose_source. apply choose_step. intro digit. cbv beta. binary_arguments.
  expose_source. eapply (scalar_read true);[exact Coeff|].
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Fit)).
  exact (helper_prefix false E M (S n) d base x y N
    (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)) Root Plain Dest Fit Write _ _).
Qed.

Lemma difference_prefix : forall E M n a env donor kind cur ret K d x y N base,
  NativeCxxLogic.below n M -> fetch M (at_cell (root d)) = Some base -> nonvector base = true ->
  fetch M d = Some (V_wide x) -> fetch M (S.coefficient_field donor) = Some (V_wide y) -> fits_wide y ->
  assign false M d (V_wide (converted true x y)) = Some N ->
  before_store E
    (Running (S.after_subscript a env donor kind cur ret (RLoc d)) K (State M n))
    (ChangeCell false d (V_wide (converted true x y))).
Proof.
  intros * Low Root Plain Dest Coeff Fit Write.
  expose_source. eapply (scalar_read false);[exact Dest|].
  expose_source. apply choose_step. intro digit. cbv beta. binary_arguments.
  expose_source. eapply (scalar_read true);[exact Coeff|].
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Fit)).
  exact (helper_prefix true E M (S n) d base x y N
    (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)) Root Plain Dest Fit Write _ _).
Qed.

Definition borrowed R t q :=
  addresses R (receiver t) = Some (slot t) /\ ordinary (receiver t) /\ guarded q.

Definition term_place p := NativeCxxValue.path p = [] \/ NativeCxxValue.path p = [PField F_terms].

Definition term_loan R t q :=
  addresses R (receiver t) = Some (slot t) /\ ordinary (receiver t) /\ guarded q /\ term_place (receiver t).

Lemma guarded_due : forall i R sigma own h k K M c D m cq gq t keys g p q ix seq op y s es out back,
  let stored := HStore (State [] c) (State M c) (State D m) (calls R) (claims R) in
  let cmd := Invoke 138 [RLoc p;RLoc q] k in
  let first := at_host i sigma own h cmd K in
  let d := (sigma,Running cmd K (State M c)) in
  space R = State D m -> addresses R p = Some cq -> ordinary p ->
  natural_table T_terms stored cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  own_object p -> rows t = enc_terms seq -> fetch M q = Some (V_index ix) -> fits_index ix -> fits_wide y ->
  (forall N f saved g' tree dest x base L,
    term_saved own h saved M N p g g' tree -> NativeCxxLogic.below f N ->
    fetch N (at_cell (root dest)) = Some base -> nonvector base = true ->
    fetch N dest = Some (V_wide x) ->
    assign false N dest (V_wide (converted op x y)) = Some L ->
    before_store (actual i) (Running (k (RLoc dest)) K (State N f))
      (ChangeCell false dest (V_wide (converted op x y)))) ->
  B.observes i first d -> locate R first = Some s ->
  body (AtSite s first) es (AtClient out back) -> delivered true (AtClient out back) = true ->
  (borrowed R out back /\ receiver out = p) /\ payment_due i out back.
Proof.
  intros * Mem Addr Plain Table Map Object Rows Key Fit Wide Prefix View Found Run Armed.
  assert (Client : B.client_at i first d).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  rewrite (located_at R (actual i) sigma own h 138 [RLoc p;RLoc q] k K p cq s eq_refl Addr Found),Mem in Run.
  destruct (term_segment i (turn (actual i)) (local_store s) sigma own h k K M c D m (calls R) (claims R)
    cq gq t keys g p q ix false Table Map Object Key Fit ltac:(discriminate) Client)
    as (full & physical & fs & steps & saved & N & f & r & t' & keys' & g' &
      Raw & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Back & New & Last & Store & Change).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Run eq_refl _ _ Raw eq_refl) as [_ Eq].
  injection Eq as -> ->. destruct r as [v|e];[|discriminate Armed].
  pose proof (running_below _ _ _ _ _ _ _ _ Back) as Low.
  assert (Index : indexed t keys) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Table))))).
  destruct (held_arithmetic op _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Index Rows New Last Object Low)
    as (j & b & x & rs & -> & _ & _ & _ & _ & _ & _ & Read & ChangeField).
  destruct (ChangeField (RVal (V_wide y)) y eq_refl Wide) as (updated & L & _ & _ & Written & _).
  destruct (term_container _ _ _ _ _ Last Object) as (base & Root & Scalar).
  pose proof (Prefix N f saved g' t' (referenced_term p g' j) x base L Store Low Root Scalar Read Written) as Next.
  split.
  - split;[|reflexivity]. split;[exact Addr|]. split;[exact Plain|].
    exact (guarded_client i sigma own (at_clock saved f) _ K N f _ _ Back Next).
  - refine (due_client i sigma own (at_clock saved f) _ K N f _ g' j _ Back _). exact Next.
Qed.

Lemma guarded_receiver : forall i R sigma own h k K M c D m cq gq t keys g p q ix seq op y s es out back,
  let stored := HStore (State [] c) (State M c) (State D m) (calls R) (claims R) in
  let cmd := Invoke 138 [RLoc p;RLoc q] k in
  let first := at_host i sigma own h cmd K in
  let d := (sigma,Running cmd K (State M c)) in
  space R = State D m -> addresses R p = Some cq -> ordinary p ->
  natural_table T_terms stored cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  own_object p -> rows t = enc_terms seq -> fetch M q = Some (V_index ix) -> fits_index ix -> fits_wide y ->
  (forall N f saved g' tree dest x base L,
    term_saved own h saved M N p g g' tree -> NativeCxxLogic.below f N ->
    fetch N (at_cell (root dest)) = Some base -> nonvector base = true ->
    fetch N dest = Some (V_wide x) ->
    assign false N dest (V_wide (converted op x y)) = Some L ->
    before_store (actual i) (Running (k (RLoc dest)) K (State N f))
      (ChangeCell false dest (V_wide (converted op x y)))) ->
  B.observes i first d -> locate R first = Some s ->
  body (AtSite s first) es (AtClient out back) -> delivered true (AtClient out back) = true ->
  borrowed R out back /\ receiver out = p.
Proof.
  intros * Mem Addr Plain Table Map Object Rows Key Fit Wide Prefix View Found Run Armed.
  exact (proj1 (guarded_due i R sigma own h k K M c D m cq gq t keys g p q ix seq op y
    s es out back Mem Addr Plain Table Map Object Rows Key Fit Wide Prefix View Found Run Armed)).
Qed.

Lemma guarded_result : forall i R sigma own h k K M c D m cq gq t keys g p q ix seq op y s es out back,
  let stored := HStore (State [] c) (State M c) (State D m) (calls R) (claims R) in
  let cmd := Invoke 138 [RLoc p;RLoc q] k in
  let first := at_host i sigma own h cmd K in
  let d := (sigma,Running cmd K (State M c)) in
  space R = State D m -> addresses R p = Some cq -> ordinary p ->
  natural_table T_terms stored cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  own_object p -> rows t = enc_terms seq -> fetch M q = Some (V_index ix) -> fits_index ix -> fits_wide y ->
  (forall N f saved g' tree dest x base L,
    term_saved own h saved M N p g g' tree -> NativeCxxLogic.below f N ->
    fetch N (at_cell (root dest)) = Some base -> nonvector base = true ->
    fetch N dest = Some (V_wide x) ->
    assign false N dest (V_wide (converted op x y)) = Some L ->
    before_store (actual i) (Running (k (RLoc dest)) K (State N f))
      (ChangeCell false dest (V_wide (converted op x y)))) ->
  B.observes i first d -> locate R first = Some s ->
  body (AtSite s first) es (AtClient out back) -> delivered true (AtClient out back) = true ->
  borrowed R out back.
Proof.
  intros * Mem Addr Plain Table Map Object Rows Key Fit Wide Prefix View Found Run Armed.
  exact (proj1 (guarded_receiver i R sigma own h k K M c D m cq gq t keys g p q ix seq op y
    s es out back Mem Addr Plain Table Map Object Rows Key Fit Wide Prefix View Found Run Armed)).
Qed.

Lemma loan_at : forall R p out back, term_place p ->
  borrowed R out back /\ receiver out = p -> term_loan R out back.
Proof. intros * Home [(Addr & Plain & Protected) <-]. exact (conj Addr (conj Plain (conj Protected Home))). Qed.

Lemma loan_from_key : forall R p out back M q ix k, term_place p ->
  fetch M q = Some (V_index ix) ->
  borrowed R out back /\ receiver out = p ->
  term_loan R out back /\
  exists key j cont, Invoke 138 [RLoc p; RLoc q] k =
    Invoke 138 [RLoc (receiver out); RLoc key] cont /\ fetch M key = Some (V_index j).
Proof.
  intros * Home Key Kept. split;[exact (loan_at _ _ _ _ Home Kept)|].
  exists q,ix,k. now rewrite (proj2 Kept).
Qed.

Lemma due_from_key : forall i R p out back M q ix k, term_place p ->
  fetch M q = Some (V_index ix) ->
  (borrowed R out back /\ receiver out = p) /\ payment_due i out back ->
  (term_loan R out back /\
   exists key j cont, Invoke 138 [RLoc p; RLoc q] k =
     Invoke 138 [RLoc (receiver out); RLoc key] cont /\ fetch M key = Some (V_index j)) /\
  payment_due i out back.
Proof.
  intros * Home Key [Kept Due]. exact (conj (loan_from_key _ _ _ _ _ _ _ _ Home Key Kept) Due).
Qed.

Theorem subscript_due : forall i R tau own h K M c D m cmd s es out back,
  let y := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (State M c)) in
  B.observes i y d -> space R = State D m -> NativeCxxLogic.below m D ->
  linked R M c D cmd -> subscript y = true -> locate R y = Some s ->
  body (AtSite s y) es (AtClient out back) -> delivered true (AtClient out back) = true ->
  (term_loan R out back /\
  exists key ix k, cmd = Invoke 138 [RLoc (receiver out); RLoc key] k /\ fetch M key = Some (V_index ix)) /\
  payment_due i out back.
Proof.
  intros * View Mem Small Link Sub Found Run Armed.
  unfold y,d in *. clear y d.
  destruct Link as
    [T rs g p id t slot tag k Addr Id
    |T rs g p id t slot tag k x index Addr Id
    | | |T slot tag t keys g p q ix id args raw x k Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    | | | |slot tag t keys g p q ix seq k Addr Tabled Keys Map Object Got Fit Rows
    |slot tag t keys g seq a env q scale kind cur ret v y acc p scope cont Addr Tabled Keys Map Rows Tab Bind Std Apart Got Fit Scaled FitY
    |slot tag t keys g seq a env donor kind cur ret v y p q cont Addr Tabled Keys Map Rows Apart Pair Fit FitY];
    try discriminate Sub.
  - destruct Id as [-> | [-> | ->]];discriminate.
  - destruct Id as [-> | [-> | ->]];discriminate.
  - destruct Args;discriminate Sub.
  - refine (due_from_key i R p out back M q v cont (or_introl eq_refl) Got _).
    refine (guarded_due i R tau own h cont K M c D m slot tag t keys g p q v seq false y
      s es out back Mem Addr ltac:(unfold ordinary,same_place;apply andb_false_r)
      (conj eq_refl (conj eq_refl (conj Tabled (conj Keys Small)))) Map
      (conj eq_refl (Forall_nil _)) Rows Got Fit FitY _ View Found Run Armed).
    intros N f saved g' tree dest x base L Store Low Root Plain Read Written.
    assert (Kept : fetch N scale = Some (V_wide y)).
    { unfold term_saved,row_saved in Store. destruct (Nat.eqb g' g).
      - now rewrite (proj2 Store).
      - unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ (proj2 Store) Apart).
        exact Scaled. }
    exact (coefficient_prefix _ N f kind cur env ret K dest scale x y L base Low Root Plain Read Kept FitY Written).
  - pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index v) Pair eq_refl) as Key.
    refine (due_from_key i R p out back M q v cont (or_intror eq_refl) Key _).
    refine (guarded_due i R tau own h cont K M c D m slot tag t keys g p q v seq true y
      s es out back Mem Addr (terms_not_values (at_cell a))
      (conj eq_refl (conj eq_refl (conj Tabled (conj Keys Small)))) Map
      ltac:(split;[reflexivity|constructor;[eexists;reflexivity|constructor]]) Rows Key Fit FitY _ View Found Run Armed).
    intros N f saved g' tree dest x base L Store Low Root Plain Read Written.
    pose proof (S.retained_donor _ _ _ _ _ _ _ _ _ _ _ _ Store Apart Pair) as Kept.
    pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide y) Kept eq_refl) as Coeff.
    exact (difference_prefix _ N f a env donor kind cur ret K dest x y L base Low Root Plain Read Coeff FitY Written).
Qed.

Theorem subscript_origin : forall i R tau own h K M c D m cmd s es out back,
  let y := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (State M c)) in
  B.observes i y d -> space R = State D m -> NativeCxxLogic.below m D ->
  linked R M c D cmd -> subscript y = true -> locate R y = Some s ->
  body (AtSite s y) es (AtClient out back) -> delivered true (AtClient out back) = true ->
  term_loan R out back /\
  exists key ix k, cmd = Invoke 138 [RLoc (receiver out); RLoc key] k /\ fetch M key = Some (V_index ix).
Proof.
  intros * View Mem Small Link Sub Found Run Armed.
  exact (proj1 (subscript_due _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    View Mem Small Link Sub Found Run Armed)).
Qed.

Theorem subscript_loan : forall i R tau own h K M c D m cmd s es out back,
  let y := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (State M c)) in
  B.observes i y d -> space R = State D m -> NativeCxxLogic.below m D ->
  linked R M c D cmd -> subscript y = true -> locate R y = Some s ->
  body (AtSite s y) es (AtClient out back) -> delivered true (AtClient out back) = true ->
  term_loan R out back.
Proof.
  intros * View Mem Small Link Sub Found Run Armed.
  exact (proj1 (subscript_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    View Mem Small Link Sub Found Run Armed)).
Qed.

Theorem subscript_borrowed : forall i R tau own h K M c D m cmd s es out back,
  let y := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (State M c)) in
  B.observes i y d -> space R = State D m -> NativeCxxLogic.below m D ->
  linked R M c D cmd -> subscript y = true -> locate R y = Some s ->
  body (AtSite s y) es (AtClient out back) -> delivered true (AtClient out back) = true ->
  borrowed R out back.
Proof.
  intros * View Mem Small Link Sub Found Run Armed.
  destruct (subscript_loan i R tau own h K M c D m cmd s es out back View Mem Small Link
    Sub Found Run Armed) as (Addr & Plain & Guard & _).
  exact (conj Addr (conj Plain Guard)).
Qed.
