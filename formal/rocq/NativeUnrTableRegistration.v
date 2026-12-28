(* Registration and use of a division key. The entry and exit courses
   are from the marked program. At both source sites the physical walks
   use the same allocation requests, including any refusal. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelEncoding NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth.
From CppL Require Syntax NativeCxxLogic NativeCxxOrderBridge NativeKernelLinear NativeKernelLinearValues
  NativeKernelTrees NativeUnrTableTurns NativeUnrBufferAgreement NativeUnrBufferEndpoint
  NativeUnrBufferHost NativeUnrOpaque NativeUnrTableStable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Module Stable := NativeUnrTableStable.

(* The marked Builder::variable expression first copies the term, then
   appends a row to system_.variables. Only the second successful
   allocation gives the enclosing division one registration. *)
Definition term_cost u := copy_needs (enc_of_term u).

Lemma paired_registration : forall M n K a index key frame t ty factors k xs con dis w s op x y,
  let u := Syntax.Prim op w s [x;y] in
  fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (enc_system xs con dis) ->
  fetch M ty = Some (type_value w s) ->
  fetch M (NativeCxxValue.member key F_term) = Some (enc_of_term u) ->
  NativeKernelTrees.term_fits u ->
  paired (register_code a index key frame t ty factors k) K (State M n)
    (Acquire (term_cost u) (variable_push a (variable_fields w s u) k)) K (State M n).
Proof.
  intros * System Ty Term Fit.
  destruct (register_site_head a index key frame t ty factors k)
    as (h & f & g & Start & Read & Fields & Copy).
  rewrite Start. eapply paired_peek; [exact System|intros; discriminate|].
  rewrite Read. eapply paired_load; [exact Ty|reflexivity|intros; discriminate|].
  rewrite Fields. eapply paired_load; [exact Term|reflexivity|intros; discriminate|].
  unfold u. rewrite (Copy _ _ _ _ _ Fit). intros i sigma own held Client.
  exists [],held. split; [reflexivity|]. split; [constructor|].
  split; [intros; constructor|exact Client].
Qed.

Definition registration_result i n xs u :=
  match serve (actual i) n 0 (term_cost u) with
  | Some err => (S n,Thrown err,[(n,0,term_cost u)])
  | None => (S (S n),granted i (S n) (variable_cost xs),
             [(n,0,term_cost u); (S n,0,variable_cost xs)])
  end.

Theorem register_variable : forall i sigma own h M n K a index key frame t ty factors k
    xs con dis w s op x y tree pending,
  let c := register_code a index key frame t ty factors k in
  let start := (sigma,Running c K (State M n)) in
  let initial := at_host i sigma own h c K in
  let u := Syntax.Prim op w s [x;y] in
  client_at i initial start -> registered a tree M pending ->
  fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (enc_system xs con dis) ->
  fetch M ty = Some (type_value w s) ->
  fetch M (NativeCxxValue.member key F_term) = Some (enc_of_term u) ->
  NativeKernelTrees.term_fits u ->
  let '(f,r,qs) := registration_result i n xs u in
  exists es N entry,
    let dst := (sigma,ends k K (State N f) r) in
    let last := response_point (actual i) sigma own entry k K r 0 in
    requests es = qs /\ host_walk initial es last /\
    (forall base, through_call i start (table_reply i base) es dst) /\
    client_at i last dst /\
    (forall cq A B method j gq dt g,
      let area := Site (divisions_field a) cq A B method j in
      linked area h gq tree dt g -> exists g', linked area entry gq tree dt g') /\
    match r with
    | Normal _ => assign true M (variables_at a) (appended xs (variable_fields w s u)) = Some N /\
                  registered a tree N (S pending)
    | Thrown e => N = M /\ caused (actual i) es e /\ registered a tree N pending
    end.
Proof.
  intros i sigma own h M n K a index key frame t ty factors k xs con dis w s op x y tree pending
    c start initial u Client Prior System Ty Term Fit.
  destruct (paired_registration M n K a index key frame t ty factors k xs con dis w s op x y
      System Ty Term Fit i sigma own h Client) as (es & saved & Free & Walk & Before & At).
  destruct (paying_copy _ _ _ _ _ _ _ _ _ At) as (Ask & Source & Ready).
  unfold granted in Ask, Source, Ready. unfold registration_result.
  unfold u in *. destruct (serve _ n _ _) as [err|] eqn:Serve.
  - exists (es ++ [RequestAt n 0 (term_cost (Syntax.Prim op w s [x;y]))]),M,(ticked saved).
    split; [unfold requests in *; rewrite flat_map_app, Free; reflexivity|].
    split; [exact (walk_last _ _ _ Walk _ _ Ask)|]. split.
    + intro base. apply keep_course; [|intros [Bad|Bad]; discriminate].
      eapply course_app; [exact (Before _)|]. econstructor; [exact (Source _)|constructor].
    + split; [exact Ready|]. split.
      * intros. eapply registration_link; [exact Client|exact Ready|left; reflexivity|eassumption].
      * split; [reflexivity|]. split; [|exact Prior].
        do 3 eexists. split; [apply in_or_app; right; left; reflexivity|exact Serve].
  - destruct (register_step i sigma own (ticked saved) M (S n) K a _ k tree pending Ready Prior)
      as (ys & N & entry & Read & Run & During & After & _ & Updated).
    pose proof (NativeCxxLogic.fetch_member _ _ F_variables _ (variables xs) System eq_refl) as Actual.
    unfold variables_at in Read. rewrite Actual in Read. injection Read as <-.
    set (r := granted i (S n) (variable_cost xs)) in *.
    set (fs := match r with
               | Normal _ => push_events a xs (variable_fields w s (Syntax.Prim op w s [x;y])) (S n)
               | Thrown _ => [Action Access; RequestAt (S n) 0 (variable_cost xs)]
               end) in *.
    exists (es ++ RequestAt n 0 (term_cost (Syntax.Prim op w s [x;y])) :: fs), N, entry.
    split; [unfold requests in *; rewrite flat_map_app, Free; unfold fs; destruct r; reflexivity|].
    split; [eapply walks_together; [exact Walk|econstructor; [exact Ask|exact Run]]|]. split.
    + intro base. apply keep_course; [|destruct r; intros [Bad|Bad]; discriminate].
      eapply course_app; [exact (Before _)|]. econstructor; [exact (Source _)|exact (proj1 (During _))].
    + split; [exact After|]. split.
      * intros. eapply registration_link; [exact Client|exact After| |eassumption].
        destruct r as [v|e]; [right; exists (appended xs (variable_fields w s (Syntax.Prim op w s [x;y])))|left];
          exact (proj1 Updated).
      * destruct r; [exact Updated|]. destruct Updated as (Eq & (b & j & ns & In & Fail) & Count).
        split; [exact Eq|]. split; [|exact Count]. exists b,j,ns.
        split; [apply in_or_app; right; right; exact In|exact Fail].
Qed.

(* A later registration or an update of another member may have
   changed the generation. Test the map contents and variable count
   instead. A failure identifies an event on this very course. *)
Definition disrupted i pi d es z a t pending N :=
  In (EndCell a) es \/
  (fetch N (divisions_field a) <> Some (map_value T_divisions (rows t)) /\
   Stable.damaging i pi d es z T_divisions (rows t) (divisions_field a)) \/
  (~registered a t N pending /\ interrupts i pi d es z a t pending).

Theorem registration_across : forall i pi sigma own h k K M c r es
    tau held entry cmd F N n a cq A B method j gq t dt g pending,
  let d := (sigma,ends k K (State M c) r) in
  let z := (tau,Running cmd F (State N n)) in
  let area := Site (divisions_field a) cq A B method j in
  client_at i (response_point (actual i) sigma own h k K r 0) d ->
  linked area h gq t dt g -> registered a t M pending ->
  source i pi d es z -> client_at i (at_host i tau held entry cmd F) z ->
  disrupted i pi d es z a t pending N \/
  (registered a t N pending /\ exists g', linked area entry gq t dt g').
Proof.
  intros i pi sigma own h k K M c r es tau held entry cmd F N n a cq A B method j gq t dt g
    pending d z area Client Link Prior Run Final.
  assert (Safe : In (EndCell a) es \/ ~In (EndCell a) es).
  { destruct (Exists_dec (fun e => e = EndCell a) es) as [Gone|Live].
    - intros [| |addr| | | | | |]; try (right; discriminate). destruct (Nat.eq_dec addr a).
      + left. now subst.
      + right. congruence.
    - rewrite Exists_exists in Gone. destruct Gone as (e & In & ->). now left.
    - right. intro Gone. apply Live. apply Exists_exists. now exists (EndCell a). }
  destruct Safe as [Gone|Live]; [left; now left|].
  pose proof (projected_view _ _ _ _ _ _ _ _ _ Client) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h).
  { destruct Client as ([_ Seen] & _). destruct r;
      cbn [d response_point ends snd turn_number done] in Seen; inversion Seen; assumption. }
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  assert (Low : a < count d).
  { destruct Prior as (xs & Read & _).
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read (caller_below _ _ _ _ _ Tidy View)) as Bound.
    destruct r; exact Bound. }
  assert (Old : NativeUnrOpaque.store_of (snd d) = Some (State M c)) by (destruct r; reflexivity).
  destruct (registered_dec a t N pending) as [Count|Lost].
  2: { left. right. right. split; [exact Lost|].
       exact (registration_path _ _ _ _ _ Run _ (State N n) _ _ _ Old eq_refl Low Live Prior Lost). }
  destruct (Stable.current_map T_divisions (rows t) (State N n) (divisions_field a) eq_refl)
    as [[g' New]|Diff].
  2: { left. right. left. split; [exact Diff|].
       exact (Stable.damage_course _ _ _ _ _ Run _ _ _ _ _ (State N n) Old eq_refl Map eq_refl Low Live Diff). }
  right. split; [exact Count|]. exists g'.
  destruct Link as (Table & Nodes & Rows & Fit & _ & Own).
  split; [exact Table|]. split; [exact Nodes|]. split; [exact Rows|]. split; [exact Fit|]. split; [|exact Own].
  pose proof (projected_view i tau (fun _ => cmd) F held entry N n (Normal (RVal VUnit)) Final) as End.
  destruct Final as (_ & (G & _ & _ & Tags) & _).
  exact (projected_map _ _ _ _ _ _ _ New End (separate_map _ _ _ _ _ _ _ Tags New Own)).
Qed.

(* Retain the source prefix. The policy spelling out actual comparator
   turns changes only digits following construction of the key. *)
Definition division_response i begin prefix base initial sigma own qs a cq A B op j gq t g key k K M c pending :=
  let p := divisions_field a in
  let site := Site p cq A B op j in
  exists pre entry ns res d h r t' dt' N g' f r' u tau fs es saved,
    let E := actual i in
    let y := invoked E sigma p (NativeKernelLinearValues.enc_key key) k K own entry in
    let b := next (client h) in
    let site' := stored_at p cq h in
    let back := response_point E tau own (at_clock saved b) k K r' (f - b) in
    let final := response_point E tau own (at_clock saved f) k K r' 0 in
    let dst := (tau, ends k K (State N f) r') in
    let delay := List.repeat Tick (f - b) in
    let events := es ++ exit_event r :: delay in
    host_walk initial pre y /\ requests pre = qs /\
    walk segment event segment_step (AtSite site y) (es ++ [exit_event r]) (AtClient site' back) /\
    host_walk back delay final /\
    through_call i begin (table_reply i u) (prefix ++ pre ++ fs) dst /\
    NativeUnrTableTurns.outside (S c) f base u /\
    Forall NativeUnrTarget.defined events /\ requests events = requests fs /\
    (forall F e, caused F fs e -> caused F events e) /\
    division_change E t (division_row key) p M g res d ns t' N g' b f r' /\
    client_at i final dst /\ linked site' (at_clock saved f) gq t' dt' g' /\
    registered a t' N pending /\ (depth t' < 2 ^ 28)%Z /\
    registration_search E A B op j cq t key M c p g res ns h r.

Definition copy_refusal i begin prefix base initial sigma own qs a area gq t dt g k K M n pending e :=
  exists es entry,
    let final := response_point (actual i) sigma own entry k K (Thrown e) 0 in
    let dst := (sigma,ends k K (State M n) (Thrown e)) in
    requests es = qs /\ host_walk initial es final /\
    through_call i begin (table_reply i base) (prefix ++ es) dst /\
    client_at i final dst /\ linked area entry gq t dt g /\
    registered a t M (S pending) /\ caused (actual i) es e.

Lemma refuse_argument : forall i begin prefix base initial start sigma own qs a area gq t dt g key k K M n pending e,
  source i (table_reply i base) begin prefix start ->
  argument_endpoint i initial start sigma own qs area gq t dt g key k K M n (Thrown e) ->
  registered a t M (S pending) ->
  copy_refusal i begin prefix base initial sigma own qs a area gq t dt g k K M n pending e.
Proof.
  intros * Before (es & saved & Paid & Run & Later & Last & Link & _ & Cause) Count.
  exists es,saved. split; [exact Paid|]. split; [exact Run|]. split.
  - apply keep_course; [|intros [Bad|Bad]; discriminate].
    eapply course_app; [exact Before|exact (proj1 (Later base))].
  - exact (conj Last (conj Link (conj Count Cause))).
Qed.

Lemma refusal_prefix : forall i begin prefix base initial sigma own qs a area gq t dt g k K M n pending e
    pre chosen,
  requests pre = [] -> host_walk initial pre chosen ->
  copy_refusal i begin (prefix ++ pre) base chosen sigma own qs a area gq t dt g k K M n pending e ->
  copy_refusal i begin prefix base initial sigma own qs a area gq t dt g k K M n pending e.
Proof.
  intros * Quiet Walk (es & saved & Cost & Run & Through & Last & Link & Count & Cause).
  exists (pre ++ es),saved. split.
  - unfold requests in *. now rewrite flat_map_app, Quiet.
  - split; [exact (walks_together _ _ _ Walk _ _ Run)|]. split; [now rewrite app_assoc|].
    split; [exact Last|]. split; [exact Link|]. split; [exact Count|].
    destruct Cause as (j & op & req & Inside & Refuse).
    exists j,op,req. split; [now apply in_or_app; right|exact Refuse].
Qed.

Definition division_after i begin prefix base sigma own h M n K a p frame t kind cur branch ret
    w s x y cq A B method j gq tree dt g pending :=
  let area := Site (divisions_field a) cq A B method j in
  let code := guard_code a p frame t kind cur branch ret in
  let initial := at_host i sigma own h code K in
  let key := quotient_key w s x y in
  let after := guard_tail a p frame t branch ret n in
  let k := division_cont after in
  let first := (S n,0,vector_copy x y) in
  let second := (key_clock n,0,quotient_copy w s x y) in
  let stack := Automatic (quotient_cell n) :: K in
  let args := quotient_in M n w s x y in
  let c := S (key_clock n) in
  match serve (actual i) (S n) 0 (vector_copy x y) with
  | Some e =>
      copy_refusal i begin prefix (factory_plan i n base) initial sigma own [first] a area gq tree dt g
        k K M (S (S n)) pending e
  | None =>
      match serve (actual i) (key_clock n) 0 (quotient_copy w s x y) with
      | Some e =>
          copy_refusal i begin prefix (factory_plan i n base) initial sigma own [first;second] a area gq tree dt g
            k stack args c pending e
      | None =>
          division_response i begin prefix (factory_plan i n base) initial sigma own [first;second]
            a cq A B method j gq tree g key k stack args c pending
      end
  end.

Lemma division_after_guard : forall i begin prefix base sigma own h M n K a p frame t kind cur branch ret
    op w s x y cq A B method j gq tree dt g pending,
  let area := Site (divisions_field a) cq A B method j in
  let code := guard_code a p frame t kind cur branch ret in
  let initial := at_host i sigma own h code K in
  let start := (sigma,Running code K (State M n)) in
  source i (table_reply i base) begin prefix start ->
  client_at i initial start -> linked area h gq tree dt g -> registered a tree M (S pending) ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  division_after i begin prefix base sigma own h M n K a p frame t kind cur branch ret
    w s x y cq A B method j gq tree dt g pending.
Proof.
  intros i begin prefix base sigma own h M n K a p frame t kind cur branch ret
    op w s x y cq A B method j gq tree dt g pending area code initial start
    Before Seen Link Count Read Ty X Y.
  destruct (registered_arguments i sigma own h code K M n a tree (S pending) w s x y Seen Count)
    as [First Second].
  destruct (division_arguments i sigma own h M n K a p frame t kind cur branch ret
    op w s x y cq A B method j gq tree dt g Seen Link Read Ty X Y) as [Fit [_ Args]].
  destruct Args as (head & cmd & ready & Quiet & FirstWalk & Choice & Args).
  set (chosen := at_host i sigma own ready cmd K).
  set (selected := (sigma,Running cmd K (State M (S n)))).
  assert (ToChoice : source i (table_reply i (factory_plan i n base)) begin (prefix ++ head) selected).
  { eapply course_app; [|exact (Choice base)].
    destruct (course_interval _ _ _ _ _ Before ltac:(intros [Bad|Bad]; discriminate)) as (_ & _ & Shift).
    apply Shift. intros q Bound. unfold table_reply, reply_at. cbn [NativeCxxOrderBridge.turning turn].
    change (count begin <= q < n) in Bound.
    unfold factory_plan. rewrite (proj2 (Nat.eqb_neq q n) ltac:(lia)). reflexivity. }
  unfold division_after.
  destruct (serve _ (S n) _ _) as [err|] eqn:One.
  { eapply refusal_prefix; [exact Quiet|exact FirstWalk|].
    eapply refuse_argument; [exact ToChoice|exact Args|exact Count]. }
  unfold granted in Args. destruct (serve _ (key_clock n) _ _) as [err|] eqn:Two.
  { eapply refusal_prefix; [exact Quiet|exact FirstWalk|].
    eapply refuse_argument; [exact ToChoice|exact Args|exact Second]. }
  destruct (registered_walk i chosen selected sigma own _ a cq A B method j gq tree dt g
    _ _ _ _ _ pending Args Fit Second (factory_plan i n base))
    as (pre & old & ns & res & d & st & r & tree' & dt' & N & g' & f & r' & u & tau & fs & es & saved &
        Walk & Costs & Run & Delay & Through & Out & Rest).
  exists (head ++ pre),old,ns,res,d,st,r,tree',dt',N,g',f,r',u,tau,fs,es,saved.
  split; [exact (walks_together _ _ _ FirstWalk _ _ Walk)|].
  split; [unfold requests in *; now rewrite flat_map_app,Quiet|].
  split; [exact Run|]. split; [exact Delay|].
  split; [|exact (conj Out Rest)]. apply keep_course; [|destruct r'; intros [Bad|Bad]; discriminate].
  replace (prefix ++ (head ++ pre) ++ fs) with ((prefix ++ head) ++ pre ++ fs) by now rewrite !app_assoc.
  eapply course_app; [|exact (proj1 Through)].
  destruct (course_interval _ _ _ _ _ ToChoice ltac:(intros [Bad|Bad]; discriminate)) as (_ & _ & Shift).
  apply Shift. intros q Bound. unfold table_reply, reply_at. cbn [NativeCxxOrderBridge.turning turn].
  rewrite Out; [reflexivity|]. left. change (count begin <= q < S n) in Bound.
  unfold key_clock,quotient_cell,arg_cell. lia.
Qed.

(* Either allocation at the registration site may fail. On success
   consider every subsequent path to the guard on this primitive. The
   trace from before the registration is retained through the two copy
   sites, the comparisons, table update or exception, and return. *)
Definition registration_flow i begin prefix base sigma own h M n K a index key frame t ty factors k
    xs w s op x y cq A B method j gq tree dt pending :=
  let c := register_code a index key frame t ty factors k in
  let initial := at_host i sigma own h c K in
  let area := Site (divisions_field a) cq A B method j in
  let u := Syntax.Prim op w s [x;y] in
  let '(f,r,qs) := registration_result i n xs u in
  exists es N entry g,
    let dst := (sigma,ends k K (State N f) r) in
    let last := response_point (actual i) sigma own entry k K r 0 in
    requests es = qs /\ host_walk initial es last /\
    through_call i begin (table_reply i base) (prefix ++ es) dst /\
    client_at i last dst /\ linked area entry gq tree dt g /\
    match r with
    | Thrown e => N = M /\ caused (actual i) es e /\ registered a tree N pending
    | Normal _ =>
        assign true M (variables_at a) (appended xs (variable_fields w s u)) = Some N /\
        registered a tree N (S pending) /\
        forall gap tau held saved H d F p local scope kind cur branch ret,
        let guard := guard_code a p local scope kind cur branch ret in
        let z := (tau,Running guard F (State H d)) in
        source i (table_reply i base) dst gap z ->
        client_at i (at_host i tau held saved guard F) z ->
        fetch H p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
        disrupted i (table_reply i base) dst gap z a tree (S pending) H \/
        exists g', division_after i begin (prefix ++ es ++ gap) base tau held saved H d F a p local
          scope kind cur branch ret w s x y cq A B method j gq tree dt g' pending
    end.

Theorem register_division : forall i base rho owned old resume stack P b result prefix
    sigma own h M n K a index key frame t ty factors k xs con dis w s op x y
    cq A B method j gq tree dt g pending,
  let begin := (rho,ends resume stack (State P b) result) in
  let before := response_point (actual i) rho owned old resume stack result 0 in
  let area := Site (divisions_field a) cq A B method j in
  let c := register_code a index key frame t ty factors k in
  let start := (sigma,Running c K (State M n)) in
  let initial := at_host i sigma own h c K in
  client_at i before begin -> linked area old gq tree dt g -> registered a tree P pending ->
  source i (table_reply i base) begin prefix start -> client_at i initial start ->
  fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (enc_system xs con dis) ->
  fetch M ty = Some (type_value w s) ->
  fetch M (NativeCxxValue.member key F_term) = Some (enc_of_term (Syntax.Prim op w s [x;y])) ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  disrupted i (table_reply i base) begin prefix start a tree pending M \/
  registration_flow i begin prefix base sigma own h M n K a index key frame t ty factors k
    xs w s op x y cq A B method j gq tree dt pending.
Proof.
  intros i base rho owned old resume stack P b result prefix
    sigma own h M n K a index key frame t ty factors k xs con dis w s op x y
    cq A B method j gq tree dt g pending begin before area c start initial
    Previous Link Count Steps Client System Ty Term OK X Y.
  destruct (registration_across i _ rho owned old resume stack P b result prefix
      sigma own h c K M n a cq A B method j gq tree dt g pending Previous Link Count Steps Client)
    as [Bad|[Prior [g0 Here]]]; [now left|right].
  pose proof (register_variable i sigma own h M n K a index key frame t ty factors k
    xs con dis w s op x y tree pending Client Prior System Ty Term
    (proj2 (quotient_fits _ _ _ _ OK X Y))) as Registered.
  unfold registration_flow.
  destruct (registration_result i n xs (Syntax.Prim op w s [x;y])) as [[f r] qs].
  destruct Registered as (es & N & entry & Paid & Run & Through & End & Preserve & Kept).
  destruct (Preserve cq A B method j gq dt g0 Here) as [g1 Ready].
  exists es,N,entry,g1. split; [exact Paid|]. split; [exact Run|]. split.
  { apply keep_course; [|destruct r; intros [Bad|Bad]; discriminate].
    eapply course_app; [exact Steps|exact (proj1 (Through base))]. }
  split; [exact End|]. split; [exact Ready|]. destruct r as [v|e]; [|exact Kept].
  destruct Kept as [Put Fresh]. split; [exact Put|]. split; [exact Fresh|].
  intros gap tau held saved H d F p local scope kind cur branch ret Next Seen Read.
  destruct (registration_across i _ sigma own entry k K N f (Normal v) gap
      tau held saved (guard_code a p local scope kind cur branch ret) F H d a cq A B method j gq tree dt g1 (S pending)
      End Ready Fresh Next Seen) as [Bad|[Current [g2 Later]]]; [now left|right].
  exists g2. refine (division_after_guard i begin _ base tau held saved H d F a p local scope
    kind cur branch ret op w s x y cq A B method j gq tree dt g2 pending _ Seen Later Current Read OK X Y).
  eapply course_app; [exact Steps|]. eapply course_app; [exact (proj1 (Through base))|exact Next].
Qed.

(* The first use starts at the real declaration. A later successful
   registration on the empty table needs no count or link hypothesis.
   An oversized vector cannot be granted an append at any clock. *)
Theorem first_registration : forall i rho owned old resume finish stack P b pc pl ps goal facts
    mode current q first count fc fl,
  let run := declaring_builder pc pl ps goal facts mode current resume finish in
  let start := (rho,Running run stack (State P b)) in
  let initial := at_host i rho owned old run stack in
  owed i -> client_at i initial start ->
  fetch P pc = Some (VObj C_Context fc) ->
  fetch P ps = Some (VSpan q first count) ->
  fetch P pl = Some (VObj C_CoreLimits fl) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S b))) in
  let after := born v (State P a) in
  let call := builder_live pc pl ps goal facts resume finish (at_cell a) in
  let frames := Automatic a :: stack in
  let begin := (rho,Running call frames after) in
  let area := first_site a in
  exists es entry,
    let final := at_host i rho owned entry call frames in
    host_walk initial es final /\
    (forall pi, through_call i start pi es begin) /\ client_at i final begin /\
    forall base prefix sigma own h M n K index key frame t ty factors k xs con dis w s op x y,
    let c := register_code a index key frame t ty factors k in
    let at_reg := (sigma,Running c K (State M n)) in
    source i (table_reply i base) begin prefix at_reg ->
    client_at i (at_host i sigma own h c K) at_reg ->
    fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (enc_system xs con dis) ->
    fetch M ty = Some (type_value w s) ->
    fetch M (NativeCxxValue.member key F_term) = Some (enc_of_term (Syntax.Prim op w s [x;y])) ->
    Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
    registration_flow i begin prefix base sigma own h M n K a index key frame t ty factors k
      xs w s op x y (slot area) (local_store area) (node_store area)
      (call_number area) (claim_number area) 0 Leaf [] 0 \/
    (fetch M (divisions_field a) <> Some (map_value T_divisions []) /\
     Stable.damaging i (table_reply i base) begin prefix at_reg T_divisions [] (divisions_field a)) \/
    (forall clock, exists e, serve (actual i) clock 0 (variable_cost xs) = Some e).
Proof.
  intros i rho owned old resume finish stack P b pc pl ps goal facts mode current q first count fc fl
    run start initial Ow Client Ctx Span Lim v a after call frames begin area.
  destruct (counted_birth i rho owned old resume finish stack P b pc pl ps goal facts mode current
    q first count fc fl Client Ctx Span Lim) as (es & entry & Walk & Through & At & Link & Count).
  exists es,entry. split; [exact Walk|]. split; [exact Through|]. split; [exact At|].
  intros base prefix sigma own h M n K index key frame t ty factors k xs con dis w s op x y
    c at_reg Steps Seen System Ty Term OK X Y.
  destruct (register_division i base rho owned entry (fun _ => call) frames (memory after) (next after)
    (Normal (RVal VUnit)) prefix sigma own h M n K a index key frame t ty factors k xs con dis w s op x y
    (slot area) (local_store area) (node_store area) (call_number area) (claim_number area)
    0 Leaf [] 0 0 At Link Count Steps Seen System Ty Term OK X Y) as [[End|[Damage|[Lost _]]]|Flow].
  - destruct At as (_ & (G & Lead & _) & _).
    destruct (Stable.retired_along _ _ _ _ _ Steps _ a Ow Lead (or_introl End)) as [_ Gone].
    unfold fetch in System. change (root (NativeCxxValue.member (at_cell a) F_system_)) with a in System.
    destruct (lookup a M) eqn:Here; [|discriminate].
    exfalso. apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)).
  - right. now left.
  - right. right. intro clock. destruct (serve (actual i) clock 0 (variable_cost xs)) eqn:Grant.
    + eexists. reflexivity.
    + exfalso. apply Lost. exists xs. split.
      * exact (NativeCxxLogic.fetch_member _ _ F_variables _ (variables xs) System eq_refl).
      * split; [apply Nat.le_0_l|]. pose proof (variable_grant _ _ _ Grant).
        change (Z.of_nat (List.length xs) <= difference_max)%Z. lia.
  - now left.
Qed.
