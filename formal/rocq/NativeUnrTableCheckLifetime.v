(* Lifetime of check_under's facts buffer at a routed table request.
   Restoration of its visible vector and release of its storage are
   separate from retiring the automatic cell. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelInterface NativeKernelCertificate NativeArithmeticCertificate
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrScope
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableClientPath NativeUnrTableRouting NativeUnrTableOrigin NativeUnrTableAlive
  NativeUnrTableReceivers NativeUnrTableOwnership NativeUnrTableRevisit NativeUnrTableBuilderFrame
  NativeUnrTableRowAccess NativeUnrTableSumRequest NativeUnrTableSumCalls NativeUnrTableBufferFrame
  NativeUnrTableSorted NativeUnrTableSystemResume NativeUnrTableRequests NativeUnrTableCheckSum NativeUnrTableCheckRoot NativeUnrTableCheckArithmetic.
From CppL Require NativeCxxLogic NativeKernelTrees NativeKernelFactObjects NativeKernelCheckLin
  NativeUnrSource NativeUnrRun NativeUnrBufferClient NativeUnrBufferFactSource NativeUnrBufferHost
  NativeUnrBufferEndpoint NativeUnrTableStable NativeUnrTableArguments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation scope := NativeUnrBufferFactSource.under_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation check_kind := (ByValue (RExp RUnit (RClass C_Rejection))).
Local Abbreviation under := (NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks scope check_kind None).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).
From CppL Require Import NativeUnrBufferSource NativeUnrBufferContracts NativeUnrBufferJoin.
From CppL Require NativeUnrBufferEnd NativeUnrBufferBound NativeUnrBufferCalls NativeUnrBufferSize NativeUnrBufferAgreement.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).

Lemma destroy_route : forall E sigma own h k K a t xs,
  H.tidy E own h -> fetch (memory (src own h)) (at_cell a) = Some (VVec t xs) ->
  exists events new out,
    host_walk (E,(sigma,H.PRunning (Invoke 88 [RLoc (at_cell a)] k) K own h)) events
      (E,(sigma,H.PRunning (k (RVal VUnit)) K new out)) /\ src new out = src own h.
Proof.
  intros E sigma own [[M c] A0 [B0 u] op q] k K a t xs.
  set (h := HStore (State M c) A0 (State B0 u) op q).
  intros Tidy Read.
  assert (Outside : table_member 88 = false) by (vm_compute;reflexivity).
  pose proof NativeUnrBufferEnd.death_marked as Mark.
  destruct (own a) eqn:Own.
  2: { exists [Action Control;Action Control],own,h. split;[|reflexivity].
       assert (Whole : H.whole own (at_cell a) = false) by (unfold H.whole;cbn [root at_cell];now rewrite Own).
       assert (Member : join own 88 [RLoc (at_cell a)] = H.JOutside).
       { unfold join. rewrite Mark. cbn [NativeUnrBufferEnd.death NativeUnrMarks.mark_role]. now rewrite Whole. }
       econstructor.
       { unfold non_table_step,B.stepP,B.advance,H.ppace.
         cbn [at_table calls_table snd fst H.pstep H.pperform H.parranges]. rewrite Outside,Member. reflexivity. }
       rewrite (NativeUnrBufferCalls.entered_member _ _ _ Mark). econstructor;[reflexivity|constructor]. }
  assert (Whole : H.whole own (at_cell a) = true) by (unfold H.whole;cbn [root at_cell];now rewrite Own).
  destruct (NativeUnrBufferSize.held_cell _ _ _ _ Tidy Whole)
    as [Bad|(t' & g & data & seq & cap & Buffer & Visible)].
  { rewrite Read in Bad. discriminate. }
  rewrite Read in Visible. injection Visible as <- <-. cbn [root at_cell] in Buffer.
  pose proof (NativeUnrBufferEnd.destroyed E own t a g data xs cap M c A0 B0 u op q Tidy Own Buffer)
    as [_ View].
  destruct (NativeUnrBufferBound.ends _ _ _ _ _
    (destructor_contract E t a g data xs cap M c A0 B0 u op q Buffer))
    as (gs & ns & h' & res & Run & _ & -> & -> & Eq).
  set (m := H.Pending 88 [RLoc (at_cell a)] k K own h).
  set (v0 := NativeUnrBufferMachine.header kernel_anatomy t data (List.length xs) cap).
  assert (Joint : H.joint_of (member E) m =
    H.Joint (NativeUnrBufferSource.member_call kernel_anatomy 88 false false false (at_cell a) [] BReturn) (room_of v0)
      (fun h' _ => Some (RVal VUnit, without own a, replaced a (NativeUnrBufferMachine.shown kernel_anatomy B0 v0) h'))).
  { unfold H.joint_of,m. cbn [H.p_held H.p_store H.p_index H.p_args]. unfold member.
    rewrite Mark. cbn [root at_cell]. rewrite (proj1 Buffer).
    cbn [NativeUnrBufferEnd.death NativeUnrMarks.mark_role]. rewrite header_parts_header. reflexivity. }
  assert (Member : join own 88 [RLoc (at_cell a)] = H.JMember).
  { unfold join. rewrite Mark. cbn [NativeUnrBufferEnd.death NativeUnrMarks.mark_role]. now rewrite Whole. }
  rewrite Eq in Run. exists (Action Control :: gs ++ [Action Control]),(without own a). eexists.
  split;[|exact View]. refine (Move _ _ _ _ _ _ _ _ _ (inside_restored E sigma m _ gs [] _ _ (RVal VUnit) _ _ Run _)).
  - unfold non_table_step,B.stepP,B.advance,H.ppace.
    cbn [at_table calls_table snd fst H.inside H.pstep H.pperform H.parranges].
    rewrite Outside,Member. change (member E own h 88 [RLoc (at_cell a)]) with (H.joint_of (member E) m).
    now rewrite Joint.
  - rewrite Joint. reflexivity.
Qed.

Definition finish_facts a (ret : control -> command) c :=
  Leave (Enter Noexcept (Invoke 88 [RLoc (at_cell a)] (fun _ => Leave (Leave (ret c))))).
Definition facts_frame a K := NativeUnrBufferFactSource.cleanup (at_cell a) :: Automatic a :: K.

Lemma facts_continuation : forall env a tail ret v,
  NativeUnrBufferFactSource.following env (at_cell a) tail ret v =
  tail (NativeUnrBufferFactSource.with_facts env (at_cell a)) (finish_facts a ret).
Proof. reflexivity. Qed.

Lemma finish_buffer : forall i tau own h a ret K result t xs M n,
  let send := fun v => finish_facts a ret (CReturn v) in
  let first := response_point (actual i) tau own h send (facts_frame a K) result 0 in
  let leave := fun v => Leave (ret (CReturn v)) in
  client_at i first (tau,ends send (facts_frame a K) (State M n) result) ->
  fetch M (at_cell a) = Some (VVec t xs) ->
  exists events new out,
    host_walk first events (response_point (actual i) tau new out leave (Automatic a :: K) result 0) /\
    a < next (src new out).
Proof.
  intros * Here Read.
  pose proof (response_below i tau own h send (facts_frame a K) M n result Here) as Low.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as Lt.
  assert (Image : H.tidy (actual i) own h /\ src own h = State M n).
  { destruct Here as ([_ Shown] & _). destruct result;cbn [first ends response_point snd] in Shown;
      inversion Shown;subst;now split. }
  destruct Image as [Tidy View].
  assert (Fetch : fetch (memory (src own h)) (at_cell a) = Some (VVec t xs)) by now rewrite View.
  destruct result as [v|e].
  - destruct (destroy_route (actual i) tau own h (fun _ => Leave (leave v)) (Noexcept :: Automatic a :: K)
      a t xs Tidy Fetch) as (es & new & out & Body & Same).
    exists (Action Control :: Action Control :: es ++ [Action Control]),new,out.
    split;[|rewrite Same,View;exact Lt].
    econstructor;[reflexivity|]. econstructor;[reflexivity|].
    refine (NativeUnrTableArguments.walks_together _ _ _ Body _ _ _). econstructor;[reflexivity|constructor].
  - destruct (destroy_route (actual i) tau own h (fun _ => Cleaned) (Unwinding e :: Automatic a :: K)
      a t xs Tidy Fetch) as (es & new & out & Body & Same).
    exists (Action Destroy :: es ++ [Action Destroy]),new,out.
    split;[|rewrite Same,View;exact Lt]. econstructor;[reflexivity|].
    refine (NativeUnrTableArguments.walks_together _ _ _ Body _ _ _). econstructor;[reflexivity|constructor].
Qed.

(* The next table call cannot still see an automatic that the final
   continuation has just removed, including during exception unwinding. *)
Lemma left_before_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post x tau own h K a k answer r b site u rho cmd J held mem,
  let leave := fun v => Leave (k v) in
  let first := response_point (actual i) tau own h leave (Automatic a::K) answer 0 in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  on_client x first -> a < next (src own h) ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  ~ In a (map fst (memory (src held mem))).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail At Lt End Table Live.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (client_match _ _ _ Tail first At ltac:(destruct answer;reflexivity) _ Call)
    as (e & y & q & rest & Cut & Step & After & (record & AtY) & Move).
  assert (Event : e = EndCell a).
  { destruct answer;unfold B.stepP,B.advance,H.ppace in Move;
      cbn [first leave response_point turn_number NativeUnrLibrary.done fst snd H.pstep H.pperform H.punwind H.parranges] in Move;
      destruct (NativeUnrBufferClient.retired a h);[now injection Move| |now injection Move|].
    all: injection Move as _ <-;
      destruct (client_match _ _ _ After _ (ex_intro _ record AtY) eq_refl _ Call)
        as (? & ? & ? & ? & _ & _ & _ & _ & Impossible);discriminate. }
  subst e.
  destruct (client_state _ _ _ _ Start first At) as (flag & st & m & Shape).
  assert (Len : List.length prefix < List.length es) by (rewrite Split,Cut,length_app;cbn [List.length];lia).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  destruct x as [raw v],y as [saved w]. cbn [snd] in Shape. subst v.
  destruct m as [|m].
  2: { destruct View as [_ (E & picks & active & frame & op & frames & bits & Eq & _)].
       destruct answer;discriminate. }
  assert (Observe : B.observes i first d) by exact (proj1 View).
  assert (Old : a < count d).
  { rewrite (B.on_time _ _ _ Observe).
    destruct answer;exact Lt. }
  destruct (NativeUnrTableAlive.taken _ _ _ _ _ _ _ _ _ Ready Past View Step
    (Earlier _ _ _ _ _ Len Start Past View)) as (fs & state & Path & Next & Quiet).
  assert (Gone : NativeUnrTableStable.retired a (snd state)).
  { refine (end_event i init pi first d a q fs state Ready Past Observe _ Move Path _).
    - destruct answer;reflexivity.
    - intros Nil. pose proof (proj2 (Quiet Nil)) as Small.
      change (A.below (fst w) (A.outside flag st first)) in Small. unfold A.below in Small.
      change (snd (A.active (fst w)) = AtClient record q) in AtY.
      rewrite AtY in Small. destruct Small as (E & x & y & InP & _).
      destruct answer;discriminate. }
  destruct (continued _ _ _ _ _ _ _ Ready Past Path) as [Le [theta Moved]].
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ After _ _ _
    (one_more _ _ _ _ _ Start Step) ltac:(rewrite Split,Cut,!length_app;cbn [List.length];lia)
    Moved Next) as (plan & final & _ & Seen & Kept).
  enough (Alive : ~ NativeUnrTableStable.retired a (snd final)) by
    exact (proj1 (Kept a (Nat.lt_le_trans _ _ _ Old Le) Alive) Gone).
  rewrite End in Seen. rewrite (running_source i rho held mem cmd J final (proj1 Seen)).
  intros [_ Absent]. exact (Absent Live).
Qed.

(* A caller still holding the facts buffer rules out table calls by
   subsequent code in the parent, regardless of the checker result. *)
Definition live_arithmetic i init es z R0 cmd held mem :=
  exists prefix post previous armed entry replies sigma own h k ret K env pc a goal pl l R U V W X
      ds limits G assumptions facts proof P t ty A ar p r b site u rho J,
  let M := memory (src own h) in
  let c := under env translate_block k (finish_facts a ret) in
  let first := at_host i sigma own h c (facts_frame a K) in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post /\ runs (initial i init) prefix x /\ runs x post z /\
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) /\ at_table dest = true /\
  fact_names i env /\ assoc "context" env = Some (LRef R pc) /\
  assoc "facts" env = Some (LObj U (at_cell a)) /\
  assoc "proposition" env = Some (LRef V goal) /\
  assoc "limits" env = Some (LRef W pl) /\
  assoc "locals" env = Some (LRef X (at_cell l)) /\
  assoc "arithmetic" env = Some (LObj A ar) /\ fetch M ar = Some (VPtr (Some p)) /\
  fetch M p = Some (arithmetic_payload facts proof) /\
  fetch M (at_cell a) = Some (VVec t (NativeKernelFactObjects.statements facts)) /\
  fetch M (at_cell l) = Some (VVec ty (map enc_ty (rev G))) /\
  NativeKernelInterface.context_at M (RLoc pc) ds /\ limits_at M (RLoc pl) limits /\
  fetch M goal = Some (enc_of_prop P) /\
  NativeKernelTrees.prop_fits P /\ fits_size (List.length G) /\ every NativeKernelTrees.ty_fits G /\
  fits_evid (NELin facts proof) /\ Forall (NativeKernelCheckLin.fact_ok ds limits G assumptions) facts /\
  R0 = fst r /\ In a (map fst (memory (src held mem))).

Lemma live_arithmetic_read : forall i init es z R cmd held mem,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  live_arithmetic i init es z R cmd held mem ->
  row_origin i init (List.length es) R cmd (src held mem) \/ (builder_at_request i init es z held mem cmd /\ pending_builder i init es z held mem).
Proof.
  intros * Ready Ow Fit Earlier Prior
    (prefix & post & previous & armed & entry & replies & sigma & own & h & k & ret & K & env &
     pc & a & goal & pl & l & R' & U & V & W & X & ds & limits & G & assumptions & facts & proof &
     P & t & ty & A0 & ar & p & r & b & site & u & rho & J & Split & Start & Tail & End & Table &
     Names & C & A & Q & L & S0 & Arith & Ptr & Value & Values & Binders & Context & Limits & Goal &
     Valid & Size & Types & Fits & Checked & -> & Live).
  destruct (arithmetic_until_return i init es z Ready Ow Fit Earlier Prior
    prefix post previous armed entry replies sigma own h k (finish_facts a ret) (facts_frame a K)
    env pc a goal pl l R' U V W X ds limits G assumptions facts proof P t ty A0 ar p r b site u rho cmd J held mem
    Split Start Tail End Table Names C A Q L S0 Arith Ptr Value Values Binders Context Limits Goal Valid Size Types Fits Checked)
    as [Origin|[Build|(trace & back & tail & picks & saved & clock & result & Cut & Run & Rest & On & Seen & _)]].
  - now left.
  - now right.
  - destruct (finish_buffer i picks own saved a ret K result t _ _ clock Seen Values)
      as (events & new & out & Walk & Lt).
    assert (Call : calling (snd z) = Some (at_host i rho held mem cmd J)).
    { rewrite End. cbn [snd]. unfold calling. cbn [fst snd A.active]. now rewrite Table. }
    destruct (to_next_call _ _ _ Walk _ _ _ _ Rest On Call)
      as (mid & suffix & Parts & Head & After & At).
    exfalso. refine (left_before_request i init es z Ready Ow Fit Earlier
      ((prefix ++ trace) ++ events) suffix mid picks new out K a (fun v => ret (CReturn v)) result
      r b site u rho cmd J held mem _ _ After At Lt End Table Live).
    + now rewrite Split,Cut,Parts,!app_assoc.
    + exact (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Start Run) Head).
Qed.

Lemma live_arithmetic_request : forall i init es z R cmd held mem,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  live_arithmetic i init es z R cmd held mem ->
  row_origin i init (List.length es) R cmd (src held mem) \/ builder_at_request i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier Prior Live.
  destruct (live_arithmetic_read i init es z R cmd held mem Ready Ow Fit Earlier Prior Live)
    as [Done|[Build _]];[now left|now right].
Qed.

Local Abbreviation past_to i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

(* At an active linear check the source case split now needs the
   builder branch only. A complete return before the call is impossible. *)
Theorem table_with_arithmetic :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> (at_table p = true -> needs_caller i init es z cmd s) ->
   (live_arithmetic i init es z (fst r) cmd own h ->
      row_origin i init n (fst r) cmd s \/ builder_at_request i init es z own h cmd) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply checker_induction.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request More).
  exact (live_arithmetic_request i init es z (fst r) cmd own h Ready
    (proj1 (proj2 View)) (proj1 (proj2 (proj2 View))) Earlier Prior).
Qed.
