(* A checker owns one automatic across the recursive call. Its release
   identifies the physical reply, including the exception path. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import Certificate NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelInterface NativeKernelEncoding NativeKernelObjects
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive
  NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferMachine NativeUnrBufferHost
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTablePickedHost NativeUnrTablePicks
  NativeUnrTableLoan NativeUnrTableAlive NativeUnrTableClientPath.
From CppL Require NativeCxxLogic NativeKernelLogic NativeKernelRefutes NativeKernelCertificate NativeKernelContradiction
  NativeUnrCalls NativeUnrRun NativeUnrMarks NativeUnrSource NativeUnrTableTree NativeUnrTableCheckSum
  NativeUnrTableCheckRoot NativeUnrTablePathReturn NativeUnrTablePickedDivisions
  NativeUnrTableStack NativeUnrTableRouting NativeUnrTableSorted NativeUnrTablePosted
  NativeUnrBufferEndpoint NativeUnrBufferSource NativeUnrTableEndpoint NativeUnrRealize
  NativeCxxOrderBridge NativeUnrCheckHistory NativeUnrDefinitionLoads NativeUnrCheckLoads
  NativeUnrTablePathSingleton NativeUnrCheckResume NativeUnrTableReceivers NativeUnrTableBufferFrame
  NativeUnrTableBuilder NativeUnrCheckCaller.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module Root := NativeUnrTableCheckRoot.
Module Sum := NativeUnrTableCheckSum.

Lemma depth_report : forall E M a ps q pl sys v cert L,
  let N := Root.checker_store M a ps pl (constraints sys) in
  NativeCxxLogic.below a M -> fetch M ps = Some v -> system_object sys v ->
  fetch M q = Some (enc_certificate cert) -> fetch M pl = Some (enc_limits L) ->
  system_fits sys -> fits_certificate cert -> limits_fit L ->
  exists cell d result,
    S a <= d /\ Root.refutes_answer sys cert result /\
    NativeUnrTablePickedDivisions.reports E (Sum.depth_call a q (KI 32) 0)
      (State N (S a)) (fun _ => True) (State ((a,cell)::M) d) result.
Proof.
  intros * Low Sys Shape Cert Limit Size Valid Good.
  assert (Bound : NativeCxxLogic.below (S a) N).
  { apply NativeCxxLogic.below_cons;[exact (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _))|lia]. }
  assert (Ext : NativeCxxLogic.extends M N).
  { eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|exact Low|lia]. }
  pose proof Size as (_ & Len & Safe & _).
  pose proof (NativeKernelRefutes.check_all (NativeUnrRun.choosing_as E) cert sys v L ps pl a q
    (constraints sys) 0 0 0 M N (S a) Bound Ext Low
    ltac:(unfold N,Root.checker_store;cbn [lookup];rewrite Nat.eqb_refl;reflexivity)
    Sys Shape Size Limit Good Cert Valid Safe Len ltac:(cbn;lia) (Nat.le_0_l _)) as Check.
  pose proof (NativeKernelLogic.wp_alike _ _ _ _ _ _ _
    (NativeKernelRefutes.check_from_zero (NativeUnrRun.choosing_as E) (at_cell a) q) Check)
    as ([[P d] x|[P d] e| |] & (depth & Run) & Post);try contradiction.
  1: { destruct Post as [Le [(g & nodes & _ & Eq) Answer]].
    cbn [memory] in Eq. unfold N,Root.checker_store in Eq. rewrite NativeUnrTableTree.update_cons_eq in Eq.
    subst P. exists (Cell g (NativeKernelContradiction.checker_object ps pl (constraints sys) nodes)),d,(Normal x).
    split;[exact Le|]. split;[intros r Id;injection Id as <-;exact Answer|]. shelve. }
  1: { destruct Post as [Le [[cell Eq] _]].
    cbn [memory] in Eq. unfold N,Root.checker_store in Eq. rewrite NativeUnrTableTree.update_cons_eq in Eq.
    subst P. exists cell,d,(Thrown e).
    split;[exact Le|]. split;[intros r Id;discriminate|]. shelve. }
  Unshelve.
  all: specialize (Run depth (le_n _)).
  all: pose proof (NativeUnrRun.kernel_entered E depth depth 315 0%N
    [RLoc (at_cell a);RLoc q;RVal (VInt (KI 32) 0)] (State N (S a))) as Enter.
  all: change (NativeUnrRealize.reaches E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    (kernel (NativeUnrRun.choosing_as E) 315 [RLoc (at_cell a);RLoc q;RVal (VInt (KI 32) 0)] depth (State N (S a)))
    (Sum.depth_call a q (KI 32) 0) (State N (S a))) in Enter.
  all: change (certificate_function "Checker::check"%string 0) with 315%positive in Run;
    rewrite Run in Enter;intros k K; eapply leads_weaken;[exact (Enter k K)|intros;exact I].
Qed.

(* Isolate the checked body with a return to the empty stack. A trace
   of ordinary commands can be replayed under the actual caller. *)
Module D := NativeUnrDefinitionLoads.
Module History := NativeUnrCheckHistory.
Module Route := NativeUnrTableRouting.
Module Posted := NativeUnrTablePosted.
Module Client := NativeUnrBufferEndpoint.
Module Endpoint := NativeUnrTableEndpoint.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,PRunning cmd K own h)) : Client.point).
Local Abbreviation physical i tau own h x :=
  ((actual i,(tau,replay own h x)) : Client.point).
Local Abbreviation on_client y p :=
  (exists s, snd (Endpoint.active (fst (snd y))) = AtClient s p).
Local Abbreviation runs := (walk Route.point event Route.stepP).
Local Abbreviation closure i := (D.captured_lambda_at_in true false false i).
Local Abbreviation kept i := (D.retained_at_in true false false false i (closure i)).
Local Abbreviation move E := (NativeUnrMachine.step E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open).

Definition initial_frame k K x y :=
  exists j args s, x = Running (Invoke j args Return) [] s /\ y = Running (Invoke j args k) K s.
Definition linked k K x y := initial_frame k K x y \/ History.after_step k K x y.

Lemma aligned_step : forall k K x y E e u,
  linked k K x y -> client_command x -> (forall pick, move E pick x = Some (e,u)) ->
  live_client u ->
  (initial_frame k K x y \/ History.inside k K x y) /\
  exists v, client_command y /\ (forall pick, move E pick y = Some (e,v)) /\ linked k K u v.
Proof.
  intros * Link Plain Step Live.
  destruct Link as [First|Progress].
  2: inversion Progress as [cur dst Body|s r|s err];subst.
  - split;[now left|]. destruct First as (j & args & s & -> & ->).
    specialize (Step 0). injection Step as <- <-.
    eexists. split;[exact Plain|]. split;[intros;reflexivity|]. right.
    apply History.More. exact (History.InBody k K _ [] _).
  - split;[now right|].
    destruct (History.same_step E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open k K x y Body
      0 e u (Step 0) ltac:(intros ->;contradiction) ltac:(intros ->;contradiction))
      as (v & One & Next).
    assert (Outside : client_command y).
    { inversion Body as [c L s|];subst;[destruct c|];exact Plain. }
    exists v. split;[exact Outside|]. split;[|now right].
    intros pick. destruct y as [c F t| |];[|exact One|contradiction].
    pose proof (proj1 (client_outside _ _ _ (proj1 Outside))) as Quiet.
    destruct c;exact One || discriminate Quiet.
  - specialize (Step 0). injection Step as <- <-. contradiction.
  - specialize (Step 0). injection Step as <- <-. contradiction.
Qed.

Lemma no_read : forall i R b site policy tau place f J own h,
  let c := Load place f in let p := at_host i tau own h c J in
  let z := ((R,(Endpoint.Point (b,AtClient site p) p [] policy,0)) : Route.point) in
  forall v l term, fetch (memory (src own h)) place = Some v ->
  Route.expression_load place v = Some (l,term) ->
  forall k K x y sigma held mem,
  (initial_frame k K x y \/ History.inside k K x y) -> kept i x ->
  Client.client_at i (physical i sigma held mem y) (sigma,y) ->
  on_client z (physical i sigma held mem y) -> False.
Proof.
  intros * Read Demand. intros * Link Safe [[_ Image] _] [old Eq].
  change (AtClient site p = AtClient old (physical i sigma held mem y)) in Eq.
  destruct Link as [(j & args & s & -> & ->)|Body];[discriminate Eq|].
  inversion Body as [cmd F t|];subst;try discriminate Eq.
  unfold p,c in Eq. injection Eq as _ <- <- _ <- <-.
  inversion Image;subst.
  destruct Safe as [[Visible _] [_ [Heap _]]].
  exact (D.no_expression _ _ _ _ _ (D.get_local _ _ _ _ Heap Visible Read) Demand).
Qed.

Lemma linked_live : forall k K x y, linked k K x y -> live_client y.
Proof.
  intros * [(j & args & s & _ & ->)|Progress];[exact I|].
  inversion Progress as [start finish Frame| |];subst;try exact I.
  inversion Frame;exact I.
Qed.

Lemma client_kept : forall i x es y, client_trace (actual i) x es y ->
  kept i x -> kept i y.
Proof.
  intros * Run Safe.
  assert (Path : client_trace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) x es y).
  { assert (Eq : NativeCxxOrderBridge.turning (actual i) (turn (actual i)) = actual i)
      by (destruct (actual i);reflexivity). rewrite Eq. exact Run. }
  exact (NativeUnrCheckLoads.coefficient_course _ _ _ _ _
    (trace_course _ _ _ _ _ Path (fun _ => 0)) Safe).
Qed.

Lemma follow_passage : forall i R b site policy tau place f J own h,
  let c := Load place f in let p := at_host i tau own h c J in
  let z := ((R,(Endpoint.Point (b,AtClient site p) p [] policy,0)) : Route.point) in
  forall v l term, fetch (memory (src own h)) place = Some v ->
  Route.expression_load place v = Some (l,term) ->
  forall k K x requests last,
    passage (actual i) requests x last -> live_client last ->
  forall y sigma held mem start post,
    linked k K x y -> kept i x ->
    Client.client_at i (physical i sigma held mem y) (sigma,y) ->
    on_client start (physical i sigma held mem y) -> runs start post z ->
    exists pre mid suffix out final,
      post = pre ++ suffix /\ runs start pre mid /\ runs mid suffix z /\
      linked k K last final /\ kept i last /\
      Client.client_at i (physical i sigma held out final) (sigma,final) /\
      on_client mid (physical i sigma held out final).
Proof.
  intros * Read Demand. intros * Path Live.
  destruct (Path (turn (actual i))) as (es & Trace & _).
  assert (Same : NativeCxxOrderBridge.turning (actual i) (turn (actual i)) = actual i)
    by (destruct (actual i);reflexivity).
  rewrite Same in Trace. clear Path.
  induction Trace as [x|x e x' events last Plain Step Trace IH];
    intros y sigma held mem start post Link Safe Seen Here Run.
  - exists [],start,post,mem,y. split;[reflexivity|]. split;[constructor|].
    exact (conj Run (conj Link (conj Safe (conj Seen Here)))).
  - pose proof (trace_alive _ _ _ _ Trace Live) as Alive.
    destruct (aligned_step _ _ _ _ _ _ _ Link Plain Step Alive)
      as (Current & y' & Regular & Next & Aligned).
    assert (One : client_trace (actual i) y [e] y')
      by (econstructor;[exact Regular|exact Next|constructor]).
    destruct (NativeUnrTablePathSingleton.trace_client i sigma held mem _ _ _ One
      (linked_live _ _ _ _ Aligned) Seen) as (out & Moved & _ & Image).
    inversion Moved as [|? ? v' ? ? Forward Tail];subst.
    inversion Tail;subst.
    destruct (non_table_step_exact _ _ _ Forward) as [Off ClientStep].
    inversion Run as [|? ev middle rest ? RouteStep Remain];subst.
    + exfalso. exact (no_read i R b site policy tau place f J own h v l term Read Demand
        _ _ _ _ _ _ _ Current Safe Seen Here).
    + destruct (NativeUnrCheckCaller.client_move _ _ _ _ Here Off RouteStep) as (q & At & Move).
      rewrite ClientStep in Move. injection Move as <- <-.
      assert (Local : kept i x') by (eapply client_kept;[econstructor;[exact Plain|exact Step|constructor]|exact Safe]).
      destruct (IH Live y' sigma held out middle rest Aligned Local Image At Remain)
        as (pre & mid & suffix & saved & final & -> & Before & After).
      exists (e::pre),mid,suffix,saved,final.
      split;[reflexivity|]. split;[econstructor;eassumption|exact After].
Qed.

Lemma release_holds : forall a x, NativeUnrCheckLoads.releasing a x -> NativeUnrCheckLoads.holding a x.
Proof.
  intros a [c K s|err K s|];[destruct c| |];try contradiction.
  all: destruct K as [|[] K];try contradiction;intros Eq;cbn [NativeUnrCheckLoads.releasing] in Eq;subst;now left.
Qed.

Lemma find_release : forall i init es R b site policy tau place f J own h,
  let c := Load place f in let p := at_host i tau own h c J in
  let z := ((R,(Endpoint.Point (b,AtClient site p) p [] policy,0)) : Route.point) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall value l term, fetch (memory (src own h)) place = Some value ->
  Route.expression_load place value = Some (l,term) ->
  forall prefix x post sigma held mem a ret F last M ps q pl sys v cert L,
  let N := Root.checker_store M a ps pl (constraints sys) in
  let cmd := Sum.depth_call a q (KI 32) 0 ret in
  let first := at_host i sigma held mem cmd (Automatic a::F) in
  let now := (sigma,Running cmd (Automatic a::F) (State N (S a))) in
  es = prefix ++ post -> runs (Route.initial i init) prefix x -> runs x post z ->
  on_client x first -> Client.client_at i first now ->
  kept i (Running cmd (Automatic a::last) (State N (S a))) ->
  (forall ok z, ret (RVal (VExp RUnit RStr ok z)) = Leave (Leave (Return (RVal (VExp RUnit RStr ok z))))) ->
  NativeCxxLogic.below a M -> fetch M ps = Some v -> system_object sys v ->
  fetch M q = Some (enc_certificate cert) -> fetch M pl = Some (enc_limits L) ->
  system_fits sys -> fits_certificate cert -> limits_fit L ->
  exists pre mid suffix rho shares out cell d result,
    let target := ends ret (Automatic a::F) (State ((a,cell)::M) d) result in
    post = pre ++ suffix /\ runs x pre mid /\ runs mid suffix z /\
    S a <= d /\ Root.refutes_answer sys cert result /\
    kept i (ends ret (Automatic a::last) (State ((a,cell)::M) d) result) /\
    on_client mid (physical i rho shares out target) /\
    Client.client_at i (physical i rho shares out target) (rho,target).
Proof.
  intros * Ready Ow Fit Earlier. intros * Read Demand.
  intros * Split Start Rest Here View Local Back Low Sys Shape Cert Limit Size Valid Good.
  assert (Held : NativeUnrCheckLoads.segment_slot a (NativeUnrCheckLoads.active_segment x)).
  { destruct Here as [at' Eq]. unfold NativeUnrCheckLoads.active_segment. rewrite Eq. now left. }
  assert (Cut : exists pre mid suffix,
    post = pre ++ suffix /\ runs x pre mid /\ runs mid suffix z /\
    (NativeUnrCheckLoads.segment_release a (NativeUnrCheckLoads.active_segment mid) \/
      (mid = z /\ NativeUnrCheckLoads.segment_slot a (NativeUnrCheckLoads.active_segment z)))).
  { destruct (NativeUnrCheckLoads.slot_in_run _ _ _ _ Rest Held) as [AtEnd|(pre & mid & e & tail & Eq & Before & After & At)].
    - exists post,z,[]. split;[now rewrite app_nil_r|]. split;[exact Rest|]. split;[constructor|]. now right.
    - exists pre,mid,(e::tail). exact (conj Eq (conj Before (conj After (or_introl At)))). }
  destruct Cut as (pre & mid & suffix & Cut & Before & After & At).
  destruct (NativeUnrCheckResume.actual_entry i init es x sigma held mem
    315 [RLoc (at_cell a); RLoc q; RVal (VInt (KI 32) 0)] ret (Automatic a::F)
    Ready Ow Fit Earlier prefix Start Here ltac:(rewrite Split,length_app;lia))
    as (arm & name & choices & Point & Past & Seen).
  assert (Store : src held mem = State N (S a)).
  { destruct View as [[_ Image] _]. inversion Image;reflexivity. }
  rewrite Store in Past,Seen.
  assert (Observed : Posted.observes i (snd x) now).
  { rewrite Point. exact (Posted.at_client i arm name first 0 now Seen). }
  destruct (NativeUnrCheckLoads.route_course _ _ _ Ready Earlier x pre mid Before prefix choices now
    Start ltac:(rewrite Split,Cut,!length_app;lia) Past Observed)
    as (pi & fs & d & Path & Observe).
  assert (Look : NativeUnrCheckLoads.holding a (snd d) /\ (NativeUnrCheckLoads.releasing a (snd d) \/ NativeUnrCheckLoads.copying_from d)).
  { destruct At as [Release|(-> & AtEnd)].
    - pose proof (proj1 (NativeUnrCheckLoads.at_release _ _ _ _ Observe Release)) as Here'.
      exact (conj (release_holds _ _ Here') (or_introl Here')).
    - assert (End : d = (tau,Running c J (src own h))) by
        exact (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ (proj1 Observe)).
      subst d. split;[exact AtEnd|]. right. exists tau,place,f,J,(src own h),value,l,term.
      exact (conj eq_refl (conj Read Demand)). }
  destruct (depth_report (replying (environment i) pi) M a ps q pl sys v cert L
    Low Sys Shape Cert Limit Size Valid Good) as (cell & n & result & Later & Answer & Report).
  assert (About : NativeUnrCheckLoads.releasing a (ends ret (Automatic a::F) (State ((a,cell)::M) n) result)).
  { destruct result as [rv|];[|reflexivity]. cbn [ends].
    destruct (Answer _ eq_refl) as [(w & -> & _)|(text & ->)];rewrite Back;reflexivity. }
  destruct View as [_ [[G [Lead _]] _]].
  destruct (NativeUnrCheckLoads.response_when_live i pi sigma 315 [RLoc (at_cell a); RLoc q; RVal (VInt (KI 32) 0)]
    (State N (S a)) a ret F last d fs G Ow Lead Path (proj1 Look) (proj2 Look) Local
    cell M n result Report About) as [Eq Protected].
  assert (Released : NativeUnrCheckLoads.segment_release a (NativeUnrCheckLoads.active_segment mid)).
  { destruct At as [Release|(-> & _)];[exact Release|].
    assert (End : d = (tau,Running c J (src own h))) by
      exact (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ (proj1 Observe)).
    rewrite <- Eq,End in About. contradiction. }
  destruct (NativeUnrCheckLoads.at_release i mid a d Observe Released) as [_ (shares & out & Loc & Seen')].
  destruct d as [rho t]. cbn [snd] in Eq. subst t.
  exists pre,mid,suffix,rho,shares,out,cell,n,result.
  exact (conj Cut (conj Before (conj After (conj Later (conj Answer
    (conj Protected (conj Loc Seen'))))))).
Qed.

Lemma outside_end : forall k K s (result : ending rv) y,
  linked k K (ends Return [] s result) y -> y = ends k K s result.
Proof.
  intros * [(j & args & u & Eq & _)|Link];[destruct result;discriminate Eq|].
  destruct result;inversion Link as [x z More| |];subst;try reflexivity.
  all: inversion More;subst;
    match goal with Eq : _ ++ [_] = [] |- _ => apply app_eq_nil in Eq as [_ Bad];discriminate end.
Qed.

Lemma outside_body : forall k K c F s y,
  linked k K (Running c (F ++ [Caller Return]) s) y ->
  y = Running c (F ++ Caller k::K) s.
Proof.
  intros * [(j & args & u & Eq & _)|Link].
  - injection Eq as _ Nil _. apply app_eq_nil in Nil as [_ Bad];discriminate.
  - inversion Link as [x z More| |];subst.
    + inversion More;subst.
      match goal with Eq : _ ++ [Caller Return] = _ ++ [Caller Return] |- _ =>
        apply app_inv_tail in Eq;now subst end.
    + match goal with Eq : _ ++ [_] = [] |- _ => apply app_eq_nil in Eq as [_ Bad];discriminate
                    | Eq : [] = _ ++ [_] |- _ => symmetry in Eq;apply app_eq_nil in Eq as [_ Bad];discriminate end.
Qed.

Definition answered i x post z k K M n :=
  exists pre mid suffix rho shares out d result,
    let target := ends k K (State M d) result in
    post = pre ++ suffix /\ runs x pre mid /\ runs mid suffix z /\
    n < d /\ (forall r, result = Normal r -> D.local_rv i r) /\
    on_client mid (physical i rho shares out target) /\
    Client.client_at i (physical i rho shares out target) (rho,target).

Lemma answered_later : forall i x pre y post z k K M n,
  runs x pre y -> answered i y post z k K M n -> answered i x (pre ++ post) z k K M n.
Proof.
  intros * Run (fs & mid & suffix & rho & shares & out & d & result & -> & Before & Rest).
  exists (pre ++ fs),mid,suffix,rho,shares,out,d,result.
  split;[now rewrite app_assoc|]. split;[|exact Rest].
  exact (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Run Before).
Qed.

Lemma leave_root : forall i R b site policy tau place f J own h,
  let c := Load place f in let p := at_host i tau own h c J in
  let z := ((R,(Endpoint.Point (b,AtClient site p) p [] policy,0)) : Route.point) in
  forall value l term, fetch (memory (src own h)) place = Some value ->
  Route.expression_load place value = Some (l,term) ->
  forall x post sigma held mem a ret handler k K M n cell d sys cert result,
  let tiny := Automatic a :: Handler handler :: [Caller Return] in
  let actual_stack := Automatic a :: Handler handler :: Caller k :: K in
  let s := State ((a,cell)::M) d in let end_point := ends ret actual_stack s result in
  runs x post z -> on_client x (physical i sigma held mem end_point) ->
  Client.client_at i (physical i sigma held mem end_point) (sigma,end_point) ->
  kept i (ends ret tiny s result) -> n < d ->
  (forall e, handler e = Root.root_handler e) ->
  (forall ok z, ret (RVal (VExp RUnit RStr ok z)) = Leave (Leave (Return (RVal (VExp RUnit RStr ok z))))) ->
  Root.refutes_answer sys cert result -> answered i x post z k K M n.
Proof.
  intros * Read Demand. intros * Rest Here Seen Safe Later Catch ReturnSpec Answer.
  destruct (Root.refutes_leave (actual i) M d a cell ret handler Return [] sys cert result
    Catch ReturnSpec Answer) as (events & d' & reply & After & Path & _).
  assert (Link : linked k K (ends ret tiny s result) end_point).
  { right. apply History.More. destruct result.
    - exact (History.InBody k K _ [Automatic a; Handler handler] _).
    - exact (History.InUnwind k K _ [Automatic a; Handler handler] _). }
  destruct (follow_passage i R b site policy tau place f J own h value l term Read Demand
    k K _ _ _ Path ltac:(destruct reply;exact I) end_point sigma held mem x post
    Link Safe Seen Here Rest)
    as (pre & mid & suffix & out & final & Cut & First & Last & Linked & Kept & View & At).
  apply outside_end in Linked. subst final.
  exists pre,mid,suffix,sigma,held,out,d',reply.
  refine (conj Cut (conj First (conj Last (conj (Nat.lt_le_trans _ _ _ Later After)
    (conj _ (conj At View)))))).
  intros r ->. exact (proj1 Kept).
Qed.

Lemma root_return : forall i init es R b site policy tau place f J own h,
  let c := Load place f in let p := at_host i tau own h c J in
  let z := ((R,(Endpoint.Point (b,AtClient site p) p [] policy,0)) : Route.point) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall value l term, fetch (memory (src own h)) place = Some value ->
  Route.expression_load place value = Some (l,term) ->
  forall prefix x post sigma held mem k K M n ps q pl sys v cert L,
  let cmd := Root.refutes_call ps q pl k in
  let first := at_host i sigma held mem cmd K in
  let now := (sigma,Running cmd K (State M n)) in
  es = prefix ++ post -> runs (Route.initial i init) prefix x -> runs x post z ->
  on_client x first -> Client.client_at i first now ->
  kept i (Root.root_source ps q pl Return [] M n) ->
  NativeCxxLogic.below n M -> fetch M ps = Some v -> system_object sys v ->
  fetch M q = Some (enc_certificate cert) -> fetch M pl = Some (enc_limits L) ->
  system_fits sys -> fits_certificate cert -> limits_fit L ->
  answered i x post z k K M n.
Proof.
  intros * Ready Ow Fit Earlier. intros * Read Demand.
  intros * Split Start Rest Here View Local Low Sys Shape Cert Limit Size Valid Good.
  pose proof (Root.refutes_entry (actual i) M n ps q pl Return [] sys v cert L
    Low Sys Shape Cert Limit) as Launch.
  set (a := match constraints sys with [] => S n | _ => S (S n) end) in *.
  assert (Later : n < a) by (unfold a;destruct (constraints sys);lia).
  assert (Link : linked k K (Root.root_source ps q pl Return [] M n) (snd now)).
  { left. exists 318%positive,[RLoc ps;RLoc q;RLoc pl],(State M n). now split. }
  destruct (match constraints sys with [] => None | _ =>
    serve (actual i) (S n) 0 (Root.root_copy (constraints sys)) end) as [err|] eqn:Cost.
  - destruct (follow_passage i R b site policy tau place f J own h value l term Read Demand
      k K _ _ _ Launch I (snd now) sigma held mem x post Link Local View Here Rest)
      as (pre & mid & suffix & out & final & Cut & First & Last & Linked & Kept & Seen & At).
    pose proof (outside_end k K (State M a) (Thrown err) _ Linked) as Eq. subst final.
    exists pre,mid,suffix,sigma,held,out,a,(Thrown err).
    refine (conj Cut (conj First (conj Last (conj Later (conj _ (conj At Seen)))))).
    intros;discriminate.
  - destruct Launch as (ret & handler & Path & Catch & Back).
    destruct (follow_passage i R b site policy tau place f J own h value l term Read Demand
      k K _ _ _ Path I (snd now) sigma held mem x post Link Local View Here Rest)
      as (pre & mid & suffix & out & final & Cut & First & Last & Linked & Kept & Seen & At).
    pose proof (outside_body k K _ [Automatic a; Handler handler] _ _ Linked) as Eq. subst final.
    destruct (find_release i init es R b site policy tau place f J own h Ready Ow Fit Earlier
      value l term Read Demand (prefix ++ pre) mid suffix sigma held out a ret
      (Handler handler::Caller k::K) [Handler handler;Caller Return] M ps q pl sys v cert L
      ltac:(now rewrite Split,Cut,app_assoc)
      (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Start First) Last At Seen Kept Back
      (NativeCxxLogic.below_later _ _ _ Low (Nat.lt_le_incl _ _ Later)) Sys Shape Cert Limit Size Valid Good)
      as (steps & end' & tail & rho & shares & saved & cell & d & result & Tail & Advance & Suffix &
        Bound & Answer & Protected & Loc & Image).
    rewrite Cut,Tail. refine (answered_later _ _ _ _ _ _ _ _ _ _ First _).
    refine (answered_later _ _ _ _ _ _ _ _ _ _ Advance _).
    exact (leave_root i R b site policy tau place f J own h value l term Read Demand
      end' tail rho shares saved a ret handler k K M n cell d sys cert result Suffix Loc Image
      Protected ltac:(lia) Catch Back Answer).
Qed.

Theorem checker_before_read : forall i init es R b site policy tau place f J own h,
  let c := Load place f in let p := at_host i tau own h c J in
  let z := ((R,(Endpoint.Point (b,AtClient site p) p [] policy,0)) : Route.point) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) c (src own h) ->
  forall prefix e post previous flag s sigma held mem k K ps q pl sys v cert L,
  let cmd := Root.refutes_call ps q pl k in
  let first := at_host i sigma held mem cmd K in
  let x := (previous,(Endpoint.outside flag s first,0)) in
  let now := (sigma,Running cmd K (src held mem)) in let M := memory (src held mem) in
  es = prefix ++ e::post -> runs (Route.initial i init) prefix x -> runs x (e::post) z ->
  Client.observes i first now ->
  D.retained true true i (D.captured_lambda true i) (snd now) ->
  fetch M ps = Some v -> system_object sys v ->
  fetch M q = Some (enc_certificate cert) -> fetch M pl = Some (enc_limits L) ->
  system_fits sys -> fits_certificate cert -> limits_fit L ->
  NativeUnrCheckResume.upcoming i init es z (List.length post).
Proof.
  intros * Ready Ow Fit Earlier Request. intros * Split Start Rest Seen Old Sys Shape Cert Limit Size Valid Good.
  pose proof Request as (value & l & term & ds & k' & events & r & a' & t & b' & sigma' & own' & h' & F & Read & Hit & _).
  destruct (src held mem) as [N n] eqn:Mem.
  assert (Low : NativeCxxLogic.below n N).
  { destruct Seen as (_ & _ & _ & [_ Image] & _).
    eapply NativeUnrTableBuilder.caller_below with (E:=actual i) (own:=held) (h:=mem);
      [inversion Image;assumption|exact Mem]. }
  unfold M in *. unfold now in *. rewrite ?Mem in *.
  destruct Old as [[Args [_ Next]] [Bound [Heap Frames]]].
  assert (Safe : kept i (Root.root_source ps q pl Return [] N n)).
  { split.
    - split;[exact Args|]. split.
      + left. intros _ _ _. apply orb_true_iff;right;reflexivity.
      + intros r' Local _. exact Local.
    - refine (conj Bound (conj Heap _)). constructor. }
  assert (View : Client.client_at i first (sigma,Running cmd K (State N n))).
  { destruct Seen as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (root_return i init es R b site policy tau place f J own h Ready Ow Fit Earlier
    value l term Read Hit prefix x (e::post) sigma held mem k K N n ps q pl sys v cert L
    Split Start Rest ltac:(exists s;reflexivity) View Safe Low Sys Shape Cert Limit Size Valid Good)
    as (pre & mid & suffix & rho & shares & out & d & reply & Cut & First & Last & Later & Local & At & Here).
  set (target := ends k K (State N d) reply) in *.
  set (final := physical i rho shares out target) in *.
  assert (Image : src shares out = State N d).
  { destruct Here as [[_ Shown] _]. destruct reply;
      cbn [final target ends replay snd] in Shown; inversion Shown;reflexivity. }
  assert (Kept : NativeUnrCheckCaller.protected false i final).
  { change (next (store_at i) <= n) in Bound.
    destruct reply as [rv|err];cbn [NativeUnrCheckCaller.protected final target ends replay snd];
      rewrite Image;left.
    - split.
      + apply Next;[exact (Local _ eq_refl)|]. split;[|intros;reflexivity].
        unfold D.converting. destruct (D.checked true true i);discriminate.
      + exact (conj (Nat.le_trans _ _ _ Bound (Nat.lt_le_incl _ _ Later)) (conj Heap Frames)).
    - exact (conj (Nat.le_trans _ _ _ Bound (Nat.lt_le_incl _ _ Later)) (conj Heap Frames)). }
  assert (Short : List.length suffix <= List.length post).
  { destruct pre as [|j rest].
    - inversion First;subst mid. destruct At as [name Eq].
      change (AtClient s first = AtClient name final) in Eq.
      assert (Same : first = final).
      { exact (f_equal (fun a => match a with AtClient _ u => u | _ => first end) Eq). }
      assert (End : Client.observes i final (rho,target)).
      { destruct Here as [Raw [Track _]]. destruct reply;
          exact (conj eq_refl (conj Ow (conj Fit (conj Raw Track)))). }
      pose proof (Client.on_time _ _ _ Seen) as Before. pose proof (Client.on_time _ _ _ End) as After.
      change (n = Client.clock first) in Before. rewrite <- Same,<- Before in After.
      assert (Time : count (rho,target) = d) by (destruct reply;reflexivity). lia.
    - injection Cut as _ ->. rewrite length_app. lia. }
  refine (NativeUnrCheckResume.upcoming_before _ _ _ _ _ _ Short _).
  exact (NativeUnrCheckResume.next_entry i init es R b site policy tau c J own h
    Ready Ow Fit Earlier Request (prefix ++ pre) mid suffix final (rho,target)
    ltac:(now rewrite Split,Cut,app_assoc)
    (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Start First) Last At eq_refl Here Kept).
Qed.
