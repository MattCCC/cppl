(* Start the physical OrderedTable site at the Builder declaration in
   arithmetic_system. The marked constructor returns a Builder with all
   four maps empty. The inline divisions_ header corresponds to the
   default member in the table text. Between calls the projection can
   change only at the object's retirement or an overlapping write. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrPlatforms
  NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableStored NativeUnrTableSearch NativeUnrTableAgreement NativeUnrSpecialSource
  NativeUnrTableStack NativeUnrTableCallbacks NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelLinearValues
  NativeKernelProjectionApart NativeUnrRun NativeUnrMarks NativeUnrSource NativeUnrRunWithin
  NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferJoin NativeUnrBufferClient
  NativeUnrBufferAgreement NativeUnrBufferEndpoint NativeUnrBufferSteps NativeUnrOpaque.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

(* Instantiate the executed constructor from the captured declaration,
   as in NativeUnrBufferFuel. Instantiate code 0 for an actual span. *)
Local Ltac constructor_body n args :=
  let decl := eval vm_compute in (kernel_function n) in
  let code := match decl with Some ?f => f end in
  let Decl := fresh "Decl" in
  let Entry := fresh "Entry" in
  assert (Decl : kernel_function n = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function n code 0%N args Decl) as Entry;
  cbn [NativeUnrMarks.variant] in Entry;
  rewrite Entry; clear Entry Decl.

Local Abbreviation no_requests E := (goes E run_entry run_open []).
Lemma peek_value : forall E p k K s v z,
  fetch (memory s) p = Some v -> no_requests E (Running (k v) K s) z ->
  no_requests E (Running (Peek p k) K s) z.
Proof.
  intros E p k K s v z F Rest.
  refine (goes_step _ _ _ _ (Action Access) _ _ _ _ Rest).
  intros. cbn [step NativeUnrMachine.perform]. rewrite F. reflexivity.
Qed.

Local Ltac expose :=
  lazymatch goal with |- goes ?E ?ent ?op ?rs (Running ?c ?K ?s) ?z =>
    let cmd := eval hnf in c in change (goes E ent op rs (Running cmd K s) z)
  end.

Local Ltac advance_control :=
  refine (goes_step _ _ _ _ (Action Control) _ _ [] _ _); [intro; reflexivity|].

(* A parameter cell is above the constructor's temporary object. *)
Local Ltac put_member :=
  expose; eapply goes_write;
    [cbn [born memory next]; eapply NativeCxxLogic.assign_there;
      [cbn [root member at_cell]; lia|eapply NativeCxxLogic.assign_here; reflexivity]|].
Local Ltac read_this :=
  expose; eapply peek_value; [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there
    by (cbn [root at_cell]; lia); unfold fetch; cbn [root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity|].

Local Ltac load_parameter :=
  expose; eapply goes_load;
    [unfold fetch; cbn [born memory next root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity|reflexivity|].

Lemma fuel_created : forall E M n,
  arrives E run_entry run_open (Invoke 20 []) (State M n) []
    (State M (S (S n))) (Normal (RVal (enc_fuel fuel_bound))).
Proof.
  intros E M n. apply body_invoked. constructor_body 20%positive (@nil rv).
  advance_control. expose. apply goes_begin. expose. apply goes_begin.
  load_parameter.
  put_member. read_this.
  expose. cbn [born memory next]. apply goes_leave. apply goes_leave. advance_control. advance_control. apply goes_here.
Qed.

Definition builder_args pc pl ps :=
  [RLoc pc; RLoc ps; RLoc pl].
Definition empty_builder pc pl q first count :=
  enc_builder pc pl (VSpan q first count) fuel_bound [] Linear.empty [] [] [] [].

Theorem builder_slots : forall (prepared : bool) E M n pc pl ps q first count fc fl,
  root pc < n -> fetch M pc = Some (VObj C_Context fc) ->
  root ps < n -> fetch M ps = Some (VSpan q first count) ->
  root pl < n -> fetch M pl = Some (VObj C_CoreLimits fl) ->
  arrives E run_entry run_open (Invoke 434 [RLoc pc; if prepared then RVal (VSpan q first count) else RLoc ps; RLoc pl]) (State M n) []
    (State M (S (S (S (S n))))) (Normal (RVal (empty_builder pc pl q first count))).
Proof.
  intros prepared E M n pc pl ps q first count fc fl C ReadC P ReadP L ReadL.
  apply body_invoked. destruct prepared.
  1: constructor_body 434%positive ([RLoc pc; RVal (VSpan q first count); RLoc pl]).
  2: constructor_body 434%positive ([RLoc pc; RLoc ps; RLoc pl]).
  all: expose; apply goes_begin; expose; eapply peek_value;
    [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by lia; exact ReadC|].
  2: expose; eapply goes_load;
    [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by lia; exact ReadP|reflexivity|].
  all: expose; apply goes_begin; expose; eapply peek_value;
    [cbn [born memory next]; rewrite !NativeCxxLogic.fetch_there by lia; exact ReadL|].
  all: put_member; load_parameter; put_member; put_member;
    expose; cbn [memory next born];
    refine (goes_on _ _ _ _ _ _ _ _ (fuel_created E _ _ _ _) _); cbn [ends];
    put_member; put_member; put_member; put_member; put_member; put_member;
    read_this; expose; cbn [memory next]; apply goes_leave; apply goes_leave;
    advance_control; apply goes_here.
Qed.

Theorem builder_created : forall E M n pc pl ps q first count fc fl,
  root pc < n -> fetch M pc = Some (VObj C_Context fc) ->
  root ps < n -> fetch M ps = Some (VSpan q first count) ->
  root pl < n -> fetch M pl = Some (VObj C_CoreLimits fl) ->
  arrives E run_entry run_open (Invoke 434 (builder_args pc pl ps)) (State M n) []
    (State M (S (S (S (S n))))) (Normal (RVal (empty_builder pc pl q first count))).
Proof. exact (builder_slots false). Qed.

Definition builder_declaration :=
  SDecl (TyName "Builder" []) "builder" (IEq (ECall (EFunction 434)
    [EId "context" []; EId "locals" []; EId "limits" []])).
Definition builder_scope := Scope [""] "" "kernel/src/linear.cpp" [].
Lemma builder_site : exists f a b c d rest handlers,
  kernel_function 465 = Some f /\ scope_of f = builder_scope /\
  fn_body f = Some (STry
    (SBlock (SSeq a (SSeq b (SSeq c (SSeq d (SSeq builder_declaration rest)))))) handlers).
Proof.
  let decl := eval vm_compute in (kernel_function 465) in
  let code := match decl with Some ?f => f end in
  exists code. do 6 eexists. split; [vm_compute; reflexivity|]. split; reflexivity.
Qed.

Definition builder_env pc pl ps goal facts : links :=
  [("locals", LObj RSpan ps); ("limits", LRef (RClass C_CoreLimits) pl);
   ("goal", LRef (RClass C_Proposition) goal); ("facts", LObj RSpan facts);
   ("context", LRef (RClass C_Context) pc)].
Definition declaring_builder pc pl ps goal facts kind current k ret :=
  NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks builder_scope kind current (builder_env pc pl ps goal facts)
    builder_declaration k ret.

Definition builder_live pc pl ps goal facts (k : links -> prog control) ret p :=
  k (("builder", LObj (RClass C_Builder) p) :: builder_env pc pl ps goal facts)
    (fun r : control => Leave (ret r)).
Definition builder_return pc pl ps goal facts k ret r :=
  NativeUnrLibrary.into kernel_layout (RClass C_Builder) r
    (fun v => Begin v (builder_live pc pl ps goal facts k ret)).
Lemma builder_invoke : forall pc pl ps goal facts kind current k ret q first count,
  exists h, declaring_builder pc pl ps goal facts kind current k ret = Load ps h /\
    h (VSpan q first count) = Invoke 434 [RLoc pc; RVal (VSpan q first count); RLoc pl]
      (builder_return pc pl ps goal facts k ret).
Proof.
  intros. eexists. split;
    lazymatch goal with |- ?c = ?r => let d := eval hnf in c in change (d = r) end;
    reflexivity.
Qed.

Lemma builder_begin : forall pc pl ps goal facts k ret q first count,
  let v := empty_builder pc pl q first count in
  builder_return pc pl ps goal facts k ret (RVal v) = Begin v (builder_live pc pl ps goal facts k ret).
Proof. intros. reflexivity. Qed.

(* No node is allocated by OrderedTable(). The caller supplies storage
   for the inline header. The table constructor leaves all heaps alone. *)
Lemma default_member : forall b T, kernel_special b T 127 [] = TReturn (HVal (table_object Leaf)).
Proof.
  intros b T. unfold kernel_special.
  assert (Ordinary : is_special 127 = false) by (vm_compute; reflexivity).
  rewrite Ordinary, enters_127. reflexivity.
Qed.

Lemma default_member_run : forall E b T k K h,
  truns E kernel_special (TRunning (TCall b T 127 [] k) K h)
    [Action Control; Action Control] [] (TRunning (k (HVal (table_object Leaf))) K h).
Proof.
  intros. refine (TNext _ _ _ _ _ _ [] _ _ _); [reflexivity|].
  rewrite default_member.
  refine (TNext _ _ _ _ _ _ [] _ _ _); [reflexivity|constructor].
Qed.

Definition divisions_field a := NativeCxxValue.member (at_cell a) F_divisions_.
Lemma divisions_owner : forall a, own_object (divisions_field a).
Proof.
  intros. split; [reflexivity|]. constructor; [exists F_divisions_; reflexivity|constructor].
Qed.

Lemma divisions_map : forall M a g pc pl lv r vars st vt xt dt rt n,
  lookup a M = Some (Cell g (enc_builder pc pl lv r vars st vt xt dt rt)) ->
  map_at T_divisions (map division_row dt) g (State M n) (divisions_field a).
Proof.
  intros. eexists. split; [exact H|]. split; [left; reflexivity|reflexivity].
Qed.

Lemma divisions_header : forall h,
  let cq := next (blocks h) in
  let B := blocks (placed (table_object Leaf) h) in
  NativeCxxLogic.below cq (memory (blocks h)) ->
  table_in (memory B) cq 0 Leaf /\ NativeCxxLogic.below (next B) (memory B).
Proof.
  intros h cq B Low. split.
  - split.
    + cbn [B cq memory blocks placed lookup]. rewrite Nat.eqb_refl. reflexivity.
    + split; [exact I|]. split; [constructor; [intro Bad; inversion Bad|constructor]|].
      split; exact I.
  - apply NativeCxxLogic.below_cons.
    + exact (NativeCxxLogic.below_later _ (S cq) _ Low (Nat.le_succ_diag_r _)).
    + exact (Nat.lt_succ_diag_r _).
Qed.

Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation stepP := NativeUnrBufferEndpoint.stepP.
Local Abbreviation tidy := NativeUnrBufferHost.tidy.
Local Abbreviation running := NativeUnrBufferHost.PRunning.
Local Abbreviation declared := NativeUnrBufferClient.declared.
Local Abbreviation caller_view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).
Local Abbreviation actual i := (allocator (environment i)).

(* The ownership invariant already bounds every client cell, including
   ordinary objects that the view does not change. *)
Lemma caller_below : forall E own h M c, tidy E own h ->
  caller_view own h = State M c -> NativeCxxLogic.below c M.
Proof.
  intros E own h M c ((_ & Bound & _) & _) View a cl Look.
  change (lookup a (memory (State M c)) = Some cl) in Look.
  rewrite <- View, NativeUnrBufferClient.view_lookup in Look.
  destruct (lookup a (memory (client h))) as [v|] eqn:Read; [|discriminate Look].
  change (a < next (State M c)). rewrite <- View.
  exact (Bound a v (NativeUnrBufferAgreement.lookup_in _ _ _ Read)).
Qed.

(* Transfer Begin on the actual continuation, keeping the caller's
   accounting for any outstanding FrameBuffers and the remaining picks. *)
Lemma declares_cell : forall i sigma own h v k K M c,
  let p := running (Begin v k) K own h in
  let d := (sigma, Running (Begin v k) K (State M c)) in
  let z := running (k (at_cell c)) (Automatic c :: K) own (declared v h) in
  let d' := (sigma, Running (k (at_cell c)) (Automatic c :: K) (born v (State M c))) in
  client_at i (actual i,(sigma,p)) d ->
  stepP (actual i,(sigma,p)) = Some (BeginCell v,(actual i,(sigma,z))) /\
  (forall a, stepping i a d = Some (BeginCell v,d')) /\ client_at i (actual i,(sigma,z)) d'.
Proof.
  intros i sigma own h v k K M c p d z d' ((_ & Seen) & (G & Lead & Prior & Tags) & _).
  cbn [snd p d] in Seen.
  assert (T : tidy (actual i) own h) by (inversion Seen; assumption).
  assert (View : caller_view own h = State M c) by (inversion Seen; reflexivity).
  assert (Clock : next (client h) = c) by (change (next (caller_view own h) = c); rewrite View; reflexivity).
  destruct (NativeUnrBufferHost.tidy_declared _ _ v _ T) as [Free T'].
  split.
  - unfold z. rewrite <- Clock. reflexivity.
  - assert (Step : forall a, stepping i a d = Some (BeginCell v,d')) by (intros; reflexivity).
    split; [exact Step|]. split.
    + split; [reflexivity|]. unfold d', z. cbn [snd].
      assert (D : caller_view own (declared v h) = born v (State M c)).
      { rewrite NativeUnrBufferClient.declared_view by exact Free. rewrite View. reflexivity. }
      rewrite <- D. constructor. exact T'.
    + split; [|exact I].
      eexists. split; [exact (NativeUnrBufferJoin.LedNext i G d (reply_at (actual i) c) _ d' Lead (Step _))|].
      split; [exact (NativeUnrBufferSteps.accounts_step _ _ (snd d) Prior I)|].
      intros a cl [At|In] Own.
      * injection At as Eq _. subst a. change (own c = true) in Own. rewrite Clock in Free. congruence.
      * exact (Tags a cl In Own).
Qed.

(* A fresh, private table site. The initial operation counters are not
   used to allocate a node. The same constructor also works above an
   existing block heap (divisions_header). *)
Definition header_storage c :=
  HStore (State [] c) (State [] 0) (State [] 0) 0 0.
Definition first_site a :=
  stored_at (divisions_field a) 0 (placed (table_object Leaf) (header_storage (S a))).

Lemma empty_site : forall a h g M n pc pl q first count own,
  lookup a M = Some (Cell g (empty_builder pc pl q first count)) ->
  caller_view own h = State M n -> own a = false ->
  linked (first_site a) h 0 Leaf [] g /\
  map_at T_divisions (rows Leaf) g (State M n) (divisions_field a).
Proof.
  intros a h g M n pc pl q first count own Read View Free.
  pose proof (divisions_map _ _ _ _ _ _ _ _ _ _ _ _ _ n Read) as Map.
  split; [|exact Map].
  destruct (divisions_header (header_storage (S a)) (NativeCxxLogic.below_nil 0)) as [Table Low].
  split; [exact Table|]. split; [exact Low|].
  split; [reflexivity|]. split; [exact I|]. split; [|apply divisions_owner].
  exact (projected_map Leaf g M n (divisions_field a) own h Map View Free).
Qed.

(* Builder is also recovered at arbitrary later stable states by the
   existing arithmetic evaluator invariant. In particular its division
   keys need no independent bound or separate representation premise. *)
Lemma builder_divisions : forall M a ds L G budget st n,
  NativeKernelLinear.builder_at M a ds L G budget st ->
  exists g dt, division_table dt st /\ every Keys.key_fits dt /\
    map_at T_divisions (map division_row dt) g (State M n) (divisions_field a).
Proof.
  intros M a ds L G budget st n Live.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Live)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Read & Parts & _).
  destruct Parts as (_ & _ & _ & Divs & _ & _ & Fits & _).
  exists g,dt. split; [exact Divs|]. split.
  - exact (Keys.division_keys_fit _ _ _ _ Fits).
  - exact (divisions_map _ _ _ _ _ _ _ _ _ _ _ _ _ n Read).
Qed.

(* The marked constructor takes four automatic slots. At its return
   we reconstruct the unchanged caller store at that clock and take
   the actual Begin step on both machines. *)
Theorem builder_placed : forall i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl,
  let run := declaring_builder pc pl ps goal facts kind current k ret in
  let start := (sigma, Running run K (State M c)) in
  client_at i (actual i,(sigma,running run K own h)) start ->
  fetch M pc = Some (VObj C_Context fc) ->
  fetch M ps = Some (VSpan q first count) ->
  fetch M pl = Some (VObj C_CoreLimits fl) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S c))) in
  let live := builder_live pc pl ps goal facts k ret in
  let after := born v (State M a) in
  let K' := Automatic a :: K in
  let call := live (at_cell a) in
  forall pi, exists es tau saved,
    let target := (tau, Running call K' after) in
    let final := running call K' own (declared v saved) in
    requests es = [] /\ through_call i start pi (es ++ [BeginCell v]) target /\
    stepP (actual i,(tau,running (Begin v live) K own saved)) =
      Some (BeginCell v,(actual i,(tau,final))) /\
    client_at i (actual i,(tau,final)) target /\
    truns (actual i) kernel_special
      (TRunning (TCall false T_divisions 127 [] TReturn) [] (header_storage (S a)))
      [Action Control; Action Control] []
      (TRunning (TReturn (HVal (table_object Leaf))) [] (header_storage (S a))) /\
    linked (first_site a) (declared v saved) 0 Leaf [] 0 /\
    map_at T_divisions (rows Leaf) 0 after (divisions_field a) /\
    NativeCxxLogic.below (next after) (memory after).
Proof.
  intros i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl
    run start Client ReadC ReadP ReadL v a live after K' call pi.
  destruct (builder_invoke pc pl ps goal facts kind current k ret q first count)
    as (read & Start & Loaded).
  set (resume := builder_return pc pl ps goal facts k ret).
  set (args := [RLoc pc; RVal (VSpan q first count); RLoc pl]).
  set (ready := (sigma,Running (Invoke 434 args resume) K (State M c))).
  assert (ReadStep : forall r, stepping i r start = Some (Action Access,ready)).
  { intros r. unfold start,run. rewrite Start. unfold stepping, pace, rest_of.
    cbn [step NativeUnrMachine.perform fst snd memory]. rewrite ReadP, Loaded. reflexivity. }
  unfold start,run in Client. rewrite Start in Client.
  destruct Client as ([_ Seen] & (G & Lead & Prior & Tags) & _).
  cbn [snd] in Seen.
  assert (T : tidy (actual i) own h) by (inversion Seen; assumption).
  assert (View : caller_view own h = State M c) by (inversion Seen; reflexivity).
  clear Seen. rewrite <- Start in Lead.
  pose proof (NativeUnrBufferJoin.LedNext i G start (reply_at (actual i) c) _ ready Lead (ReadStep _)) as Ready.
  pose proof (NativeUnrBufferSteps.accounts_step _ _ (Running (Load ps read) K (State M c)) Prior I) as Accounts.
  pose proof (caller_below _ _ _ _ _ T View) as Low.
  pose proof (builder_slots true (replying (environment i) pi) M c pc pl ps q first count fc fl
    (NativeCxxLogic.fetch_root _ _ _ _ ReadC Low) ReadC
    (NativeCxxLogic.fetch_root _ _ _ _ ReadP Low) ReadP
    (NativeCxxLogic.fetch_root _ _ _ _ ReadL Low) ReadL) as Built.
  destruct (invocation_course i pi 434 args (State M c)
    (fun rs => rs = []) (State M a) (Normal (RVal v)) Built sigma resume K)
    as (fs & tau & _ & Paid & [Course _] & Preserve).
  set (saved := Nat.iter 4 ticked h).
  destruct (digits_preserve h 4) as (_ & Tidy & Visible).
  assert (Save : caller_view own saved = State M a).
  { unfold saved. rewrite Visible, View. cbn [memory].
    change (State M (next (caller_view own h) + 4) = State M a). rewrite View. cbn [next].
    unfold a. f_equal. lia. }
  pose proof (returning i tau resume K own saved M a (Normal (RVal v))
    (Tidy _ _ T) Save Tags (Preserve _ _ Ready Accounts)) as C.
  change (client_at i (actual i,(tau,running (Begin v live) K own saved))
    (tau,Running (Begin v live) K (State M a))) in C.
  destruct (declares_cell i tau own saved v live K M a C) as (Step & Source & Client').
  exists (Action Access :: Action Control :: fs),tau,saved. split; [exact Paid|].
  split.
  - apply keep_course; [|intros [Bad|Bad]; discriminate].
    eapply course_app; [econstructor; [exact (ReadStep _)|exact Course]|].
    econstructor; [exact (Source _)|constructor].
  - split; [exact Step|]. split; [exact Client'|]. split; [apply default_member_run|].
    destruct (NativeUnrBufferHost.tidy_declared _ _ v _ (Tidy _ _ T)) as [Free New].
    assert (Clock : next (client saved) = a)
      by (change (next (caller_view own saved) = a); rewrite Save; reflexivity).
    assert (Seen : caller_view own (declared v saved) = after).
    { rewrite NativeUnrBufferClient.declared_view by exact Free. rewrite Save. reflexivity. }
    change (own (next (client saved)) = false) in Free. rewrite Clock in Free.
    assert (Read : lookup a (memory after) = Some (Cell 0 v)).
    { cbn [after born memory next lookup]. rewrite Nat.eqb_refl. reflexivity. }
    destruct (empty_site a (declared v saved) 0 (memory after) (next after) pc pl q first count own Read Seen Free)
      as [Link Map].
    exact (conj Link (conj Map (caller_below _ _ _ (memory after) (next after) New Seen))).
Qed.

(* A write into a sibling member can increment the generation of
   Builder. The address of divisions_ has no saved generation. Track
   the new generation, even for structural writes into another map. *)
Local Abbreviation store_of := NativeUnrOpaque.store_of.
Local Abbreviation divergent := NativeKernelProjectionApart.divergent.
Definition affects (p : place) (e : event) :=
  match e with
  | ChangeCell _ q _ => Nat.eqb (root p) (root q) &&
                          negb (divergent (NativeCxxValue.path q) (NativeCxxValue.path p))
  | EndCell a => Nat.eqb (root p) a
  | _ => false
  end.

Lemma changed_image : forall E enter open pick x b q v y s t,
  step E enter open pick x = Some (ChangeCell b q v,y) ->
  store_of x = Some s -> store_of y = Some t ->
  assign b (memory s) q v = Some (memory t).
Proof.
  intros E enter open pick [c K h|e K h|o] b q v y s t Step Before After;
    cbn [step] in Step;
    [destruct c; cbn [NativeUnrMachine.perform] in Step|unfold NativeUnrMachine.unwind in Step|discriminate].
  all: repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
    unfold NativeUnrMachine.wrong in Step; try discriminate Step.
  injection Step as <- <- <- <-. injection Before as <-. injection After as <-. assumption.
Qed.

Lemma sibling_write : forall T rows g p s t b q v,
  map_at T rows g s p -> version p = None ->
  root p = root q -> divergent (NativeCxxValue.path q) (NativeCxxValue.path p) = true ->
  assign b (memory s) q v = Some (memory t) -> exists g', map_at T rows g' t p.
Proof.
  intros T rows g p s t b q v (u & Read & _ & Path) Plain Same Apart Write.
  unfold assign in Write. rewrite <- Same, Read in Write.
  destruct (current q _) eqn:Now; [|discriminate]. cbn [contents generation] in Write.
  destruct (path_set _ _ _) as [w|] eqn:SetAt; [|discriminate].
  injection Write as New. exists (if b then S g else g),w. split.
  - rewrite <- New. eapply NativeCxxHeapLogic.lookup_update_same. exact Read.
  - split; [left; exact Plain|].
    rewrite (NativeKernelProjectionApart.path_write_frame _ _ _ _ SetAt _ Apart). exact Path.
Qed.

Lemma spared_or_sibling : forall p ev, affects p ev = false ->
  NativeUnrBufferEvidence.spares (root p) ev \/
  exists b q v, ev = ChangeCell b q v /\ root p = root q /\
    divergent (NativeCxxValue.path q) (NativeCxxValue.path p) = true.
Proof.
  intros p [| |a|b q v| | | | |] Safe; try exact (or_introl I).
  - left. exact (proj1 (Nat.eqb_neq _ _) Safe).
  - cbn [affects] in Safe. destruct (Nat.eqb_spec (root p) (root q)) as [Same|Ne].
    + right. exists b,q,v. split; [reflexivity|]. split; [exact Same|].
      now apply negb_false_iff.
    + left. exact Ne.
Qed.

Lemma map_step : forall E enter open pick x ev y T rs g p s t,
  step E enter open pick x = Some (ev,y) ->
  store_of x = Some s -> store_of y = Some t ->
  map_at T rs g s p -> version p = None ->
  root p < clock_of x -> affects p ev = false -> exists g', map_at T rs g' t p.
Proof.
  intros E enter open pick x ev y T rs g p s t Step Before After Map Plain Low Safe.
  destruct (spared_or_sibling _ _ Safe) as [Away|(b & q & v & -> & Same & Apart)].
  - assert (Cell : NativeUnrBufferEvidence.cell_at (root p) (memory s) x).
    { unfold NativeUnrBufferEvidence.cell_at. rewrite Before. reflexivity. }
    pose proof (NativeUnrBufferEvidence.cell_step _ _ _ _ _ _ _ _ _ Cell Low Step Away) as Keep.
    unfold NativeUnrBufferEvidence.cell_at in Keep. rewrite After in Keep.
    destruct Map as (v & Read & Rest). exists g,v. split; [rewrite Keep; exact Read|exact Rest].
  - exact (sibling_write _ _ _ _ _ _ _ _ _ Map Plain Same Apart
      (changed_image _ _ _ _ _ _ _ _ _ _ _ Step Before After)).
Qed.

Theorem map_course : forall i pi d es z, course drawing reply event count (stepping i) pi d es z ->
  forall T rs g p s t, store_of (snd d) = Some s -> store_of (snd z) = Some t ->
  map_at T rs g s p -> version p = None -> root p < count d ->
  existsb (affects p) es = false -> exists g', map_at T rs g' t p.
Proof.
  intros i pi d es z Steps. induction Steps as [d|[sigma x] ev y es z One Steps IH];
    intros T rs g p s t Before After Map Plain Low Safe.
  - rewrite Before in After. injection After as <-. exists g. exact Map.
  - unfold on, stepping, pace in One. cbn [snd fst] in One.
    destruct (step _ _ _ _ _) as [[e u]|] eqn:Step; [|discriminate].
    injection One as <- <-. cbn [existsb] in Safe. apply orb_false_iff in Safe as [Away More].
    assert (Live : ~ spoiled u).
    { intros [Bad|Bad]; subst u; inversion Steps; subst; discriminate. }
    assert (Ready : exists w, store_of u = Some w).
    { destruct u as [| |[| | |]]; try (eexists; reflexivity); exfalso; apply Live;
        [left|right]; reflexivity. }
    destruct Ready as [w Kept].
    destruct (map_step _ _ _ _ _ _ _ _ _ _ _ _ _ Step Before Kept Map Plain Low Away) as [g' New].
    refine (IH _ _ _ _ _ _ Kept After New Plain _ More).
    change (root p < clock_of u). change (root p < clock_of x) in Low.
    destruct (NativeUnrPlatforms.step_clock _ _ _ _ _ _ _ Step) as [Lt|[_ [Bad|Eq]]];
      [lia|contradiction|rewrite Eq; exact Low].
Qed.

(* An owned buffer header cannot contain an inline map at any path
   consisting of fields. This recovers the caller's map from linked. *)
Lemma buffer_distinct : forall F t data n cap p T rs,
  Forall (fun st => exists f, st = PField f) p ->
  path_get p (NativeUnrBufferMachine.header F t data n cap) <> Some (map_value T rs).
Proof.
  intros F t data n cap [|st tail] T rs Fields; [discriminate|].
  destruct (Forall_inv Fields) as [f ->]. cbn [path_get step_get NativeUnrBufferMachine.header field_get].
  repeat match goal with |- context [Pos.eqb ?a ?b] => destruct (Pos.eqb a b) end;
    destruct tail as [|st tail]; try discriminate;
    destruct (Forall_inv (Forall_inv_tail Fields)) as [g ->]; discriminate.
Qed.

Lemma linked_view : forall area h gq t dt g E own s,
  linked area h gq t dt g -> tidy E own h -> caller_view own h = s ->
  map_at T_divisions (rows t) g s (receiver area).
Proof.
  intros area h gq t dt g E own s (_ & _ & _ & _ & (v & Look & Rest) & _ & Fields) [Kept _] <-.
  exists v. split; [|exact Rest].
  destruct (own (root (receiver area))) eqn:Owned.
  - pose proof (NativeUnrBufferAgreement.lookup_in _ _ _ Look) as In.
    destruct (proj1 (proj2 (proj2 Kept)) _ _ In Owned) as (kind & data & xs & cap & At).
    pose proof (NativeUnrBufferAgreement.kept_content _ _ _ _ _ _ _ _ _ _ Kept Owned In At) as Same.
    cbn [contents] in Same. subst v. exfalso. exact (buffer_distinct _ _ _ _ _ _ _ _ Fields (proj2 Rest)).
  - rewrite NativeUnrBufferClient.view_plain by exact Owned. exact Look.
Qed.

(* Start immediately after a declaration or after either exit from a
   call. Any intervening source run keeps the same physical site, or
   exposes a concrete write through an overlapping path or a retirement.
   In particular the other three Builder maps may change structurally. *)
Theorem between_calls : forall i pi area h gq t dt g sigma own k K M c r es
    tau held entry nextk frames N d key,
  let p := receiver area in
  let src := (sigma,ends k K (State M c) r) in
  let dst := (tau,Running (Invoke 136 (division_args p key) nextk) frames (State N d)) in
  client_at i (response_point (actual i) sigma own h k K r 0) src ->
  linked area h gq t dt g ->
  course drawing reply event count (stepping i) pi src es dst ->
  client_at i (invoked (actual i) tau p (Keys.enc_key key) nextk frames held entry) dst ->
  (exists e, In e es /\ affects p e = true) \/
  (exists g', linked area entry gq t dt g' /\
    map_at T_divisions (rows t) g' (State N d) p /\ NativeCxxLogic.below d N).
Proof.
  intros i pi area h gq t dt g sigma own k K M c r es tau held entry nextk frames N d key
    p src dst Client Link Run Next.
  destruct (existsb (affects p) es) eqn:Safe.
  { left. apply existsb_exists. exact Safe. }
  right. pose proof (projected_view _ _ _ _ _ _ _ _ _ Client) as View.
  assert (Tidy : tidy (actual i) own h).
  { destruct Client as ([_ Seen] & _). destruct r; cbn [src response_point ends snd turn_number done] in Seen;
      inversion Seen; assumption. }
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  destruct Link as (Table & Nodes & Rows & Fit & _ & Own).
  destruct (entering _ _ _ _ _ _ _ _ _ _ Next) as (T & Visible & Tags & _).
  assert (Current : store_of (snd src) = Some (State M c)) by (destruct r; reflexivity).
  assert (Low : root p < count src).
  { assert (Bound : root p < c).
    { destruct Map as (v & Read & _). exact (caller_below _ _ _ _ _ Tidy View _ _ Read). }
    destruct r; exact Bound. }
  destruct (map_course _ _ _ _ _ Run _ _ _ _ _ (State N d) Current eq_refl Map (proj1 Own) Low Safe)
    as [g' New].
  exists g'. split; [|exact (conj New (caller_below _ _ _ _ _ T Visible))].
  split; [exact Table|]. split; [exact Nodes|]. split; [exact Rows|]. split; [exact Fit|].
  split; [|exact Own]. exact (projected_map _ _ _ _ _ _ _ New Visible (separate_map _ _ _ _ _ _ _ Tags New Own)).
Qed.
