(* The final loop of Checker::contradiction reads an unchanged table.
   The first nonzero node selects the diagnostic in the captured body. *)
From Stdlib Require Import Sorting.Sorted List String Bool ZArith Arith Lia Sorting.Permutation.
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
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps NativeUnrTableSubtractResult
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableCombination.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
From CppL Require Import NativeUnrTableResident NativeUnrTableLoan.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation range_loop := (NativeUnrSource.turns_over 123 125).
Local Abbreviation item q idx := (RVal (VIter q idx)).

Definition final_scan := Eval vm_compute in
  match kernel_function 317 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq _ (SSeq scan _)))))) => scan
    | _ => SSkip end
  | _ => SSkip end.
Definition scan_body := Eval vm_compute in
  match final_scan with SForRange _ _ _ a => a | _ => SSkip end.
Definition negative := Eval vm_compute in
  match scan_body with SBlock (SIf _ _ _ a _) => a | _ => SSkip end.
Definition scan_env c ty a sum this :=
  [("constant",c);("coefficients",LObj ty (at_cell a));("sum",sum);("this",this)].
Definition scan_row env d :=
  NativeUnrSource.declare_names kernel_layout checker_scope (TyRef (TyConst TyAuto))
    ["variable";"coefficient"] (RLoc d) env
    (fun scope => combine_run sum_kind None scope scan_body (fun _ => done CNext)).
Definition scan_failed env d :=
  let names := ("coefficient",LRef RAny (coefficient_field d)) ::
               ("variable",LRef RAny (variable_field d)) :: env in
  then_ (then_ (combine_run sum_kind None names negative (fun _ => done CNext))
          (done CNext)) (done CNext).

Local Opaque NativeCxxInteger.convert NativeUnrMarks.table_here NativeUnrMarks.table_entry.
Lemma zero_test : forall E M n env d v x ret K,
  fetch M d = Some (VPair (V_index v) (V_wide x)) -> NativeKernelObjects.fits_wide x ->
  passage E [] (Running (scan_row env d ret) K (State M n))
    (Running (if Z.eqb x 0 then ret CNext else scan_failed env d ret) K (State M n)).
Proof.
  intros * Pair Fit.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide x) Pair eq_refl) as Coeff.
  expose_source. eapply pass_load; [exact Pair|reflexivity|reflexivity|].
  expose_source. eapply pass_load; [exact Coeff|reflexivity|reflexivity|].
  expose_source. change (Z.max 128 32) with 128%Z.
  rewrite (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl),
          (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Fit)).
  destruct (Z.eqb x 0); apply resting.
Qed.

Lemma zero_at : forall v acc, all_zero acc = true -> coeff_at v acc = 0%Z.
Proof.
  intros v acc. unfold all_zero. induction acc as [|[u z] acc IH]; [reflexivity|].
  cbn [coeff_at forallb snd]. rewrite Bool.andb_true_iff,Z.eqb_eq.
  intros [-> Good]. destruct (Nat.eqb u v); [reflexivity|exact (IH Good)].
Qed.
Definition zero_prefix (rs : list (nat * Z)) index :=
  forall k r, k < index -> nth_error rs k = Some r -> snd r = 0%Z.
Definition scan_outcome env q ret rs acc last :=
  if all_zero acc then last = ret CNext
  else exists index v x rem,
    let n := List.length (enc_terms rs) in
    nth_error rs index = Some (v,x) /\ x <> 0%Z /\ zero_prefix rs index /\
    S index + rem = n /\
    last = scan_failed env (NativeUnrSource.row_at q index)
      (turn_cont q index n rem (scan_row env) ret).

(* Project a run at its actual dispatch boundaries.  AtClient cannot
   skip a marked invocation, including the first one after a return. *)
Theorem resident_path : forall s p es t q,
  walk segment event resident_step (AtClient s p) es (AtClient t q) ->
  physical_path p es q.
Proof.
  intros * Run.
  assert (Split : forall x es y, walk segment event resident_step x es y ->
    forall t q, y = AtClient t q ->
    exists u r prefix suffix, es = prefix ++ suffix /\
      walk segment event segment_step x prefix (AtClient u r) /\ physical_path r suffix q).
  { clear. intros x es y Steps. induction Steps as [x|x e y fs z Step Rest IH]; intros t q End.
    - subst x. exists t,q,[],[]. split;[reflexivity|]. split;[constructor|apply physical_client;constructor].
    - destruct (IH _ _ End) as (u & r & prefix & suffix & -> & Member & Tail).
      destruct x as [s p|E w ctx st|s p].
      1,2: exists u,r,(e::prefix),suffix; split;[reflexivity|];split;[econstructor;eassumption|exact Tail].
      exists s,p,[],(e::prefix ++ suffix). split;[reflexivity|]. split;[constructor|].
      cbn [resident_step] in Step. destruct (at_table p) eqn:Here.
      + change (physical_path p ((e::prefix) ++ suffix) q).
        eapply physical_join;[eapply physical_member; econstructor; [exact Step|exact Member]|exact Tail].
      + destruct (B.stepP p) as [[a b]|] eqn:Head; [|discriminate].
        injection Step as -> <-. inversion Member; subst; [|discriminate].
        eapply physical_join with (es := [e]); [|exact Tail].
        apply physical_client. econstructor; [unfold non_table_step; now rewrite Here,Head|constructor]. }
  destruct (Split _ _ _ Run _ _ eq_refl) as (u & r & prefix & suffix & -> & Member & Tail).
  inversion Member; subst; [exact Tail|discriminate].
Qed.

Definition read_steps x es y :=
  walk segment event resident_step x es y /\
  walk (bool * segment)%type event loan_step (false,x) es (false,y).

Lemma read_client : forall s p es q,
  walk B.point event non_table_step p es q ->
  read_steps (AtClient s p) es (AtClient s q).
Proof.
  intros * Run. exact (conj (resident_client _ _ _ _ Run) (loan_client _ _ _ _ Run)).
Qed.

Lemma read_segment : forall s p es t q,
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  subscript p = false ->
  read_steps (AtClient s p) es (AtClient t q).
Proof.
  intros * Run Read. split;[exact (resident_member _ _ _ _ _ Run)|].
  pose proof (loan_member _ _ _ _ _ Run) as Full.
  rewrite Read in Full. unfold delivered in Full. now destruct (snd (snd q)).
Qed.

Lemma read_append : forall x es y fs z, read_steps x es y -> read_steps y fs z ->
  read_steps x (es ++ fs) z.
Proof.
  intros * [Run Loan] [Tail End].
  exact (conj (resident_join _ _ _ _ _ Run Tail) (loan_join _ _ _ _ _ Loan End)).
Qed.

Definition scan_run B cq base A op part m x es y :=
  exists last, m <= last /\ read_steps
    (AtClient (Site base cq A (State B m) op part) x) es
    (AtClient (Site base cq A (State B last) op part) y).

Theorem scan_terms : forall i u sigma own h K M c B m A (op part : nat) cq gq t rs g a constant ty sum this (k : links -> prog control) reply acc,
  let p := at_cell a in let q := stamped g p in
  let env := scan_env constant ty a sum this in
  let ret := fun ctl => match ctl with CNext => k env | _ => done ctl end reply in
  let body := scan_row env in let n := List.length (enc_terms rs) in
  let cmd := combine_run sum_kind None env final_scan k reply in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State M c)) in
  table_in B cq gq t -> NativeCxxLogic.below m B ->
  rows t = enc_terms rs -> rows_fit rs -> tabulates rs acc ->
  map_at T_terms (enc_terms rs) g (State M c) p ->
  client_at i initial origin ->
  exists events es after last,
    let target := (sigma,Running last K (State M c)) in
    scan_outcome env q ret rs acc last /\
    requests events = [] /\ requests es = [] /\
    scan_run B cq p A op part m initial events (at_host i sigma own after last K) /\
    through_call i origin (table_reply i u) es target /\
    client_at i (at_host i sigma own after last K) target.
Proof.
  intros i u sigma own h K M c B m A op part cq gq t rs g a constant ty sum this k reply acc p q env ret body n cmd initial origin
    Table Low Rows Fit Tab Map At.
  assert (Len : n = List.length (cells t)).
  { unfold n. rewrite <- Rows. apply NativeUnrTableInsert.rows_cells. }
  assert (Size : n = List.length rs) by (unfold n,enc_terms; apply length_map).
  destruct coefficient_site as (_ & _ & _ & _ & Mark).
  destruct (range_begin i u A sigma own h K M c T_terms (enc_terms rs) g p B m op part cq gq t
    checker_scope (EId "coefficients" []) body ret Mark Len Map Table At)
    as (first & pre & Path & _ & Free & Paid & Trace & Linked & a0 & b0 & left & right & Shape & Head & First & Past & BeginRead & PastRead).
  set (run := fun index remaining =>
    range_loop remaining (item q index) (item q n) body ret).
  let answer := match goal with |- ?goal => goal end in
  assert (Begin : forall remaining index cur front prefix f,
    index + remaining = n -> zero_prefix rs index -> NativeCxxLogic.below f B ->
    requests front = [] -> requests prefix = [] ->
    m <= f ->
    read_steps (AtClient (Site p cq A (State B m) op part) initial)
      front (AtClient (Site p cq A (State B f) op part) (at_host i sigma own cur (run index remaining) K)) ->
    through_call i origin (table_reply i u) prefix (sigma,Running (run index remaining) K (State M c)) ->
    client_at i (at_host i sigma own cur (run index remaining) K)
      (sigma,Running (run index remaining) K (State M c)) ->
    answer).
  2: { eapply (Begin n 0 h first pre m);
         [reflexivity|intros j r Less; lia|exact Low|exact Free|exact Paid|lia| |exact Trace|exact Linked].
       rewrite Shape. eapply read_append with (es := [Action Access]).
       - apply read_client. econstructor;[exact Head|constructor].
       - exact (read_append _ _ _ _ _ (read_segment _ _ _ _ _ First BeginRead) (read_segment _ _ _ _ _ Past PastRead)). }
  clear At Low Free Paid Path Trace Linked a0 b0 left right Shape Head First Past BeginRead PastRead.
  induction remaining as [|rem IH]; intros index cur front prefix f Until Done Bound NoF NoE Growth Walk Before Here.
  - assert (Stop : run index 0 = ret CNext).
    { unfold run. rewrite Nat.add_0_r in Until. rewrite Until.
      exact (proj2 (proj2 (range_stop q n n 0 body ret (RVal VUnit)))). }
    assert (Zero : all_zero acc = true).
    { apply (tabulates_zero _ _ Tab). intros r Row. apply In_nth_error in Row as [j Row].
      apply (Done j r); [|exact Row]. rewrite Nat.add_0_r in Until.
      rewrite Until,Size. apply nth_error_Some. rewrite Row. discriminate. }
    exists front,prefix,cur,(ret CNext).
    split; [unfold scan_outcome; now rewrite Zero|]. split; [exact NoF|]. split; [exact NoE|].
    rewrite Stop in Walk,Before,Here. split;[exists f;exact (conj Growth Walk)|exact (conj Before Here)].
  - destruct (nth_error (cells t) index) as [node|] eqn:Node.
    2: { apply nth_error_None in Node. clear -Until Len Node. lia. }
    destruct (nth_error rs index) as [[v x]|] eqn:Row.
    2: { apply nth_error_None in Row. clear -Until Size Row. lia. }
    pose proof (map_row _ _ _ _ _ _ _ _ Map (NativeKernelLinear.nth_terms _ _ _ Row)) as Read.
    assert (X : NativeKernelObjects.fits_wide x).
    { unfold rows_fit in Fit. apply every_forall in Fit.
      exact (proj2 ((proj1 (Forall_forall _ _)) Fit _ (nth_error_In _ _ Row))). }
    destruct (range_read i u A sigma own cur K M c T_terms (enc_terms rs) g p
      B f op part cq gq t index node rem body ret Len Map Bound Table Node Here)
      as (fs & es & Stepped & _ & FreeF & FreeE & Run & Linked).
    set (cont := turn_cont q index n rem body ret).
    set (d := NativeUnrSource.row_at q index).
    set (next := if Z.eqb x 0 then cont CNext else scan_failed env d cont).
    assert (Joined : through_call i origin (table_reply i u) (prefix ++ es)
       (sigma,Running (body d cont) K (State M c))).
    { apply keep_course; [eapply course_app; [exact (proj1 Before)|exact (proj1 Run)]
        |intros [Bad|Bad]; discriminate]. }
    destruct (client_progress i origin (prefix ++ es) u sigma own cur (body d cont) K M c
      (fun _ => next) K (State M c) (Normal (RVal VUnit)) [] Joined Linked
      (zero_test (actual i) M c env d v x cont K Read X))
      as (more & events & after & Price & Cost & Test & Through & Back).
    pose proof (read_append _ _ _ _ _
      (read_append _ _ _ _ _ Walk (read_segment _ _ _ _ _ Stepped
        ltac:(cbn [subscript snd NativeUnrSource.turns_over NativeUnrSource.same_spot];
          rewrite (proj2 (Nat.eqb_neq index (List.length (enc_terms rs))) ltac:(unfold n in Until;lia)); reflexivity)))
      (read_client _ _ _ _ Test)) as All.
    assert (Free : requests ((front ++ fs) ++ events) = []) by
      (unfold requests in *; rewrite !flat_map_app,NoF,FreeF,Cost; reflexivity).
    assert (Paid : requests ((prefix ++ es) ++ more) = []) by
      (unfold requests in *; rewrite !flat_map_app,NoE,FreeE,Price; reflexivity).
    unfold next in *. destruct (Z.eqb x 0) eqn:Decision.
    2: { exists ((front ++ fs) ++ events),((prefix ++ es) ++ more),after,(scan_failed env d cont).
         split; [|split;[exact Free|];split;[exact Paid|];split;
              [exists (S f);split;[lia|exact All]|exact (conj Through Back)]].
         unfold scan_outcome. apply Z.eqb_neq in Decision.
         destruct (all_zero acc) eqn:Zero.
         - destruct (proj1 (proj2 (proj2 Tab) _ _) (nth_error_In _ _ Row)) as [_ Value].
           rewrite (zero_at v acc Zero) in Value. exfalso. apply Decision. symmetry. exact Value.
         - exists index,v,x,rem. split; [exact Row|]. split; [exact Decision|].
           split; [exact Done|]. split; [rewrite Nat.add_succ_r in Until; exact Until|reflexivity]. }
    pose proof (NativeCxxLogic.below_later _ (S f) _ Bound (Nat.le_succ_diag_r _)) as Later.
    destruct (range_continue i u A sigma own after K M c T_terms (enc_terms rs) g p B (S f)
      op part cq gq t index node rem body ret CNext Len Map Later Table Node (or_introl eq_refl) Back)
      as (fs' & es' & Again & _ & NoF' & NoE' & Continued & Client).
    eapply (IH (S index) after (((front ++ fs) ++ events) ++ fs') (((prefix ++ es) ++ more) ++ es') (S (S f))).
    + rewrite Nat.add_succ_r in Until. exact Until.
    + intros j r Less Lookup. destruct (Nat.eq_dec j index) as [->|Other].
      * rewrite Row in Lookup. injection Lookup as <-. exact (proj1 (Z.eqb_eq _ _) Decision).
      * apply (Done j); [clear -Less Other;lia|exact Lookup].
    + exact (NativeCxxLogic.below_later _ _ _ Later (Nat.le_succ_diag_r _)).
    + unfold requests in *. rewrite flat_map_app,Free,NoF'. reflexivity.
    + unfold requests in *. rewrite flat_map_app,Paid,NoE'. reflexivity.
    + lia.
    + exact (read_append _ _ _ _ _ All (read_segment _ _ _ _ _ Again eq_refl)).
    + apply keep_course; [eapply course_app; [exact (proj1 Through)|exact (proj1 Continued)]
        |intros [Bad|Bad]; discriminate].
    + exact Client.
Qed.
