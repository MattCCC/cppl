(* Replay the text construction at the exact counter after the loop,
   including the platform's capacity choice and any allocation refusal. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition report_policy (E : platform) steps m j : platform :=
  {| object_size := object_size E; object_alignment := object_alignment E;
     row_size := row_size E; row_alignment := row_alignment E;
     shared_size := shared_size E; shared_alignment := shared_alignment E;
     max_size := max_size E; text_limit := text_limit E; inline_text := inline_text E;
     spare := spare E; NativeCxxPlatform.grown := fun op => NativeCxxPlatform.grown E (if Nat.eqb op m then j else op);
     buffer := buffer E; turn := turn E;
     refuses := fun op i r =>
       if Nat.eqb op m then refuses E j i r else refuses (replay_policy E steps) op i r;
     object_positive := object_positive E; object_aligned := object_aligned E;
     object_multiple := object_multiple E; object_bounded := object_bounded E;
     row_positive := row_positive E; row_aligned := row_aligned E; row_holds := row_holds E;
     shared_positive := shared_positive E; shared_aligned := shared_aligned E;
     max_size_bytes := max_size_bytes E; max_size_distance := max_size_distance E;
     max_size_largest := max_size_largest E; text_limit_bytes := text_limit_bytes E;
     inline_text_fits := inline_text_fits E;
     spare_natural := spare_natural E |}.


Lemma report_request : forall E steps m j site,
  text_request (report_policy E steps m j) m site = text_request E j site.
Proof.
  intros. unfold text_request.
  cbn [serve demand_of capacity_for invalid_length report_policy
       text_limit inline_text NativeCxxPlatform.grown refuses].
  unfold capacity_for. cbn [report_policy NativeCxxPlatform.grown].
  rewrite !Nat.eqb_refl. reflexivity.
Qed.

Lemma report_rows : forall E steps m n k l k' j,
  intervals m n steps -> bounded_log m n k l steps -> k <= k' ->
  Forall (routed (report_policy E steps k' j)) steps.
Proof.
  intros E steps m n k l k' j Times [_ [_ Bound]] Later.
  pose proof (one_policy E _ _ _ Times) as All.
  apply Forall_forall. intros [A [[i p]|]] InLog; [|exact I].
  specialize (proj1 (Forall_forall _ _) All _ InLog) as R.
  specialize (proj1 (Forall_forall _ _) Bound _ InLog) as Early.
  cbn [before_exit request_at] in Early.
  cbn [routed request_at allocator serves_row serve demand_of report_policy
       row_size row_alignment refuses] in R |- *.
  rewrite (proj2 (Nat.eqb_neq i k')) by lia. exact R.
Qed.

Definition classify E x y (body : exec bool) : exec (option overflow_site) :=
  ok <- body ;
  if ok then
    fits <- last_difference E x y ;
    ret (if fits then None else Some Constant)
  else ret (Some Coefficient).

Definition phase x y how :=
  match how with
  | Continue => if in_kind (KI 128) (x-y) then None else Some Constant
  | Overflow => Some Coefficient
  | Failed _ => None
  end.

Definition stage_exit (s : state) x y how : outcome state (option overflow_site) :=
  match how with
  | Failed e => Raised s e
  | _ => Returned s (phase x y how)
  end.

Lemma classified : forall E x y body initial M n how,
  below n M -> fits_wide y ->
  ends body initial (exit_at (State M n) how) ->
  ends (classify E x y body) initial
    (stage_exit (State M (after_clock how n)) x y how).
Proof.
  intros E x y body initial M n [| |e] B Y Run.
  - eapply completed_chain; [exact Run|].
    eapply completed_chain; [exact (last_difference_exact E x y M n B Y)|].
    exists 0. reflexivity.
  - eapply completed_chain; [exact Run|exists 0; reflexivity].
  - eapply interrupted_chain. exact Run.
Qed.

Definition notify_error F sc env (cleanup : exec unit) site :=
  r <- diagnostic F sc env site ; cleanup ;; ret (Some r).

Definition reported E F sc env x y cleanup body :=
  unwinding cleanup
    (mark <- classify E x y body ;
     match mark with None => ret None | Some site => notify_error F sc env cleanup site end).

Definition reported_exit s site answer : outcome state (option rv) :=
  match answer with
  | Some e => Raised s e
  | None => Returned s (Some (rejection site))
  end.

Definition delivered F n x y how s :=
  match how, phase x y how with
  | Failed e, _ => Raised s e
  | _, Some site => reported_exit s site (text_request F n site)
  | _, None => Returned s None
  end.

Definition kept (how : progress) (M N : heap) :=
  match how with Continue => M | _ => N end.

Lemma deliver_error : forall E F sc env x y cleanup body initial M n N site,
  below n M ->
  ends (classify E x y body) initial (Returned (State M n) (Some site)) ->
  (forall m, n <= m -> ends cleanup (State M m) (Returned (State N m) tt)) ->
  exists m, n < m /\
    ends (reported E F sc env x y cleanup body) initial
      (reported_exit (State N m) site (text_request F n site)).
Proof.
  intros E F sc env x y cleanup body initial M n N site B [i Run] Drop.
  destruct (diagnostic_exact F sc env site M n B) as [m [Time [[j Msg] _]]].
  destruct (Drop m ltac:(lia)) as [k Clean]. exists m. split; [exact Time|].
  exists (i+j+k). intros d Enough. unfold reported, unwinding, notify_error, chain.
  rewrite Run, Msg by lia. destruct (text_request F n site);
    cbn [diagnostic_result]; rewrite Clean by lia; reflexivity.
Qed.

Theorem delivery : forall E F sc env x y body cleanup initial M n N how,
  below n M -> fits_wide y ->
  ends body initial (exit_at (State M n) how) ->
  (forall m, n <= m -> ends cleanup (State M m) (Returned (State N m) tt)) ->
  let k := after_clock how n in
  exists m, k <= m /\
    (phase x y how <> None -> k < m) /\
    ends (reported E F sc env x y cleanup body) initial
      (delivered F k x y how (State (kept (after_constant x y how) M N) m)).
Proof.
  intros E F sc env x y body cleanup initial M n N how B Y Body Drop k.
  pose proof (classified E x y body initial M n how B Y Body) as Run.
  assert (Later : n <= k) by (unfold k; destruct how; cbn [after_clock]; lia).
  assert (Clean : forall m, k <= m -> ends cleanup (State M m) (Returned (State N m) tt))
    by (intros; apply Drop; lia).
  destruct how as [| |e].
  - cbn [stage_exit phase] in Run. cbn [phase after_constant delivered].
    destruct (in_kind (KI 128) (x-y)).
    + exists k. split; [lia|]. split; [congruence|].
      destruct Run as [j Run]. exists j. intros d H. unfold reported, unwinding, chain.
      rewrite Run by lia. reflexivity.
    + destruct (deliver_error E F sc env x y _ _ _ _ k N Constant
        (below_le _ _ _ B Later) Run Clean) as [m [Time Done]].
      exists m. split; [lia|]. split; [lia|exact Done].
  - destruct (deliver_error E F sc env x y _ _ _ _ k N Coefficient
      (below_le _ _ _ B Later) Run Clean) as [m [Time Done]].
    exists m. split; [lia|]. split; [lia|exact Done].
  - exists k. split; [lia|]. split; [cbn [phase]; congruence|].
    destruct Run as [i Run]. destruct (Clean k (le_n k)) as [j Free].
    exists (i+j). intros d H. unfold reported, unwinding, chain.
    rewrite Run by lia. cbn [stage_exit]. rewrite Free by lia. reflexivity.
Qed.
