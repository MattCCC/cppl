(* On whole arguments the guard only moves the counter.

   NativeKernelOpenCoverage.native_kernel_keeps_whole says that the guarded
   `check` ends on whole arguments as the pinned text is registered to end, and
   a Rejection is always one of those endings. This is the part it leaves open:
   the guard refuses no whole argument. Where both walks pass, the guarded text
   ends exactly as the pinned text does from some later counter: with the same
   object, exception and store (`guard_moves_the_counter`). The counter numbers
   the requests for storage and the objects made, so nothing else can tell the
   two runs apart. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeKernelProgram NativeKernelDepth NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelBoxes NativeKernelChecker NativeKernelAcceptance
  KernelEntry NativeKernelOpenObjects NativeObligations NativeKernelGuardText NativeKernelGuardRun NativeKernelGuardWalks NativeKernelGuardEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* The two refusals, and the statements after them: the pinned text has the
   depth test and then these. *)
Definition goal_test : stmt := Eval vm_compute in match after 6 check_block with SSeq s _ => s | _ => SSkip end.
Definition evidence_test : stmt := Eval vm_compute in match after 7 check_block with SSeq s _ => s | _ => SSkip end.
Definition pinned_statements : stmt := Eval vm_compute in after 8 check_block.
Definition pinned_check_function : func := Eval vm_compute in
  match kernel_function entry_point with Some f => f | None => Func "" "" false "" false false false [] [] [] (TyName "void" []) [] None end.
Theorem pinned_check_is : kernel_function entry_point = Some pinned_check_function.
Proof. vm_compute. reflexivity. Qed.
Theorem guard_is_inserted :
  fn_body pinned_check_function = Some (STry (SBlock (SSeq depth_test pinned_statements)) check_handlers) /\
  fn_body guarded_check_function = Some (STry (SBlock check_block) check_handlers) /\
  after 6 check_block = SSeq goal_test (SSeq evidence_test pinned_statements).
Proof. split; [reflexivity | split; reflexivity]. Qed.

(* The pinned body, taken apart as `check_body_binds` takes the guarded one. *)
Lemma pinned_body_binds : forall refuse a b c d,
  kernel_body refuse (kernel refuse) entry_point [a; b; c; d] =
  bind_reference refuse kernel_layout (RClass C_Context) a (fun pc =>
  bind_reference refuse kernel_layout (RClass C_Proposition) b (fun pp =>
  bind_reference refuse kernel_layout (RClass C_ProofTerm) c (fun pe =>
  bind_reference refuse kernel_layout (RClass C_CoreLimits) d (fun pl =>
    r <- run_stmt refuse (arguments pc pp pe pl) (STry (SBlock (SSeq depth_test pinned_statements)) check_handlers) (fun _ => ret CNext) ; returned check_kind r)))).
Proof.
  intros. unfold kernel_body. rewrite pinned_check_is. unfold run_function.
  generalize (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse)). intros X.
  lazy -[bind_reference chain ret returned kernel_layout]. reflexivity.
Qed.
(* The statements after the guard name none of the walks. *)
Lemma walks_unnamed : forall refuse T t W k E c p e l,
  run_stmt refuse (check_names T t W k E c p e l) pinned_statements (fun _ => ret CNext) = run_stmt refuse (arguments c p e l) pinned_statements (fun _ => ret CNext).
Proof.
  intros. let u := eval residual in (run_stmt refuse (check_names T t W k E c p e l) pinned_statements (fun _ => ret CNext)) in
  let w := eval residual in (run_stmt refuse (arguments c p e l) pinned_statements (fun _ => ret CNext)) in change (u = w). reflexivity.
Qed.

(* A test that lets the run go on. *)
Lemma test_passes : forall refuse env s rest d t t', match s with SIf _ _ _ _ _ => True | _ => False end ->
  run_stmt refuse env s (fun _ => ret CNext) d t = Some (Returned t' CNext) -> run_stmt refuse env s (fun _ => rest) d t = rest d t'.
Proof.
  intros refuse env s rest d t t' I H. destruct s; try contradiction. rewrite exec_if in *. cbv beta in *. unfold then_, chain in *.
  match goal with |- match ?m with _ => _ end = _ => destruct m as [[u [| | |r]|u x| |]|]; try discriminate H end. injection H as <-. reflexivity.
Qed.
(* What surrounds the depth test sees only how it and the rest end. *)
Lemma around_ends : forall refuse c p e l rest rest' d t t',
  run_stmt refuse (arguments c p e l) depth_test (fun _ => rest) d t = run_stmt refuse (arguments c p e l) depth_test (fun _ => rest') d t' ->
  check_around refuse c p e l rest d t = check_around refuse c p e l rest' d t'.
Proof.
  intros refuse c p e l rest rest' d t t' H. cbv beta delta [check_around chain then_ catching]. rewrite H. reflexivity.
Qed.

(* A pinned function ends as its body does. *)
Lemma kernel_body_ends : forall refuse i args s o, ends (kernel refuse i args) s o -> ends (kernel_body refuse (kernel refuse) i args) s o.
Proof.
  intros refuse i args s o [n R]. exists (S n). intros [|d] L; [lia|]. pose proof (R (S d) ltac:(lia)) as E. unfold kernel in E. cbn [kernel_at] in E.
  pose proof (kernel_body_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) (S d) (S d) (kernel_at refuse d) (kernel refuse) i args (le_n _)) as F.
  specialize (F (fun j bs u => kernel_at_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) (S d) (S d) (le_n _) d (S d) j bs (Nat.le_succ_diag_r d) u) s).
  rewrite E in F. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.

(* A parameter that names an object of its type. *)
Lemma refers_here : forall A refuse layout t p v (k : place -> exec A) d s, fetch (memory s) p = Some v -> has_type t v = true -> t <> RAny ->
  bind_reference refuse layout t (RLoc p) k d s = k p d s.
Proof.
  intros A refuse layout t p v k d s F T N. unfold bind_reference. destruct t; try contradiction; unfold chain, peek; rewrite F; cbv beta iota; rewrite T; reflexivity.
Qed.

(* A test that ends the run. *)
Lemma test_stops : forall refuse env s rest d t o, match s with SIf _ _ _ _ _ => True | _ => False end ->
  run_stmt refuse env s (fun _ => ret CNext) d t = Some o -> match o with Returned _ CNext => False | _ => True end ->
  run_stmt refuse env s (fun _ => rest) d t = Some o.
Proof.
  intros refuse env s rest d t o I H N. destruct s; try contradiction. rewrite exec_if in *. cbv beta in *. unfold then_, chain in *.
  match goal with |- match ?m with _ => _ end = _ => destruct m as [[u [| | |r]|u x| |]|]; try discriminate H end; injection H as <-; try contradiction; reflexivity.
Qed.
Lemma ends_on : forall m M n n', wp m (fun t c => exists k, t = State M k /\ n' <= k /\ c = CNext) (fun _ _ => False) (State M n) ->
  exists k, n' <= k /\ ends m (State M n) (Returned (State M k) CNext).
Proof. intros m M n n' [[t c|t x| |] [R H]]; try contradiction. destruct H as (k & -> & L & ->). exists k. split; [exact L | exact R]. Qed.
Ltac run_test := lazymatch goal with |- wp ?m ?Q ?E ?s => let r := eval residual in m in change (wp r Q E s) end.

Theorem guard_moves_the_counter : forall refuse p0 p1 p2 p3 ds revision P e L M n, below n M -> limits_fit L ->
  fetch M p0 = Some (enc_context ds revision) -> fetch M p1 = Some (enc_any_prop P) -> fetch M p2 = Some (enc_any_evid e) -> fetch M p3 = Some (enc_limits L) ->
  walk_prop P = true -> walk_evid e = true ->
  exists n', n <= n' /\ forall o, ends (kernel refuse entry_point [RLoc p0; RLoc p1; RLoc p2; RLoc p3]) (State M n') o ->
    ends (guarded refuse guarded_check_point [RLoc p0; RLoc p1; RLoc p2; RLoc p3]) (State M n) o.
Proof.
  intros refuse p0 p1 p2 p3 ds revision P e L M n B FL F0 F1 F2 F3 WP We.
  destruct (declared_walks refuse p0 p1 p2 p3) as (T & t & W & k & E & Names & HW & HE).
  set (tail := run_stmt refuse (arguments p0 p1 p2 p3) pinned_statements (fun _ => ret CNext)).
  set (guard := run_stmt refuse (check_names T t W k E p0 p1 p2 p3) (after 6 check_block) (fun _ => ret CNext)).
  assert (Guarded : forall d u, memory u = M ->
    check_body refuse (kernel refuse) [RLoc p0; RLoc p1; RLoc p2; RLoc p3] d u = check_around refuse p0 p1 p2 p3 guard d u).
  { intros d u HM. rewrite check_body_binds.
    do 4 (etransitivity; [eapply refers_here; [rewrite HM; eassumption | reflexivity | discriminate] | cbv beta]).
    change check_block with (SSeq depth_test (after 1 check_block)). rewrite tried, depth_tested. cbv beta. rewrite walks_are_declared, Names. reflexivity. }
  assert (Pinned : forall d u, memory u = M ->
    kernel_body refuse (kernel refuse) entry_point [RLoc p0; RLoc p1; RLoc p2; RLoc p3] d u = check_around refuse p0 p1 p2 p3 tail d u).
  { intros d u HM. rewrite pinned_body_binds.
    do 4 (etransitivity; [eapply refers_here; [rewrite HM; eassumption | reflexivity | discriminate] | cbv beta]).
    rewrite tried, depth_tested. reflexivity. }
  destruct (Z.eq_dec (Z.of_nat (max_term_depth L)) 4294967295) as [Full|Room].
  - (* The depth test returns in both. *)
    assert (Stop : exists o, ends (run_stmt refuse (arguments p0 p1 p2 p3) depth_test (fun _ => ret CNext)) (State M n) o /\
      match o with Returned _ CNext => False | _ => True end).
    { assert (S : wp (run_stmt refuse (arguments p0 p1 p2 p3) depth_test (fun _ => ret CNext)) (fun _ c => c <> CNext) (fun _ _ => True) (State M n)).
      { run_test. repeat (first [step | split_if]; try (exfalso; lia)). all: first [discriminate | unfold limits_fit, fits_index in FL; lia]. }
      destruct S as [o [R H]]. exists o. split; [exact R|]. destruct o as [? [| | |]|? ?| |]; try exact I; contradiction. }
    destruct Stop as [o [[k1 R1] N]]. exists n. split; [apply le_n|]. intros o' R'. apply guarded_check_ends.
    destruct (kernel_body_ends _ _ _ _ _ R') as [k2 R2]. exists (Nat.max k1 k2). intros d Ld.
    rewrite <- (R2 d ltac:(lia)), Guarded, Pinned by reflexivity. apply around_ends.
    rewrite !(test_stops refuse (arguments p0 p1 p2 p3) depth_test _ d (State M n) o I (R1 d ltac:(lia)) N). reflexivity.
  - (* It passes in both, and so do the walks. *)
    assert (Test : forall m, below m M -> ends (run_stmt refuse (arguments p0 p1 p2 p3) depth_test (fun _ => ret CNext)) (State M m) (Returned (State M (S m)) CNext)).
    { intros m Bm. assert (S : wp (run_stmt refuse (arguments p0 p1 p2 p3) depth_test (fun _ => ret CNext)) (fun t c => t = State M (S m) /\ c = CNext) (fun _ _ => False) (State M m)).
      { run_test. repeat (first [step | split_if]; try (exfalso; lia)). all: first [reflexivity | unfold limits_fit, fits_index in FL; lia]. }
      destruct S as [[u c|u x| |] [R H]]; try contradiction. destruct H as [-> ->]. exact R. }
    set (names := check_names T t W k E p0 p1 p2 p3) in *.
    assert (B1 : below (S n) M) by below_tac.
    assert (Goal_walked : exists k1, S n <= k1 /\ ends (run_stmt refuse names goal_test (fun _ => ret CNext)) (State M (S n)) (Returned (State M k1) CNext)).
    { apply ends_on. unfold names. run_test. repeat (first [walk_known | step | split_if]; try congruence). eexists. repeat split; lia. }
    destruct Goal_walked as [k1 [L1 R1]].
    assert (B2 : below k1 M) by below_tac.
    assert (Evidence_walked : exists k2, k1 <= k2 /\ ends (run_stmt refuse names evidence_test (fun _ => ret CNext)) (State M k1) (Returned (State M k2) CNext)).
    { apply ends_on. unfold names. run_test. repeat (first [walk_known | step | split_if]; try congruence). eexists. repeat split; lia. }
    destruct Evidence_walked as [k2 [L2 R2]].
    destruct k2 as [|m]; [lia|]. exists m. split; [lia|]. intros o R. apply guarded_check_ends.
    assert (B3 : below m M) by below_tac.
    destruct (kernel_body_ends _ _ _ _ _ R) as [d3 R3], (Test n B) as [d0 R0], (Test m B3) as [d4 R4], R1 as [d1 R1], R2 as [d2 R2].
    exists (d0 + d1 + d2 + d3 + d4). intros d Ld.
    rewrite <- (R3 d ltac:(lia)), Guarded, Pinned by reflexivity. apply around_ends.
    rewrite (test_passes refuse _ depth_test guard d _ _ I (R0 d ltac:(lia))), (test_passes refuse _ depth_test tail d _ _ I (R4 d ltac:(lia))).
    unfold guard, tail. fold names.
    change (run_stmt refuse names (after 6 check_block) (fun _ => ret CNext)) with
      (run_stmt refuse names goal_test (fun _ => run_stmt refuse names evidence_test (fun _ => run_stmt refuse names pinned_statements (fun _ => ret CNext)))).
    rewrite (test_passes refuse names goal_test _ d _ _ I (R1 d ltac:(lia))), (test_passes refuse names evidence_test _ d _ _ I (R2 d ltac:(lia))).
    unfold names. rewrite walks_unnamed. reflexivity.
Qed.
