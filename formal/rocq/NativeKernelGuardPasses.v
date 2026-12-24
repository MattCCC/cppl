(* On whole arguments the guard passes, or fails to get storage.

   A Rejection is one of the endings that the statements about `check` allow for
   any arguments (NativeObligations.ends_exactly), so none of them says that the
   guard refuses no whole argument. This module says it. `unguarded_check` is
   the body of `check` without the block of its guard, made from the text by
   leaving that block out. Where the proposition and the evidence are whole, the
   call ends with a failure to get storage for a vector of the guard, on the
   caller's store, or it ends exactly as the body without the guard does from
   some later counter: with the same object, exception and store
   (`guard_passes_or_fails`). The counter numbers the requests for storage and
   the objects made, so nothing else can tell the two runs apart.
   `define_guard_passes_or_fails` is the same of `Context::define`: its
   statements from the guard on against those after the guard.

   `entries_are_not_called`: no function of the kernel calls either of the two,
   under a name or without one, so a guard runs once for each call from outside.

   `type_of` and `normalize` have no guard. Each is one try block with one
   handler, which takes std::bad_variant_access and nothing else
   (`handlers_take_bad_variant_access`), so the failure of a request for storage
   leaves them. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeKernelProgram NativeKernelDepth NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelBoxes NativeKernelChecker
  KernelEntry NativeKernelOpenObjects NativeObligations NativeKernelOpenDefinition NativeKernelGuardCalls NativeKernelGuardVectors NativeKernelGuardWalks NativeKernelGuardEntry
  NativeKernelGuardDefineEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Definition no_entry (i : positive) : bool := negb (Pos.eqb i entry_point) && negb (Pos.eqb i define_point).
Theorem entries_are_not_called : kept_tables no_entry kernel_tables = true /\
  forallb (fun f => at_heap_level (snd f) || kept_function no_entry kernel_names (snd f)) kernel_functions = true.
Proof. split; [vm_compute; reflexivity | vm_cast_no_check (eq_refl true)]. Qed.

(* ------------------------------------------------------------------------ *)
(* `check`.                                                                 *)

Definition unguarded_check (refuse : platform) (c p e l : place) : exec rv :=
  (r <- run_stmt refuse (arguments c p e l) (STry (SBlock (SSeq depth_test checking)) check_handlers) (fun _ => ret CNext) ; returned check_kind r).

(* A parameter that names an object of its type. *)
Lemma refers_here : forall A refuse layout t p v (k : place -> exec A) d s, fetch (memory s) p = Some v -> has_type t v = true -> t <> RAny ->
  bind_reference refuse layout t (RLoc p) k d s = k p d s.
Proof.
  intros A refuse layout t p v k d s F T N. unfold bind_reference. destruct t; try contradiction; unfold chain, peek; rewrite F; cbv beta iota; rewrite T; reflexivity.
Qed.

(* The try block sees how a first part ends: what follows a part that goes on
   runs from there, and what follows one that does not go on is not reached. *)
Lemma around_after : forall refuse call c p e l first rest s t o, ends first s (Returned t CNext) ->
  ends (check_around refuse call c p e l (then_ first rest)) s o -> ends (check_around refuse call c p e l rest) t o.
Proof.
  intros refuse call c p e l first rest s t o [d1 R1] [d2 R2]. exists (d1 + d2). intros d Ld. rewrite <- (R2 d ltac:(lia)).
  cbv beta delta [check_around chain then_ catching]. rewrite (R1 d ltac:(lia)). reflexivity.
Qed.
Lemma around_stops : forall refuse call c p e l first rest rest' s u o, ends first s u -> match u with Returned _ CNext => False | _ => True end ->
  ends (check_around refuse call c p e l (then_ first rest)) s o -> ends (check_around refuse call c p e l (then_ first rest')) s o.
Proof.
  intros refuse call c p e l first rest rest' s u o [d1 R1] N [d2 R2]. exists (d1 + d2). intros d Ld. rewrite <- (R2 d ltac:(lia)).
  cbv beta delta [check_around chain then_ catching]. rewrite (R1 d ltac:(lia)). destruct u as [t [| | |r]|t x| |]; try contradiction; reflexivity.
Qed.

Theorem guard_passes_or_fails : forall refuse p0 p1 p2 p3 ds revision P e L M n, below n M -> limits_fit L ->
  fetch M p0 = Some (enc_context ds revision) -> fetch M p1 = Some (enc_any_prop P) ->
  fetch M p2 = Some (enc_any_evid e) -> fetch M p3 = Some (enc_limits L) -> walk_prop P = true -> walk_evid e = true ->
  (exists n' x, n <= n' /\ only_allocation x /\
     ends (kernel refuse entry_point [RLoc p0; RLoc p1; RLoc p2; RLoc p3]) (State M n) (Raised (State M n') x))
  \/ (exists n', n <= n' /\ forall o,
     ends (unguarded_check refuse p0 p1 p2 p3) (State M n') o ->
     ends (kernel refuse entry_point [RLoc p0; RLoc p1; RLoc p2; RLoc p3]) (State M n) o).
Proof.
  intros refuse p0 p1 p2 p3 ds revision P e L M n B FL F0 F1 F2 F3 WP We.
  destruct (depth_test_apart refuse (kernel refuse) (arguments p0 p1 p2 p3)) as [m Em].
  set (G := run_stmt refuse (arguments p0 p1 p2 p3) guard_block (fun _ => ret CNext)).
  set (T := run_stmt refuse (arguments p0 p1 p2 p3) checking (fun _ => ret CNext)).
  assert (Call : forall o, ends (check_around refuse (kernel refuse) p0 p1 p2 p3 (then_ m (then_ G T))) (State M n) o ->
    ends (kernel refuse entry_point [RLoc p0; RLoc p1; RLoc p2; RLoc p3]) (State M n) o).
  { intros o [N R]. apply kernel_ends. rewrite check_body_binds. exists N. intros d Ld.
    do 4 (etransitivity; [eapply refers_here; [eassumption | reflexivity | discriminate] | cbv beta]).
    rewrite check_statements_are, check_block_is, sequence_first, Em, block_first. exact (R d Ld). }
  assert (Bare : unguarded_check refuse p0 p1 p2 p3 = check_around refuse (kernel refuse) p0 p1 p2 p3 (then_ m T)).
  { unfold unguarded_check, check_around. rewrite tried, sequence_first, Em. reflexivity. }
  rewrite Bare. clear Bare. destruct (full_depth L) eqn:Full.
  - (* The depth test ends both. *)
    destruct (depth_test_runs refuse p0 p1 p2 p3 L M n (fun _ c => c <> CNext) (fun _ _ => True) B F3 FL) as [u [R H]].
    { intros _ k _ X. discriminate X. }
    { intros X. rewrite Full in X. discriminate X. }
    { intros k x _ _. exact I. }
    rewrite (Em (fun _ => ret CNext)) in R. apply ends_then_nothing in R. right. exists n. split; [apply le_n|]. intros o R'. apply Call.
    refine (around_stops _ _ _ _ _ _ _ _ _ _ _ _ R _ R'). destruct u as [? [| | |]|? ?| |]; try exact I. contradiction (H eq_refl).
  - (* It lets both go on, one number further. *)
    unfold full_depth in Full. apply Z.eqb_neq in Full. change (2 ^ 32 - 1)%Z with 4294967295%Z in Full.
    assert (Test : forall k, below k M -> ends m (State M k) (Returned (State M (S k)) CNext)).
    { intros k Bk. assert (Go : wp (run_stmt refuse (arguments p0 p1 p2 p3) depth_test (fun _ => ret CNext))
        (fun t c => t = State M (S k) /\ c = CNext) (fun _ _ => False) (State M k)).
      { run_statements. repeat (first [step | split_if]; try (exfalso; lia)). all: first [split; reflexivity | unfold limits_fit, fits_index in FL; lia]. }
      destruct Go as [[u c|u x| |] [R H]]; try contradiction. destruct H as [-> ->].
      rewrite (Em (fun _ => ret CNext)) in R. exact (ends_then_nothing _ _ _ R). }
    destruct (guard_runs refuse p0 p1 p2 p3 P e M (S n) (fun t c => exists w, t = State M w /\ S n <= w /\ c = CNext)
      (fun t x => exists w, t = State M w /\ S n <= w /\ only_allocation x) ltac:(below_tac) F1 F2) as [u [R H]].
    { intros w Lw. unfold guard_answer. rewrite WP, We. exists w. split; [reflexivity | split; [exact Lw | reflexivity]]. }
    { intros w x Lw Ox. exists w. split; [reflexivity | split; [exact Lw | exact Ox]]. }
    destruct u as [t c|t x| |]; try contradiction; destruct H as (w & -> & Lw & H).
    + subst c. destruct w as [|k]; [lia|]. right. exists k. split; [lia|]. intros o R'. apply Call.
      apply (around_next _ _ _ _ _ _ _ _ _ _ _ (Test n B)), (around_next _ _ _ _ _ _ _ _ _ _ _ R).
      exact (around_after _ _ _ _ _ _ _ _ _ _ _ (Test k ltac:(below_tac)) R').
    + left. exists w, x. split; [lia | split; [exact H|]]. apply Call.
      exact (around_next _ _ _ _ _ _ _ _ _ _ _ (Test n B) (around_raises _ _ _ _ _ _ _ _ _ _ _ R H)).
Qed.

(* ------------------------------------------------------------------------ *)
(* `Context::define`.                                                       *)

(* What follows the test of the identifier: the block of the guard first. *)
Definition guarded_rest (refuse : platform) (p q : place) : exec rv :=
  define_result (run_define_stmt refuse (define_names p q) (after 1 define_block) (fun _ => ret CNext)).
Theorem define_guard_passes_or_fails : forall refuse p q d M n, below n M -> fetch M q = Some (enc_any_definition d) -> walk_definition d = true ->
  (exists n' x, n <= n' /\ only_allocation x /\ ends (guarded_rest refuse p q) (State M n) (Raised (State M n') x))
  \/ (exists n', n <= n' /\ forall o, ends (define_rest refuse p q) (State M n') o -> ends (guarded_rest refuse p q) (State M n) o).
Proof.
  intros refuse p q d M n B F W.
  assert (Parts : guarded_rest refuse p q = define_result (then_ (run_define_stmt refuse (define_names p q) define_guard_block (fun _ => ret CNext))
    (run_define_stmt refuse (define_names p q) defining (fun _ => ret CNext)))).
  { unfold guarded_rest. change (after 1 define_block) with (SSeq (SBlock define_guard_block) defining). rewrite block_first. reflexivity. }
  rewrite Parts. clear Parts.
  destruct (define_guard_runs refuse p q d M n (fun t c => exists k, t = State M k /\ n <= k /\ c = CNext)
    (fun t x => exists k, t = State M k /\ n <= k /\ only_allocation x) B F) as [u [R H]].
  { intros k Lk. unfold define_guard_answer. rewrite W. exists k. split; [reflexivity | split; [exact Lk | reflexivity]]. }
  { intros k x Lk Ox. exists k. split; [reflexivity | split; [exact Lk | exact Ox]]. }
  destruct u as [t c|t x| |]; try contradiction; destruct H as (k & -> & Lk & H).
  - subst c. right. exists k. split; [exact Lk|]. intros o End. exact (define_next _ _ _ _ _ R End).
  - left. exists k, x. split; [exact Lk | split; [exact H|]]. exact (define_raises _ _ _ _ _ R).
Qed.

(* ------------------------------------------------------------------------ *)
(* `type_of` and `normalize`.                                               *)

(* The body is one try block, whose one handler takes std::bad_variant_access
   and nothing else. *)
Definition one_handler (f : option func) : Prop :=
  match option_map fn_body f with
  | Some (Some (STry _ [(t, _)])) => forall e, catches t e = true <-> e = BadVariantAccess
  | _ => False
  end.
Theorem handlers_take_bad_variant_access :
  one_handler (kernel_function (context_function "type_of" 0)) /\ one_handler (kernel_function (context_function "normalize" 0)).
Proof. split; vm_compute; intros e; destruct e; split; intros H; first [discriminate H | reflexivity]. Qed.
