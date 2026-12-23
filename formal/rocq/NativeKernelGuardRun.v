(* The guarded program beside the pinned one, and its runs at different depths.

   The guarded check.cpp of RFC 0069 (NativeKernelGuardText) changes the body
   of `check` and nothing else that the semantics reads: the names, the operator
   tables, the layouts, the constants and every other function are the same
   (`shared_*`, each by computation), and no function calls `check`
   (`kernel_kept`, `check_kept`). A function other than `check` therefore ends
   in the guarded program as it does in the pinned one (`kernel_to_guarded`),
   and the guarded `check` ends as its body does when every function it calls
   is the pinned one (`guarded_check_ends`). The specifications of the pinned
   functions serve for the guarded text this way.

   `guarded_deeper`, `guarded_refused` and `guarded_ends` are what
   NativeKernelDepth has of the pinned program. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelDepth NativeKernelGuardText NativeKernelGuardCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* What the two programs share. *)
Theorem shared_names : guarded_names = kernel_names.
Proof. vm_compute. reflexivity. Qed.
Theorem shared_tables : guarded_tables = kernel_tables.
Proof. vm_compute. reflexivity. Qed.
Theorem shared_layouts : guarded_layouts = kernel_layouts.
Proof. vm_compute. reflexivity. Qed.
Theorem shared_constants : guarded_constants = kernel_constants.
Proof. vm_compute. reflexivity. Qed.
Lemma shared_layout : guarded_layout = kernel_layout.
Proof. unfold guarded_layout, kernel_layout. rewrite shared_layouts. reflexivity. Qed.
Lemma shared_global : guarded_global = kernel_global.
Proof. unfold guarded_global, kernel_global. rewrite shared_constants. reflexivity. Qed.

(* Every number but that of `check` names the same function. *)
Definition known (i : positive) : bool := negb (Pos.eqb i guarded_check_point).
Definition but_check (l : list (positive * func)) : list (positive * func) := filter (fun f => known (fst f)) l.
Theorem shared_functions : but_check guarded_functions = but_check kernel_functions.
Proof. vm_compute. reflexivity. Qed.
Theorem check_point : kernel_lookup "kernel/src/check.cpp" "check" 0 = Some guarded_check_point.
Proof. vm_compute. reflexivity. Qed.
Lemma but_check_lookup : forall i l, known i = true -> table_lookup i (but_check l) = table_lookup i l.
Proof.
  intros i l K. induction l as [|[j f] l IH]; [reflexivity|]. cbn [but_check filter fst table_lookup]. fold (but_check l).
  destruct (Pos.eqb_spec i j) as [<-|D].
  - rewrite K. cbn [table_lookup]. rewrite Pos.eqb_refl. reflexivity.
  - destruct (known j); [cbn [table_lookup]; rewrite (proj2 (Pos.eqb_neq i j) D)|]; exact IH.
Qed.
Lemma shared_function : forall i, known i = true -> guarded_function i = kernel_function i.
Proof.
  intros i K. unfold guarded_function, kernel_function.
  rewrite <- (but_check_lookup i guarded_functions K), <- (but_check_lookup i kernel_functions K), shared_functions. reflexivity.
Qed.
Lemma unknown_is_check : forall i, known i = false -> i = guarded_check_point.
Proof. intros i K. unfold known in K. apply negb_false_iff in K. apply Pos.eqb_eq, K. Qed.

(* The guarded `check`. *)
Definition guarded_check_function : func := Eval vm_compute in
  match table_lookup guarded_check_point guarded_functions with
  | Some f => f | None => Func "" "" false "" false false false [] [] [] (TyName "void" []) [] None end.
Theorem guarded_check_is : guarded_function guarded_check_point = Some guarded_check_function.
Proof. vm_compute. reflexivity. Qed.

(* No function of the two programs calls `check`, under a name or without one,
   and none throws bad_alloc itself. *)
Theorem tables_kept : kept_tables known kernel_tables = true.
Proof. vm_compute. reflexivity. Qed.
Theorem kernel_kept : forallb (fun f => at_heap_level (snd f) || kept_function known kernel_names (snd f)) kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem check_kept : kept_function known kernel_names guarded_check_function = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma kernel_function_kept : forall i f, kernel_function i = Some f -> kept_function known kernel_names f = true.
Proof.
  intros i f H. unfold kernel_function in H. destruct (table_lookup i kernel_functions) as [g|] eqn:T; [|discriminate].
  destruct (at_heap_level g) eqn:C; [discriminate|]. injection H as ->. assert (In (i, f) kernel_functions) as M.
  { revert T. generalize kernel_functions. intros l. induction l as [|[j g] l IH]; cbn [table_lookup]; intros T; [discriminate|].
    destruct (Pos.eqb_spec i j) as [->|]; [injection T as ->; left; reflexivity | right; exact (IH T)]. }
  pose proof (proj1 (forallb_forall _ _) kernel_kept _ M) as K. cbn [snd] in K. rewrite C in K. exact K.
Qed.
Lemma guarded_function_kept : forall i f, guarded_function i = Some f -> kept_function known kernel_names f = true.
Proof.
  intros i f H. destruct (known i) eqn:K; [rewrite (shared_function i K) in H; exact (kernel_function_kept i f H)|].
  apply unknown_is_check in K. subst i. rewrite guarded_check_is in H. injection H as <-. exact check_kept.
Qed.

(* A function of the guarded program, with the tables of the pinned one. *)
Lemma guarded_body_is : forall refuse call i args, guarded_body refuse call i args =
  match guarded_function i with
  | Some f => run_function kernel_names kernel_global kernel_layout refuse kernel_tables call f args
  | None => undefined end.
Proof. intros. unfold guarded_body. rewrite shared_names, shared_global, shared_layout, shared_tables. reflexivity. Qed.
Lemma guarded_body_known : forall refuse call i args, known i = true -> guarded_body refuse call i args = kernel_body refuse call i args.
Proof. intros refuse call i args K. rewrite guarded_body_is, (shared_function i K). reflexivity. Qed.
(* The body of the guarded `check`, given what the functions it calls do. *)
Definition check_body (refuse : platform) (call : positive -> list rv -> exec rv) (args : list rv) : exec rv :=
  run_function kernel_names kernel_global kernel_layout refuse kernel_tables call guarded_check_function args.
Lemma guarded_body_check : forall refuse call args, guarded_body refuse call guarded_check_point args = check_body refuse call args.
Proof. intros. rewrite guarded_body_is, guarded_check_is. reflexivity. Qed.

Section Depths.

Variable refuse : platform.
Variable allowed : exception_kind -> Prop.
Hypothesis refusal : forall op i ds e, serve refuse op i ds = Some e -> allowed e.
Hypothesis others : forall e, storage_failure e = false -> allowed e.

(* Two runs of one function of the guarded program whose callees agree but for `check`. *)
Lemma guarded_body_follows : forall near far call call' i args, near <= far ->
  (forall i args, known i = true -> follows allowed near far (call i args) (call' i args)) ->
  follows allowed near far (guarded_body refuse call i args) (guarded_body refuse call' i args).
Proof.
  intros near far call call' i args L H. rewrite !guarded_body_is. destruct (guarded_function i) as [f|] eqn:F; [|apply follows_undefined].
  apply (kept_run_function refuse allowed refusal others near far L) with (known := known);
    [exact H | exact tables_kept | exact (guarded_function_kept i f F)].
Qed.
Lemma guarded_at_follows : forall near far, near <= far -> forall m m' i args, m <= m' ->
  follows allowed near far (guarded_at refuse m i args) (guarded_at refuse m' i args).
Proof.
  intros near far L m. induction m as [|m IH]; intros [|m'] i args M; cbn [guarded_at]; try apply follows_diverge; [lia|].
  apply guarded_body_follows; [exact L|]. intros j bs _. apply IH. lia.
Qed.
Lemma guarded_follows : forall near far i args, near <= far -> follows allowed near far (guarded refuse i args) (guarded refuse i args).
Proof. intros near far i args L s. exact (guarded_at_follows near far L near far i args L s). Qed.
(* From the pinned program to the guarded one. *)
Lemma kernel_to_guarded_at : forall near far, near <= far -> forall m m' i args, m <= m' -> known i = true ->
  follows allowed near far (kernel_at refuse m i args) (guarded_at refuse m' i args).
Proof.
  intros near far L m. induction m as [|m IH]; intros [|m'] i args M K; cbn [kernel_at guarded_at]; try apply follows_diverge; [lia|].
  rewrite <- (guarded_body_known refuse (kernel_at refuse m) i args K).
  apply guarded_body_follows; [exact L|]. intros j bs Kj. apply IH; [lia | exact Kj].
Qed.

End Depths.

Theorem kernel_to_guarded : forall refuse i args s o, known i = true -> ends (kernel refuse i args) s o -> ends (guarded refuse i args) s o.
Proof.
  intros refuse i args s o K [n R]. exists n. intros d L.
  pose proof (kernel_to_guarded_at refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d d (le_n d) d d i args (le_n d) K s) as F.
  unfold kernel in R. rewrite (R d L) in F. unfold guarded. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.
Theorem guarded_deeper : forall refuse i args s d d' o, d <= d' -> guarded refuse i args d s = Some o -> guarded refuse i args d' s = Some o.
Proof.
  intros refuse i args s d d' o L H.
  pose proof (guarded_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d d' i args L s) as F. rewrite H in F.
  destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.
(* Every exception of the guarded kernel for want of storage has its cause. *)
Theorem guarded_refused : forall refuse i args s d t e,
  guarded refuse i args d s = Some (Raised t e) -> storage_failure e = true -> served refuse e.
Proof.
  intros refuse i args s d t e H S.
  pose proof (guarded_follows refuse (fun e => storage_failure e = true -> served refuse e)) as F.
  specialize (F ltac:(intros op k ds x R _; exists op, k, ds; exact R) ltac:(intros x N X; congruence) d d i args (le_n d) s).
  rewrite H in F. exact (proj2 F S).
Qed.
Theorem guarded_ends : forall refuse i args s o, ends (guarded_body refuse (guarded refuse) i args) s o -> ends (guarded refuse i args) s o.
Proof.
  intros refuse i args s o [n R]. exists (S n). intros [|d] L; [lia|]. unfold guarded. cbn [guarded_at].
  assert (N : d <= S d) by lia.
  pose proof (guarded_body_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d (S d) (guarded refuse) (guarded_at refuse d) i args N) as F.
  specialize (F (fun j bs _ u => guarded_at_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d (S d) N d d j bs (le_n d) u) s).
  rewrite (R d ltac:(lia)) in F. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.
(* The guarded `check` ends as its body does on the functions of the pinned kernel. *)
Theorem guarded_check_ends : forall refuse args s o,
  ends (check_body refuse (kernel refuse) args) s o -> ends (guarded refuse guarded_check_point args) s o.
Proof.
  intros refuse args s o [n R]. exists (S n). intros [|d] L; [lia|]. unfold guarded. cbn [guarded_at].
  assert (N : d <= S d) by lia.
  pose proof (guarded_body_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d (S d) (kernel refuse) (guarded_at refuse d)
    guarded_check_point args N) as F.
  specialize (F (fun j bs K u => kernel_to_guarded_at refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d (S d) N d d j bs (le_n d) K u) s).
  rewrite (guarded_body_check refuse (kernel refuse) args), (R d ltac:(lia)) in F.
  destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.
Lemma guarded_check_enter : forall refuse args Q E s,
  wp (check_body refuse (kernel refuse) args) Q E s -> wp (guarded refuse guarded_check_point args) Q E s.
Proof. intros refuse args Q E s [o [R H]]. exists o. split; [apply guarded_check_ends, R | exact H]. Qed.
