(* The program of the candidate beside the pinned one.

   Part A of RFC 0069 changes the bodies of `check` and of `Context::define`
   and nothing else that the semantics reads: the names, the operator tables,
   the layouts, the constants and every other function are the same
   (`candidate_*` equalities, each by computation), and no function calls one
   of the two (`pinned_closed`, `candidate_closed`). So every other function
   runs in the candidate as in the pinned kernel (`candidate_known_runs`), and
   the guarded `define` ends as its body does on the pinned functions
   (`candidate_define_ends`).

   `candidate_check_runs`: `check` of the candidate runs as it does in the
   program of NativeKernelGuardText, which has the pinned context.cpp, at every
   depth and from every state. What NativeKernelOpenRefusal and
   NativeKernelOpenWhole prove there holds of the candidate. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeKernelProgram NativeObligations NativeKernelGuardText NativeKernelGuardCalls NativeKernelGuardRun NativeKernelGuardPrograms NativeKernelGuardDefineText.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Theorem candidate_shares_names : candidate_names = kernel_names.
Proof. vm_compute. reflexivity. Qed.
Theorem candidate_shares_tables : candidate_tables = kernel_tables.
Proof. vm_compute. reflexivity. Qed.
Theorem candidate_shares_layouts : candidate_layouts = kernel_layouts.
Proof. vm_compute. reflexivity. Qed.
Theorem candidate_shares_constants : candidate_constants = kernel_constants.
Proof. vm_compute. reflexivity. Qed.
Theorem candidate_define_is_there : candidate_define_point = define_point /\ kernel_lookup "kernel/src/context.cpp" "Context::define" 0 = Some define_point.
Proof. vm_compute. split; reflexivity. Qed.

(* The two candidates as programs that share all but their functions. *)
Lemma guarded_runs : forall refuse, guarded refuse = run_in guarded_functions refuse.
Proof.
  intros refuse. unfold guarded, guarded_at, guarded_body, guarded_layout, guarded_global, guarded_function.
  rewrite shared_names, shared_tables, shared_layouts, shared_constants. reflexivity.
Qed.
Lemma candidate_runs : forall refuse, candidate refuse = run_in candidate_functions refuse.
Proof.
  intros refuse. unfold candidate, candidate_at, candidate_body, candidate_layout, candidate_global, candidate_function.
  rewrite candidate_shares_names, candidate_shares_tables, candidate_shares_layouts, candidate_shares_constants. reflexivity.
Qed.

(* Every number but that of `define`, and every number but those of the two. *)
Definition but_define (i : positive) : bool := negb (Pos.eqb i define_point).
Definition neither (i : positive) : bool := but_define i && negb (Pos.eqb i guarded_check_point).
Theorem candidate_shares_functions : known_of neither kernel_functions = known_of neither candidate_functions.
Proof. vm_compute. reflexivity. Qed.
Theorem candidate_shares_check : known_of but_define candidate_functions = known_of but_define guarded_functions.
Proof. vm_compute. reflexivity. Qed.
Theorem neither_in_tables : kept_tables neither kernel_tables = true.
Proof. vm_compute. reflexivity. Qed.
Theorem pinned_closed : closed neither kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem candidate_closed : closed neither candidate_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma define_not_in_tables : kept_tables but_define kernel_tables = true.
Proof. vm_compute. reflexivity. Qed.
Lemma guarded_closed_but_define : closed but_define guarded_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma candidate_closed_but_define : closed but_define candidate_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* The tables of functions are compared by the equalities above only. *)
#[local] Opaque kernel_functions guarded_functions candidate_functions.
Theorem candidate_known_runs : forall refuse i args d s, neither i = true -> candidate refuse i args d s = kernel refuse i args d s.
Proof.
  intros refuse i args d s K. pose (at_state := fun F : positive -> list rv -> exec rv => F i args d s).
  exact (eq_trans (f_equal at_state (candidate_runs refuse)) (eq_sym (eq_trans (f_equal at_state (eq_sym (pinned_runs refuse)))
    (same_runs neither neither_in_tables _ _ pinned_closed candidate_closed candidate_shares_functions refuse i args d s K)))).
Qed.
Theorem candidate_check_runs : forall refuse args d s, candidate refuse guarded_check_point args d s = guarded refuse guarded_check_point args d s.
Proof.
  intros refuse args d s. pose (at_state := fun F : positive -> list rv -> exec rv => F guarded_check_point args d s).
  exact (eq_trans (f_equal at_state (candidate_runs refuse)) (eq_trans
    (same_runs but_define define_not_in_tables _ _ candidate_closed_but_define guarded_closed_but_define candidate_shares_check refuse guarded_check_point args d s eq_refl)
    (f_equal at_state (eq_sym (guarded_runs refuse))))).
Qed.

Theorem candidate_deeper : forall refuse i args s d d' o, d <= d' -> candidate refuse i args d s = Some o -> candidate refuse i args d' s = Some o.
Proof. intros refuse i args s d d' o. rewrite candidate_runs. apply (run_deeper neither neither_in_tables _ candidate_closed). Qed.
Theorem candidate_refused : forall refuse i args s d t e,
  candidate refuse i args d s = Some (Raised t e) -> storage_failure e = true -> served refuse e.
Proof. intros refuse i args s d t e. rewrite candidate_runs. apply (run_refused neither neither_in_tables _ candidate_closed). Qed.

(* The guarded `define`, given what the functions it calls do. *)
Definition guarded_define_function : func := Eval vm_compute in
  match table_lookup define_point candidate_functions with
  | Some f => f | None => Func "" "" false "" false false false [] [] [] (TyName "void" []) [] None end.
Theorem guarded_define_is : candidate_function define_point = Some guarded_define_function.
Proof. vm_compute. reflexivity. Qed.
Definition define_body (refuse : platform) (call : positive -> list rv -> exec rv) (args : list rv) : exec rv :=
  run_function kernel_names kernel_global kernel_layout refuse kernel_tables call guarded_define_function args.
Theorem candidate_define_ends : forall refuse args s o,
  ends (define_body refuse (kernel refuse) args) s o -> ends (candidate refuse define_point args) s o.
Proof.
  intros refuse args s o H. rewrite candidate_runs.
  apply (body_ends neither neither_in_tables _ _ pinned_closed candidate_closed candidate_shares_functions). rewrite pinned_runs.
  replace (body_in candidate_functions refuse (kernel refuse) define_point args) with (define_body refuse (kernel refuse) args); [exact H|].
  change (function_in candidate_functions) with candidate_function. unfold body_in. change (function_in candidate_functions define_point) with (candidate_function define_point).
  rewrite guarded_define_is. reflexivity.
Qed.
Lemma candidate_define_enter : forall refuse args Q E s,
  wp (define_body refuse (kernel refuse) args) Q E s -> wp (candidate refuse define_point args) Q E s.
Proof. intros refuse args Q E s [o [R H]]. exists o. split; [apply candidate_define_ends, R | exact H]. Qed.
