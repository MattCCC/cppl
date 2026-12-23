(* The body of the guarded `check` around its walks.

   `check_body_binds` and `walks_are_declared` take the body apart by
   computation: four reference parameters, a try block, the depth test, the
   five declarations, and the statements after them, in which the walks are
   functions known by their specifications (`guarded_check_run`). With a gap in
   the proposition or in the evidence the first two of those statements return
   the Rejection RFC 0069 names for it (`gap_rejection`), or fail to get storage
   for its text (`gap_refused`). *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelDepth NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelBoxes NativeKernelChecker NativeKernelAcceptance
  NativeKernelOpenObjects NativeObligations NativeKernelGuardText NativeKernelGuardRun NativeKernelGuardWalks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Definition check_kind : result_kind := Eval vm_compute in match kind_of kernel_names check_scope (fn_return guarded_check_function) with Some k => k | None => ByReference end.
Definition check_handlers : list (option cty * stmt) := Eval vm_compute in match fn_body guarded_check_function with Some (STry _ hs) => hs | _ => [] end.
Definition depth_test : stmt := Eval vm_compute in match check_block with SSeq s _ => s | _ => SSkip end.
Abbreviation run_stmt refuse := (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse) check_scope check_kind None).

(* The body on bound parameters, with `rest` for what follows the depth test. *)
Definition check_around (refuse : platform) (c p e l : place) (rest : exec control) : exec rv :=
  (r <- then_ (catching (then_ (run_stmt refuse (arguments c p e l) depth_test (fun _ => rest)) (ret CNext))
         (fun ex => handler kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse) check_scope (arguments c p e l) check_kind ex check_handlers)) (ret CNext) ;
   returned check_kind r).
Lemma tried : forall N G L refuse T call sc kind env first rest hs,
  exec_stmt N G L refuse T call sc kind None env (STry (SBlock (SSeq first rest)) hs) (fun _ => ret CNext)
  = then_ (catching (then_ (exec_stmt N G L refuse T call sc kind None env first (fun env => exec_stmt N G L refuse T call sc kind None env rest (fun _ => ret CNext))) (ret CNext))
         (fun ex => handler N G L refuse T call sc env kind ex hs)) (ret CNext).
Proof. reflexivity. Qed.
Lemma depth_tested : forall refuse env (k : environment -> exec control),
  run_stmt refuse env depth_test k = run_stmt refuse env depth_test (fun _ => k env).
Proof. intros. unfold depth_test. rewrite !exec_if. reflexivity. Qed.
Lemma check_body_binds : forall refuse a b c d,
  check_body refuse (kernel refuse) [a; b; c; d] =
  bind_reference refuse kernel_layout (RClass C_Context) a (fun pc =>
  bind_reference refuse kernel_layout (RClass C_Proposition) b (fun pp =>
  bind_reference refuse kernel_layout (RClass C_ProofTerm) c (fun pe =>
  bind_reference refuse kernel_layout (RClass C_CoreLimits) d (fun pl =>
    r <- run_stmt refuse (arguments pc pp pe pl) (STry (SBlock check_block) check_handlers) (fun _ => ret CNext) ; returned check_kind r)))).
Proof.
  intros. unfold check_body, run_function.
  generalize (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse)). intros X.
  lazy -[bind_reference chain ret returned kernel_layout]. reflexivity.
Qed.
Lemma walk_declared : forall refuse env t x e cs y ps body rest k, e = ELambda cs (Param y "self" :: ps) (Some (TyName "bool" [])) body ->
  run_stmt refuse env (SSeq (SDecl t x (IEq e)) rest) k = run_stmt refuse ((x, BFun (walk refuse env e)) :: env)%list rest k.
Proof. intros. subst e. reflexivity. Qed.
Lemma walks_are_declared : forall refuse c p e l k,
  run_stmt refuse (arguments c p e l) (after 1 check_block) k = run_stmt refuse (declared_names refuse c p e l) (after 6 check_block) k.
Proof.
  intros. set (t := TyConst TyAuto).
  change (after 1 check_block) with (SSeq (SDecl t "whole_type" (IEq type_lambda)) (after 2 check_block)). erewrite walk_declared by reflexivity.
  change (after 2 check_block) with (SSeq (SDecl t "whole_term" (IEq term_lambda)) (after 3 check_block)). erewrite walk_declared by reflexivity.
  change (after 3 check_block) with (SSeq (SDecl t "whole_proposition" (IEq proposition_lambda)) (after 4 check_block)). erewrite walk_declared by reflexivity.
  change (after 4 check_block) with (SSeq (SDecl t "whole_certificate" (IEq certificate_lambda)) (after 5 check_block)). erewrite walk_declared by reflexivity.
  change (after 5 check_block) with (SSeq (SDecl t "whole_proof" (IEq proof_lambda)) (after 6 check_block)). erewrite walk_declared by reflexivity.
  reflexivity.
Qed.

(* A run of the guarded `check` is a run of the statements after the five
   declarations, on parameters that name the caller's objects and walks that
   answer as `walk_prop` and `walk_evid` do. *)
Lemma guarded_check_run : forall refuse a b c d ds revision P e L M n R X, below n M ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_any_prop P) b ->
  argument_is (State M n) (enc_any_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  (forall T t W k E p0 p1 p2 p3 M' n', below n' M' -> n <= n' -> extends M M' ->
     fetch M' p0 = Some (enc_context ds revision) -> fetch M' p1 = Some (enc_any_prop P) ->
     fetch M' p2 = Some (enc_any_evid e) -> fetch M' p3 = Some (enc_limits L) ->
     walks W enc_any_prop walk_prop -> walks E enc_any_evid walk_evid ->
     pure (check_around refuse p0 p1 p2 p3 (run_stmt refuse (check_names T t W k E p0 p1 p2 p3) (after 6 check_block) (fun _ => ret CNext))) M' n' R X) ->
  pure (guarded refuse guarded_check_point [a; b; c; d]) M n R X.
Proof.
  intros refuse a b c d ds revision P e L M n R X B Ga Gb Gc Gd K. unfold pure. apply guarded_check_enter. rewrite check_body_binds.
  change (pure (bind_reference refuse kernel_layout (RClass C_Context) a (fun pc =>
    bind_reference refuse kernel_layout (RClass C_Proposition) b (fun pp =>
    bind_reference refuse kernel_layout (RClass C_ProofTerm) c (fun pe =>
    bind_reference refuse kernel_layout (RClass C_CoreLimits) d (fun pl =>
      r <- run_stmt refuse (arguments pc pp pe pl) (STry (SBlock check_block) check_handlers) (fun _ => ret CNext) ; returned check_kind r))))) M n R X).
  eapply pure_argument; [exact B | exact Ga | reflexivity | right; reflexivity |]. intros M0 p0 n0 B0 L0 X0 F0.
  eapply pure_argument; [exact B0 | eapply argument_later; [exact Gb | extends_tac] | reflexivity | right; reflexivity |]. intros M1 p1 n1 B1 L1 X1 F1.
  eapply pure_argument; [exact B1 | eapply argument_later; [exact Gc | extends_tac] | reflexivity | right; reflexivity |]. intros M2 p2 n2 B2 L2 X2 F2.
  eapply pure_argument; [exact B2 | eapply argument_later; [exact Gd | extends_tac] | reflexivity | right; reflexivity |]. intros M3 p3 n3 B3 L3 X3 F3.
  change check_block with (SSeq depth_test (after 1 check_block)). rewrite tried, depth_tested. cbv beta. rewrite walks_are_declared.
  destruct (declared_walks refuse p0 p1 p2 p3) as (T & t & W & k & E & -> & HW & HE).
  apply (K T t W k E p0 p1 p2 p3 M3 n3); [exact B3 | lia | extends_tac | | | | | exact HW | exact HE].
  all: eapply fetch_extends; [eassumption | extends_tac].
Qed.

(* The statements after the declarations, computed from their tree. *)
Ltac run_check :=
  lazymatch goal with |- pure ?m ?M ?n ?P ?X => let r := eval residual in m in change (pure r M n P X) end; unfold pure.

(* A Rejection, and the one a call with a gap is answered with: the depth limit
   is tested first, then the proposition is walked, then the evidence. *)
Definition rejected (v : value) : rv := RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v).
Definition rejection (kind : Z) (detail : string) : value := VObj C_Rejection [(F_kind, VEnum E_RejectionKind kind); (F_detail, VStr detail)].
Definition gap_rejection (P : any_prop) (L : core_limits) : value :=
  if (Z.of_nat (max_term_depth L) =? 2 ^ 32 - 1)%Z then rejection 4 "depth limit leaves no room for a checked successor"
  else if walk_prop P then rejection 1 "proof term holds a valueless variant or an empty Box"
  else rejection 0 "proposition holds a valueless variant or an empty Box".
Theorem gap_refused : forall refuse a b c d ds revision P e L M n, below n M -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_any_prop P) b ->
  argument_is (State M n) (enc_any_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  walk_prop P = false \/ walk_evid e = false ->
  pure (guarded refuse guarded_check_point [a; b; c; d]) M n (fun r => r = rejected (gap_rejection P L)) only_allocation.
Proof.
  intros refuse a b c d ds revision P e L M n B FL Ga Gb Gc Gd Gap.
  apply (guarded_check_run refuse a b c d ds revision P e L M n _ _ B Ga Gb Gc Gd).
  intros T t W k E p0 p1 p2 p3 M' n' B' L' X' F0 F1 F2 F3 HW HE. run_check.
  repeat (first [walk_known | step | split_if]; try (exfalso; destruct Gap; congruence)).
  1: unfold limits_fit, fits_index in FL; lia.
  all: try solve [uncaught_storage; leave; reflexivity].
  all: leave; unfold gap_rejection.
  1: rewrite D; reflexivity.
  all: match goal with N : Z.of_nat (max_term_depth _) <> _, H : walk_prop _ = _ |- _ => rewrite (proj2 (Z.eqb_neq _ _) N), H; reflexivity end.
Qed.
