(* The body of the guarded `Context::define`, taken apart around its guard.

   `define_guard_is_inserted`: the pinned body is the refusal of an identifier
   that is held already (`duplicate_test`) and then `define_statements`; the
   guarded body has the declarations of the two walks and three tests between
   them. The walks are the lambdas of `check`, tree for tree, and run alike in
   the scope of `define` (`same_type_walk`, `same_term_walk`), so their
   specifications hold here as well (`define_walks`).

   `pinned_define_splits`, `guarded_define_splits`: a run of either body makes
   the parameter, runs `duplicate_test` and then the rest, which is
   `pinned_rest` or `guarded_rest`. With a gap in the Definition `guarded_rest`
   returns a CoreError, or fails to get storage for its text, and leaves the
   store as it was (`guard_refuses`). On a whole Definition it ends as
   `pinned_rest` does from the same store and a later counter
   (`define_guard_moves_the_counter`): the guard refuses none, and the counter
   is all it changes. `guarded_call` is the rule for a call of the guarded
   text, up to `guarded_rest`. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelDepth NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelContext NativeKernelDefine NativeKernelOpenObjects NativeObligations
  NativeKernelOpenDefinition NativeKernelGuardRun NativeKernelGuardWalks NativeKernelGuardDefineText NativeKernelGuardDefineRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* The text.                                                                *)

Definition define_block : stmt := Eval vm_compute in match fn_body guarded_define_function with Some (SBlock b) => b | _ => SSkip end.
Definition define_scope : scope := Eval vm_compute in scope_of guarded_define_function.
Definition define_kind : result_kind := Eval vm_compute in
  match kind_of kernel_names define_scope (fn_return guarded_define_function) with Some k => k | None => ByReference end.
Definition first_of (s : stmt) : stmt := match s with SSeq a _ => a | _ => SSkip end.
Definition duplicate_test : stmt := Eval vm_compute in first_of define_block.
Definition parameters_test : stmt := Eval vm_compute in first_of (after 3 define_block).
Definition result_test : stmt := Eval vm_compute in first_of (after 4 define_block).
Definition body_test : stmt := Eval vm_compute in first_of (after 5 define_block).
Definition define_statements : stmt := Eval vm_compute in after 6 define_block.
Definition pinned_define_function : func := Eval vm_compute in
  match kernel_function define_point with Some f => f | None => Func "" "" false "" false false false [] [] [] (TyName "void" []) [] None end.
Theorem pinned_define_is : kernel_function define_point = Some pinned_define_function.
Proof. vm_compute. reflexivity. Qed.
Theorem define_guard_is_inserted :
  fn_body pinned_define_function = Some (SBlock (SSeq duplicate_test define_statements)) /\
  fn_body guarded_define_function = Some (SBlock (SSeq duplicate_test (after 1 define_block))) /\
  declares (after 1 define_block) = type_lambda /\ declares (after 2 define_block) = term_lambda /\
  after 3 define_block = SSeq parameters_test (SSeq result_test (SSeq body_test define_statements)).
Proof. repeat split; reflexivity. Qed.

Abbreviation run_define_stmt refuse := (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse) define_scope define_kind None).

(* ------------------------------------------------------------------------ *)
(* The two walks.                                                           *)

(* The parameter, an object at q, and the Context the function is called on. *)
Definition define_names (p q : place) : environment := [("definition", BObj (RClass C_Definition) q); ("this", BRef RAny p)]%list.
Definition define_walk (refuse : platform) (env : environment) (e : expr) : list rv -> exec rv := recursive (walk_in define_scope refuse env e).
Lemma same_type_walk : forall refuse p q c self a,
  walk_in define_scope refuse (define_names p q) type_lambda self [a] = walk_once refuse (arguments c c c c) type_lambda self [a].
Proof.
  intros. let u := eval residual in (walk_in define_scope refuse (define_names p q) type_lambda self [a]) in
  let w := eval residual in (walk_once refuse (arguments c c c c) type_lambda self [a]) in change (u = w). reflexivity.
Qed.
Lemma same_term_walk : forall refuse p q c T self a,
  walk_in define_scope refuse (("whole_type", BFun T) :: define_names p q)%list term_lambda self [a]
  = walk_once refuse (("whole_type", BFun T) :: arguments c c c c)%list term_lambda self [a].
Proof.
  intros. let u := eval residual in (walk_in define_scope refuse (("whole_type", BFun T) :: define_names p q)%list term_lambda self [a]) in
  let w := eval residual in (walk_once refuse (("whole_type", BFun T) :: arguments c c c c)%list term_lambda self [a]) in change (u = w). reflexivity.
Qed.
Lemma define_walk_ends : forall refuse env e args M n P X, clean_expr e = true -> steady_names env ->
  pure (walk_in define_scope refuse env e (define_walk refuse env e) args) M n P X -> pure (define_walk refuse env e args) M n P X.
Proof. intros refuse env e args M n P X C S H. apply wp_recursive; [exact (walk_uniform define_scope refuse env e C S) | exact H]. Qed.

(* The names after the two declarations. *)
Definition walked_names (whole_type whole_term : list rv -> exec rv) (p q : place) : environment :=
  (("whole_term", BFun whole_term) :: ("whole_type", BFun whole_type) :: define_names p q)%list.
Definition declared_define_names (refuse : platform) (p q : place) : environment :=
  let env := define_names p q in
  let env := (("whole_type", BFun (define_walk refuse env type_lambda)) :: env)%list in
  (("whole_term", BFun (define_walk refuse env term_lambda)) :: env)%list.
Theorem define_walks : forall refuse p q, exists whole_type whole_term,
  declared_define_names refuse p q = walked_names whole_type whole_term p q /\
  walks whole_type enc_any_type walk_type /\ walks whole_term enc_any_term walk_term.
Proof.
  intros refuse p q. assert (S0 : steady_names (define_names p q)) by (repeat constructor).
  set (T := define_walk refuse (define_names p q) type_lambda).
  assert (W1 : walks T enc_any_type walk_type).
  { apply (type_walk refuse p p p p T). intros a M n P X H. apply define_walk_ends; [reflexivity | exact S0|]. rewrite (same_type_walk refuse p q p). exact H. }
  assert (S1 : steady_names (("whole_type", BFun T) :: define_names p q)%list).
  { constructor; [|exact S0]. intros near far args L. apply (follows_recursive (fun _ => True) near far L).
    exact (walk_uniform define_scope refuse _ type_lambda eq_refl S0 near far L). }
  exists T, (define_walk refuse (("whole_type", BFun T) :: define_names p q)%list term_lambda). split; [reflexivity|]. split; [exact W1|].
  apply (term_walk refuse p p p p T _ W1). intros a M n P X H. apply define_walk_ends; [reflexivity | exact S1|]. rewrite (same_term_walk refuse p q p). exact H.
Qed.

(* ------------------------------------------------------------------------ *)
(* The two bodies around the tests.                                         *)

(* The parameter is made of the argument, the identifier is tested, and `rest`
   follows, given the place of the parameter. *)
Definition define_with (refuse : platform) (p : place) (arg : rv) (rest : place -> exec control) : exec rv :=
  (v <- into refuse kernel_layout (RClass C_Definition) arg ;
   with_cell v (fun q => c <- run_define_stmt refuse (define_names p q) duplicate_test (fun _ => rest q) ; returned define_kind c)).
Definition pinned_rest (refuse : platform) (p q : place) : exec control :=
  run_define_stmt refuse (define_names p q) define_statements (fun _ => ret CNext).
Definition guarded_rest (refuse : platform) (p q : place) : exec control :=
  run_define_stmt refuse (declared_define_names refuse p q) (after 3 define_block) (fun _ => ret CNext).

Lemma chain_alike : forall A B (m : exec A) (k k' : A -> exec B) d s, (forall a t, k a d t = k' a d t) -> chain m k d s = chain m k' d s.
Proof. intros A B m k k' d s H. unfold chain. destruct (m d s) as [[t a|t e| |]|]; auto. Qed.
Lemma cell_alike : forall A v (k k' : place -> exec A) d s, (forall q t, k q d t = k' q d t) -> with_cell v k d s = with_cell v k' d s.
Proof. intros A v k k' d s H. unfold with_cell. rewrite H. reflexivity. Qed.
Lemma then_nothing : forall m d s, then_ m (ret CNext) d s = m d s.
Proof. intros m d s. unfold then_, chain. destruct (m d s) as [[t [| | |r]|t e| |]|]; reflexivity. Qed.
(* A block whose first statement is a test. *)
Lemma test_first : forall refuse env b f c s s' rest d t,
  run_define_stmt refuse env (SBlock (SSeq (SIf b f c s s') rest)) (fun _ => ret CNext) d t
  = run_define_stmt refuse env (SIf b f c s s') (fun _ => run_define_stmt refuse env rest (fun _ => ret CNext)) d t.
Proof.
  intros. change (run_define_stmt refuse env (SBlock (SSeq (SIf b f c s s') rest)) (fun _ => ret CNext)) with
    (then_ (run_define_stmt refuse env (SSeq (SIf b f c s s') rest) (fun _ => ret CNext)) (ret CNext)).
  rewrite then_nothing. reflexivity.
Qed.
Lemma define_walk_declared : forall refuse env t x e cs y ps body rest k, e = ELambda cs (Param y "self" :: ps) (Some (TyName "bool" [])) body ->
  run_define_stmt refuse env (SSeq (SDecl t x (IEq e)) rest) k = run_define_stmt refuse ((x, BFun (define_walk refuse env e)) :: env)%list rest k.
Proof. intros. subst e. reflexivity. Qed.
Lemma guarded_rest_is : forall refuse p q,
  run_define_stmt refuse (define_names p q) (after 1 define_block) (fun _ => ret CNext) = guarded_rest refuse p q.
Proof.
  intros. set (t := TyConst TyAuto).
  change (after 1 define_block) with (SSeq (SDecl t "whole_type" (IEq type_lambda)) (after 2 define_block)). erewrite define_walk_declared by reflexivity.
  change (after 2 define_block) with (SSeq (SDecl t "whole_term" (IEq term_lambda)) (after 3 define_block)). erewrite define_walk_declared by reflexivity.
  reflexivity.
Qed.

Local Ltac split_body refuse :=
  generalize (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse)); intros X;
  lazy -[chain ret returned kernel_layout with_cell into]; reflexivity.
Theorem pinned_define_splits : forall refuse p arg d s,
  kernel_body refuse (kernel refuse) define_point [RLoc p; arg] d s = define_with refuse p arg (pinned_rest refuse p) d s.
Proof.
  intros refuse p arg d s. unfold kernel_body. rewrite pinned_define_is.
  transitivity ((v <- into refuse kernel_layout (RClass C_Definition) arg ;
    with_cell v (fun q => c <- run_define_stmt refuse (define_names p q) (SBlock (SSeq duplicate_test define_statements)) (fun _ => ret CNext) ; returned define_kind c)) d s).
  - unfold run_function. split_body refuse.
  - apply chain_alike. intros v t. apply cell_alike. intros q u. unfold chain at 1. unfold duplicate_test at 1. rewrite test_first. reflexivity.
Qed.
Theorem guarded_define_splits : forall refuse p arg d s,
  define_body refuse (kernel refuse) [RLoc p; arg] d s = define_with refuse p arg (guarded_rest refuse p) d s.
Proof.
  intros refuse p arg d s.
  transitivity ((v <- into refuse kernel_layout (RClass C_Definition) arg ;
    with_cell v (fun q => c <- run_define_stmt refuse (define_names p q) (SBlock (SSeq duplicate_test (after 1 define_block))) (fun _ => ret CNext) ; returned define_kind c)) d s).
  - unfold define_body, run_function. split_body refuse.
  - apply chain_alike. intros v t. apply cell_alike. intros q u. unfold chain at 1. unfold duplicate_test at 1. rewrite test_first, guarded_rest_is. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The tests.                                                               *)

(* A test leaves the store M as it was and only moves the counter on. It passes,
   or it returns the error e, or gets no storage for the text of e. *)
Definition declined (e : value) : control := CReturn (RVal (VExp RUnit (RClass C_CoreError) false e)).
Definition tested (M : heap) (n : nat) (passes : bool) (e : value) (t : state) (c : control) : Prop :=
  exists m, t = State M m /\ n <= m /\ c = if passes then CNext else declined e.
Definition starved (M : heap) (n : nat) (passes : bool) (t : state) (x : exception_kind) : Prop :=
  passes = false /\ exists m, t = State M m /\ n <= m /\ only_allocation x.
Definition no_type : value := error_of 7 "definition holds a valueless type".
Definition no_body : value := error_of 6 "definition body holds a valueless term or type".

Local Ltac run_test := lazymatch goal with |- wp ?m ?Q ?E ?s => let r := eval residual in m in change (wp r Q E s) end.
Local Ltac members H := unfold enc_any_definition in H; cbn [any_id any_name any_parameters any_result any_body] in *.
Local Ltac outcome := eexists; split; [reflexivity|]; split; [lia | first [assumption | reflexivity | eexists; reflexivity]].

(* The identifier is held already, or it is new. *)
Lemma duplicate_tested : forall refuse p q ds r d M n,
  below n M -> fetch M p = Some (enc_context ds r) -> fetch M q = Some (enc_any_definition d) -> fits_index (any_id d) ->
  wp (run_define_stmt refuse (define_names p q) duplicate_test (fun _ => ret CNext))
    (fun t c => exists m, t = State M m /\ n <= m /\
       match definition_of ds (any_id d) with None => c = CNext | Some _ => exists text, c = declined (error_of 0 text) end)
    (fun t x => exists m, t = State M m /\ n <= m /\ only_allocation x) (State M n).
Proof.
  intros refuse p q ds r [id name Ps R t] M n B Fp Fq Fi. members Fq.
  run_test. crun. all: destruct (definition_of ds id) as [old|] eqn:Old.
  all: try match goal with Y : points _ (option_map _ _) _ |- _ => cbn [option_map] in Y end. all: crun.
  all: outcome.
Qed.

Section Tests.
Variables (refuse : platform) (whole_type whole_term : list rv -> exec rv).
Hypothesis Types : walks whole_type enc_any_type walk_type.
Hypothesis Terms : walks whole_term enc_any_term walk_term.
Variables (p q : place) (d : any_definition) (M : heap).
Hypothesis Given : fetch M q = Some (enc_any_definition d).

Lemma parameters_tested : forall n, below n M ->
  wp (run_define_stmt refuse (walked_names whole_type whole_term p q) parameters_test (fun _ => ret CNext))
    (tested M n (forallb walk_type (any_parameters d)) no_type) (starved M n (forallb walk_type (any_parameters d))) (State M n).
Proof.
  destruct d as [id name Ps R b]. members Given. intros n B. run_test. crun.
  eapply (wp_each_element (fun i s => exists m, s = State M m /\ n <= m /\ forallb walk_type (firstn i Ps) = true) M);
    [fetch_tac | cbn [memory]; extends_tac | exists n; repeat split; lia | |].
  - intros i v q' s Hi Fq' _ (m & -> & Hm & G). rewrite nth_error_map in Hi. destruct (nth_error Ps i) as [a|] eqn:Ea; [|discriminate]. injection Hi as <-.
    eapply wp_refer; [cbn [memory]; exact Fq' | reflexivity |]. repeat (first [walk_known | step | split_if]).
    1: { eexists. split; [reflexivity|]. split; [lia | exact (first_answers _ _ _ _ _ Ea G D)]. }
    all: unfold tested, starved; rewrite (every_answer _ _ _ _ _ Ea D); try (split; [reflexivity|]); outcome.
  - intros s (m & -> & Hm & G). rewrite length_map, firstn_all in G. go. unfold tested. rewrite G. outcome.
Qed.
Lemma result_tested : forall n, below n M ->
  wp (run_define_stmt refuse (walked_names whole_type whole_term p q) result_test (fun _ => ret CNext))
    (tested M n (walk_type (any_result d)) no_type) (starved M n (walk_type (any_result d))) (State M n).
Proof.
  destruct d as [id name Ps R b]. members Given. intros n B. run_test. repeat (first [walk_known | step | split_if]).
  all: unfold tested, starved; rewrite ?D; try (split; [reflexivity|]); outcome.
Qed.
Lemma body_tested : forall n, below n M ->
  wp (run_define_stmt refuse (walked_names whole_type whole_term p q) body_test (fun _ => ret CNext))
    (tested M n (walk_term (any_body d)) no_body) (starved M n (walk_term (any_body d))) (State M n).
Proof.
  destruct d as [id name Ps R b]. members Given. intros n B. run_test. repeat (first [walk_known | step | split_if]).
  all: unfold tested, starved; rewrite ?D; try (split; [reflexivity|]); outcome.
Qed.
End Tests.

(* A test in front of the rest of a body: it ends the run, or the rest goes on
   where the test stopped. *)
Definition is_test (s : stmt) : Prop := match s with SIf _ _ _ _ _ | SForRange _ _ _ _ => True | _ => False end.
Lemma test_then : forall refuse env s rest, is_test s -> exists m,
  run_define_stmt refuse env s (fun _ => rest) = then_ m rest /\ run_define_stmt refuse env s (fun _ => ret CNext) = then_ m (ret CNext).
Proof. intros refuse env s rest I. destruct s; try contradiction; [rewrite !exec_if | rewrite !exec_range]; eexists; split; reflexivity. Qed.
Lemma test_passes : forall refuse env s rest d t t', is_test s ->
  run_define_stmt refuse env s (fun _ => ret CNext) d t = Some (Returned t' CNext) -> run_define_stmt refuse env s (fun _ => rest) d t = rest d t'.
Proof.
  intros refuse env s rest d t t' I H. destruct (test_then refuse env s rest I) as (m & -> & E). rewrite E, then_nothing in H.
  unfold then_, chain. rewrite H. reflexivity.
Qed.
Lemma wp_test : forall refuse env s rest (Q : state -> control -> Prop) E t, is_test s ->
  wp (run_define_stmt refuse env s (fun _ => ret CNext)) (fun u c => match c with CNext => wp rest Q E u | _ => Q u c end) E t ->
  wp (run_define_stmt refuse env s (fun _ => rest)) Q E t.
Proof.
  intros refuse env s rest Q E t I H. destruct (test_then refuse env s rest I) as (m & -> & N). rewrite N in H.
  destruct H as [o [[n R] H]]. apply wp_then. exists o. split; [|exact H]. exists n. intros d L. rewrite <- (then_nothing m d t). exact (R d L).
Qed.

(* ------------------------------------------------------------------------ *)
(* The guard.                                                               *)

(* The statements after it name neither walk. *)
Lemma walks_not_named : forall refuse T t p q,
  run_define_stmt refuse (walked_names T t p q) define_statements (fun _ => ret CNext) = pinned_rest refuse p q.
Proof.
  intros. unfold pinned_rest. let u := eval residual in (run_define_stmt refuse (walked_names T t p q) define_statements (fun _ => ret CNext)) in
  let w := eval residual in (run_define_stmt refuse (define_names p q) define_statements (fun _ => ret CNext)) in change (u = w). reflexivity.
Qed.
Lemma guarded_rest_tests : forall refuse p q T t, declared_define_names refuse p q = walked_names T t p q ->
  guarded_rest refuse p q =
  run_define_stmt refuse (walked_names T t p q) parameters_test (fun _ =>
  run_define_stmt refuse (walked_names T t p q) result_test (fun _ =>
  run_define_stmt refuse (walked_names T t p q) body_test (fun _ => pinned_rest refuse p q))).
Proof. intros refuse p q T t E. unfold guarded_rest. rewrite E, <- (walks_not_named refuse T t). reflexivity. Qed.

(* The error it answers a gap with: that of the first test that finds one. *)
Definition gap_error (d : any_definition) : value :=
  if forallb walk_type (any_parameters d) && walk_type (any_result d) then no_body else no_type.
Theorem guard_refuses : forall refuse p q d M n, below n M -> fetch M q = Some (enc_any_definition d) -> walk_definition d = false ->
  wp (guarded_rest refuse p q) (fun t c => exists m, t = State M m /\ n <= m /\ c = declined (gap_error d))
    (fun t x => exists m, t = State M m /\ n <= m /\ only_allocation x) (State M n).
Proof.
  intros refuse p q d M n B F Gap. destruct (define_walks refuse p q) as (T & t & Names & HT & Ht).
  rewrite (guarded_rest_tests refuse p q T t Names). unfold walk_definition in Gap. unfold gap_error.
  apply wp_test; [exact I|]. eapply wp_mono; [exact (parameters_tested refuse T t HT p q d M F n B) | |].
  2: { intros s x (_ & m & E & L & X). exists m. auto. }
  intros s c (m & -> & L & ->). destruct (forallb walk_type (any_parameters d)); [|exists m; auto]. cbn [andb] in Gap |- *.
  apply wp_test; [exact I|]. assert (B1 : below m M) by below_tac. eapply wp_mono; [exact (result_tested refuse T t HT p q d M F m B1) | |].
  2: { intros s x (_ & m1 & E & L1 & X). exists m1. split; [exact E | split; [lia | exact X]]. }
  intros s c (m1 & -> & L1 & ->). destruct (walk_type (any_result d)); [|exists m1; split; [reflexivity | split; [lia | reflexivity]]]. cbn [andb] in Gap |- *.
  apply wp_test; [exact I|]. assert (B2 : below m1 M) by below_tac. eapply wp_mono; [exact (body_tested refuse T t Ht p q d M F m1 B2) | |].
  2: { intros s x (_ & m2 & E & L2 & X). exists m2. split; [exact E | split; [lia | exact X]]. }
  intros s c (m2 & -> & L2 & ->). rewrite Gap. exists m2. split; [reflexivity | split; [lia | reflexivity]].
Qed.

Lemma passed_ends : forall m M n e passes, passes = true -> wp m (tested M n passes e) (starved M n passes) (State M n) ->
  exists k, n <= k /\ ends m (State M n) (Returned (State M k) CNext).
Proof.
  intros m M n e passes -> [[t c|t x| |] [R H]]; try contradiction; [|destruct H as [H _]; discriminate H].
  destruct H as (k & -> & L & ->). exists k. split; [exact L | exact R].
Qed.
Theorem define_guard_moves_the_counter : forall refuse p q d M n, below n M -> fetch M q = Some (enc_any_definition d) -> walk_definition d = true ->
  exists n', n <= n' /\ forall o, ends (pinned_rest refuse p q) (State M n') o -> ends (guarded_rest refuse p q) (State M n) o.
Proof.
  intros refuse p q d M n B F W. destruct (define_walks refuse p q) as (T & t & Names & HT & Ht).
  rewrite (guarded_rest_tests refuse p q T t Names). unfold walk_definition in W. apply andb_prop in W as [W Wt]. apply andb_prop in W as [Wp WR].
  destruct (passed_ends _ _ _ _ _ Wp (parameters_tested refuse T t HT p q d M F n B)) as (k1 & L1 & [d1 R1]).
  assert (B1 : below k1 M) by below_tac. destruct (passed_ends _ _ _ _ _ WR (result_tested refuse T t HT p q d M F k1 B1)) as (k2 & L2 & [d2 R2]).
  assert (B2 : below k2 M) by below_tac. destruct (passed_ends _ _ _ _ _ Wt (body_tested refuse T t Ht p q d M F k2 B2)) as (k3 & L3 & [d3 R3]).
  exists k3. split; [lia|]. intros o [d4 R4]. exists (d1 + d2 + d3 + d4). intros e Le.
  rewrite (test_passes refuse _ parameters_test _ e _ _ I (R1 e ltac:(lia))), (test_passes refuse _ result_test _ e _ _ I (R2 e ltac:(lia))),
    (test_passes refuse _ body_test _ e _ _ I (R3 e ltac:(lia))). exact (R4 e ltac:(lia)).
Qed.
Lemma guard_lets_through : forall refuse p q d M n Q E, below n M -> fetch M q = Some (enc_any_definition d) -> walk_definition d = true ->
  (forall m, n <= m -> wp (pinned_rest refuse p q) Q E (State M m)) -> wp (guarded_rest refuse p q) Q E (State M n).
Proof.
  intros refuse p q d M n Q E B F W H. destruct (define_guard_moves_the_counter refuse p q d M n B F W) as (m & L & K).
  destruct (H m L) as [o [R G]]. exists o. split; [exact (K o R) | exact G].
Qed.

(* ------------------------------------------------------------------------ *)
(* A call.                                                                  *)

Lemma wp_alike : forall A (m m' : exec A) Q E s, (forall d, m d s = m' d s) -> wp m' Q E s -> wp m Q E s.
Proof. intros A m m' Q E s H (o & [n R] & K). exists o. split; [exists n; intros d L; rewrite H; exact (R d L) | exact K]. Qed.

(* A call of the guarded text on a Context at p that holds ds and on the argument
   arg for the Definition d. The parameter is made, which leaves the store M' of
   the caller, or a copy of it gets no storage. An identifier that is held
   already is refused. Otherwise `guarded_rest` runs with the parameter in a cell
   of its own, which is gone once the call ends. *)
Lemma guarded_call : forall refuse p arg d ds r M n (Q : state -> rv -> Prop) E,
  below n M -> passes M arg (enc_any_definition d) -> fits_index (any_id d) ->
  (forall M', passed M arg M' -> fetch M' p = Some (enc_context ds r)) ->
  (forall M' m x, passed M arg M' -> n <= m -> only_allocation x -> E (State M' m) x) ->
  (forall M' m text, passed M arg M' -> n <= m -> definition_of ds (any_id d) <> None ->
     Q (State M' m) (RVal (VExp RUnit (RClass C_CoreError) false (error_of 0 text)))) ->
  (forall M' k m, passed M arg M' -> n <= k -> k < m -> below k M' -> definition_of ds (any_id d) = None ->
     wp (guarded_rest refuse p (at_cell k)) (fun t c => wp (returned define_kind c) (popping k Q) (popping k E) t) (popping k E)
       (State ((k, Cell 0 (enc_any_definition d)) :: M') m)) ->
  wp (candidate refuse define_point [RLoc p; arg]) Q E (State M n).
Proof.
  intros refuse p arg d ds r M n Q E B G Fi Fp Starved Held Rest. apply candidate_define_enter.
  eapply wp_alike; [intros e; apply guarded_define_splits|]. unfold define_with. apply wp_chain.
  change (into refuse kernel_layout (RClass C_Definition) arg) with (chain (obtain refuse arg) (initialize refuse kernel_layout (RClass C_Definition))).
  apply wp_chain. eapply wp_obtain_passed;
    [exact G | reflexivity | apply any_definition_copies | reflexivity | reflexivity | unfold enc_any_definition, VPair; intros x y X; discriminate X | |].
  2: { intros x X Pd. exact (Starved M (S n) x Pd ltac:(lia) X). }
  intros M' k Pd Lk. apply wp_initialize_same; [reflexivity|]. apply wp_cell.
  assert (Bk : below k M') by (eapply passed_below; [exact Pd | eapply below_later; [exact B | exact Lk]]).
  assert (Fq : fetch ((k, Cell 0 (enc_any_definition d)) :: M') (at_cell k) = Some (enc_any_definition d)) by fetch_tac.
  assert (Fc : fetch ((k, Cell 0 (enc_any_definition d)) :: M') p = Some (enc_context ds r)) by (eapply fetch_extends; [exact (Fp M' Pd) | extends_tac]).
  assert (B1 : below (S k) ((k, Cell 0 (enc_any_definition d)) :: M')) by below_tac.
  apply wp_chain. apply wp_test; [exact I|]. eapply wp_mono; [exact (duplicate_tested refuse p (at_cell k) ds r d _ (S k) B1 Fc Fq Fi) | |].
  - intros t c (m & -> & Lm & H). destruct (definition_of ds (any_id d)) as [old|] eqn:Old.
    + destruct H as [text ->]. unfold declined. apply wp_ret. split; [reflexivity|]. apply Held; [exact Pd | cbn [next]; lia | discriminate].
    + subst c. exact (Rest M' k m Pd Lk ltac:(lia) Bk eq_refl).
  - intros t x (m & -> & Lm & X). split; [reflexivity|]. apply Starved; [exact Pd | cbn [next]; lia | exact X].
Qed.
