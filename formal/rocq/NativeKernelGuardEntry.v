(* The body of `check` around its guard (RFC 0069).

   `check_body_binds` takes the body apart by computation: four reference
   parameters, and then `check_statements`, a try block that holds the depth
   test, the block of the guard, and the statements that check the evidence
   (`check_rest`). The block declares five vectors and thirteen lambdas
   (`vectors_declared`, `guard_is_declared`), leaves the proposition waiting and
   asks `whole`, then the same for the evidence. `guard_runs` is what the block
   does on the caller's store: it goes on when `walk_prop` and `walk_evid` say
   yes, returns the Rejection RFC 0069 names for the first of them that says no
   (`guard_answer`), or fails to get storage for a vector or for the text of
   the Rejection; in each case the store is the caller's again, since the
   vectors end with the block. What is left of the block is the number of the
   next request: `inspected` names the run and the number it ends at, and the
   statements after the guard run from there.

   `check_enters` puts this together for any objects of the four types: the call
   fails to get storage, or returns the Rejection of the depth limit or of a
   gap (`entry_answer`), or runs `check_rest` from the number at which the block
   ended. `check_enters_whole` is that rule for whole objects, which have no
   gap. Both hold for any callees that are the kernel's but for `check_under`
   and `validate_proposition` (`kernel_beside`): neither the depth test nor the
   block calls these two. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram
  NativeKernelDepth NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelBoxes
  NativeKernelChecker NativeKernelOpenObjects NativeKernelOpenCoverage KernelEntry NativeKernelGuardCalls NativeKernelGuardVectors NativeKernelGuardWalks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition check_kind : result_kind := Eval vm_compute in match kind_of kernel_names check_scope (fn_return check_tree) with Some k => k | None => ByReference end.
Definition check_handlers : list (option cty * stmt) := Eval vm_compute in match fn_body check_tree with Some (STry _ hs) => hs | _ => [] end.
Definition depth_test : stmt := Eval vm_compute in first_of check_block.
Definition checking : stmt := Eval vm_compute in after 2 check_block.
Theorem check_block_is : check_block = SSeq depth_test (SSeq (SBlock guard_block) checking).
Proof. reflexivity. Qed.
(* A statement of `check`, with `call` for the functions it calls. *)
Abbreviation check_stmt refuse call := (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables call check_scope check_kind None).
Abbreviation run_stmt refuse := (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse) check_scope check_kind None).

(* The body on bound parameters. *)
Definition check_statements (refuse : platform) (call : positive -> list rv -> exec rv) (c p e l : place) : exec rv :=
  (r <- check_stmt refuse call (arguments c p e l) (STry (SBlock check_block) check_handlers) (fun _ => ret CNext) ; returned check_kind r).
Lemma check_body_binds : forall refuse call a b c d,
  kernel_body refuse call entry_point [a; b; c; d] =
  bind_reference refuse kernel_layout (RClass C_Context) a (fun pc =>
  bind_reference refuse kernel_layout (RClass C_Proposition) b (fun pp =>
  bind_reference refuse kernel_layout (RClass C_ProofTerm) c (fun pe =>
  bind_reference refuse kernel_layout (RClass C_CoreLimits) d (fun pl => check_statements refuse call pc pp pe pl)))).
Proof.
  intros. unfold kernel_body. rewrite check_tree_is. unfold run_function, check_statements.
  generalize (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables call). intros X.
  lazy -[bind_reference chain ret returned kernel_layout]. reflexivity.
Qed.
(* The try block of the body around `inner`, and the result of the call; and
   what of the body follows the guard. *)
Definition check_around (refuse : platform) (call : positive -> list rv -> exec rv) (c p e l : place) (inner : exec control) : exec rv :=
  (r <- then_ (catching (then_ inner (ret CNext))
         (fun ex => handler kernel_names kernel_global kernel_layout refuse kernel_tables call check_scope (arguments c p e l) check_kind ex check_handlers)) (ret CNext) ;
   returned check_kind r).
Definition check_rest refuse call (c p e l : place) : exec rv :=
  check_around refuse call c p e l (check_stmt refuse call (arguments c p e l) checking (fun _ => ret CNext)).
(* Four forms of statement, over parts of any size. *)
Lemma blocked : forall N G L refuse T call sc kind env b k,
  exec_stmt N G L refuse T call sc kind None env (SBlock b) k
  = then_ (exec_stmt N G L refuse T call sc kind None env b (fun _ => ret CNext)) (k env).
Proof. reflexivity. Qed.
Lemma sequence_first : forall N G L refuse T call sc kind env first rest k,
  exec_stmt N G L refuse T call sc kind None env (SSeq first rest) k
  = exec_stmt N G L refuse T call sc kind None env first (fun env => exec_stmt N G L refuse T call sc kind None env rest k).
Proof. reflexivity. Qed.
Lemma block_first : forall N G L refuse T call sc kind env b rest k,
  exec_stmt N G L refuse T call sc kind None env (SSeq (SBlock b) rest) k
  = then_ (exec_stmt N G L refuse T call sc kind None env b (fun _ => ret CNext)) (exec_stmt N G L refuse T call sc kind None env rest k).
Proof. reflexivity. Qed.
Lemma tried : forall N G L refuse T call sc kind env b hs,
  exec_stmt N G L refuse T call sc kind None env (STry (SBlock b) hs) (fun _ => ret CNext)
  = then_ (catching (then_ (exec_stmt N G L refuse T call sc kind None env b (fun _ => ret CNext)) (ret CNext))
         (fun ex => handler N G L refuse T call sc env kind ex hs)) (ret CNext).
Proof. reflexivity. Qed.
Lemma check_statements_are : forall refuse call c p e l, check_statements refuse call c p e l =
  check_around refuse call c p e l (check_stmt refuse call (arguments c p e l) check_block (fun _ => ret CNext)).
Proof. intros. unfold check_statements, check_around. rewrite tried. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* The block of the guard.                                                  *)

(* The vectors: five cells, and the statements after their declarations in an
   environment that names them. *)
Definition vector_of (u x : string) : stmt := SDecl (TyName "std::vector" [TyPtr (TyConst (TyName u []))]) x INone.
Definition vectors_then (rest : stmt) : stmt :=
  SSeq (vector_of "Type" "types") (SSeq (vector_of "Term" "terms") (SSeq (vector_of "ArithmeticCertificate" "certificates")
    (SSeq (vector_of "Proposition" "propositions") (SSeq (vector_of "ProofTerm" "proofs") rest)))).
Lemma guard_block_is : guard_block = vectors_then (after 5 guard_block).
Proof. reflexivity. Qed.
Definition in_vectors (body : place -> place -> place -> place -> place -> exec control) : exec control :=
  with_cell (VVec RPtr []) (fun p0 => with_cell (VVec RPtr []) (fun p1 => with_cell (VVec RPtr []) (fun p2 =>
    with_cell (VVec RPtr []) (fun p3 => with_cell (VVec RPtr []) (fun p4 => body p0 p1 p2 p3 p4))))).
Lemma vectors_declared : forall refuse env rest k,
  run_stmt refuse env (vectors_then rest) k =
  in_vectors (fun p0 p1 p2 p3 p4 =>
    run_stmt refuse
      (("proofs", BObj (RVec RPtr) p4) :: ("propositions", BObj (RVec RPtr) p3) :: ("certificates", BObj (RVec RPtr) p2)
       :: ("terms", BObj (RVec RPtr) p1) :: ("types", BObj (RVec RPtr) p0) :: env) rest k).
Proof. reflexivity. Qed.
Definition five (a : nat) (c0 c1 c2 c3 c4 : cell) : heap :=
  [(S (S (S (S a))), c4); (S (S (S a)), c3); (S (S a), c2); (S a, c1); (a, c0)].
Definition popping_five {A} (a : nat) (Q : state -> A -> Prop) : state -> A -> Prop :=
  popping (S (S (S (S a)))) (popping (S (S (S a))) (popping (S (S a)) (popping (S a) (popping a Q)))).
Lemma wp_in_vectors : forall body (Q : state -> control -> Prop) E M n,
  wp (body (at_cell n) (at_cell (S n)) (at_cell (S (S n))) (at_cell (S (S (S n)))) (at_cell (S (S (S (S n))))))
    (popping_five n Q) (popping_five n E)
    (State (five n (Cell 0 (VVec RPtr [])) (Cell 0 (VVec RPtr [])) (Cell 0 (VVec RPtr [])) (Cell 0 (VVec RPtr [])) (Cell 0 (VVec RPtr [])) ++ M)
       (S (S (S (S (S n)))))) ->
  wp (in_vectors body) Q E (State M n).
Proof. intros body Q E M n H. unfold in_vectors. do 5 apply wp_cell. exact H. Qed.
(* The vectors end with the block: whatever they held, the store below them
   is the caller's. *)
Lemma kept_five : forall M a c0 c1 c2 c3 c4 K', below a M -> kept 5 a (five a c0 c1 c2 c3 c4 ++ M) K' ->
  exists d0 d1 d2 d3 d4, K' = five a d0 d1 d2 d3 d4 ++ M.
Proof.
  intros M a c0 c1 c2 c3 c4 K' B H. eapply kept_over in H; [|first [lia | exact B]..]. destruct H as (cs & -> & Ec).
  destruct cs as [|[x4 d4] [|[x3 d3] [|[x2 d2] [|[x1 d1] [|[x0 d0] [|]]]]]]; try discriminate Ec.
  cbn [map fst five] in Ec. injection Ec as -> -> -> -> ->. exists d0, d1, d2, d3, d4. reflexivity.
Qed.
Lemma popped_five : forall A (Q : state -> A -> Prop) M a c0 c1 c2 c3 c4 K' n' x, below a M ->
  kept 5 a (five a c0 c1 c2 c3 c4 ++ M) K' -> Q (State M n') x -> popping_five a Q (State K' n') x.
Proof.
  intros A Q M a c0 c1 c2 c3 c4 K' n' x B H HQ. destruct (kept_five M a c0 c1 c2 c3 c4 K' B H) as (d0 & d1 & d2 & d3 & d4 & ->).
  unfold popping_five, five. cbn [app popping memory next]. repeat (split; [reflexivity|]). exact HQ.
Qed.

(* The thirteen lambdas: the statements after their declarations in an
   environment that names each as the evaluator runs it. *)
Lemma lambda_declared : forall refuse env t x e cs ty y body rest k,
  e = ELambda cs [Param ty y] (Some (TyName "bool" [])) body -> In y ["item"; "items"; "box"; "current"] ->
  run_stmt refuse env (SSeq (SDecl t x (IEq e)) rest) k = run_stmt refuse ((x, BFun (lambda_run check_scope refuse env e)) :: env) rest k.
Proof. intros refuse env t x e cs ty y body rest k -> [<-|[<-|[<-|[<-|[]]]]]; reflexivity. Qed.
Lemma thunk_declared : forall refuse env t x e cs body rest k, e = ELambda cs [] (Some (TyName "bool" [])) body ->
  run_stmt refuse env (SSeq (SDecl t x (IEq e)) rest) k = run_stmt refuse ((x, BFun (lambda_run check_scope refuse env e)) :: env) rest k.
Proof. intros refuse env t x e cs body rest k ->. reflexivity. Qed.
Local Ltac declared x e i :=
  change (after i guard_block) with (SSeq (SDecl (TyConst TyAuto) x (IEq e)) (after (S i) guard_block));
  first [ erewrite lambda_declared; [ | reflexivity | repeat first [left; reflexivity | right] ]
        | erewrite thunk_declared; [ | reflexivity ] ].
Lemma guard_is_declared : forall refuse a c p e l k,
  run_stmt refuse (vectors a c p e l) (after 5 guard_block) k = run_stmt refuse (declared_names refuse a c p e l) (after 18 guard_block) k.
Proof.
  intros refuse a c p e l k.
  declared "defer_type" defer_type_lambda 5. declared "defer_types" defer_types_lambda 6. declared "defer_term" defer_term_lambda 7.
  declared "defer_terms" defer_terms_lambda 8. declared "defer_certificate" defer_certificate_lambda 9.
  declared "defer_proposition" defer_proposition_lambda 10. declared "defer_proof" defer_proof_lambda 11.
  declared "visit_type" visit_type_lambda 12. declared "visit_term" visit_term_lambda 13.
  declared "visit_certificate" visit_certificate_lambda 14. declared "visit_proposition" visit_proposition_lambda 15.
  declared "visit_proof" visit_proof_lambda 16. declared "whole" whole_lambda 17. reflexivity.
Qed.

(* A Rejection, and what the block of the guard answers: it goes on, or it
   returns the Rejection for the first of the two trees that has a gap. *)
Definition rejected (v : value) : rv := RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v).
Definition rejection (kind : Z) (detail : string) : value := VObj C_Rejection [(F_kind, VEnum E_RejectionKind kind); (F_detail, VStr detail)].
Definition guard_answer (P : any_prop) (e : any_evid) : control :=
  if walk_prop P then
    if walk_evid e then CNext else CReturn (rejected (rejection 1 "proof term holds a valueless variant or an empty Box"))
  else CReturn (rejected (rejection 0 "proposition holds a valueless variant or an empty Box")).

(* The statements after the declarations, where nothing waits: the proposition
   is left waiting and `whole` asked, then the evidence. *)
Lemma guard_tail_runs : forall refuse c p e l P ev M a D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 V5 W K n
    (Q : state -> control -> Prop) (E : state -> exception_kind -> Prop),
  below a M -> empties 5 M a W -> fetch M p = Some (enc_any_prop P) -> fetch M e = Some (enc_any_evid ev) ->
  Waiting 5 M a true 0 K -> below n K -> a + 5 <= n ->
  (forall K' n', kept 5 a K K' -> n <= n' -> Q (State K' n') (guard_answer P ev)) ->
  (forall K' n' x, kept 5 a K K' -> n <= n' -> only_allocation x -> E (State K' n') x) ->
  wp (run_stmt refuse (guard_names D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 V5 W a c p e l) (after 18 guard_block) (fun _ => ret CNext)) Q E (State K n).
Proof.
  intros refuse c p e l P ev M a D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 V5 W K n Q E Low HW Fp Fe Wt B La HQ HE.
  pose proof (Waiting_extends _ _ _ _ _ _ Wt) as Xt.
  unfold guard_answer in HQ. revert HQ. destruct (walk_prop P) eqn:WP; destruct (walk_evid ev) eqn:WE; intros HQ.
  all: lazymatch goal with |- wp ?m ?Q ?E ?s => let r := eval residual in m in change (wp r Q E s) end.
  all: guard_loop.
  all: try raise_done.
  all: apply HQ; [kept_tac | lia].
Qed.

(* The block of the guard on the caller's store. *)
Theorem guard_runs : forall refuse c p e l P ev M n (Q : state -> control -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> fetch M p = Some (enc_any_prop P) -> fetch M e = Some (enc_any_evid ev) ->
  (forall n', n <= n' -> Q (State M n') (guard_answer P ev)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (run_stmt refuse (arguments c p e l) guard_block (fun _ => ret CNext)) Q E (State M n).
Proof.
  intros refuse c p e l P ev M n Q E B Fp Fe HQ HE. rewrite guard_block_is, vectors_declared. apply wp_in_vectors.
  lazymatch goal with |- wp _ ?Q' ?E' ?s =>
    change (wp (run_stmt refuse (vectors n c p e l) (after 5 guard_block) (fun _ => ret CNext)) Q' E' s) end.
  rewrite guard_is_declared.
  destruct (declared_guard refuse n c p e l) as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & V1 & V2 & V3 & V4 & V5 & W & -> & HW).
  set (empty := Cell 0 (VVec RPtr [])).
  eapply (guard_tail_runs refuse c p e l P ev M n); [exact B | exact (HW M B) | exact Fp | exact Fe | | | lia | | ].
  - apply Waiting_nothing; [lia | cbn [five app]; extends_tac | ].
    intros j Lj. destruct j as [|[|[|[|[|j]]]]]; [| | | | |lia]; cbn [five app Nat.add]; lookup_tac.
  - cbn [five app]. below_tac.
  - intros K' n' Kp Ln. exact (popped_five _ Q M n empty empty empty empty empty K' n' _ B Kp (HQ n' ltac:(lia))).
  - intros K' n' x Kp Ln Ox. exact (popped_five _ E M n empty empty empty empty empty K' n' x B Kp (HE n' x ltac:(lia) Ox)).
Qed.

(* The block of the guard, begun on the store M at the number n, goes on at w.
   The store is as it was. The numbers from n to w are those of the storage the
   block asked for and of the cells it held, so the first cell after the guard
   is the cell w. *)
Definition inspected (refuse : platform) (M : heap) (n w : nat) (c p e l : place) : Prop :=
  n <= w /\ ends (run_stmt refuse (arguments c p e l) guard_block (fun _ => ret CNext)) (State M n) (Returned (State M w) CNext).

(* ------------------------------------------------------------------------ *)
(* The depth test, and the two together.                                     *)

(* A part of a body, computed from its tree. *)
Ltac run_statements := lazymatch goal with |- wp ?m ?Q ?E ?s => let r := eval residual in m in change (wp r Q E s) end.

Definition depth_refusal : rv := rejected (rejection 4 "depth limit leaves no room for a checked successor").
Definition full_depth (L : core_limits) : bool := (Z.of_nat (max_term_depth L) =? 2 ^ 32 - 1)%Z.
Lemma depth_test_runs : forall refuse c p e l L M n (Q : state -> control -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> fetch M l = Some (enc_limits L) -> limits_fit L ->
  (full_depth L = true -> forall m, n <= m -> Q (State M m) (CReturn depth_refusal)) ->
  (full_depth L = false -> Q (State M (S n)) CNext) ->
  (forall m x, n <= m -> only_allocation x -> E (State M m) x) ->
  wp (run_stmt refuse (arguments c p e l) depth_test (fun _ => ret CNext)) Q E (State M n).
Proof.
  intros refuse c p e l L M n Q E B Fl FL Full Room HE. unfold full_depth in *. run_statements. repeat first [step | split_if].
  1: unfold limits_fit, fits_index in FL; lia.
  all: try solve [apply HE; [lia | assumption]].
  - apply Full; [exact (proj2 (Z.eqb_eq _ _) D) | lia].
  - exact (Room (proj2 (Z.eqb_neq _ _) D)).
Qed.

(* What `check` answers before it checks: the Rejection of the depth limit, the
   answer of the guard, or nothing, and then it goes on. *)
Definition entry_answer (P : any_prop) (e : any_evid) (L : core_limits) : control :=
  if full_depth L then CReturn depth_refusal else guard_answer P e.

(* The callees of the body are the kernel's but for the two functions that
   check. *)
Definition beside_checks (i : positive) : bool :=
  negb (Pos.eqb i (check_function "check_under" 0) || Pos.eqb i (check_function "validate_proposition" 0)).
Definition kernel_beside (refuse : platform) (call : positive -> list rv -> exec rv) : Prop :=
  forall i args, beside_checks i = true -> call i args = kernel refuse i args.
Lemma kernel_beside_itself : forall refuse, kernel_beside refuse (kernel refuse).
Proof. intros refuse i args _. reflexivity. Qed.
Lemma tables_beside : kept_tables beside_checks kernel_tables = true.
Proof. vm_compute. reflexivity. Qed.
Lemma entry_beside : kept_stmt beside_checks depth_test = true /\ kept_stmt beside_checks guard_block = true.
Proof. vm_compute. split; reflexivity. Qed.
Lemma ends_beside : forall refuse call, kernel_beside refuse call -> forall b, kept_stmt beside_checks b = true -> forall c p e l s o,
  ends (run_stmt refuse (arguments c p e l) b (fun _ => ret CNext)) s o ->
  ends (check_stmt refuse call (arguments c p e l) b (fun _ => ret CNext)) s o.
Proof.
  intros refuse call Same b Kb c p e l s o [n R]. exists n. intros d Ld. specialize (R d Ld).
  assert (F : follows (fun _ => True) d d (run_stmt refuse (arguments c p e l) b (fun _ => ret CNext))
    (check_stmt refuse call (arguments c p e l) b (fun _ => ret CNext))).
  { apply (execution_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d d (le_n d)) with (known := beside_checks).
    - intros i args K. rewrite (Same i args K). exact (kernel_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d d i args (le_n d)).
    - exact tables_beside.
    - exact Kb.
    - unfold same_names, arguments. repeat constructor. }
  specialize (F s). rewrite R in F. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.

(* A first part of the try block and the rest of it. *)
Lemma around_next : forall refuse call c p e l first rest s t o, ends first s (Returned t CNext) ->
  ends (check_around refuse call c p e l rest) t o -> ends (check_around refuse call c p e l (then_ first rest)) s o.
Proof.
  intros refuse call c p e l first rest s t o [d1 R1] [d2 R2]. exists (d1 + d2). intros d Ld. rewrite <- (R2 d ltac:(lia)).
  cbv beta delta [check_around chain then_ catching]. rewrite (R1 d ltac:(lia)). reflexivity.
Qed.
Lemma around_returns : forall refuse call c p e l first rest s t r, ends first s (Returned t (CReturn r)) ->
  ends (check_around refuse call c p e l (then_ first rest)) s (Returned t r).
Proof.
  intros refuse call c p e l first rest s t r [d1 R1]. exists d1. intros d Ld.
  cbv beta delta [check_around chain then_ catching]. rewrite (R1 d Ld). reflexivity.
Qed.
(* No handler of `check` takes the failure of a request for storage. *)
Lemma around_raises : forall refuse call c p e l first rest s t x, ends first s (Raised t x) -> only_allocation x ->
  ends (check_around refuse call c p e l (then_ first rest)) s (Raised t x).
Proof.
  intros refuse call c p e l first rest s t x [d1 R1] Ox. exists d1. intros d Ld.
  cbv beta delta [check_around chain then_ catching]. rewrite (R1 d Ld). destruct x; try discriminate Ox; reflexivity.
Qed.
Lemma then_nothing : forall m d s, then_ m (ret CNext) d s = m d s.
Proof. intros m d s. unfold then_, chain. destruct (m d s) as [[t [| | |r]|t e| |]|]; reflexivity. Qed.
Lemma ends_then_nothing : forall m s o, ends (then_ m (ret CNext)) s o -> ends m s o.
Proof. intros m s o [n R]. exists n. intros d Ld. rewrite <- (then_nothing m d s). exact (R d Ld). Qed.
(* The test is one computation, whatever follows it. *)
Lemma depth_test_apart : forall refuse call env, exists m, forall k, check_stmt refuse call env depth_test k = then_ m (k env).
Proof. intros refuse call env. eexists. intros k. unfold depth_test. rewrite exec_if. reflexivity. Qed.

Theorem check_enters : forall refuse call, kernel_beside refuse call -> forall p0 p1 p2 p3 P e L M n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> limits_fit L -> fetch M p1 = Some (enc_any_prop P) -> fetch M p2 = Some (enc_any_evid e) -> fetch M p3 = Some (enc_limits L) ->
  (forall m x, n <= m -> only_allocation x -> E (State M m) x) ->
  (forall m r, n <= m -> entry_answer P e L = CReturn r -> Q (State M m) r) ->
  (forall w, entry_answer P e L = CNext -> inspected refuse M (S n) w p0 p1 p2 p3 -> wp (check_rest refuse call p0 p1 p2 p3) Q E (State M w)) ->
  wp (check_statements refuse call p0 p1 p2 p3) Q E (State M n).
Proof.
  intros refuse call Same p0 p1 p2 p3 P e L M n Q E B FL F1 F2 F3 HE HR HN.
  destruct (depth_test_apart refuse call (arguments p0 p1 p2 p3)) as [m Em].
  assert (Parts : check_statements refuse call p0 p1 p2 p3 = check_around refuse call p0 p1 p2 p3
    (then_ m (then_ (check_stmt refuse call (arguments p0 p1 p2 p3) guard_block (fun _ => ret CNext))
                (check_stmt refuse call (arguments p0 p1 p2 p3) checking (fun _ => ret CNext))))).
  { rewrite check_statements_are, check_block_is, sequence_first, Em, block_first. reflexivity. }
  rewrite Parts. clear Parts. unfold entry_answer in HR, HN.
  (* The depth test. *)
  destruct (depth_test_runs refuse p0 p1 p2 p3 L M n
    (fun t c => exists k, t = State M k /\ n <= k /\ (if full_depth L then c = CReturn depth_refusal else k = S n /\ c = CNext))
    (fun t x => exists k, t = State M k /\ n <= k /\ only_allocation x) B F3 FL) as [o [R H]].
  { intros ->. intros k Lk. exists k. split; [reflexivity | split; [exact Lk | reflexivity]]. }
  { intros ->. exists (S n). split; [reflexivity | split; [lia | split; reflexivity]]. }
  { intros k x Lk Ox. exists k. split; [reflexivity | split; [exact Lk | exact Ox]]. }
  apply (ends_beside refuse call Same depth_test (proj1 entry_beside)) in R. rewrite (Em (fun _ => ret CNext)) in R. apply ends_then_nothing in R.
  destruct o as [t c|t x| |]; try contradiction; destruct H as (k & -> & Lk & H).
  2: { exists (Raised (State M k) x). split; [exact (around_raises _ _ _ _ _ _ _ _ _ _ _ R H) | exact (HE k x Lk H)]. }
  destruct (full_depth L) eqn:Full.
  { subst c. exists (Returned (State M k) depth_refusal). split; [exact (around_returns _ _ _ _ _ _ _ _ _ _ _ R) | exact (HR k _ Lk eq_refl)]. }
  destruct H as [-> ->].
  (* The block of the guard. *)
  destruct (guard_runs refuse p0 p1 p2 p3 P e M (S n) (fun t c => exists w, t = State M w /\ S n <= w /\ c = guard_answer P e)
    (fun t x => exists w, t = State M w /\ S n <= w /\ only_allocation x) ltac:(below_tac) F1 F2) as [o [G H]].
  { intros w Lw. exists w. split; [reflexivity | split; [exact Lw | reflexivity]]. }
  { intros w x Lw Ox. exists w. split; [reflexivity | split; [exact Lw | exact Ox]]. }
  pose proof (ends_beside refuse call Same guard_block (proj2 entry_beside) _ _ _ _ _ _ G) as G'.
  destruct o as [t c|t x| |]; try contradiction; destruct H as (w & -> & Lw & H).
  2: { exists (Raised (State M w) x). split; [|exact (HE w x ltac:(lia) H)].
       exact (around_next _ _ _ _ _ _ _ _ _ _ _ R (around_raises _ _ _ _ _ _ _ _ _ _ _ G' H)). }
  subst c. destruct (guard_answer P e) as [| | |r] eqn:Answer.
  - destruct (HN w eq_refl (conj Lw G)) as [o [End Ho]]. exists o. split; [|exact Ho].
    exact (around_next _ _ _ _ _ _ _ _ _ _ _ R (around_next _ _ _ _ _ _ _ _ _ _ _ G' End)).
  - unfold guard_answer in Answer. destruct (walk_prop P); [destruct (walk_evid e)|]; discriminate Answer.
  - unfold guard_answer in Answer. destruct (walk_prop P); [destruct (walk_evid e)|]; discriminate Answer.
  - exists (Returned (State M w) r). split; [|exact (HR w r ltac:(lia) eq_refl)].
    exact (around_next _ _ _ _ _ _ _ _ _ _ _ R (around_returns _ _ _ _ _ _ _ _ _ _ _ G')).
Qed.

(* Whole objects have no gap: `check` returns the Rejection of the depth limit,
   or fails to get storage, or checks them. *)
Theorem check_enters_whole : forall refuse call, kernel_beside refuse call -> forall p0 p1 p2 p3 P e L M n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> fits_prop P -> fits_evid e -> limits_fit L ->
  fetch M p1 = Some (enc_prop P) -> fetch M p2 = Some (enc_evid e) -> fetch M p3 = Some (enc_limits L) ->
  (forall m x, n <= m -> only_allocation x -> E (State M m) x) ->
  (forall m, n <= m -> Q (State M m) depth_refusal) ->
  (forall w, inspected refuse M (S n) w p0 p1 p2 p3 -> (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
     wp (check_rest refuse call p0 p1 p2 p3) Q E (State M w)) ->
  wp (check_statements refuse call p0 p1 p2 p3) Q E (State M n).
Proof.
  intros refuse call Same p0 p1 p2 p3 P e L M n Q E B FP Fe FL F1 F2 F3 HE HR HN.
  destruct (prop_is_open P FP) as [WP EP], (evid_is_open e Fe) as [We Ee]. rewrite <- EP in F1. rewrite <- Ee in F2.
  apply (check_enters refuse call Same p0 p1 p2 p3 _ _ L M n Q E B FL F1 F2 F3 HE).
  - unfold entry_answer, guard_answer. rewrite WP, We. intros m r Lm. destruct (full_depth L); intros H; [|discriminate H].
    injection H as <-. exact (HR m Lm).
  - unfold entry_answer, guard_answer. rewrite WP, We. intros w H In. apply (HN w In).
    destruct (full_depth L) eqn:Full; [discriminate H|]. apply Z.eqb_neq in Full. unfold limits_fit, fits_index in FL.
    change (2 ^ 32 - 1)%Z with 4294967295%Z in Full. lia.
Qed.
