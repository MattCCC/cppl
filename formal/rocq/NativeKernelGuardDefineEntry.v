(* The body of `Context::define` around its guard (RFC 0069).

   `define_block_is`: the body is the refusal of an identifier that is held
   already (`duplicate_test`), the block of the guard, and the statements that
   check the Definition and append it (`defining`). The block declares two
   vectors, for the types and the terms that wait, four lambdas that leave
   waiting what they are given, two that take one variant apart, and `whole`,
   the loop over the vectors; then it leaves the types of the Definition waiting
   and asks `whole`, and the same for the body. The first six lambdas are those
   of `check`, tree for tree (`define_shares_lambdas`); their specifications are
   shown here on the two vectors of this block (`declared_define_guard`). The
   measure of the loop is the number of variants in the trees that wait, one
   fewer each turn.

   `define_body_binds`: a call makes the parameter in a cell of its own and runs
   `define_statements` on it. `define_guard_runs` is what the block does on the
   caller's store: it goes on where the Definition is whole, returns the
   CoreError RFC 0069 names where it has a gap, or fails to get storage for a
   vector or for the text of the error; in each case the store is the caller's
   again, since the vectors end with the block.

   `define_enters` puts this together for any Definition: the call fails to get
   storage, or returns the CoreError of an identifier that is held or of a gap,
   or runs `define_rest`, the statements after the guard, from the same store
   and a later counter. `define_enters_whole` is that rule for whole
   Definitions, which have no gap: the guard refuses none, and the counter is
   all it changes. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelDepth NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelRepresentation NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelContext NativeKernelOpenObjects NativeObligations
  NativeKernelOpenDefinition NativeKernelGuardVectors NativeKernelGuardWalks NativeKernelGuardEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* The text.                                                                *)

Definition define_tree : func := Eval vm_compute in match kernel_function define_point with Some f => f | None => no_function end.
Theorem define_tree_is : kernel_function define_point = Some define_tree.
Proof. vm_compute. reflexivity. Qed.
Definition define_block : stmt := Eval vm_compute in match fn_body define_tree with Some (SBlock b) => b | _ => SSkip end.
Definition define_scope : scope := Eval vm_compute in scope_of define_tree.
Definition define_kind : result_kind := Eval vm_compute in
  match kind_of kernel_names define_scope (fn_return define_tree) with Some k => k | None => ByReference end.
Definition duplicate_test : stmt := Eval vm_compute in first_of define_block.
Definition define_guard_block : stmt := Eval vm_compute in match first_of (after 1 define_block) with SBlock b => b | _ => SSkip end.
Definition define_whole_lambda : expr := Eval vm_compute in declares (after 8 define_guard_block).
Definition defining : stmt := Eval vm_compute in after 2 define_block.
Theorem define_block_is : fn_body define_tree = Some (SBlock define_block) /\
  define_block = SSeq duplicate_test (SSeq (SBlock define_guard_block) defining).
Proof. split; reflexivity. Qed.
Theorem define_shares_lambdas :
  declares (after 2 define_guard_block) = defer_type_lambda /\ declares (after 3 define_guard_block) = defer_types_lambda /\
  declares (after 4 define_guard_block) = defer_term_lambda /\ declares (after 5 define_guard_block) = defer_terms_lambda /\
  declares (after 6 define_guard_block) = visit_type_lambda /\ declares (after 7 define_guard_block) = visit_term_lambda.
Proof. repeat split; reflexivity. Qed.

Abbreviation run_define_stmt refuse := (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse) define_scope define_kind None).

(* The parameter, an object at q, and the Context the function is called on;
   then the two vectors, in the cells from a on. *)
Definition define_names (p q : place) : environment := [("definition", BObj (RClass C_Definition) q); ("this", BRef RAny p)].
Definition define_vectors (a : nat) (p q : place) : environment :=
  [("terms", BObj (RVec RPtr) (at_cell (S a))); ("types", BObj (RVec RPtr) (at_cell a))] ++ define_names p q.

(* ------------------------------------------------------------------------ *)
(* The lambdas of the guard, on its two vectors.                            *)

Section DefineWalks.
Variables (refuse : platform) (p q : place) (M : heap) (a : nat).
Hypothesis Low : below a M.

Lemma define_defer_type_spec :
  defers_one 2 M a (lambda_run define_scope refuse (define_vectors a p q) defer_type_lambda) enc_any_type walk_type variants_type.
Proof. intros X q0 ans wt Fq. guard_start. enter_lambda. refer. guard_loop. answer_done. Qed.
Lemma define_defer_types_spec : forall D1,
  defers_all 2 M a (lambda_run define_scope refuse (named [("defer_type", D1)] (define_vectors a p q)) defer_types_lambda)
    enc_any_type walk_type variants_type.
Proof.
  intros D1 t Xs q0 ans wt Fq. guard_start. enter_lambda. refer. guard_loop. each_start walk_type variants_type Xs.
  - intros i v q1 s Nv Fv Rq (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite nth_error_map in Nv.
    destruct (nth_error Xs i) as [X|] eqn:NX; [|discriminate Nv]. injection Nv as <-.
    cbn [app]. pose proof (Waiting_extends _ _ _ _ _ _ Wn) as Xn. refer. guard_loop.
    eapply (each_time_next _ 2 M a [] K n); [exact NX | kept_tac | lia | below_tac | eassumption].
  - intros s (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite length_map, firstn_all in Wn. cbn [app]. guard_loop. answer_done.
Qed.
Lemma define_defer_term_spec : forall D1 D2,
  defers_one 2 M a (lambda_run define_scope refuse (named [("defer_types", D2); ("defer_type", D1)] (define_vectors a p q)) defer_term_lambda)
    enc_any_term walk_term variants_term.
Proof. intros D1 D2 X q0 ans wt Fq. guard_start. enter_lambda. refer. guard_loop. answer_done. Qed.
Lemma define_defer_terms_spec : forall D1 D2 D3,
  defers_all 2 M a
    (lambda_run define_scope refuse (named [("defer_term", D3); ("defer_types", D2); ("defer_type", D1)] (define_vectors a p q)) defer_terms_lambda)
    enc_any_term walk_term variants_term.
Proof.
  intros D1 D2 D3 t Xs q0 ans wt Fq. guard_start. enter_lambda. refer. guard_loop. each_start walk_term variants_term Xs.
  - intros i v q1 s Nv Fv Rq (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite nth_error_map in Nv.
    destruct (nth_error Xs i) as [X|] eqn:NX; [|discriminate Nv]. injection Nv as <-.
    cbn [app]. pose proof (Waiting_extends _ _ _ _ _ _ Wn) as Xn. refer. guard_loop.
    eapply (each_time_next _ 2 M a [] K n); [exact NX | kept_tac | lia | below_tac | eassumption].
  - intros s (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite length_map, firstn_all in Wn. cbn [app]. guard_loop. answer_done.
Qed.

(* The two that take one variant apart, given what the four do. *)
Definition define_defers_known (D1 D2 D3 D4 : list rv -> exec rv) : Prop :=
  defers_one 2 M a D1 enc_any_type walk_type variants_type /\ defers_all 2 M a D2 enc_any_type walk_type variants_type /\
  defers_one 2 M a D3 enc_any_term walk_term variants_term /\ defers_all 2 M a D4 enc_any_term walk_term variants_term.
Definition define_deferring (D1 D2 D3 D4 : list rv -> exec rv) : list (string * (list rv -> exec rv)) :=
  [("defer_terms", D4); ("defer_term", D3); ("defer_types", D2); ("defer_type", D1)].
Lemma define_visit_type_spec : forall D1 D2 D3 D4, define_defers_known D1 D2 D3 D4 ->
  visits 2 M a (lambda_run define_scope refuse (named (define_deferring D1 D2 D3 D4) (define_vectors a p q)) visit_type_lambda)
    enc_any_type walk_type variants_type.
Proof.
  intros D1 D2 D3 D4 (H1 & H2 & H3 & H4) X q0 ans wt Fq. guard_start. enter_lambda. refer.
  destruct X; unfold enc_any_type in Fq; cbn [enc_any_type_node] in Fq; guard_loop; answer_done.
Qed.
Lemma define_visit_term_spec : forall D1 D2 D3 D4 V1, define_defers_known D1 D2 D3 D4 ->
  visits 2 M a
    (lambda_run define_scope refuse (named (("visit_type", V1) :: define_deferring D1 D2 D3 D4) (define_vectors a p q)) visit_term_lambda)
    enc_any_term walk_term variants_term.
Proof.
  intros D1 D2 D3 D4 V1 (H1 & H2 & H3 & H4) X q0 ans wt Fq. guard_start. enter_lambda. refer.
  destruct X; unfold enc_any_term in Fq; cbn [enc_any_term_node] in Fq; guard_loop; answer_done.
Qed.

(* The loop: each turn takes one variant, so the weight is one less after it;
   it ends with no where a visit says no, and with yes once nothing waits. *)
Lemma define_whole_spec : forall D1 D2 D3 D4 V1 V2,
  visits 2 M a V1 enc_any_type walk_type variants_type -> visits 2 M a V2 enc_any_term walk_term variants_term ->
  empties 2 M a
    (lambda_run define_scope refuse
       (named (("visit_term", V2) :: ("visit_type", V1) :: define_deferring D1 D2 D3 D4) (define_vectors a p q)) define_whole_lambda).
Proof.
  intros D1 D2 D3 D4 V1 V2 H1 H2 ans wt. guard_start. enter_lambda.
  apply wp_chain_later. intros Kc HKc. apply wp_then_later. intros Kr HKr.
  eapply (wp_repeat (fun k s => exists K' n', s = State K' n' /\ kept 2 a K K' /\ n <= n' /\ below n' K' /\ Waiting 2 M a ans k K')).
  { exists K, n. split; [reflexivity | split; [apply kept_same | split; [lia | split; [exact B | exact Wt]]]]. }
  intros k s (K' & n' & -> & Kp & Ln & Bn & (W & I & Ea & Ek)). do 2 step. apply wp_then_later. intros Kb HKb.
  assert (Go : forall K2 n2 wt2, kept 2 a K' K2 -> n' <= n2 -> below n2 K2 -> Waiting 2 M a (answer W) wt2 K2 -> S wt2 = weight W ->
               Kb (State K2 n2) CContinue).
  { intros K2 n2 wt2 Kp2 Ln2 Bn2 Wn2 Sw. apply HKb. cbv beta iota. apply wp_ret. cbv beta. exists wt2. split; [lia|].
    exists K2, n2. split; [reflexivity | split; [kept_tac | split; [lia | split; [exact Bn2 | rewrite <- Ea; exact Wn2]]]]. }
  assert (No : forall K2 n2 ans2 wt2, kept 2 a K' K2 -> n' <= n2 -> below n2 K2 -> Waiting 2 M a ans2 wt2 K2 -> answer W = false ->
               Kb (State K2 n2) (CReturn (RVal (VBool false)))).
  { intros K2 n2 ans2 wt2 Kp2 Ln2 Bn2 Wn2 Af. apply HKb. cbv beta iota. apply HKr. cbv beta iota. apply HKc. cbv beta iota. apply wp_ret.
    apply (HQ K2 n2 _ ans2 wt2); [kept_tac | lia | exact Bn2 | exact Wn2 | ].
    split; [rewrite <- Ea, Af; reflexivity | intros G; rewrite <- Ea, Af in G; discriminate G]. }
  assert (Out : forall K2 n2 x, kept 2 a K' K2 -> n' <= n2 -> only_allocation x -> E (State K2 n2) x).
  { intros K2 n2 x Kp2 Ln2 Ox. apply HE; [kept_tac | lia | exact Ox]. }
  eapply (wp_turn 2 M a ltac:(lia) Low refuse _ _ _ 0 V1);
    [lia | apply visits_types; exact H1 | exact I | exact Bn | lia | intros E0 | exact Go | exact No | exact Out].
  eapply (wp_turn 2 M a ltac:(lia) Low refuse _ _ _ 1 V2);
    [lia | apply visits_terms; exact H2 | exact I | exact Bn | lia | intros E1 | exact Go | exact No | exact Out].
  destruct (nothing_waits W) as [At Wz].
  { intros j Lj. destruct j as [|[|j]]; [assumption | assumption | exact (proj2 (proj2 I) (S (S j)) ltac:(lia))]. }
  clear Go No. go. apply (HQ K' n' _ ans k); [exact Kp | lia | exact Bn | exists W; split; [exact I | split; assumption] | ].
  split; [rewrite <- Ea, At; reflexivity | intros G; split; [exact G | lia]].
Qed.
End DefineWalks.

(* The names of the block once its vectors and lambdas are declared. *)
Definition declared_define_names (refuse : platform) (a : nat) (p q : place) : environment :=
  let env := define_vectors a p q in
  let env := ("defer_type", BFun (lambda_run define_scope refuse env defer_type_lambda)) :: env in
  let env := ("defer_types", BFun (lambda_run define_scope refuse env defer_types_lambda)) :: env in
  let env := ("defer_term", BFun (lambda_run define_scope refuse env defer_term_lambda)) :: env in
  let env := ("defer_terms", BFun (lambda_run define_scope refuse env defer_terms_lambda)) :: env in
  let env := ("visit_type", BFun (lambda_run define_scope refuse env visit_type_lambda)) :: env in
  let env := ("visit_term", BFun (lambda_run define_scope refuse env visit_term_lambda)) :: env in
  ("whole", BFun (lambda_run define_scope refuse env define_whole_lambda)) :: env.
Definition define_guard_names (D1 D2 D3 D4 V1 V2 W : list rv -> exec rv) (a : nat) (p q : place) : environment :=
  named (("whole", W) :: ("visit_term", V2) :: ("visit_type", V1) :: define_deferring D1 D2 D3 D4) (define_vectors a p q).
(* They are the vectors, six functions, and a `whole` that answers what the
   walks of the specification say of everything that waits. *)
Theorem declared_define_guard : forall refuse a p q, exists D1 D2 D3 D4 V1 V2 W,
  declared_define_names refuse a p q = define_guard_names D1 D2 D3 D4 V1 V2 W a p q /\
  forall M, below a M ->
    defers_one 2 M a D1 enc_any_type walk_type variants_type /\ defers_all 2 M a D2 enc_any_type walk_type variants_type /\
    defers_one 2 M a D3 enc_any_term walk_term variants_term /\ empties 2 M a W.
Proof.
  intros refuse a p q.
  pose (base := define_vectors a p q).
  pose (D1 := lambda_run define_scope refuse base defer_type_lambda).
  pose (D2 := lambda_run define_scope refuse (named [("defer_type", D1)] base) defer_types_lambda).
  pose (D3 := lambda_run define_scope refuse (named [("defer_types", D2); ("defer_type", D1)] base) defer_term_lambda).
  pose (D4 := lambda_run define_scope refuse (named [("defer_term", D3); ("defer_types", D2); ("defer_type", D1)] base) defer_terms_lambda).
  pose (ds := define_deferring D1 D2 D3 D4).
  pose (V1 := lambda_run define_scope refuse (named ds base) visit_type_lambda).
  pose (V2 := lambda_run define_scope refuse (named (("visit_type", V1) :: ds) base) visit_term_lambda).
  pose (W := lambda_run define_scope refuse (named (("visit_term", V2) :: ("visit_type", V1) :: ds) base) define_whole_lambda).
  exists D1, D2, D3, D4, V1, V2, W. split; [reflexivity|]. intros M Low.
  assert (HD : define_defers_known M a D1 D2 D3 D4).
  { split; [exact (define_defer_type_spec refuse p q M a Low)|]. split; [exact (define_defer_types_spec refuse p q M a Low D1)|].
    split; [exact (define_defer_term_spec refuse p q M a Low D1 D2) | exact (define_defer_terms_spec refuse p q M a Low D1 D2 D3)]. }
  destruct HD as (H1 & H2 & H3 & H4). split; [exact H1 | split; [exact H2 | split; [exact H3|]]].
  exact (define_whole_spec refuse p q M a Low D1 D2 D3 D4 V1 V2
           (define_visit_type_spec refuse p q M a Low D1 D2 D3 D4 (conj H1 (conj H2 (conj H3 H4))))
           (define_visit_term_spec refuse p q M a Low D1 D2 D3 D4 V1 (conj H1 (conj H2 (conj H3 H4))))).
Qed.

(* ------------------------------------------------------------------------ *)
(* The block of the guard.                                                  *)

(* A CoreError as the result of the call. *)
Definition core_refusal (e : value) : rv := RVal (VExp RUnit (RClass C_CoreError) false e).
Definition no_type : value := error_of 7 "definition holds a valueless type".
Definition no_body : value := error_of 6 "definition body holds a valueless term or type".

Local Ltac members H := unfold enc_any_definition in H; cbn [any_id any_name any_parameters any_result any_body] in *.

(* The vectors: two cells, and the statements after their declarations in an
   environment that names them. *)
Definition define_vectors_then (rest : stmt) : stmt :=
  SSeq (SDecl (TyName "std::vector" [TyPtr (TyConst (TyName "Type" []))]) "types" INone)
    (SSeq (SDecl (TyName "std::vector" [TyPtr (TyConst (TyName "Term" []))]) "terms" INone) rest).
Lemma define_guard_block_is : define_guard_block = define_vectors_then (after 2 define_guard_block).
Proof. reflexivity. Qed.
Definition in_two_vectors (body : place -> place -> exec control) : exec control :=
  with_cell (VVec RPtr []) (fun p0 => with_cell (VVec RPtr []) (fun p1 => body p0 p1)).
Lemma define_vectors_declared : forall refuse env rest k,
  run_define_stmt refuse env (define_vectors_then rest) k =
  in_two_vectors (fun p0 p1 => run_define_stmt refuse (("terms", BObj (RVec RPtr) p1) :: ("types", BObj (RVec RPtr) p0) :: env) rest k).
Proof. reflexivity. Qed.
Definition two (a : nat) (c0 c1 : cell) : heap := [(S a, c1); (a, c0)].
Definition popping_two {A} (a : nat) (Q : state -> A -> Prop) : state -> A -> Prop := popping (S a) (popping a Q).
Lemma wp_in_two_vectors : forall body (Q : state -> control -> Prop) E M n,
  wp (body (at_cell n) (at_cell (S n))) (popping_two n Q) (popping_two n E)
    (State (two n (Cell 0 (VVec RPtr [])) (Cell 0 (VVec RPtr [])) ++ M) (S (S n))) ->
  wp (in_two_vectors body) Q E (State M n).
Proof. intros body Q E M n H. unfold in_two_vectors. do 2 apply wp_cell. exact H. Qed.
(* The vectors end with the block: whatever they held, the store below them
   is the caller's. *)
Lemma kept_two : forall M a c0 c1 K', below a M -> kept 2 a (two a c0 c1 ++ M) K' -> exists d0 d1, K' = two a d0 d1 ++ M.
Proof.
  intros M a c0 c1 K' B H. eapply kept_over in H; [|first [lia | exact B]..]. destruct H as (cs & -> & Ec).
  destruct cs as [|[x1 d1] [|[x0 d0] [|]]]; try discriminate Ec.
  cbn [map fst two] in Ec. injection Ec as -> ->. exists d0, d1. reflexivity.
Qed.
Lemma popped_two : forall A (Q : state -> A -> Prop) M a c0 c1 K' n' x, below a M ->
  kept 2 a (two a c0 c1 ++ M) K' -> Q (State M n') x -> popping_two a Q (State K' n') x.
Proof.
  intros A Q M a c0 c1 K' n' x B H HQ. destruct (kept_two M a c0 c1 K' B H) as (d0 & d1 & ->).
  unfold popping_two, two. cbn [app popping memory next]. repeat (split; [reflexivity|]). exact HQ.
Qed.

(* The seven lambdas: the statements after their declarations in an
   environment that names each as the evaluator runs it. *)
Lemma define_lambda_declared : forall refuse env t x e cs ty y body rest k,
  e = ELambda cs [Param ty y] (Some (TyName "bool" [])) body -> In y ["item"; "items"; "current"] ->
  run_define_stmt refuse env (SSeq (SDecl t x (IEq e)) rest) k = run_define_stmt refuse ((x, BFun (lambda_run define_scope refuse env e)) :: env) rest k.
Proof. intros refuse env t x e cs ty y body rest k -> [<-|[<-|[<-|[]]]]; reflexivity. Qed.
Lemma define_thunk_declared : forall refuse env t x e cs body rest k, e = ELambda cs [] (Some (TyName "bool" [])) body ->
  run_define_stmt refuse env (SSeq (SDecl t x (IEq e)) rest) k = run_define_stmt refuse ((x, BFun (lambda_run define_scope refuse env e)) :: env) rest k.
Proof. intros refuse env t x e cs body rest k ->. reflexivity. Qed.
Local Ltac declared x e i :=
  change (after i define_guard_block) with (SSeq (SDecl (TyConst TyAuto) x (IEq e)) (after (S i) define_guard_block));
  first [ erewrite define_lambda_declared; [ | reflexivity | repeat first [left; reflexivity | right] ]
        | erewrite define_thunk_declared; [ | reflexivity ] ].
Lemma define_guard_is_declared : forall refuse a p q k,
  run_define_stmt refuse (define_vectors a p q) (after 2 define_guard_block) k =
  run_define_stmt refuse (declared_define_names refuse a p q) (after 9 define_guard_block) k.
Proof.
  intros refuse a p q k.
  declared "defer_type" defer_type_lambda 2. declared "defer_types" defer_types_lambda 3. declared "defer_term" defer_term_lambda 4.
  declared "defer_terms" defer_terms_lambda 5. declared "visit_type" visit_type_lambda 6. declared "visit_term" visit_term_lambda 7.
  declared "whole" define_whole_lambda 8. reflexivity.
Qed.

(* The error the guard answers a gap with, and what its block answers: it goes
   on, or it returns that error. *)
Definition gap_error (d : any_definition) : value :=
  if forallb walk_type (any_parameters d) && walk_type (any_result d) then no_body else no_type.
Definition define_guard_answer (d : any_definition) : control := if walk_definition d then CNext else CReturn (core_refusal (gap_error d)).

(* The statements after the declarations, where nothing waits: the types of
   the Definition are left waiting and `whole` asked, then its body. *)
Lemma define_guard_tail_runs : forall refuse p q d M a D1 D2 D3 D4 V1 V2 W K n
    (Q : state -> control -> Prop) (E : state -> exception_kind -> Prop),
  below a M -> defers_one 2 M a D1 enc_any_type walk_type variants_type -> defers_all 2 M a D2 enc_any_type walk_type variants_type ->
  defers_one 2 M a D3 enc_any_term walk_term variants_term -> empties 2 M a W ->
  fetch M q = Some (enc_any_definition d) -> Waiting 2 M a true 0 K -> below n K -> a + 2 <= n ->
  (forall K' n', kept 2 a K K' -> n <= n' -> Q (State K' n') (define_guard_answer d)) ->
  (forall K' n' x, kept 2 a K K' -> n <= n' -> only_allocation x -> E (State K' n') x) ->
  wp (run_define_stmt refuse (define_guard_names D1 D2 D3 D4 V1 V2 W a p q) (after 9 define_guard_block) (fun _ => ret CNext)) Q E (State K n).
Proof.
  intros refuse p q [id name Ps R b] M a D1 D2 D3 D4 V1 V2 W K n Q E Low H1 H2 H3 HW Fq Wt B La HQ HE.
  pose proof (Waiting_extends _ _ _ _ _ _ Wt) as Xt. members Fq.
  unfold define_guard_answer, gap_error, walk_definition in HQ. cbn [any_parameters any_result any_body] in HQ. revert HQ.
  destruct (forallb walk_type Ps) eqn:WPs; destruct (walk_type R) eqn:WR; destruct (walk_term b) eqn:Wb; cbn [andb]; intros HQ.
  all: run_statements.
  all: guard_loop.
  all: try raise_done.
  all: apply HQ; [kept_tac | lia].
Qed.

(* The block of the guard on the caller's store. *)
Theorem define_guard_runs : forall refuse p q d M n (Q : state -> control -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> fetch M q = Some (enc_any_definition d) ->
  (forall n', n <= n' -> Q (State M n') (define_guard_answer d)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (run_define_stmt refuse (define_names p q) define_guard_block (fun _ => ret CNext)) Q E (State M n).
Proof.
  intros refuse p q d M n Q E B Fq HQ HE. rewrite define_guard_block_is, define_vectors_declared. apply wp_in_two_vectors.
  lazymatch goal with |- wp _ ?Q' ?E' ?s =>
    change (wp (run_define_stmt refuse (define_vectors n p q) (after 2 define_guard_block) (fun _ => ret CNext)) Q' E' s) end.
  rewrite define_guard_is_declared.
  destruct (declared_define_guard refuse n p q) as (D1 & D2 & D3 & D4 & V1 & V2 & W & -> & HW).
  destruct (HW M B) as (H1 & H2 & H3 & H4).
  set (empty := Cell 0 (VVec RPtr [])).
  eapply (define_guard_tail_runs refuse p q d M n); [exact B | exact H1 | exact H2 | exact H3 | exact H4 | exact Fq | | | lia | | ].
  - apply Waiting_nothing; [lia | cbn [two app]; extends_tac | ].
    intros j Lj. destruct j as [|[|j]]; [| |lia]; cbn [two app Nat.add]; lookup_tac.
  - cbn [two app]. below_tac.
  - intros K' n' Kp Ln. exact (popped_two _ Q M n empty empty K' n' _ B Kp (HQ n' ltac:(lia))).
  - intros K' n' x Kp Ln Ox. exact (popped_two _ E M n empty empty K' n' x B Kp (HE n' x ltac:(lia) Ox)).
Qed.

(* ------------------------------------------------------------------------ *)
(* The test of the identifier.                                              *)

Local Ltac outcome := eexists; split; [reflexivity|]; split; [lia | first [assumption | reflexivity | eexists; reflexivity]].

(* The identifier is held already, or it is new. *)
Lemma duplicate_tested : forall refuse p q ds r d M n,
  below n M -> fetch M p = Some (enc_context ds r) -> fetch M q = Some (enc_any_definition d) -> fits_index (any_id d) ->
  wp (run_define_stmt refuse (define_names p q) duplicate_test (fun _ => ret CNext))
    (fun t c => exists m, t = State M m /\ n <= m /\
       match definition_of ds (any_id d) with None => c = CNext | Some _ => exists text, c = CReturn (core_refusal (error_of 0 text)) end)
    (fun t x => exists m, t = State M m /\ n <= m /\ only_allocation x) (State M n).
Proof.
  intros refuse p q ds r [id name Ps R t] M n B Fp Fq Fi. members Fq.
  run_statements. crun. all: destruct (definition_of ds id) as [old|] eqn:Old.
  all: try match goal with Y : points _ (option_map _ _) _ |- _ => cbn [option_map] in Y end. all: crun.
  all: outcome.
Qed.
(* The test is one computation, whatever follows it. *)
Lemma duplicate_test_apart : forall refuse env, exists m, forall k, run_define_stmt refuse env duplicate_test k = then_ m (k env).
Proof. intros refuse env. eexists. intros k. unfold duplicate_test. rewrite exec_if. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* The body around the two.                                                 *)

(* The body once the parameter lies at q, and what of it follows the guard. *)
Definition define_result (inner : exec control) : exec rv := (c <- inner ; returned define_kind c).
Definition define_statements (refuse : platform) (p q : place) : exec rv :=
  define_result (run_define_stmt refuse (define_names p q) (SBlock define_block) (fun _ => ret CNext)).
Definition define_rest (refuse : platform) (p q : place) : exec rv :=
  define_result (run_define_stmt refuse (define_names p q) defining (fun _ => ret CNext)).
Lemma define_body_binds : forall refuse p arg, kernel_body refuse (kernel refuse) define_point [RLoc p; arg] =
  (v <- into refuse kernel_layout (RClass C_Definition) arg ; with_cell v (fun q => define_statements refuse p q)).
Proof.
  intros refuse p arg. unfold kernel_body. rewrite define_tree_is. unfold run_function, define_statements, define_result.
  generalize (exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse)). intros X.
  lazy -[chain ret returned kernel_layout with_cell into]. reflexivity.
Qed.

(* A first part of the body and the rest of it. *)
Lemma define_next : forall first rest s t o, ends first s (Returned t CNext) ->
  ends (define_result rest) t o -> ends (define_result (then_ first rest)) s o.
Proof.
  intros first rest s t o [d1 R1] [d2 R2]. exists (d1 + d2). intros d Ld. rewrite <- (R2 d ltac:(lia)).
  cbv beta delta [define_result chain then_]. rewrite (R1 d ltac:(lia)). reflexivity.
Qed.
Lemma define_returns : forall first rest s t r, ends first s (Returned t (CReturn r)) -> ends (define_result (then_ first rest)) s (Returned t r).
Proof.
  intros first rest s t r [d1 R1]. exists d1. intros d Ld. cbv beta delta [define_result chain then_]. rewrite (R1 d Ld). reflexivity.
Qed.
Lemma define_raises : forall first rest s t x, ends first s (Raised t x) -> ends (define_result (then_ first rest)) s (Raised t x).
Proof.
  intros first rest s t x [d1 R1]. exists d1. intros d Ld. cbv beta delta [define_result chain then_]. rewrite (R1 d Ld). reflexivity.
Qed.
Lemma ends_alike : forall A (m m' : exec A) s o, (forall d, m d s = m' d s) -> ends m' s o -> ends m s o.
Proof. intros A m m' s o H [n R]. exists n. intros d Ld. rewrite (H d). exact (R d Ld). Qed.

Theorem define_enters : forall refuse p q ds r d M n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> fetch M p = Some (enc_context ds r) -> fetch M q = Some (enc_any_definition d) -> fits_index (any_id d) ->
  (forall m x, n <= m -> only_allocation x -> E (State M m) x) ->
  (forall m text, n <= m -> definition_of ds (any_id d) <> None -> Q (State M m) (core_refusal (error_of 0 text))) ->
  (forall m, n <= m -> definition_of ds (any_id d) = None -> walk_definition d = false -> Q (State M m) (core_refusal (gap_error d))) ->
  (forall m, n <= m -> definition_of ds (any_id d) = None -> walk_definition d = true -> wp (define_rest refuse p q) Q E (State M m)) ->
  wp (define_statements refuse p q) Q E (State M n).
Proof.
  intros refuse p q ds r d M n Q E B Fp Fq Fi HE Held Gap HN.
  destruct (duplicate_test_apart refuse (define_names p q)) as [m Em].
  assert (Parts : forall e s, define_statements refuse p q e s = define_result
    (then_ m (then_ (run_define_stmt refuse (define_names p q) define_guard_block (fun _ => ret CNext))
                (run_define_stmt refuse (define_names p q) defining (fun _ => ret CNext)))) e s).
  { intros e s. unfold define_statements, define_result. rewrite blocked, (proj2 define_block_is), sequence_first, Em, block_first.
    unfold chain at 1. rewrite then_nothing. reflexivity. }
  (* The test of the identifier. *)
  destruct (duplicate_tested refuse p q ds r d M n B Fp Fq Fi) as [o [R H]]. rewrite (Em (fun _ => ret CNext)) in R. apply ends_then_nothing in R.
  destruct o as [t c|t x| |]; try contradiction; destruct H as (k & -> & Lk & H).
  2: { exists (Raised (State M k) x). split; [|exact (HE k x Lk H)]. exact (ends_alike _ _ _ _ _ (fun e => Parts e _) (define_raises _ _ _ _ _ R)). }
  destruct (definition_of ds (any_id d)) as [old|] eqn:Old.
  { destruct H as [text ->]. exists (Returned (State M k) (core_refusal (error_of 0 text))). split; [|exact (Held k text Lk ltac:(discriminate))].
    exact (ends_alike _ _ _ _ _ (fun e => Parts e _) (define_returns _ _ _ _ _ R)). }
  subst c.
  (* The block of the guard. *)
  destruct (define_guard_runs refuse p q d M k (fun t c => exists w, t = State M w /\ k <= w /\ c = define_guard_answer d)
    (fun t x => exists w, t = State M w /\ k <= w /\ only_allocation x) (below_later _ _ _ B Lk) Fq) as [o [G H]].
  { intros w Lw. exists w. split; [reflexivity | split; [exact Lw | reflexivity]]. }
  { intros w x Lw Ox. exists w. split; [reflexivity | split; [exact Lw | exact Ox]]. }
  destruct o as [t c|t x| |]; try contradiction; destruct H as (w & -> & Lw & H).
  2: { exists (Raised (State M w) x). split; [|exact (HE w x ltac:(lia) H)].
       exact (ends_alike _ _ _ _ _ (fun e => Parts e _) (define_next _ _ _ _ _ R (define_raises _ _ _ _ _ G))). }
  subst c. unfold define_guard_answer in G. destruct (walk_definition d) eqn:W.
  - destruct (HN w ltac:(lia) eq_refl eq_refl) as [o [End Ho]]. exists o. split; [|exact Ho].
    exact (ends_alike _ _ _ _ _ (fun e => Parts e _) (define_next _ _ _ _ _ R (define_next _ _ _ _ _ G End))).
  - exists (Returned (State M w) (core_refusal (gap_error d))). split; [|exact (Gap w ltac:(lia) eq_refl eq_refl)].
    exact (ends_alike _ _ _ _ _ (fun e => Parts e _) (define_next _ _ _ _ _ R (define_returns _ _ _ _ _ G))).
Qed.

(* A whole Definition has no gap: `define` refuses an identifier that is held,
   or fails to get storage, or checks the Definition. *)
Theorem define_enters_whole : forall refuse p q ds r id name Ps R t M n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> fetch M p = Some (enc_context ds r) -> fetch M q = Some (definition_object id name Ps R t) ->
  fits_index id -> every fits_type Ps -> fits_type R -> fits_term t ->
  (forall m x, n <= m -> only_allocation x -> E (State M m) x) ->
  (forall m text, n <= m -> definition_of ds id <> None -> Q (State M m) (core_refusal (error_of 0 text))) ->
  (forall m, n <= m -> definition_of ds id = None -> wp (define_rest refuse p q) Q E (State M m)) ->
  wp (define_statements refuse p q) Q E (State M n).
Proof.
  intros refuse p q ds r id name Ps R t M n Q E B Fp Fq Fi FP FR Ft HE Held HN.
  destruct (fits_walk_definition id name Ps R t FP FR Ft) as [W O]. rewrite <- O, <- (walked_definition _ W) in Fq.
  apply (define_enters refuse p q ds r (any_of_definition id name Ps R t) M n Q E B Fp Fq Fi HE Held).
  - intros m Lm Old Gap. rewrite W in Gap. discriminate Gap.
  - intros m Lm Old _. exact (HN m Lm Old).
Qed.
