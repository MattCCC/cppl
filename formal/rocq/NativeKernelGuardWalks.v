(* The guard of `check` (RFC 0069), run from its source.

   The guard is a block in the body of `check`: five vectors of pointers, one
   for each kind of tree; seven lambdas that leave waiting what they are given
   (`defer_*`), five that take one variant apart (`visit_*`), and `whole`,
   whose loop takes one variant from the vectors at each turn. Each lambda is
   taken here from the tree of that body and run as the evaluator runs it
   (`lambda_run`), with the lambdas declared before it as functions of which
   only the specification is known. The specifications are those of
   NativeKernelGuardVectors over the trees with or without gaps of
   NativeKernelOpenObjects: a `defer_*` adds the walk of its tree to the
   answer of what waits and its variants to the weight; a `visit_*` that
   answers yes has replaced a variant by what it holds, one variant fewer, and
   answers no only where the walk of the specification does; `whole` answers
   what the walks say of everything that waits, and leaves nothing waiting
   when that is yes. Any of them may fail to get storage for a vector. The
   loop is followed with the weight as its measure: nothing here assumes that
   it ends. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands
  NativeCxxSemantics NativeCxxEquations NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelDepth NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelBoxes NativeKernelOpenObjects NativeKernelGuardVectors KernelEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The tree of `check`. *)
Definition no_function : func := Func "" "" false "" false false false [] [] [] (TyName "void" []) [] None.
Definition check_tree : func := Eval vm_compute in match kernel_function entry_point with Some f => f | None => no_function end.
Theorem check_tree_is : kernel_function entry_point = Some check_tree.
Proof. vm_compute. reflexivity. Qed.
(* Its statements: the depth test, the block of the guard, and those that
   check. The block: the five vectors, the thirteen lambdas, and the two
   refusals. *)
Definition check_block : stmt := Eval vm_compute in
  match fn_body check_tree with Some (STry (SBlock b) _) => b | _ => SSkip end.
Fixpoint after (n : nat) (s : stmt) : stmt := match n, s with O, _ => s | S n, SSeq _ b => after n b | _, _ => SSkip end.
Definition first_of (s : stmt) : stmt := match s with SSeq a _ => a | _ => s end.
Definition guard_block : stmt := Eval vm_compute in match first_of (after 1 check_block) with SBlock b => b | _ => SSkip end.
Definition declares (s : stmt) : expr := match s with SSeq (SDecl _ _ (IEq e)) _ => e | _ => ENull end.
Definition check_scope : scope := Eval vm_compute in scope_of check_tree.
Definition defer_type_lambda : expr := Eval vm_compute in declares (after 5 guard_block).
Definition defer_types_lambda : expr := Eval vm_compute in declares (after 6 guard_block).
Definition defer_term_lambda : expr := Eval vm_compute in declares (after 7 guard_block).
Definition defer_terms_lambda : expr := Eval vm_compute in declares (after 8 guard_block).
Definition defer_certificate_lambda : expr := Eval vm_compute in declares (after 9 guard_block).
Definition defer_proposition_lambda : expr := Eval vm_compute in declares (after 10 guard_block).
Definition defer_proof_lambda : expr := Eval vm_compute in declares (after 11 guard_block).
Definition visit_type_lambda : expr := Eval vm_compute in declares (after 12 guard_block).
Definition visit_term_lambda : expr := Eval vm_compute in declares (after 13 guard_block).
Definition visit_certificate_lambda : expr := Eval vm_compute in declares (after 14 guard_block).
Definition visit_proposition_lambda : expr := Eval vm_compute in declares (after 15 guard_block).
Definition visit_proof_lambda : expr := Eval vm_compute in declares (after 16 guard_block).
Definition whole_lambda : expr := Eval vm_compute in declares (after 17 guard_block).

(* A lambda of a function of the scope sc, as the evaluator runs it. *)
Definition lambda_run (sc : scope) (refuse : platform) (env : environment) (e : expr) (args : list rv) : exec rv :=
  match e with
  | ELambda _ ps r body =>
      match result_of kernel_names sc r with
      | Some kind => closure kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse) sc kind ps body env args
      | None => undefined end
  | _ => undefined end.

(* The parameters of `check`, its five vectors in the cells from a on, and the
   lambdas declared so far, the last one first. *)
Definition arguments (c p e l : place) : environment :=
  [("limits", BRef (RClass C_CoreLimits) l); ("proof", BRef (RClass C_ProofTerm) e); ("proposition", BRef (RClass C_Proposition) p);
   ("context", BRef (RClass C_Context) c)].
Definition vectors (a : nat) (c p e l : place) : environment :=
  [("proofs", BObj (RVec RPtr) (at_cell (S (S (S (S a)))))); ("propositions", BObj (RVec RPtr) (at_cell (S (S (S a)))));
   ("certificates", BObj (RVec RPtr) (at_cell (S (S a)))); ("terms", BObj (RVec RPtr) (at_cell (S a))); ("types", BObj (RVec RPtr) (at_cell a))]
  ++ arguments c p e l.
Definition named (fs : list (string * (list rv -> exec rv))) (env : environment) : environment :=
  map (fun f => (fst f, BFun (snd f))) fs ++ env.

(* The body of a lambda, computed from its tree. *)
Ltac enter_lambda :=
  lazymatch goal with
  | |- wp (lambda_run ?sc ?refuse ?env ?e [?x]) ?Q ?E ?s =>
      let b := constr:(fun y => lambda_run sc refuse env e [y]) in
      let r := eval residual in b in let r := eval cbv beta in (r x) in change (wp r Q E s)
  | |- wp (lambda_run ?sc ?refuse ?env ?e []) ?Q ?E ?s =>
      let r := eval residual in (lambda_run sc refuse env e []) in change (wp r Q E s)
  end.
(* A function of the guard on the store of its caller, and on its argument. *)
Ltac guard_start :=
  apply does_framed; [lia | assumption | ];
  let K := fresh "K" in let n := fresh "n" in let Q := fresh "Q" in let E := fresh "E" in
  intros K n Q E Wt B La HQ HE;
  pose proof (Waiting_extends _ _ _ _ _ _ Wt) as Xt.
Ltac refer := eapply wp_refer; [cbn [memory]; fetch_tac | reflexivity |].
(* The answer of a function of the guard, its relation to what waits left to show. *)
Ltac answer_here :=
  lazymatch goal with HQ : forall K' n' r ans' wt', kept _ _ _ K' -> _ -> _ -> _ -> _ -> ?Q _ r |- ?Q (State ?K ?n) ?r =>
    lazymatch goal with W : Waiting _ _ _ ?ans ?wt K |- _ => apply (HQ K n r ans wt); [kept_tac | lia | below_tac | exact W | ] end end.

(* A loop over the objects Xs of a vector that leaves each of them waiting:
   what waits after i of them. *)
Definition each_time {A} (count : nat) (M : heap) (a : nat) (T K : heap) (n : nat) (walk : A -> bool) (size : A -> nat) (Xs : list A)
    (ans : bool) (wt : nat) (i : nat) (s : state) : Prop :=
  exists K' n', s = State (T ++ K') n' /\ kept count a K K' /\ n <= n' /\ below n' K' /\
    Waiting count M a (ans && forallb walk (firstn i Xs)) (wt + list_sum (map size (firstn i Xs))) K'.
Lemma forallb_firstn_next : forall A (f : A -> bool) xs i x, nth_error xs i = Some x -> forallb f (firstn (S i) xs) = forallb f (firstn i xs) && f x.
Proof. intros A f xs i x H. rewrite (firstn_next _ xs i x H), forallb_app. cbn [forallb]. rewrite andb_true_r. reflexivity. Qed.
Lemma sum_firstn_next : forall A (f : A -> nat) xs i x, nth_error xs i = Some x ->
  list_sum (map f (firstn (S i) xs)) = list_sum (map f (firstn i xs)) + f x.
Proof. intros A f xs i x H. rewrite (firstn_next _ xs i x H), map_app, list_sum_app. cbn [map list_sum fold_right]. lia. Qed.
Lemma forallb_false_at : forall A (f : A -> bool) xs i x, nth_error xs i = Some x -> f x = false -> forallb f xs = false.
Proof.
  intros A f xs. induction xs as [|y xs IH]; intros [|i] x H G; try discriminate H; cbn [nth_error forallb] in *.
  - injection H as ->. rewrite G. reflexivity.
  - rewrite (IH i x H G). apply andb_false_r.
Qed.
Lemma each_time_first : forall A count M a T K n (walk : A -> bool) size Xs ans wt,
  below n K -> Waiting count M a ans wt K -> each_time count M a T K n walk size Xs ans wt 0 (State (T ++ K) n).
Proof.
  intros A count M a T K n walk size Xs ans wt B W. exists K, n. split; [reflexivity | split; [apply kept_same | split; [lia | split; [exact B|]]]].
  cbn [firstn forallb map list_sum fold_right]. rewrite andb_true_r, Nat.add_0_r. exact W.
Qed.
Lemma each_time_next : forall A count M a T K n (walk : A -> bool) size Xs ans wt i X K' n',
  nth_error Xs i = Some X -> kept count a K K' -> n <= n' -> below n' K' ->
  Waiting count M a (ans && forallb walk (firstn i Xs) && walk X) (wt + list_sum (map size (firstn i Xs)) + size X) K' ->
  each_time count M a T K n walk size Xs ans wt (S i) (State (T ++ K') n').
Proof.
  intros A count M a T K n walk size Xs ans wt i X K' n' NX Kp Ln Bn Wn. exists K', n'.
  split; [reflexivity | split; [exact Kp | split; [exact Ln | split; [exact Bn|]]]].
  rewrite (forallb_firstn_next _ walk Xs i X NX), (sum_firstn_next _ size Xs i X NX), andb_assoc, Nat.add_assoc. exact Wn.
Qed.
(* The loop itself, at a store whose upper cells are those of the function. *)
Ltac each_start walk size Xs :=
  framed;
  lazymatch goal with
  | W : Waiting ?count ?M ?a ?ans ?wt ?K |- wp (chain (elements (RLoc ?q)) _) _ _ (State (?T ++ ?K) ?n) =>
      eapply (wp_each_element (each_time count M a T K n walk size Xs ans wt) M q);
      [fetch_tac | cbn [memory app]; extends_tac | apply each_time_first; [below_tac | assumption] | | ]
  end.

(* The end of one turn of such a loop: the object X is left waiting too. *)
Ltac each_next NX :=
  lazymatch goal with
  | |- each_time ?count ?M ?a ?T ?K ?n ?walk ?size ?Xs ?ans ?wt (S ?i) _ =>
      eapply (each_time_next _ count M a T K n walk size Xs ans wt i); [exact NX | kept_tac | lia | below_tac | ]
  end.

Section Walks.
Variables (refuse : platform) (c p e l : place) (M : heap) (a : nat).
Hypothesis Low : below a M.

(* The seven that leave waiting what they are given. *)
Lemma defer_type_spec :
  defers_one 5 M a (lambda_run check_scope refuse (vectors a c p e l) defer_type_lambda) enc_any_type walk_type variants_type.
Proof. intros X q ans wt Fq. guard_start. enter_lambda. refer. guard_loop. answer_done. Qed.
Lemma defer_types_spec : forall D1,
  defers_all 5 M a (lambda_run check_scope refuse (named [("defer_type", D1)] (vectors a c p e l)) defer_types_lambda)
    enc_any_type walk_type variants_type.
Proof.
  intros D1 t Xs q ans wt Fq. guard_start. enter_lambda. refer. guard_loop. each_start walk_type variants_type Xs.
  - intros i v q0 s Nv Fv Rq (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite nth_error_map in Nv.
    destruct (nth_error Xs i) as [X|] eqn:NX; [|discriminate Nv]. injection Nv as <-.
    cbn [app]. pose proof (Waiting_extends _ _ _ _ _ _ Wn) as Xn. refer. guard_loop.
    eapply (each_time_next _ 5 M a [] K n); [exact NX | kept_tac | lia | below_tac | eassumption].
  - intros s (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite length_map, firstn_all in Wn. cbn [app]. guard_loop. answer_done.
Qed.
Lemma defer_term_spec : forall D1 D2,
  defers_one 5 M a (lambda_run check_scope refuse (named [("defer_types", D2); ("defer_type", D1)] (vectors a c p e l)) defer_term_lambda)
    enc_any_term walk_term variants_term.
Proof. intros D1 D2 X q ans wt Fq. guard_start. enter_lambda. refer. guard_loop. answer_done. Qed.
Lemma defer_terms_spec : forall D1 D2 D3,
  defers_all 5 M a
    (lambda_run check_scope refuse (named [("defer_term", D3); ("defer_types", D2); ("defer_type", D1)] (vectors a c p e l)) defer_terms_lambda)
    enc_any_term walk_term variants_term.
Proof.
  intros D1 D2 D3 t Xs q ans wt Fq. guard_start. enter_lambda. refer. guard_loop. each_start walk_term variants_term Xs.
  - intros i v q0 s Nv Fv Rq (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite nth_error_map in Nv.
    destruct (nth_error Xs i) as [X|] eqn:NX; [|discriminate Nv]. injection Nv as <-.
    cbn [app]. pose proof (Waiting_extends _ _ _ _ _ _ Wn) as Xn. refer. guard_loop.
    eapply (each_time_next _ 5 M a [] K n); [exact NX | kept_tac | lia | below_tac | eassumption].
  - intros s (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite length_map, firstn_all in Wn. cbn [app]. guard_loop. answer_done.
Qed.
Lemma defer_certificate_spec : forall D1 D2 D3 D4,
  defers_box 5 M a
    (lambda_run check_scope refuse (named [("defer_terms", D4); ("defer_term", D3); ("defer_types", D2); ("defer_type", D1)] (vectors a c p e l))
       defer_certificate_lambda)
    enc_any_certificate walk_certificate variants_certificate.
Proof. intros D1 D2 D3 D4 o q ans wt Fq. guard_start. enter_lambda. destruct o as [X|]; refer; guard_loop; answer_done. Qed.
Lemma defer_proposition_spec : forall D1 D2 D3 D4 D5,
  defers_box 5 M a
    (lambda_run check_scope refuse
       (named [("defer_certificate", D5); ("defer_terms", D4); ("defer_term", D3); ("defer_types", D2); ("defer_type", D1)] (vectors a c p e l))
       defer_proposition_lambda)
    enc_any_prop walk_prop variants_prop.
Proof. intros D1 D2 D3 D4 D5 o q ans wt Fq. guard_start. enter_lambda. destruct o as [X|]; refer; guard_loop; answer_done. Qed.
Lemma defer_proof_spec : forall D1 D2 D3 D4 D5 D6,
  defers_box 5 M a
    (lambda_run check_scope refuse
       (named [("defer_proposition", D6); ("defer_certificate", D5); ("defer_terms", D4); ("defer_term", D3); ("defer_types", D2); ("defer_type", D1)]
          (vectors a c p e l))
       defer_proof_lambda)
    enc_any_evid walk_evid variants_evid.
Proof. intros D1 D2 D3 D4 D5 D6 o q ans wt Fq. guard_start. enter_lambda. destruct o as [X|]; refer; guard_loop; answer_done. Qed.

(* The five that take one variant apart, given what the seven do. *)
Definition defers_known (D1 D2 D3 D4 D5 D6 D7 : list rv -> exec rv) : Prop :=
  defers_one 5 M a D1 enc_any_type walk_type variants_type /\ defers_all 5 M a D2 enc_any_type walk_type variants_type /\
  defers_one 5 M a D3 enc_any_term walk_term variants_term /\ defers_all 5 M a D4 enc_any_term walk_term variants_term /\
  defers_box 5 M a D5 enc_any_certificate walk_certificate variants_certificate /\ defers_box 5 M a D6 enc_any_prop walk_prop variants_prop /\
  defers_box 5 M a D7 enc_any_evid walk_evid variants_evid.
Definition deferring (D1 D2 D3 D4 D5 D6 D7 : list rv -> exec rv) : list (string * (list rv -> exec rv)) :=
  [("defer_proof", D7); ("defer_proposition", D6); ("defer_certificate", D5); ("defer_terms", D4); ("defer_term", D3); ("defer_types", D2);
   ("defer_type", D1)].
Lemma visit_type_spec : forall D1 D2 D3 D4 D5 D6 D7, defers_known D1 D2 D3 D4 D5 D6 D7 ->
  visits 5 M a (lambda_run check_scope refuse (named (deferring D1 D2 D3 D4 D5 D6 D7) (vectors a c p e l)) visit_type_lambda)
    enc_any_type walk_type variants_type.
Proof.
  intros D1 D2 D3 D4 D5 D6 D7 (H1 & H2 & H3 & H4 & H5 & H6 & H7) X q ans wt Fq. guard_start. enter_lambda. refer.
  destruct X; unfold enc_any_type in Fq; cbn [enc_any_type_node] in Fq; guard_loop; answer_done.
Qed.
Lemma visit_term_spec : forall D1 D2 D3 D4 D5 D6 D7 V1, defers_known D1 D2 D3 D4 D5 D6 D7 ->
  visits 5 M a
    (lambda_run check_scope refuse (named (("visit_type", V1) :: deferring D1 D2 D3 D4 D5 D6 D7) (vectors a c p e l)) visit_term_lambda)
    enc_any_term walk_term variants_term.
Proof.
  intros D1 D2 D3 D4 D5 D6 D7 V1 (H1 & H2 & H3 & H4 & H5 & H6 & H7) X q ans wt Fq. guard_start. enter_lambda. refer.
  destruct X; unfold enc_any_term in Fq; cbn [enc_any_term_node] in Fq; guard_loop; answer_done.
Qed.
Lemma visit_certificate_spec : forall D1 D2 D3 D4 D5 D6 D7 V1 V2, defers_known D1 D2 D3 D4 D5 D6 D7 ->
  visits 5 M a
    (lambda_run check_scope refuse (named (("visit_term", V2) :: ("visit_type", V1) :: deferring D1 D2 D3 D4 D5 D6 D7) (vectors a c p e l))
       visit_certificate_lambda)
    enc_any_certificate walk_certificate variants_certificate.
Proof.
  intros D1 D2 D3 D4 D5 D6 D7 V1 V2 (H1 & H2 & H3 & H4 & H5 & H6 & H7) X q ans wt Fq. guard_start. enter_lambda. refer.
  destruct X; unfold enc_any_certificate in Fq; cbn [enc_any_certificate_node] in Fq; guard_loop; answer_done.
Qed.
Lemma visit_proposition_spec : forall D1 D2 D3 D4 D5 D6 D7 V1 V2 V3, defers_known D1 D2 D3 D4 D5 D6 D7 ->
  visits 5 M a
    (lambda_run check_scope refuse
       (named (("visit_certificate", V3) :: ("visit_term", V2) :: ("visit_type", V1) :: deferring D1 D2 D3 D4 D5 D6 D7) (vectors a c p e l))
       visit_proposition_lambda)
    enc_any_prop walk_prop variants_prop.
Proof.
  intros D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 (H1 & H2 & H3 & H4 & H5 & H6 & H7) X q ans wt Fq. guard_start. enter_lambda. refer.
  destruct X; unfold enc_any_prop in Fq; cbn [enc_any_prop_node] in Fq; guard_loop; answer_done.
Qed.
(* A proof term. The facts of a linear step are left waiting one after the
   other, and the first Box among them that holds no object ends the visit. *)
Lemma visit_proof_spec : forall D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4, defers_known D1 D2 D3 D4 D5 D6 D7 ->
  visits 5 M a
    (lambda_run check_scope refuse
       (named (("visit_proposition", V4) :: ("visit_certificate", V3) :: ("visit_term", V2) :: ("visit_type", V1) :: deferring D1 D2 D3 D4 D5 D6 D7)
          (vectors a c p e l))
       visit_proof_lambda)
    enc_any_evid walk_evid variants_evid.
Proof.
  intros D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 (H1 & H2 & H3 & H4 & H5 & H6 & H7) X q ans wt Fq. guard_start. enter_lambda. refer.
  destruct X; unfold enc_any_evid in Fq; cbn [enc_any_evid_node] in Fq; guard_loop; try answer_done.
  each_start (fun f : any_prop * option any_evid => walk_prop (fst f) && match snd f with Some held => walk_evid held | None => false end)
    (fun f : any_prop * option any_evid => variants_prop (fst f) + match snd f with Some held => variants_evid held | None => 0 end) fs.
  - intros i v q1 s Nv Fv Rq (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite nth_error_map in Nv.
    destruct (nth_error fs i) as [[P0 o]|] eqn:NX; [|discriminate Nv]. injection Nv as <-. cbn [fst snd] in Fv.
    cbn [app]. pose proof (Waiting_extends _ _ _ _ _ _ Wn) as Xn. refer. guard_loop.
    + each_next NX. cbv beta. cbn [fst snd]. rewrite andb_assoc, Nat.add_assoc. eassumption.
    + answer_here. right. split; [reflexivity|]. cbn [walk_evid].
      rewrite (forallb_false_at _ _ fs i (P0, None) NX); [reflexivity|]. cbn [fst snd]. apply andb_false_r.
  - intros s (K' & n' & -> & Kp & Ln & Bn & Wn). rewrite length_map, firstn_all in Wn. cbn [app]. guard_loop. answer_done.
Qed.

(* The loop: each turn takes one variant, so the weight is one less after it;
   it ends with no where a visit says no, and with yes once nothing waits. *)
Definition visiting (V1 V2 V3 V4 V5 : list rv -> exec rv) : list (string * (list rv -> exec rv)) :=
  [("visit_proof", V5); ("visit_proposition", V4); ("visit_certificate", V3); ("visit_term", V2); ("visit_type", V1)].
Lemma whole_spec : forall D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 V5,
  visits 5 M a V1 enc_any_type walk_type variants_type -> visits 5 M a V2 enc_any_term walk_term variants_term ->
  visits 5 M a V3 enc_any_certificate walk_certificate variants_certificate -> visits 5 M a V4 enc_any_prop walk_prop variants_prop ->
  visits 5 M a V5 enc_any_evid walk_evid variants_evid ->
  empties 5 M a
    (lambda_run check_scope refuse (named (visiting V1 V2 V3 V4 V5 ++ deferring D1 D2 D3 D4 D5 D6 D7) (vectors a c p e l)) whole_lambda).
Proof.
  intros D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 V5 H1 H2 H3 H4 H5 ans wt. guard_start. enter_lambda.
  apply wp_chain_later. intros Kc HKc. apply wp_then_later. intros Kr HKr.
  eapply (wp_repeat (fun k s => exists K' n', s = State K' n' /\ kept 5 a K K' /\ n <= n' /\ below n' K' /\ Waiting 5 M a ans k K')).
  { exists K, n. split; [reflexivity | split; [apply kept_same | split; [lia | split; [exact B | exact Wt]]]]. }
  intros k s (K' & n' & -> & Kp & Ln & Bn & (W & I & Ea & Ek)). do 2 step. apply wp_then_later. intros Kb HKb.
  assert (Go : forall K2 n2 wt2, kept 5 a K' K2 -> n' <= n2 -> below n2 K2 -> Waiting 5 M a (answer W) wt2 K2 -> S wt2 = weight W ->
               Kb (State K2 n2) CContinue).
  { intros K2 n2 wt2 Kp2 Ln2 Bn2 Wn2 Sw. apply HKb. cbv beta iota. apply wp_ret. cbv beta. exists wt2. split; [lia|].
    exists K2, n2. split; [reflexivity | split; [kept_tac | split; [lia | split; [exact Bn2 | rewrite <- Ea; exact Wn2]]]]. }
  assert (No : forall K2 n2 ans2 wt2, kept 5 a K' K2 -> n' <= n2 -> below n2 K2 -> Waiting 5 M a ans2 wt2 K2 -> answer W = false ->
               Kb (State K2 n2) (CReturn (RVal (VBool false)))).
  { intros K2 n2 ans2 wt2 Kp2 Ln2 Bn2 Wn2 Af. apply HKb. cbv beta iota. apply HKr. cbv beta iota. apply HKc. cbv beta iota. apply wp_ret.
    apply (HQ K2 n2 _ ans2 wt2); [kept_tac | lia | exact Bn2 | exact Wn2 | ].
    split; [rewrite <- Ea, Af; reflexivity | intros G; rewrite <- Ea, Af in G; discriminate G]. }
  assert (Out : forall K2 n2 x, kept 5 a K' K2 -> n' <= n2 -> only_allocation x -> E (State K2 n2) x).
  { intros K2 n2 x Kp2 Ln2 Ox. apply HE; [kept_tac | lia | exact Ox]. }
  eapply (wp_turn 5 M a ltac:(lia) Low refuse _ _ _ 0 V1);
    [lia | apply visits_types; exact H1 | exact I | exact Bn | lia | intros E0 | exact Go | exact No | exact Out].
  eapply (wp_turn 5 M a ltac:(lia) Low refuse _ _ _ 1 V2);
    [lia | apply visits_terms; exact H2 | exact I | exact Bn | lia | intros E1 | exact Go | exact No | exact Out].
  eapply (wp_turn 5 M a ltac:(lia) Low refuse _ _ _ 2 V3);
    [lia | apply visits_certificates; exact H3 | exact I | exact Bn | lia | intros E2 | exact Go | exact No | exact Out].
  eapply (wp_turn 5 M a ltac:(lia) Low refuse _ _ _ 3 V4);
    [lia | apply visits_props; exact H4 | exact I | exact Bn | lia | intros E3 | exact Go | exact No | exact Out].
  eapply (wp_turn 5 M a ltac:(lia) Low refuse _ _ _ 4 V5);
    [lia | apply visits_evids; exact H5 | exact I | exact Bn | lia | intros E4 | exact Go | exact No | exact Out].
  destruct (nothing_waits W) as [At Wz].
  { intros j Lj. destruct j as [|[|[|[|[|j]]]]]; [assumption | assumption | assumption | assumption | assumption | lia]. }
  clear Go No. go. apply (HQ K' n' _ ans k); [exact Kp | lia | exact Bn | exists W; split; [exact I | split; assumption] | ].
  split; [rewrite <- Ea, At; reflexivity | intros G; split; [exact G | lia]].
Qed.
End Walks.

(* The names of the block once its vectors and lambdas are declared. *)
Definition declared_names (refuse : platform) (a : nat) (c p e l : place) : environment :=
  let env := vectors a c p e l in
  let env := ("defer_type", BFun (lambda_run check_scope refuse env defer_type_lambda)) :: env in
  let env := ("defer_types", BFun (lambda_run check_scope refuse env defer_types_lambda)) :: env in
  let env := ("defer_term", BFun (lambda_run check_scope refuse env defer_term_lambda)) :: env in
  let env := ("defer_terms", BFun (lambda_run check_scope refuse env defer_terms_lambda)) :: env in
  let env := ("defer_certificate", BFun (lambda_run check_scope refuse env defer_certificate_lambda)) :: env in
  let env := ("defer_proposition", BFun (lambda_run check_scope refuse env defer_proposition_lambda)) :: env in
  let env := ("defer_proof", BFun (lambda_run check_scope refuse env defer_proof_lambda)) :: env in
  let env := ("visit_type", BFun (lambda_run check_scope refuse env visit_type_lambda)) :: env in
  let env := ("visit_term", BFun (lambda_run check_scope refuse env visit_term_lambda)) :: env in
  let env := ("visit_certificate", BFun (lambda_run check_scope refuse env visit_certificate_lambda)) :: env in
  let env := ("visit_proposition", BFun (lambda_run check_scope refuse env visit_proposition_lambda)) :: env in
  let env := ("visit_proof", BFun (lambda_run check_scope refuse env visit_proof_lambda)) :: env in
  ("whole", BFun (lambda_run check_scope refuse env whole_lambda)) :: env.
Definition guard_names (D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 V5 W : list rv -> exec rv) (a : nat) (c p e l : place) : environment :=
  named (("whole", W) :: visiting V1 V2 V3 V4 V5 ++ deferring D1 D2 D3 D4 D5 D6 D7) (vectors a c p e l).
(* They are the vectors, twelve functions, and a `whole` that answers what
   the walks of the specification say of everything that waits. *)
Theorem declared_guard : forall refuse a c p e l, exists D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 V5 W,
  declared_names refuse a c p e l = guard_names D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 V5 W a c p e l /\
  forall M, below a M -> empties 5 M a W.
Proof.
  intros refuse a c p e l.
  pose (base := vectors a c p e l).
  pose (D1 := lambda_run check_scope refuse base defer_type_lambda).
  pose (D2 := lambda_run check_scope refuse (named [("defer_type", D1)] base) defer_types_lambda).
  pose (D3 := lambda_run check_scope refuse (named [("defer_types", D2); ("defer_type", D1)] base) defer_term_lambda).
  pose (D4 := lambda_run check_scope refuse (named [("defer_term", D3); ("defer_types", D2); ("defer_type", D1)] base) defer_terms_lambda).
  pose (D5 := lambda_run check_scope refuse (named [("defer_terms", D4); ("defer_term", D3); ("defer_types", D2); ("defer_type", D1)] base)
                defer_certificate_lambda).
  pose (D6 := lambda_run check_scope refuse
                (named [("defer_certificate", D5); ("defer_terms", D4); ("defer_term", D3); ("defer_types", D2); ("defer_type", D1)] base)
                defer_proposition_lambda).
  pose (D7 := lambda_run check_scope refuse
                (named [("defer_proposition", D6); ("defer_certificate", D5); ("defer_terms", D4); ("defer_term", D3); ("defer_types", D2);
                        ("defer_type", D1)] base)
                defer_proof_lambda).
  pose (ds := deferring D1 D2 D3 D4 D5 D6 D7).
  pose (V1 := lambda_run check_scope refuse (named ds base) visit_type_lambda).
  pose (V2 := lambda_run check_scope refuse (named (("visit_type", V1) :: ds) base) visit_term_lambda).
  pose (V3 := lambda_run check_scope refuse (named (("visit_term", V2) :: ("visit_type", V1) :: ds) base) visit_certificate_lambda).
  pose (V4 := lambda_run check_scope refuse (named (("visit_certificate", V3) :: ("visit_term", V2) :: ("visit_type", V1) :: ds) base)
                visit_proposition_lambda).
  pose (V5 := lambda_run check_scope refuse
                (named (("visit_proposition", V4) :: ("visit_certificate", V3) :: ("visit_term", V2) :: ("visit_type", V1) :: ds) base)
                visit_proof_lambda).
  pose (W := lambda_run check_scope refuse (named (visiting V1 V2 V3 V4 V5 ++ ds) base) whole_lambda).
  exists D1, D2, D3, D4, D5, D6, D7, V1, V2, V3, V4, V5, W. split; [reflexivity|]. intros M Low.
  assert (HD : defers_known M a D1 D2 D3 D4 D5 D6 D7).
  { split; [exact (defer_type_spec refuse c p e l M a Low)|]. split; [exact (defer_types_spec refuse c p e l M a Low D1)|].
    split; [exact (defer_term_spec refuse c p e l M a Low D1 D2)|]. split; [exact (defer_terms_spec refuse c p e l M a Low D1 D2 D3)|].
    split; [exact (defer_certificate_spec refuse c p e l M a Low D1 D2 D3 D4)|].
    split; [exact (defer_proposition_spec refuse c p e l M a Low D1 D2 D3 D4 D5) | exact (defer_proof_spec refuse c p e l M a Low D1 D2 D3 D4 D5 D6)]. }
  exact (whole_spec refuse c p e l M a Low D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 V5
           (visit_type_spec refuse c p e l M a Low D1 D2 D3 D4 D5 D6 D7 HD)
           (visit_term_spec refuse c p e l M a Low D1 D2 D3 D4 D5 D6 D7 V1 HD)
           (visit_certificate_spec refuse c p e l M a Low D1 D2 D3 D4 D5 D6 D7 V1 V2 HD)
           (visit_proposition_spec refuse c p e l M a Low D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 HD)
           (visit_proof_spec refuse c p e l M a Low D1 D2 D3 D4 D5 D6 D7 V1 V2 V3 V4 HD)).
Qed.
