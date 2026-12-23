(* The five walks of the guarded `check` (RFC 0069), run from their source.

   `whole_type`, `whole_term`, `whole_proposition`, `whole_certificate` and
   `whole_proof` are recursive generic lambdas in the body of `check`. Each is
   taken here from the tree of that body (`type_lambda` to `proof_lambda`) and
   run as the evaluator runs it (`walk`), with the lambdas declared before it
   as functions of which only the specification is known. The theorems: given
   the object of a tree, with or without gaps (NativeKernelOpenObjects), a walk
   returns what `walk_*` says of the tree, leaves the store as it was, asks
   for no storage and throws nothing. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands
  NativeCxxSemantics NativeCxxEquations NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelDepth NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelOpenObjects NativeKernelGuardText NativeKernelGuardRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* The statements of `check`: the depth test, the five walks, the two
   refusals, and the statements of the pinned text after them. *)
Definition check_block : stmt := Eval vm_compute in
  match fn_body guarded_check_function with Some (STry (SBlock b) _) => b | _ => SSkip end.
Fixpoint after (n : nat) (s : stmt) : stmt := match n, s with O, _ => s | S n, SSeq _ b => after n b | _, _ => SSkip end.
Definition declares (s : stmt) : expr := match s with SSeq (SDecl _ _ (IEq e)) _ => e | _ => ENull end.
Definition type_lambda : expr := Eval vm_compute in declares (after 1 check_block).
Definition term_lambda : expr := Eval vm_compute in declares (after 2 check_block).
Definition proposition_lambda : expr := Eval vm_compute in declares (after 3 check_block).
Definition certificate_lambda : expr := Eval vm_compute in declares (after 4 check_block).
Definition proof_lambda : expr := Eval vm_compute in declares (after 5 check_block).
Definition check_scope : scope := Eval vm_compute in scope_of guarded_check_function.

(* A recursive generic lambda in a function of the scope sc: its body on a self,
   and the function that is its own self. *)
Definition walk_in (sc : scope) (refuse : platform) (env : environment) (e : expr) (self : list rv -> exec rv) (args : list rv) : exec rv :=
  match e with
  | ELambda _ (_ :: qs) r body =>
      match result_of kernel_names sc r with
      | Some kind => closure kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse) sc kind qs body (("self", BFun self) :: env)%list args
      | None => undefined end
  | _ => undefined end.
Definition walk_once := walk_in check_scope.
Definition walk (refuse : platform) (env : environment) (e : expr) : list rv -> exec rv := recursive (walk_once refuse env e).

(* A function that answers alike however deep its calls go. *)
Definition alike_at_depths (F : list rv -> exec rv) : Prop :=
  forall (near far : nat) args, (near <= far)%nat -> follows (fun _ => True) near far (F args) (F args).
Definition steady_names (env : environment) : Prop := Forall (fun x => match snd x with BFun F => alike_at_depths F | _ => True end) env.
Lemma steady_same : forall env near far, steady_names env -> near <= far -> same_names (fun _ => True) near far env env.
Proof.
  intros env near far S L. induction S as [|[x b] env B S IH]; [constructor|]. constructor; [|exact IH].
  split; [reflexivity|]. cbn [snd] in *. destruct b; try reflexivity. intros args. apply B, L.
Qed.
Lemma walk_uniform : forall sc refuse env e, clean_expr e = true -> steady_names env -> uniform (walk_in sc refuse env e).
Proof.
  intros sc refuse env e C S near far L self self' H args. unfold walk_in.
  destruct e as [| | | | | | | | | | | | | | | | | | | |cs [|x qs] r b| |]; try apply follows_undefined.
  destruct (result_of _ _ _) as [k|]; [|apply follows_undefined].
  apply (follows_closure refuse (fun _ => True) (fun _ _ _ _ _ => Logic.I) (fun _ _ => Logic.I) near far).
  - apply (proj1 (proj2 (syntax_follows refuse (fun _ => True) (fun _ _ _ _ _ => Logic.I) (fun _ _ => Logic.I) near far L kernel_names kernel_global kernel_layout kernel_tables
      (kernel refuse) (kernel refuse) (fun i bs => kernel_follows refuse (fun _ => True) (fun _ _ _ _ _ => Logic.I) (fun _ _ => Logic.I) near far i bs L)))).
  - exact C.
  - apply same_cons; [exact H | exact (steady_same env near far S L)].
Qed.
Lemma walk_alike : forall refuse env e, clean_expr e = true -> steady_names env -> alike_at_depths (walk refuse env e).
Proof.
  intros refuse env e C S near far args L. apply (follows_recursive (fun _ => True) near far L). exact (walk_uniform check_scope refuse env e C S near far L).
Qed.
(* A walk ends as its body does on the walk. Its self dropped, it takes one argument. *)
Definition runs (refuse : platform) (env : environment) (e : expr) (F : list rv -> exec rv) : Prop :=
  forall a M n P X, pure (walk_once refuse env e F [a]) M n P X -> pure (F [a]) M n P X.
Lemma walk_runs : forall refuse env e, clean_expr e = true -> steady_names env -> runs refuse env e (walk refuse env e).
Proof. intros refuse env e C S a M n P X H. apply wp_recursive; [exact (walk_uniform check_scope refuse env e C S) | exact H]. Qed.

(* The parameters of `check`. *)
Definition arguments (c p e l : place) : environment :=
  [("limits", BRef (RClass C_CoreLimits) l); ("proof", BRef (RClass C_ProofTerm) e); ("proposition", BRef (RClass C_Proposition) p);
   ("context", BRef (RClass C_Context) c)]%list.

(* What a walk does: it answers `answer a` of the object of a. *)
Definition walks_one {A} (F : list rv -> exec rv) (object : A -> value) (answer : A -> bool) (a : A) : Prop :=
  forall q M0 M n, fetch M0 q = Some (object a) -> extends M0 M -> below n M -> pure (F [RLoc q]) M n (yields (VBool (answer a))) nothing.
Definition walks {A} (F : list rv -> exec rv) (object : A -> value) (answer : A -> bool) : Prop := forall a, walks_one F object answer a.
Lemma walks_box : forall A (F : list rv -> exec rv) (object : A -> value) answer, walks F object answer -> forall o, in_box (walks_one F object answer) o.
Proof. intros A F object answer H [a|]; [exact (H a) | exact Logic.I]. Qed.

(* The body of a walk, computed from its tree. *)
Ltac enter_walk R :=
  apply R;
  lazymatch goal with |- pure (walk_once ?refuse ?env ?e ?self [?a]) ?M ?n ?P ?X =>
    let b := constr:(fun x => walk_once refuse env e self [x]) in
    let r := eval residual in b in let r := eval cbv beta in (r a) in change (pure r M n P X) end;
  repeat bind; unfold pure.
(* A call of a walk of which the specification is known. *)
Ltac walk_call H :=
  eapply wp_pure; [eapply H; [known_tac | cbn [memory]; extends_tac | below_tac]
    | let n := fresh "n" in let r := fresh "r" in let L := fresh "L" in let Y := fresh "Y" in
      intros n r L Y; unfold yields in Y; subst r; cbv beta iota
    | let N := fresh in intros ? ? ? N; destruct N].

(* `for (const T& x : xs) if (!walk(x)) return false;` *)
Lemma every_answer : forall A (answer : A -> bool) ts i a, nth_error ts i = Some a -> answer a = false -> forallb answer ts = false.
Proof.
  intros A answer ts i a. revert i. induction ts as [|b ts IH]; intros [|i] H F; try discriminate; cbn [nth_error forallb] in *.
  - injection H as ->. rewrite F. reflexivity.
  - rewrite (IH i H F). apply andb_false_r.
Qed.
Lemma first_answers : forall A (answer : A -> bool) ts i a,
  nth_error ts i = Some a -> forallb answer (firstn i ts) = true -> answer a = true -> forallb answer (firstn (S i) ts) = true.
Proof.
  intros A answer ts i a. revert i. induction ts as [|b ts IH]; intros [|i] H F G; try discriminate; cbn [nth_error] in *.
  - injection H as ->. cbn [firstn forallb]. rewrite G. reflexivity.
  - rewrite firstn_cons in *. cbn [forallb] in *. apply andb_prop in F as [F1 F2]. rewrite F1. exact (IH i H F2 G).
Qed.
Lemma wp_refer : forall A refuse layout t p v (k : place -> exec A) (Q : state -> A -> Prop) E s,
  fetch (memory s) p = Some v -> has_type t v = true -> wp (k p) Q E s -> wp (bind_reference refuse layout t (RLoc p) k) Q E s.
Proof.
  intros A refuse layout t p v k Q E s F T H. unfold bind_reference. destruct t; try exact H; apply wp_chain; (eapply wp_peek; [exact F|]); rewrite T; exact H.
Qed.
Lemma wp_each_walked : forall A (object : A -> value) (answer : A -> bool) refuse layout u t ts p M0 M n body (Q : state -> control -> Prop) E,
  fetch M0 p = Some (VVec t (map object ts)) -> extends M0 M -> (forall a, has_type u (object a) = true) ->
  (forall a q m (K : state -> control -> Prop), In a ts -> fetch M0 q = Some (object a) -> n <= m ->
     (forall m', m <= m' -> answer a = true -> K (State M m') CNext) ->
     (forall m', m <= m' -> answer a = false -> K (State M m') (CReturn (RVal (VBool false)))) -> wp (body q) K E (State M m)) ->
  (forall m, n <= m -> forallb answer ts = true -> Q (State M m) CNext) ->
  (forall m, n <= m -> forallb answer ts = false -> Q (State M m) (CReturn (RVal (VBool false)))) ->
  wp (ps <- elements (RLoc p) ; for_each ps (fun q => bind_reference refuse layout u (RLoc q) body)) Q E (State M n).
Proof.
  intros A object answer refuse layout u t ts p M0 M n body Q E F X T Hbody Hend Hstop.
  apply (wp_each_element (fun i s => exists m, s = State M m /\ n <= m /\ forallb answer (firstn i ts) = true) M0 p t (map object ts)); [exact F | exact X | | | ].
  - exists n. repeat split; lia.
  - intros i v q s Hi Fq _ (m & -> & Hm & G). rewrite nth_error_map in Hi. destruct (nth_error ts i) as [a|] eqn:Ea; [|discriminate]. injection Hi as <-.
    eapply wp_refer; [cbn [memory]; exact (fetch_extends M0 M q _ Fq X) | apply T |].
    apply (Hbody a q m); [exact (nth_error_In _ _ Ea) | exact Fq | exact Hm | | ]; intros m' Hm' Aa.
    + exists m'. split; [reflexivity | split; [lia | exact (first_answers _ _ _ _ _ Ea G Aa)]].
    + apply Hstop; [lia | exact (every_answer _ _ _ _ _ Ea Aa)].
  - intros s (m & -> & Hm & G). rewrite length_map, firstn_all in G. exact (Hend m Hm G).
Qed.

(* A Box is whole when `get_if` finds an object in it that the walk passes. *)
Lemma box_get_if_spec : forall refuse o p M0 M n,
  fetch M0 p = Some (enc_box o) -> extends M0 M -> below n M ->
  pure (kernel refuse (ltac:(function_number "kernel/include/cppl/kernel/box.hpp" "Box::get_if" 0)) [RLoc p]) M n
    (fun r => exists a, r = RVal (VPtr a) /\ match o, a with Some v, Some q => fetch M0 q = Some v | None, None => True | _, _ => False end) nothing.
Proof.
  intros refuse o p M0 M n F X B. unfold enc_box in F. destruct o as [v|]; enter; go; leave.
  - eexists (Some _). split; [reflexivity | assumption].
  - exists None. split; [reflexivity | exact Logic.I].
Qed.
Definition boxed_lambda : expr := Eval vm_compute in match proposition_lambda with ELambda _ _ _ b => declares b | _ => ENull end.
Ltac boxed_code refuse F p :=
  let t := constr:(match boxed_lambda with ELambda _ qs r body => match result_of kernel_names check_scope r with
    | Some kind => closure kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse) check_scope kind qs body [("self", BFun F)]%list [RLoc p]
    | None => undefined end | _ => undefined end) in
  let t := eval residual in t in exact t.
Lemma boxed_run : forall A refuse (F : list rv -> exec rv) (object : A -> value) (answer : A -> bool) o p M0 M n (Q : state -> rv -> Prop) E,
  fetch M0 p = Some (match o with Some a => box (object a) | None => empty_box end) -> extends M0 M -> below n M ->
  in_box (walks_one F object answer) o ->
  (forall n', n <= n' -> Q (State M n') (RVal (VBool match o with Some a => answer a | None => false end))) ->
  wp (ltac:(boxed_code refuse F p)) Q E (State M n).
Proof.
  intros A refuse F object answer o p M0 M n Q E Fp X B H K.
  assert (Fo : fetch M0 p = Some (enc_box (option_map object o))) by (destruct o; exact Fp).
  go. eapply wp_pure; [eapply box_get_if_spec; [exact Fo | exact X | exact B] | | intros ? ? ? []].
  intros n1 r L1 (a & -> & G). destruct o as [b|], a as [q|]; cbn [option_map in_box] in *; try contradiction; go.
  - walk_call H. go. apply K. lia.
  - apply K. lia.
Qed.

(* One fact of linear arithmetic: a proposition and a Box of evidence. *)
Definition enc_any_fact (f : any_prop * option any_evid) : value :=
  VObj C_ArithmeticFact [(F_proposition, enc_any_prop (fst f));
    (F_evidence, match snd f with Some held => box (VObj C_ProofTerm [(F_node, enc_any_evid_node held)]) | None => empty_box end)].
Definition walk_fact (f : any_prop * option any_evid) : bool :=
  walk_prop (fst f) && match snd f with Some held => walk_evid held | None => false end.

(* Decisions already taken, in the answer of a tree. *)
Ltac answers := unfold walk_fact in *; repeat match goal with D : ?b = true |- context [?b] => rewrite D | D : ?b = false |- context [?b] => rewrite D end;
  rewrite ?andb_true_r, ?andb_false_r; reflexivity.
(* One step of a walk's body: a call of a walk, the test of a Box, a loop over a
   vector of objects, or a step of the machine. *)
Ltac walk_known :=
  lazymatch goal with |- wp (?F [RLoc _]) _ _ _ => match goal with H : walks F _ _ |- _ => walk_call H | H : walks_one F _ _ _ |- _ => walk_call H end end.
Ltac walk_box_as F object answer held :=
  eapply (boxed_run _ _ F object answer); [known_tac | cbn [memory]; extends_tac | below_tac | held | intros ? ?; cbv beta iota].
Ltac walk_box :=
  let class := constr:(C_Box) in
  lazymatch goal with |- wp (bind_reference _ _ (RClass class) (RLoc _) ?body) _ _ _ =>
    match goal with
    | H : in_box (fun a => walks_one ?F ?object ?answer a) _ |- _ => lazymatch body with context [F] => walk_box_as F object answer ltac:(exact H) end
    | H : walks ?F ?object ?answer |- _ => lazymatch body with context [F] => walk_box_as F object answer ltac:(apply (walks_box _ _ _ _ H)) end
    end end.
Ltac walk_vector object answer :=
  lazymatch goal with |- wp (chain (elements (RLoc ?p)) _) _ _ (State ?M ?n) =>
    let b := base_place p in
    match goal with F : fetch ?M1 b = Some _ |- _ =>
      eapply (wp_each_walked _ object answer _ _ _ _ _ p M1); [fetch_tac | extends_tac | intros ?; reflexivity | | | ] end end;
  [ let a := fresh "a" in let q := fresh "q" in let m := fresh "m" in let K := fresh "K" in let I := fresh "In" in let F := fresh "F" in let L := fresh "L" in
    let KT := fresh "KT" in let KF := fresh "KF" in
    intros a q m K I F L KT KF;
    try match goal with H : Forall _ ?ts, J : In a ?ts |- _ => let W := fresh "W" in pose proof (proj1 (Forall_forall _ _) H a J) as W; cbv beta in W end
  | let m := fresh "m" in let L := fresh "L" in let D := fresh "D" in intros m L D
  | let m := fresh "m" in let L := fresh "L" in let D := fresh "D" in intros m L D ].
Ltac walk_loop :=
  first [walk_vector enc_any_type walk_type | walk_vector enc_any_term walk_term | walk_vector enc_any_fact walk_fact].
Ltac walk_done :=
  match goal with
  | KT : forall m, _ -> _ = true -> ?K (State _ m) CNext |- ?K _ CNext => apply KT; [lia | first [assumption | answers]]
  | KF : forall m, _ -> _ = false -> ?K (State _ m) (CReturn _) |- ?K _ (CReturn _) => apply KF; [lia | first [assumption | answers]]
  end.
Ltac walk_on := repeat first [walk_known | walk_box | walk_loop | step | split_if | walk_done].
Ltac answered := leave; f_equal; f_equal; answers.

Section TypeWalk.
Variables (refuse : platform) (c p e l : place) (whole_type : list rv -> exec rv).
Hypothesis Run : runs refuse (arguments c p e l) type_lambda whole_type.
Theorem type_walk : walks whole_type enc_any_type walk_type.
Proof.
  intros T. induction T as [w s | i ts H | k ts H | F |] using raw_type_ind'; intros q M0 M n Fq X B; unfold enc_any_type in Fq; cbn [enc_any_type_node walk_type] in *.
  all: enter_walk Run; walk_on; answered.
Qed.
End TypeWalk.

Section TermWalk.
Variables (refuse : platform) (c p e l : place) (whole_type whole_term : list rv -> exec rv).
Hypothesis Types : walks whole_type enc_any_type walk_type.
Hypothesis Run : runs refuse (("whole_type", BFun whole_type) :: arguments c p e l)%list term_lambda whole_term.
Theorem term_walk : walks whole_term enc_any_term walk_term.
Proof.
  intros t. induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H |] using any_term_ind';
    intros q M0 M n Fq X B; unfold enc_any_term in Fq; cbn [enc_any_term_node walk_term] in *.
  all: enter_walk Run; walk_on; answered.
Qed.
End TermWalk.

Section PropositionWalk.
Variables (refuse : platform) (c p e l : place) (whole_type whole_term whole_proposition : list rv -> exec rv).
Hypothesis Types : walks whole_type enc_any_type walk_type.
Hypothesis Terms : walks whole_term enc_any_term walk_term.
Hypothesis Run : runs refuse (("whole_term", BFun whole_term) :: ("whole_type", BFun whole_type) :: arguments c p e l)%list proposition_lambda whole_proposition.
Theorem proposition_walk : walks whole_proposition enc_any_prop walk_prop.
Proof.
  intros P. induction P as [T a b | T B IH | A B IHA IHB | A B IHA IHB | A B IHA IHB | | T B IH |] using any_prop_ind';
    intros q M0 M n Fq X B0; unfold enc_any_prop in Fq; cbn [enc_any_prop_node walk_prop] in *.
  all: enter_walk Run; walk_on; answered.
Qed.
End PropositionWalk.

Section CertificateWalk.
Variables (refuse : platform) (c p e l : place) (whole_type whole_term whole_proposition whole_certificate : list rv -> exec rv).
Hypothesis Run : runs refuse (("whole_proposition", BFun whole_proposition) :: ("whole_term", BFun whole_term) :: ("whole_type", BFun whole_type) :: arguments c p e l)%list
  certificate_lambda whole_certificate.
Theorem certificate_walk : walks whole_certificate enc_any_certificate walk_certificate.
Proof.
  intros k. induction k as [ms | ts z a b IHa IHb | i a b IHa IHb |] using any_certificate_ind';
    intros q M0 M n Fq X B; unfold enc_any_certificate in Fq; cbn [enc_any_certificate_node walk_certificate] in *.
  all: enter_walk Run; walk_on; answered.
Qed.
End CertificateWalk.

Section ProofWalk.
Variables (refuse : platform) (c p e l : place) (whole_type whole_term whole_proposition whole_certificate whole_proof : list rv -> exec rv).
Hypothesis Types : walks whole_type enc_any_type walk_type.
Hypothesis Terms : walks whole_term enc_any_term walk_term.
Hypothesis Props : walks whole_proposition enc_any_prop walk_prop.
Hypothesis Certificates : walks whole_certificate enc_any_certificate walk_certificate.
Hypothesis Run : runs refuse (("whole_certificate", BFun whole_certificate) :: ("whole_proposition", BFun whole_proposition) :: ("whole_term", BFun whole_term)
  :: ("whole_type", BFun whole_type) :: arguments c p e l)%list proof_lambda whole_proof.
Theorem proof_walk : walks whole_proof enc_any_evid walk_evid.
Proof.
  intros x. induction x as [ | T a IHa | P a t IHa | k | P a IHa | P a b IHa IHb | T x y C a b IHa IHb
                 | T d t f P a b IHa IHb | fs k IH | a b IHa IHb | P a r IHa | a r IHa | P a b d IHa IHb IHd
                 | a IHa | T a b IHa IHb | T t P a IHa | P a b IHa IHb | k ts | k ts | ] using any_evid_ind';
    intros q M0 M n Fq X B; unfold enc_any_evid in Fq; cbn [enc_any_evid_node walk_evid] in *.
  all: enter_walk Run; walk_on; answered.
Qed.
End ProofWalk.

(* The names in the body of `check` after its five declarations: each walk is
   declared among those before it. *)
Definition check_names (whole_type whole_term whole_proposition whole_certificate whole_proof : list rv -> exec rv) (c p e l : place) : environment :=
  (("whole_proof", BFun whole_proof) :: ("whole_certificate", BFun whole_certificate) :: ("whole_proposition", BFun whole_proposition)
    :: ("whole_term", BFun whole_term) :: ("whole_type", BFun whole_type) :: arguments c p e l)%list.
Definition declared_names (refuse : platform) (c p e l : place) : environment :=
  let env := arguments c p e l in
  let env := (("whole_type", BFun (walk refuse env type_lambda)) :: env)%list in
  let env := (("whole_term", BFun (walk refuse env term_lambda)) :: env)%list in
  let env := (("whole_proposition", BFun (walk refuse env proposition_lambda)) :: env)%list in
  let env := (("whole_certificate", BFun (walk refuse env certificate_lambda)) :: env)%list in
  (("whole_proof", BFun (walk refuse env proof_lambda)) :: env)%list.
Theorem declared_walks : forall refuse c p e l, exists whole_type whole_term whole_proposition whole_certificate whole_proof,
  declared_names refuse c p e l = check_names whole_type whole_term whole_proposition whole_certificate whole_proof c p e l /\
  walks whole_proposition enc_any_prop walk_prop /\ walks whole_proof enc_any_evid walk_evid.
Proof.
  intros refuse c p e l.
  assert (S0 : steady_names (arguments c p e l)) by (repeat constructor).
  assert (R1 : runs refuse (arguments c p e l) type_lambda (walk refuse (arguments c p e l) type_lambda)) by (apply walk_runs; [reflexivity | exact S0]).
  assert (A1 : alike_at_depths (walk refuse (arguments c p e l) type_lambda)) by (apply walk_alike; [reflexivity | exact S0]).
  pose proof (type_walk refuse c p e l _ R1) as W1.
  set (T := walk refuse (arguments c p e l) type_lambda) in *.
  set (env1 := (("whole_type", BFun T) :: arguments c p e l)%list).
  assert (S1 : steady_names env1) by (constructor; [exact A1 | exact S0]).
  assert (R2 : runs refuse env1 term_lambda (walk refuse env1 term_lambda)) by (apply walk_runs; [reflexivity | exact S1]).
  assert (A2 : alike_at_depths (walk refuse env1 term_lambda)) by (apply walk_alike; [reflexivity | exact S1]).
  pose proof (term_walk refuse c p e l T _ W1 R2) as W2.
  set (t := walk refuse env1 term_lambda) in *.
  set (env2 := (("whole_term", BFun t) :: env1)%list).
  assert (S2 : steady_names env2) by (constructor; [exact A2 | exact S1]).
  assert (R3 : runs refuse env2 proposition_lambda (walk refuse env2 proposition_lambda)) by (apply walk_runs; [reflexivity | exact S2]).
  assert (A3 : alike_at_depths (walk refuse env2 proposition_lambda)) by (apply walk_alike; [reflexivity | exact S2]).
  pose proof (proposition_walk refuse c p e l T t _ W1 W2 R3) as W3.
  set (P := walk refuse env2 proposition_lambda) in *.
  set (env3 := (("whole_proposition", BFun P) :: env2)%list).
  assert (S3 : steady_names env3) by (constructor; [exact A3 | exact S2]).
  assert (R4 : runs refuse env3 certificate_lambda (walk refuse env3 certificate_lambda)) by (apply walk_runs; [reflexivity | exact S3]).
  assert (A4 : alike_at_depths (walk refuse env3 certificate_lambda)) by (apply walk_alike; [reflexivity | exact S3]).
  pose proof (certificate_walk refuse c p e l T t P _ R4) as W4.
  set (k := walk refuse env3 certificate_lambda) in *.
  set (env4 := (("whole_certificate", BFun k) :: env3)%list).
  assert (S4 : steady_names env4) by (constructor; [exact A4 | exact S3]).
  assert (R5 : runs refuse env4 proof_lambda (walk refuse env4 proof_lambda)) by (apply walk_runs; [reflexivity | exact S4]).
  pose proof (proof_walk refuse c p e l T t P k _ W1 W2 W3 W4 R5) as W5.
  exists T, t, P, k, (walk refuse env4 proof_lambda). split; [reflexivity | split; [exact W3 | exact W5]].
Qed.
