(* The operands the machine evaluates from left to right without asking the
   platform, because they do not interfere (NativeCxxOperands.operands): every
   order of evaluation gives what that one gives. Two operands may be swapped
   where one gives a value in every state or both only read, and a group that
   does not interfere has only such pairs.

   The operands the evaluator makes of names and constants are such. A name, a
   member of one, and std::move or std::forward of one only read. A literal and
   `this` give a value where they have one: an integer literal that has a type,
   and `this` where there is an object. std::move and std::forward are the
   library's only where no lambda of the block has their name: such a lambda is
   called, and may do anything (shadowed_move). *)
From Stdlib Require Import String List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeCxxPermutations.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope string_scope.

(* ------------------------------------------------------------------------ *)
(* Computations that may run in either order.                               *)

Lemma chain_returned : forall X (m : exec X) d s t x, m d s = Some (Returned t x) ->
  forall Y (f : X -> exec Y), chain m f d s = f x d t.
Proof. intros X m d s t x E Y f. unfold chain. now rewrite E. Qed.
Lemma chain_undefined : forall X (m : exec X) d s, m d s = Some Undefined ->
  forall Y (f : X -> exec Y), chain m f d s = Some Undefined.
Proof. intros X m d s E Y f. unfold chain. now rewrite E. Qed.
Lemma chain_same : forall X Y (m : exec X) (f g : X -> exec Y) d s,
  (forall t x, m d s = Some (Returned t x) -> f x d t = g x d t) -> chain m f d s = chain m g d s.
Proof.
  intros X Y m f g d s H. unfold chain.
  destruct (m d s) as [[t x|t e| |]|] eqn:E; [apply H; first [exact E|reflexivity]|..]; reflexivity.
Qed.

Ltac run_known := repeat match goal with
  | H : ?m ?d ?s = Some (Returned _ _) |- context [chain ?m _ ?d ?s] =>
      rewrite (chain_returned _ _ _ _ _ _ H); cbv beta
  | H : ?m ?d ?s = Some Undefined |- context [chain ?m _ ?d ?s] => rewrite (chain_undefined _ _ _ _ H)
  end.

(* A computation that gives x and leaves the state, in every state. *)
Definition valued {X} (m : exec X) (x : X) : Prop := forall d s, m d s = Some (Returned s x).
(* A computation that gives a value and leaves the state, or is undefined. *)
Definition reading {X} (m : exec X) : Prop :=
  forall d s, (exists x, m d s = Some (Returned s x)) \/ m d s = Some Undefined.

Lemma valued_swap : forall X Y B (m : exec X) x (n : exec Y) (k : X -> Y -> exec B) d s,
  valued m x ->
  chain m (fun a => chain n (fun b => k a b)) d s = chain n (fun b => chain m (fun a => k a b)) d s.
Proof.
  intros X Y B m x n k d s M. rewrite (chain_returned _ _ _ _ _ _ (M d s)). cbv beta.
  apply chain_same. intros t b _. cbv beta. rewrite (chain_returned _ _ _ _ _ _ (M d t)). reflexivity.
Qed.
Lemma reading_swap : forall X Y B (m : exec X) (n : exec Y) (k : X -> Y -> exec B) d s,
  reading m -> reading n ->
  chain m (fun a => chain n (fun b => k a b)) d s = chain n (fun b => chain m (fun a => k a b)) d s.
Proof.
  intros X Y B m n k d s M Nr.
  destruct (M d s) as [[x Mx]|Mu]; destruct (Nr d s) as [[y Ny]|Nu]; run_known; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Operands.                                                                *)

(* Two operands that give the same in either order. *)
Definition commute (u v : operand) : Prop := forall A (k : rv -> rv -> exec A) d s,
  chain (act u) (fun r => chain (act v) (fun q => k r q)) d s =
  chain (act v) (fun q => chain (act u) (fun r => k r q)) d s.
(* A value: the same in every state. *)
Definition settled (u : operand) : Prop := exists r, forall d s, act u d s = Some (Returned s r).
(* A read: gives a value and leaves the state, or is undefined; never raises,
   never runs out of fuel. *)
Definition reads (u : operand) : Prop :=
  forall d s, (exists r, act u d s = Some (Returned s r)) \/ act u d s = Some Undefined.

Lemma settled_reads : forall u, settled u -> reads u.
Proof. intros u [r R] d s. left. exists r. apply R. Qed.
Lemma settled_left : forall u v, settled u -> commute u v.
Proof. intros u v [r R] A k d s. exact (valued_swap _ _ _ (act u) r (act v) k d s R). Qed.
Lemma settled_right : forall u v, settled v -> commute u v.
Proof.
  intros u v [r R] A k d s. symmetry. exact (valued_swap _ _ _ (act v) r (act u) (fun q r => k r q) d s R).
Qed.
Lemma reads_commute : forall u v, reads u -> reads v -> commute u v.
Proof. intros u v U V A k d s. exact (reading_swap _ _ _ (act u) (act v) k d s U V). Qed.

Section Pairs.
Variables (X : Type) (R : X -> X -> Prop).
Lemma pairs_before : forall left u right, ForallOrdPairs R (left ++ u :: right) -> Forall (fun x => R x u) left.
Proof.
  induction left as [|x left IH]; intros u right H; [constructor|].
  cbn [app] in H. inversion H as [|y ys Here Rest]; subst.
  apply Forall_app in Here as [_ Here]. constructor; [exact (Forall_inv Here)|exact (IH _ _ Rest)].
Qed.
Lemma pairs_without : forall left u right, ForallOrdPairs R (left ++ u :: right) -> ForallOrdPairs R (left ++ right).
Proof.
  induction left as [|x left IH]; intros u right H; cbn [app] in H |- *;
    inversion H as [|y ys Here Rest]; subst; [exact Rest|].
  apply Forall_app in Here as [Before After].
  constructor; [apply Forall_app; split; [exact Before|exact (Forall_inv_tail After)]|exact (IH _ _ Rest)].
Qed.
End Pairs.

(* An operand that commutes with all before it may be evaluated first. *)
Lemma first_commuting : forall A left u right, Forall (fun x => commute x u) left ->
  forall (k : list rv -> exec A) d s,
  in_turn false (left ++ u :: right) k d s =
    chain (act u) (fun r => in_turn false (left ++ right) (fun rs => k (put_result (length left) r rs))) d s.
Proof.
  intros A left u right H. induction H as [|x xs Swap Rest IH]; intros k d s; [reflexivity|].
  transitivity (chain (act x) (fun a => chain (act u) (fun r =>
    in_turn false (xs ++ right) (fun rs => k (a :: put_result (length xs) r rs)))) d s).
  - change (in_turn false ((x :: xs) ++ u :: right) k d s)
      with (chain (act x) (fun a => in_turn false (xs ++ u :: right) (fun rs => k (a :: rs))) d s).
    apply chain_same. intros t a _. cbv beta. apply IH.
  - etransitivity; [apply Swap|]. reflexivity.
Qed.

(* Operands that commute pairwise give in every order what they give from left
   to right. *)
Theorem commuting_order : forall A us order run, arranged A us order run ->
  ForallOrdPairs commute us -> forall (k : list rv -> exec A) d s, run k d s = in_turn false us k d s.
Proof.
  intros A us order run Plan. induction Plan as [|left u right rest run P IH]; intros H k d s; [reflexivity|].
  rewrite (first_commuting A left u right (pairs_before _ _ _ _ _ H)). cbv beta.
  apply chain_same. intros t r _. cbv beta. apply IH. exact (pairs_without _ _ _ _ _ H).
Qed.

(* What an operand of a group without interference has to be: a constant a
   value, a name a read. *)
Definition harmless (u : operand) : Prop :=
  match kind u with Constant => settled u | Name => reads u | Action => True end.

Lemma constants_settled : forall us, concerned us = 0 -> Forall harmless us -> Forall settled us.
Proof.
  induction us as [|u us IH]; intros Few H; [constructor|].
  pose proof (Forall_inv H) as Hu. pose proof (Forall_inv_tail H) as Hs. unfold harmless in Hu.
  revert Few Hu. cbn [concerned]. destruct (kind u); intros Few Hu; simpl in Few, Hu; try discriminate Few.
  constructor; [exact Hu|exact (IH Few Hs)].
Qed.
Lemma one_concerned : forall us, concerned us <= 1 -> Forall harmless us -> ForallOrdPairs commute us.
Proof.
  induction us as [|u us IH]; intros Few H; [constructor|].
  pose proof (Forall_inv H) as Hu. pose proof (Forall_inv_tail H) as Hs. unfold harmless in Hu.
  revert Few Hu. cbn [concerned]. destruct (kind u); intros Few Hu; simpl in Few, Hu.
  - constructor; [rewrite Forall_forall; intros v _; exact (settled_left u v Hu)|exact (IH Few Hs)].
  - assert (Zero : concerned us = 0) by lia. pose proof (constants_settled us Zero Hs) as Values.
    constructor; [|apply IH; [lia|exact Hs]].
    rewrite Forall_forall in Values |- *. intros v Member. exact (settled_right u v (Values v Member)).
  - assert (Zero : concerned us = 0) by lia. pose proof (constants_settled us Zero Hs) as Values.
    constructor; [|apply IH; [lia|exact Hs]].
    rewrite Forall_forall in Values |- *. intros v Member. exact (settled_right u v (Values v Member)).
Qed.
Lemma no_change : forall us, changing us = false -> Forall harmless us -> Forall reads us.
Proof.
  induction us as [|u us IH]; intros Changed H; [constructor|].
  pose proof (Forall_inv H) as Hu. pose proof (Forall_inv_tail H) as Hs. unfold harmless in Hu.
  revert Changed Hu. cbn [changing]. destruct (kind u), (spent u); intros Changed Hu; simpl in Changed, Hu;
    try discriminate Changed; (constructor; [|exact (IH Changed Hs)]).
  - exact (settled_reads u Hu).
  - exact Hu.
Qed.
Lemma harmless_pairs : forall us, interfere us = false -> Forall harmless us -> ForallOrdPairs commute us.
Proof.
  intros us Quiet H. revert Quiet. unfold interfere. destruct (concerned us) as [|[|n]] eqn:Few; intros Quiet.
  - apply one_concerned; [rewrite Few; lia|exact H].
  - apply one_concerned; [rewrite Few; lia|exact H].
  - apply ForallPairs_ForallOrdPairs. intros u v U V.
    pose proof (no_change us Quiet H) as Rd. rewrite Forall_forall in Rd.
    exact (reads_commute u v (Rd u U) (Rd v V)).
Qed.

(* A group that does not interfere gives in every order what the machine gives,
   from left to right. *)
Theorem quiet_group_order : forall A us order run, arranged A us order run -> interfere us = false ->
  Forall (fun u => match kind u with Constant => settled u | Name => reads u | Action => True end) us ->
  forall (k : list rv -> exec A) d s, run k d s = in_turn false us k d s.
Proof. intros A us order run Plan Quiet H. exact (commuting_order A us order run Plan (harmless_pairs us Quiet H)). Qed.
Corollary quiet_operands : forall A us order run, arranged A us order run -> interfere us = false ->
  Forall harmless us -> forall E fixed (k : list rv -> exec A) d s, run k d s = operands E fixed us k d s.
Proof.
  intros A us order run Plan Quiet H E fixed k d s. unfold operands. rewrite Quiet.
  exact (quiet_group_order A us order run Plan Quiet H k d s).
Qed.

Lemma pair_quiet : forall u v, interfere [u; v]%list = false ->
  kind u = Constant \/ kind v = Constant \/ (kind u = Name /\ kind v = Name).
Proof.
  intros [ku mu su] [kv mv sv]. unfold interfere. cbn [kind spent concerned changing].
  destruct ku, kv, su, sv; cbn; intros Quiet; try discriminate Quiet;
    first [left; reflexivity|right; left; reflexivity|right; right; split; reflexivity].
Qed.
Lemma lone_operand : forall A E fixed u (k : list rv -> exec A),
  operands E fixed [u]%list k = chain (act u) (fun r => k [r]%list).
Proof. intros A E fixed u k. unfold operands, interfere. cbn [concerned]. destruct (kind u); reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* Reads.                                                                   *)

Lemma reading_ret : forall X (x : X), reading (ret x).
Proof. intros X x d s. left. exists x. reflexivity. Qed.
Lemma reading_undefined : forall X, reading (@undefined X).
Proof. intros X d s. right. reflexivity. Qed.
Lemma reading_chain : forall X Y (m : exec X) (f : X -> exec Y),
  reading m -> (forall x, reading (f x)) -> reading (chain m f).
Proof.
  intros X Y m f M F d s. destruct (M d s) as [[x E]|E].
  - rewrite (chain_returned _ _ _ _ _ _ E). exact (F x d s).
  - right. exact (chain_undefined _ _ _ _ E _ f).
Qed.
Lemma reading_peek : forall p, reading (peek p).
Proof. intros p d s. unfold peek. destruct (fetch (memory s) p); [left; eexists|right]; reflexivity. Qed.
Lemma reading_load : forall p, reading (load p).
Proof.
  intros p d s. unfold load. destruct (fetch (memory s) p) as [v|]; [destruct v|];
    first [left; eexists; reflexivity|right; reflexivity].
Qed.
Lemma reading_read : forall r, reading (read r).
Proof. intros [v|p|p]; [apply reading_ret|apply reading_load|apply reading_load]. Qed.

Ltac split_matches := repeat (match goal with |- context [match ?x with _ => _ end] => destruct x end; cbv beta iota).
Ltac decide_closed := repeat match goal with
  | |- context [if ?c then _ else _] =>
      let b := eval vm_compute in c in
      match b with true => change c with true | false => change c with false end; cbv beta iota
  end.

Lemma reading_field : forall reference f r, reading (field_access reference f r).
Proof.
  intros reference f r. unfold field_access. cbv beta zeta. split_matches;
    first [apply reading_ret|apply reading_undefined|apply reading_chain; [apply reading_peek|intros; apply reading_ret]].
Qed.

(* What a constant and std::move or std::forward of a name need to be what their
   role says: an integer literal a type that holds it, `this` an object, and the
   library name no lambda of the block that hides it. *)
Definition operand_ready (env : environment) (e : expr) : Prop :=
  match e with
  | EInt z u => literal_value z u <> None
  | EThis => this_place env <> None
  | ECall (EId f _) [a] => gives_up f && names_object a = true -> forall g, assoc f env <> Some (BFun g)
  | _ => True
  end.

Lemma constant_shape : forall e, role_of e = Constant ->
  match e with EInt _ _ | EBool _ | EChr _ | ENull | EThis => True | _ => False end.
Proof.
  intros e Role. destruct e as [ | | | | | | x ts | a m | | | f es | | | | | | | | | | | | ];
    try exact I; try discriminate Role.
  - revert Role. cbn [role_of names_object]. destruct (names_object a); intros Role; discriminate Role.
  - revert Role. destruct f; try (intros Role; discriminate Role).
    destruct es as [|b [|c es]]; try (intros Role; discriminate Role).
    cbn [role_of]. match goal with |- (if ?c then _ else _) = _ -> _ => destruct c end; intros Role; discriminate Role.
Qed.
Lemma name_shape : forall e, role_of e = Name ->
  names_object e = true \/ exists f ts a, e = ECall (EId f ts) [a] /\ gives_up f && names_object a = true.
Proof.
  intros e Role. destruct e as [ | | | | | | x ts | a m | | | f es | | | | | | | | | | | | ];
    try discriminate Role.
  - left. reflexivity.
  - cbn [names_object]. revert Role. cbn [role_of names_object].
    destruct (names_object a); intros Role; [left; reflexivity|discriminate Role].
  - right. revert Role. destruct f; try (intros Role; discriminate Role).
    destruct es as [|b [|c es]]; try (intros Role; discriminate Role).
    intros Role. do 3 eexists. split; [reflexivity|]. revert Role. cbn [role_of].
    match goal with |- _ -> ?c = true => destruct c end; intros Role; [reflexivity|discriminate Role].
Qed.

(* ------------------------------------------------------------------------ *)
(* The operands of expressions.                                             *)

Section Expressions.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable refuse : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Local Abbreviation eval := (eval N global layout refuse T call).
Local Abbreviation operand_at sc env e := (operand_of N global T sc env e (eval sc env e)).

Lemma reading_variable : forall sc env x, reading (variable_named N global T sc env x).
Proof.
  intros sc env x. unfold variable_named. split_matches;
    first [apply reading_ret|apply reading_undefined|apply reading_field].
Qed.
Lemma reading_types : forall X sc env ts (k : list (option rty) -> exec X),
  (forall us, reading (k us)) -> reading (type_arguments N sc env ts k).
Proof.
  intros X sc env ts. induction ts as [|t ts IH]; intros k K; [apply K|]. cbn [type_arguments]. split_matches;
    first [apply IH; intros; apply K|apply reading_chain; [apply reading_peek|intros; apply IH; intros; apply K]].
Qed.

Lemma name_reads : forall sc env e, names_object e = true -> reading (eval sc env e).
Proof.
  intros sc env e. induction e; intros Named; cbn [names_object] in Named; try discriminate Named.
  - rewrite eval_name. split_matches;
      first [apply reading_undefined|apply reading_variable|apply reading_chain; [apply reading_peek|intros; apply reading_ret]].
  - rewrite eval_member. apply reading_chain; [exact (IHe Named)|intros r].
    split_matches; first [apply reading_field|apply reading_undefined].
Qed.

(* std::move and std::forward of a name, where the block does not hide them. *)
Lemma move_reads : forall sc env f ts a, gives_up f && names_object a = true ->
  (forall g, assoc f env <> Some (BFun g)) -> reading (eval sc env (ECall (EId f ts) [a])).
Proof.
  intros sc env f ts a Moves Free. apply andb_true_iff in Moves as [Gives Named].
  rewrite eval_call. destruct (assoc f env) as [b|] eqn:Bound.
  - destruct b; try apply reading_undefined. exfalso. exact (Free _ eq_refl).
  - unfold gives_up in Gives. apply orb_true_iff in Gives as [Is|Is]; apply String.eqb_eq in Is; subst f;
      cbv beta iota; decide_closed; apply reading_types; intros us; unfold roles_in; cbv beta iota;
      destruct (drops_self env a).
    + intros d s. right. reflexivity.
    + rewrite lone_operand. apply reading_chain; [exact (name_reads sc env a Named)|intros r d s].
      left. eexists. reflexivity.
    + intros d s. right. reflexivity.
    + rewrite lone_operand. apply reading_chain; [exact (name_reads sc env a Named)|intros r d s].
      left. eexists. reflexivity.
Qed.

Lemma constant_value : forall sc env e, role_of e = Constant -> operand_ready env e ->
  exists v, forall d s, eval sc env e d s = Some (Returned s (RVal v)).
Proof.
  intros sc env e Role Ready. pose proof (constant_shape e Role) as Shape.
  destruct e as [z u|b| |c| | | | | | | | | | | | | | | | | | | ]; try destruct Shape.
  - cbn [operand_ready] in Ready. destruct (literal_value z u) as [v|] eqn:Lit;
      [|exfalso; apply Ready; first [reflexivity|exact Lit]].
    exists v. intros d s.
    assert (Ev : eval sc env (EInt z u) = (x <- of_option (literal_value z u) ; ret (RVal x))) by reflexivity.
    rewrite Ev, Lit. reflexivity.
  - exists (VBool b). intros d s. reflexivity.
  - exists (VInt KChar c). intros d s. reflexivity.
  - exists (VPtr None). intros d s. reflexivity.
  - cbn [operand_ready] in Ready. destruct (this_place env) as [p|] eqn:This;
      [|exfalso; apply Ready; first [reflexivity|exact This]].
    exists (VPtr (Some p)). intros d s.
    assert (Ev : eval sc env EThis = match this_place env with
      Some p => ret (RVal (VPtr (Some p))) | None => undefined end) by reflexivity.
    rewrite Ev, This. reflexivity.
Qed.

(* A constant is a value where it has one; a name only reads. *)
Theorem constant_operand_settled : forall sc env e, role_of e = Constant -> operand_ready env e ->
  settled (operand_at sc env e).
Proof. intros sc env e Role Ready. destruct (constant_value sc env e Role Ready) as [v Value]. exists (RVal v). exact Value. Qed.
Theorem name_operand_reads : forall sc env e, role_of e = Name -> operand_ready env e ->
  reads (operand_at sc env e).
Proof.
  intros sc env e Role Ready. change (reading (eval sc env e)).
  destruct (name_shape e Role) as [Named|[f [ts [a [-> Moves]]]]].
  - exact (name_reads sc env e Named).
  - exact (move_reads sc env f ts a Moves (Ready Moves)).
Qed.
Lemma operand_harmless : forall sc env e, operand_ready env e -> harmless (operand_at sc env e).
Proof.
  intros sc env e Ready. unfold harmless. change (kind (operand_at sc env e)) with (role_of e).
  destruct (role_of e) eqn:Role.
  - exact (constant_operand_settled sc env e Role Ready).
  - exact (name_operand_reads sc env e Role Ready).
  - exact I.
Qed.

(* std::move of a name that a lambda of the block has: it is called, and throws. *)
Lemma shadowed_move : forall sc p,
  let env := [("x", BObj RAny p); ("std::move", BFun (fun _ => raise OtherException))]%list in
  let e := ECall (EId "std::move" []) [EId "x" []] in
  role_of e = Name /\ ~ reads (operand_at sc env e).
Proof.
  intros sc p env e. split; [reflexivity|]. intros Reads.
  assert (Throws : act (operand_at sc env e) 0 (State [] 0) = Some (Raised (State [] 0) OtherException))
    by reflexivity.
  destruct (Reads 0 (State [] 0)) as [[r Gives]|Fails]; rewrite Throws in *; discriminate.
Qed.

(* The operands of an argument list, without the lambdas passed to themselves. *)
Definition argument_operands sc env (es : list expr) : list operand :=
  roles_in (drops_self env) (fun e => operand_at sc env e) es.

Lemma eval_lambda_call : forall sc env f ts es g, assoc f env = Some (BFun g) ->
  eval sc env (ECall (EId f ts) es) = operands refuse false (argument_operands sc env es) g.
Proof. intros sc env f ts es g Bound. rewrite eval_call, Bound. reflexivity. Qed.
Lemma eval_numbered_call : forall sc env i es,
  eval sc env (ECall (EFunction i) es) = operands refuse false (argument_operands sc env es) (call i).
Proof. reflexivity. Qed.

Lemma arguments_harmless : forall sc env es, Forall (operand_ready env) es -> Forall harmless (argument_operands sc env es).
Proof.
  intros sc env es Ready. induction Ready as [|e es One Rest IH]; [constructor|].
  change (Forall harmless (if drops_self env e then argument_operands sc env es
    else operand_at sc env e :: argument_operands sc env es)).
  destruct (drops_self env e); [exact IH|constructor; [exact (operand_harmless sc env e One)|exact IH]].
Qed.

(* Arguments that do not interfere give in every order what the machine gives. *)
Theorem quiet_arguments : forall sc env es,
  interfere (argument_operands sc env es) = false -> Forall (operand_ready env) es ->
  forall A order run, arranged A (argument_operands sc env es) order run ->
  forall (k : list rv -> exec A) d s, run k d s = operands refuse false (argument_operands sc env es) k d s.
Proof.
  intros sc env es Quiet Ready A order run Plan.
  exact (quiet_operands A _ order run Plan Quiet (arguments_harmless sc env es Ready) refuse false).
Qed.
Theorem quiet_lambda_call : forall sc env f ts es g, assoc f env = Some (BFun g) ->
  interfere (argument_operands sc env es) = false -> Forall (operand_ready env) es ->
  forall order run, arranged rv (argument_operands sc env es) order run ->
  forall d s, run g d s = eval sc env (ECall (EId f ts) es) d s.
Proof.
  intros sc env f ts es g Bound Quiet Ready order run Plan d s.
  rewrite (eval_lambda_call sc env f ts es g Bound). exact (quiet_arguments sc env es Quiet Ready rv order run Plan g d s).
Qed.
Theorem quiet_numbered_call : forall sc env i es,
  interfere (argument_operands sc env es) = false -> Forall (operand_ready env) es ->
  forall order run, arranged rv (argument_operands sc env es) order run ->
  forall d s, run (call i) d s = eval sc env (ECall (EFunction i) es) d s.
Proof.
  intros sc env i es Quiet Ready order run Plan d s.
  rewrite eval_numbered_call. exact (quiet_arguments sc env es Quiet Ready rv order run Plan (call i) d s).
Qed.

(* What a binary operator does with the results of its operands. *)
Definition operator_rest (op : binop) (rs : list rv) : exec rv :=
  match rs with
  | [r; q] => x <- read r ; y <- read q ; v <- binary refuse op x y ; ret (RVal v)
  | _ => undefined
  end%list.

(* The machine reads the left operand before it evaluates the right one: where
   they do not interfere, that is the same. *)
Lemma binary_sequence : forall sc env a b (M : value -> value -> exec rv) d s,
  interfere [operand_at sc env a; operand_at sc env b]%list = false -> operand_ready env a -> operand_ready env b ->
  chain (eval sc env a) (fun r => chain (eval sc env b) (fun q =>
    chain (read r) (fun x => chain (read q) (fun y => M x y)))) d s =
  chain (eval sc env a) (fun r => chain (read r) (fun x =>
    chain (eval sc env b) (fun q => chain (read q) (fun y => M x y)))) d s.
Proof.
  intros sc env a b M d s Quiet Ra Rb.
  destruct (pair_quiet _ _ Quiet) as [Ca|[Cb|[Na Nb]]].
  - destruct (constant_value sc env a Ca Ra) as [v Value].
    rewrite !(chain_returned _ _ _ _ _ _ (Value d s)). cbv beta. symmetry.
    apply valued_swap with (x := v). intros d' s'. reflexivity.
  - apply chain_same. intros t r _. cbv beta.
    destruct (constant_value sc env b Cb Rb) as [w Value].
    exact (valued_swap _ _ _ (eval sc env b) (RVal w) (read r) (fun q x => chain (read q) (fun y => M x y)) d t Value).
  - apply chain_same. intros t r _. cbv beta.
    exact (reading_swap _ _ _ (eval sc env b) (read r) (fun q x => chain (read q) (fun y => M x y)) d t
      (name_operand_reads sc env b Nb Rb) (reading_read r)).
Qed.

(* The operands of a binary operator that do not interfere give in every order
   what the machine gives. *)
Theorem quiet_binary : forall sc env op a b, op <> BLogAnd -> op <> BLogOr ->
  interfere [operand_at sc env a; operand_at sc env b]%list = false -> operand_ready env a -> operand_ready env b ->
  forall order run, arranged rv [operand_at sc env a; operand_at sc env b]%list order run ->
  forall d s, run (operator_rest op) d s = eval sc env (EBin op a b) d s.
Proof.
  intros sc env op a b And Or Quiet Ra Rb order run Plan d s.
  assert (Each : Forall harmless [operand_at sc env a; operand_at sc env b]%list)
    by (repeat constructor; apply operand_harmless; assumption).
  rewrite (quiet_group_order rv _ order run Plan Quiet Each).
  transitivity (chain (eval sc env a) (fun r => chain (eval sc env b) (fun q => chain (read r) (fun x =>
    chain (read q) (fun y => chain (binary refuse op x y) (fun v => ret (RVal v)))))) d s); [reflexivity|].
  etransitivity; [apply (binary_sequence sc env a b); assumption|].
  rewrite eval_binary. destruct op; try congruence; cbv beta iota zeta; rewrite ?Quiet; reflexivity.
Qed.

End Expressions.
