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
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeCxxPermutations.
From CppL Require NativeCxxUnits NativeCxxUnitRules NativeCxxSingleAction NativeCxxReadOrder.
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
Local Abbreviation modes env i es :=
  (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es)).
Lemma eval_numbered_call : forall sc env i es,
  eval sc env (ECall (EFunction i) es) =
    argument_units refuse layout (modes env i es) (argument_operands sc env es) (call i).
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
(* The old operand argument applies at the raw interface for every callee.
   A prepared call permutes the complete units, including initialization.
   In particular the role of a name before a copy need not be its role after
   the copy has been included. *)
Theorem quiet_raw_call : forall sc env i es,
  interfere (argument_operands sc env es) = false -> Forall (operand_ready env) es ->
  forall order run, arranged rv (argument_operands sc env es) order run ->
  forall d s, run (call i) d s = argument_units refuse layout None (argument_operands sc env es) (call i) d s.
Proof.
  intros sc env i es Quiet Ready order run Plan d s.
  exact (quiet_arguments sc env es Quiet Ready rv order run Plan (call i) d s).
Qed.

Theorem quiet_numbered_call : forall sc env i es,
  let us := argument_operands sc env es in
  let actual := eval sc env (ECall (EFunction i) es) in
  match modes env i es with
  | None => interfere us = false -> Forall (operand_ready env) es ->
      forall order run, arranged rv us order run ->
      forall d s, run (call i) d s = actual d s
  | Some ms =>
      let ws := prepared (value_unit refuse layout) ms us in
      if interfere ws then forall d s, actual d s =
        in_any_order (turn refuse (next s)) ws (spread ws (call i)) d (State (memory s) (S (next s)))
      else actual = in_turn false ws (call i) /\
        (Forall harmless ws -> forall order run, arranged rv ws order run ->
          forall d s, run (call i) d s = actual d s)
  end.
Proof.
  intros sc env i es. rewrite eval_numbered_call.
  destruct (modes env i es) as [ms|]; [|exact (quiet_raw_call sc env i es)].
  cbv zeta. rewrite argument_units_order. cbv zeta.
  destruct (interfere _) eqn:Quiet; [intros; reflexivity|].
  split; [reflexivity|]. intros Each order run Plan.
  exact (quiet_group_order rv _ order run Plan Quiet Each (call i)).
Qed.

(* A completed scalar read only needs to be stationary in the state in
   which it was made.  A different state may hold an object of a different
   type or no object at all at that address. *)
Lemma field_not_moved : forall ref f r, (forall p, r <> RMove p) ->
  forall d s t p, field_access ref f r d s <> Some (Returned t (RMove p)).
Proof.
  intros ref f [v|q|q] Plain d s t p; [| |exfalso; exact (Plain q eq_refl)];
    unfold field_access,chain,peek,ret,undefined; cbv beta iota zeta; split_matches; discriminate.
Qed.

Lemma name_not_moved : forall sc env e, names_object e = true ->
  forall d s t p, eval sc env e d s <> Some (Returned t (RMove p)).
Proof.
  intros sc env e. induction e; cbn [names_object]; try discriminate; intros NameOk d st t p.
  - rewrite eval_name. unfold variable_named. split_matches;
      first [discriminate | apply field_not_moved; discriminate
            | unfold chain,peek,ret; split_matches; discriminate].
  - rewrite eval_member. unfold chain.
    destruct (eval sc env e d st) as [[q r| | |]|] eqn:Read; try discriminate.
    cbv beta. destruct (intern N _); [apply field_not_moved|discriminate].
    intros z ->. exact (IHe NameOk d st q z Read).
Qed.

Lemma plain_name : forall e, role_of e = Name -> moved_names e = [] -> names_object e = true.
Proof.
  intros e Role Clean. destruct (name_shape _ Role) as [Ok|(f & ts & a & -> & Move)]; [exact Ok|].
  assert (Source : move_source a = names_object a).
  { apply andb_true_iff in Move as [_ Named]. destruct a; try reflexivity; discriminate Named. }
  cbn [moved_names] in Clean. rewrite Source, Move in Clean. discriminate.
Qed.

Definition stable_return (u : operand) := forall d s t r, act u d s = Some (Returned t r) ->
  (kind u = Constant -> settled u) /\ (kind u = Name -> spent u = [] -> t = s).

Lemma constant_success : forall sc env e d s t r, role_of e = Constant ->
  eval sc env e d s = Some (Returned t r) ->
  exists v, valued (eval sc env e) (RVal v).
Proof.
  intros * Role Hit. apply constant_value; [exact Role|].
  pose proof (constant_shape _ Role) as Shape.
  destruct e; try contradiction; cbn [operand_ready]; try exact I;
    intros Bad; cbn [NativeCxxSemantics.eval] in Hit; rewrite Bad in Hit; discriminate.
Qed.

Lemma named_success : forall sc env e d s t r, role_of e = Name ->
  spent (operand_at sc env e) = [] -> eval sc env e d s = Some (Returned t r) ->
  t = s /\ forall p, r <> RMove p.
Proof.
  intros * Role Empty Hit.
  assert (Clean : moved_names e = []).
  { cbn [operand_of spent] in Empty. destruct (moved_names e); [reflexivity|discriminate]. }
  pose proof (plain_name e Role Clean) as Ok.
  destruct (name_reads sc env e Ok d s) as [[x Eq]|Bad]; [rewrite Eq in Hit|congruence].
  injection Hit as <- <-. split; [reflexivity|]. intros p ->.
  exact (name_not_moved sc env e Ok d s s p Eq).
Qed.

Lemma unit_constant : forall u v ty d s t r, NativeCxxUnits.scalar_type ty = true ->
  valued (act u) (RVal v) ->
  act (value_unit refuse layout u (NativeCxxUnits.ByValue ty)) d s = Some (Returned t r) ->
  settled (value_unit refuse layout u (NativeCxxUnits.ByValue ty)).
Proof.
  intros * Scalar Fixed Hit. exists r. intros h a. rewrite unit_shape in Hit |- *.
  cbn [act] in Hit |- *. unfold chain at 1 in Hit. unfold chain at 1. rewrite Fixed in Hit |- *. cbv beta iota in Hit |- *.
  destruct (pending_view _ _) eqn:Pending; [injection Hit as <- <-;reflexivity|].
  destruct (NativeCxxUnitRules.initialize_shape refuse layout ty v)
    as [Init|[(p & q & j & -> & _)|[(u' & p & q & j & -> & _)|(u' & -> & _)]]]; try discriminate Scalar.
  cbn [NativeCxxUnits.settle] in Hit |- *. unfold chain in Hit |- *.
  rewrite NativeCxxUnitRules.into_value,Init in Hit |- *.
  destruct (coerce layout conversion_depth ty v); [injection Hit as <- <-; reflexivity|discriminate].
Qed.

Lemma plain_parameter_role : forall t r k,
  NativeCxxUnits.parameter_role r (NativeCxxUnits.ByValue t) = k -> k <> Action ->
  NativeCxxUnits.scalar_type t = true /\ r = k.
Proof. intros t r k <- H. destruct t, r; first [now split|contradiction]. Qed.

Lemma unit_stable : forall sc env e m, stable_return (value_unit refuse layout (operand_at sc env e) m).
Proof.
  intros sc env e m d s t r Hit. pose proof Hit as Raw.
  rewrite unit_shape in Raw. cbn [act operand_of] in Raw. unfold chain at 1 in Raw.
  destruct (eval sc env e d s) as [[q a| | |]|] eqn:Read; try discriminate. cbv beta iota in Raw.
  destruct m as [|ty].
  - injection Raw as <- <-. split.
    + intro Role. destruct (constant_success _ _ _ _ _ _ _ Role Read) as [v Fixed].
      exists (RVal v). intros h st. cbn [value_unit NativeCxxUnits.unit_of act operand_of].
      unfold chain. rewrite Fixed. reflexivity.
    + intros Role Empty. exact (proj1 (named_success sc env e d s q a Role Empty Read)).
  - split.
    + intro Role. rewrite unit_shape in Role. cbn [kind NativeCxxUnits.unit_kind operand_of] in Role.
      apply plain_parameter_role in Role as [Scalar Role]; [|discriminate].
      destruct (constant_success _ _ _ _ _ _ _ Role Read) as [v Fixed].
      exact (unit_constant (operand_at sc env e) v ty d s t r Scalar Fixed Hit).
    + intros Role Empty. rewrite unit_shape in Role,Empty. cbn [kind spent NativeCxxUnits.unit_kind operand_of] in Role,Empty.
      apply plain_parameter_role in Role as [Scalar Role]; [|discriminate].
      destruct (named_success sc env e d s q a Role Empty Read) as [-> Plain].
      destruct (pending_view _ _) eqn:Pending; [now injection Raw|].
      destruct (NativeCxxUnitRules.scalar_settle_still _ _ _ _ _ _ _ _ Scalar Raw) as [->|(p & xs & Eq & _)]; [reflexivity|].
      exfalso;exact (Plain _ Eq).
Qed.

Lemma prepared_stable : forall sc env es ms,
  Forall stable_return (prepared (value_unit refuse layout) ms (argument_operands sc env es)).
Proof.
  intros sc env es. induction es as [|e es IH]; intros [|m ms]; try constructor.
  all: unfold argument_operands; cbn [roles_in]; destruct (drops_self env e); [apply IH|].
  - constructor; [|exact (IH [])].
    intros d s t r Hit. split.
    + intro Role. destruct (constant_success _ _ _ _ _ _ _ Role Hit) as [v Fixed].
      exists (RVal v). exact Fixed.
    + intros Role Empty. exact (proj1 (named_success sc env e d s t r Role Empty Hit)).
  - constructor; [apply unit_stable|apply IH].
Qed.

Lemma finished_reads : forall A us (k : list rv -> exec A) d s t rs,
  Forall stable_return us -> in_turn false us k d s = Some (Returned t rs) ->
  Forall (fun u => kind u = Constant -> settled u) us /\
  (changing us = false -> Forall (NativeCxxReadOrder.inspection d s) us).
Proof.
  intros A us. induction us as [|u us IH]; intros k d s t rs Stable Ran.
  - split; [constructor|intros;constructor].
  - cbn [in_turn] in Ran. unfold chain at 1 in Ran.
    destruct (act u d s) as [[q a| | |]|] eqn:Step; try discriminate Ran.
    destruct (Forall_inv Stable _ _ _ _ Step) as [Value Read].
    destruct (IH _ _ _ _ _ (Forall_inv_tail Stable) Ran) as [Values Reads].
    split; [now constructor|]. cbn [changing].
    destruct (kind u) eqn:Role, (spent u) eqn:Spent; try discriminate; intros Quiet.
    + destruct (Value eq_refl) as [x Exact]. rewrite (Exact d s) in Step. injection Step as <- <-.
      constructor; [left; eexists;apply Exact|exact (Reads Quiet)].
    + specialize (Read eq_refl eq_refl). subst q. constructor; [left;now exists a|exact (Reads Quiet)].
Qed.

Lemma only_constants : forall us, concerned us = 0 ->
  Forall (fun u => kind u = Constant -> settled u) us -> Forall NativeCxxSingleAction.fixed_result us.
Proof.
  induction us as [|u us IH]; intros Count Values; [constructor|].
  cbn [concerned] in Count. destruct (kind u) eqn:Role; try discriminate.
  constructor; [exact (Forall_inv Values Role)|exact (IH Count (Forall_inv_tail Values))].
Qed.

Lemma at_most_one_action : forall us, concerned us <= 1 ->
  Forall (fun u => kind u = Constant -> settled u) us -> NativeCxxSingleAction.one_action us.
Proof.
  induction us as [|u us IH]; intros Count Values; [exact I|].
  cbn [concerned] in Count. cbn [NativeCxxSingleAction.one_action].
  destruct (kind u) eqn:Role.
  - left. split; [exact (Forall_inv Values Role)|exact (IH Count (Forall_inv_tail Values))].
  - right. exact (only_constants us ltac:(lia) (Forall_inv_tail Values)).
  - right. exact (only_constants us ltac:(lia) (Forall_inv_tail Values)).
Qed.

(* Once the arguments have initialized successfully, the exact result in
   any quiet arrangement agrees, even if the callee raises or diverges. *)
Theorem completed_order : forall A sc env es ms,
  let us := argument_operands sc env es in
  let ws := prepared (value_unit refuse layout) ms us in
  interfere ws = false -> forall d s t rs,
  in_turn false ws ret d s = Some (Returned t rs) ->
  forall order run, arranged A ws order run -> forall k,
    run k d s = argument_units refuse layout (Some ms) us k d s.
Proof.
  intros A sc env es ms us ws Quiet d s t rs Done order run Plan k.
  rewrite argument_units_order. cbv zeta. fold ws. rewrite Quiet.
  destruct (finished_reads _ ws _ d s t rs (prepared_stable sc env es ms) Done) as [Fixed Seen].
  unfold interfere in Quiet. destruct (concerned ws) as [|[|]] eqn:Count.
  - apply (NativeCxxSingleAction.single_action_order _ _ _ _ Plan). now apply NativeCxxSingleAction.fixed_list, only_constants.
  - apply (NativeCxxSingleAction.single_action_order _ _ _ _ Plan). apply at_most_one_action; [lia|exact Fixed].
  - exact (NativeCxxReadOrder.inspect_order _ _ _ _ Plan _ _ (Seen Quiet) _).
Qed.

Theorem completed_numbered_order : forall sc env i es ms, modes env i es = Some ms ->
  let ws := prepared (value_unit refuse layout) ms (argument_operands sc env es) in
  interfere ws = false -> forall d s t rs,
  in_turn false ws ret d s = Some (Returned t rs) ->
  forall order run, arranged rv ws order run ->
    run (call i) d s = eval sc env (ECall (EFunction i) es) d s.
Proof.
  intros sc env i es ms Modes ws Quiet d s t rs Done order run Plan.
  rewrite eval_numbered_call, Modes.
  exact (completed_order rv sc env es ms Quiet d s t rs Done order run Plan (call i)).
Qed.

(* In a group made of reads, even an invalid name just gives Undefined.
   The one exceptional path starts by copying an object whose value could
   not initialize the scalar parameter in the first place. *)
Lemma scalar_copy : forall ty v w, NativeCxxUnits.scalar_type ty = true ->
  coerce layout conversion_depth ty v = Some w -> copying v <> CopyEmptyBox.
Proof.
  intros * Scalar Good.
  destruct (NativeCxxUnitRules.scalar_coerce _ _ _ _ _ Scalar Good)
    as [_ [Plain | [(xs & ->) | (k & ->)]]].
  - destruct v; discriminate.
  - destruct ty; try discriminate Scalar.
    all: destruct xs as [|x [|y ys]]; try discriminate Good.
    all: destruct x; cbn [coerce has_type] in Good; discriminate.
  - discriminate.
Qed.

Lemma scalar_initialize : forall ty v, NativeCxxUnits.scalar_type ty = true ->
  forall d s, initialize refuse layout ty v d s = of_option (coerce layout conversion_depth ty v) d s.
Proof.
  intros ty v Scalar.
  destruct (NativeCxxUnitRules.initialize_shape refuse layout ty v)
    as [Init|[(p & q & j & -> & _)|[(u & p & q & j & -> & _)|(u & -> & _)]]]; try discriminate Scalar.
  exact Init.
Qed.

Definition malformed_scalar ty r s :=
  NativeCxxUnits.scalar_type ty = true /\ ty <> RSpan /\
  exists p v, r = RLoc p /\ fetch (memory s) p = Some v /\
    coerce layout conversion_depth ty v = None /\
    (copying v = CopyEmptyBox \/ owns_storage v = true).

Lemma scalar_read : forall ty r d s, NativeCxxUnits.scalar_type ty = true ->
  (forall p, r <> RMove p) ->
  (exists v, into refuse layout ty r d s = Some (Returned s v)) \/
  into refuse layout ty r d s = Some Undefined \/ malformed_scalar ty r s.
Proof.
  intros ty [v|p|p] d s Scalar Plain; [| |exfalso; exact (Plain p eq_refl)].
  - rewrite NativeCxxUnitRules.into_value, scalar_initialize by exact Scalar.
    destruct (coerce _ _ _ _); [left;eexists|right;left]; reflexivity.
  - destruct (reading_load p d s) as [[v Load]|Bad].
    2: { right; left. destruct ty; cbn [into obtain]; unfold chain; now rewrite Bad. }
    assert (View : ty = RSpan \/ ty <> RSpan) by (destruct ty; first [left;reflexivity|right;discriminate]).
    destruct View as [->|Other].
    + cbn [into]. unfold chain. rewrite Load. destruct v; try (right;left;reflexivity); try (left;eexists;reflexivity).
      cbv beta iota. unfold chain,part. destruct (lookup (root p) (memory s)) as [c|];
        [destruct (current p c); [left;eexists|right;left]|right;left]; reflexivity.
    + rewrite NativeCxxUnitRules.into_plain by exact Other. cbn [obtain]. unfold chain. rewrite Load.
      assert (Fault : copying v = CopyEmptyBox \/ owns_storage v = true -> malformed_scalar ty (RLoc p) s).
      { intros Copy. split; [exact Scalar|]. split; [exact Other|].
        exists p,v. split; [reflexivity|]. split; [exact (proj1 (proj2 (NativeCxxUnitRules.load_state _ _ _ _ _ Load)))|].
        split; [|exact Copy]. destruct (coerce _ _ _ _) as [w|] eqn:C; [|reflexivity].
        exfalso. destruct Copy as [Empty|Own]; [exact (scalar_copy _ _ _ Scalar C Empty)|].
        rewrite (proj1 (NativeCxxUnitRules.scalar_coerce _ _ _ _ _ Scalar C)) in Own. discriminate. }
      unfold copy. destruct (copying v) eqn:Copy; [|right;right;apply Fault;now left|right;left;reflexivity].
      destruct (owns_storage v) eqn:Own; [right;right;apply Fault;now right|].
      cbn [ret]. rewrite scalar_initialize by exact Scalar.
      destruct (coerce _ _ _ _); [left;eexists|right;left]; reflexivity.
Qed.

Lemma constant_total : forall sc env e, role_of e = Constant ->
  (exists v, valued (eval sc env e) (RVal v)) \/ (forall d s, eval sc env e d s = Some Undefined).
Proof.
  intros * Role. assert (Ready : operand_ready env e \/ (forall d s, eval sc env e d s = Some Undefined)).
  { pose proof (constant_shape _ Role) as Shape.
    destruct e; try contradiction; try (left;exact I); cbn [operand_ready].
    all: match goal with |- ?arg <> None \/ _ => destruct arg eqn:Test end;
      [left;discriminate|right;intros;cbn [NativeCxxSemantics.eval];now rewrite Test]. }
  destruct Ready as [Good|Bad]; [left;exact (constant_value sc env e Role Good)|now right].
Qed.

Definition always_bad u := forall d s, act u d s = Some Undefined.

Lemma prepared_constant : forall sc env e m,
  let u := value_unit refuse layout (operand_at sc env e) m in
  kind u = Constant -> settled u \/ always_bad u.
Proof.
  intros sc env e [|ty] u Role; unfold u in Role |- *; rewrite unit_shape in Role |- *;
    cbn [kind NativeCxxUnits.unit_kind operand_of] in Role.
  - destruct (constant_total sc env e Role) as [[v Fixed]|Bad].
    + left. exists (RVal v). intros. cbn [act operand_of]. unfold chain. now rewrite Fixed.
    + right. intros d s. cbn [act operand_of]. unfold chain. now rewrite Bad.
  - apply plain_parameter_role in Role as [Scalar Role]; [|discriminate].
    destruct (constant_total sc env e Role) as [[v Fixed]|Bad].
    2: { right. intros d s. cbn [act operand_of]. unfold chain. now rewrite Bad. }
    destruct (pending_view (NativeCxxUnits.ByValue ty) (RVal v)) eqn:Pending.
    + left. exists (RVal v). intros. cbn [act operand_of]. unfold chain. now rewrite Fixed,Pending.
    + destruct (coerce layout conversion_depth ty v) as [w|] eqn:C.
      * left. exists (RVal w). intros. cbn [act operand_of NativeCxxUnits.settle]. unfold chain.
        now rewrite Fixed,Pending,NativeCxxUnitRules.into_value,scalar_initialize,C.
      * right. intros d s. cbn [act operand_of NativeCxxUnits.settle]. unfold chain.
        now rewrite Fixed,Pending,NativeCxxUnitRules.into_value,scalar_initialize,C.
Qed.

Lemma clean_name : forall sc env e d s, role_of e = Name ->
  spent (operand_at sc env e) = [] -> NativeCxxReadOrder.inspection d s (operand_at sc env e).
Proof.
  intros * Role Empty. assert (Clean : moved_names e = []).
  { cbn [operand_of spent] in Empty. destruct (moved_names e); [reflexivity|discriminate]. }
  exact (name_reads sc env e (plain_name e Role Clean) d s).
Qed.

Lemma prepared_name : forall sc env e m d s,
  let u := value_unit refuse layout (operand_at sc env e) m in
  kind u = Name -> spent u = [] ->
  NativeCxxReadOrder.inspection d s u \/
  (exists ty r, m = NativeCxxUnits.ByValue ty /\ eval sc env e d s = Some (Returned s r) /\ malformed_scalar ty r s).
Proof.
  intros sc env e [|ty] d s u Role Empty; unfold u in Role,Empty |- *;
    rewrite unit_shape in Role,Empty |- *; cbn [kind NativeCxxUnits.unit_kind spent operand_of] in Role,Empty;
    unfold NativeCxxReadOrder.inspection; cbn [act operand_of]; unfold chain at 1 2.
  - left. destruct (clean_name sc env e d s Role Empty) as [[r Read]|Bad]; cbn [act operand_of] in *.
    + left. exists r. now rewrite Read.
    + right. now rewrite Bad.
  - apply plain_parameter_role in Role as [Scalar Role]; [|discriminate].
    destruct (clean_name sc env e d s Role Empty) as [[r Read]|Bad]; cbn [act operand_of] in *.
    2: { left; right. now rewrite Bad. }
    rewrite Read. cbv beta iota. destruct (pending_view _ _) eqn:Pending; [left;left;exists r;reflexivity|].
    cbn [NativeCxxUnits.settle]. unfold chain.
    destruct (scalar_read ty r d s Scalar (proj2 (named_success _ _ _ _ _ _ _ Role Empty Read)))
      as [[v Success]|[Fail|Wrong]].
    + left;left. exists (RVal v). now rewrite Success.
    + left;right. now rewrite Fail.
    + right. exists ty,r. auto.
Qed.

Lemma prepared_member : forall sc env es ms u,
  let us := argument_operands sc env es in
  In u (prepared (value_unit refuse layout) ms us) ->
  exists e, In e es /\
    (u = operand_at sc env e \/
     exists m, In (operand_at sc env e, m) (combine us ms) /\
       u = value_unit refuse layout (operand_at sc env e) m).
Proof.
  intros sc env es. induction es as [|e es IH]; intros ms u us Here.
  - destruct ms; contradiction.
  - unfold us,argument_operands in *. cbn [roles_in] in Here |- *.
    destruct (drops_self env e).
    + destruct (IH ms u Here) as (a & InA & H). exists a. split; [now right|exact H].
    + destruct ms as [|m ms].
      * destruct Here as [<-|Rest]; [exists e;split;now left|].
        destruct (IH [] u Rest) as (a & InA & [Raw|(k & Pair & _)]).
        -- exists a. split; [now right|now left].
        -- now rewrite combine_nil in Pair.
      * destruct Here as [<-|Rest].
        -- exists e. split; [now left|right;exists m;split;[now left|reflexivity]].
        -- destruct (IH ms u Rest) as (a & InA & [Raw|(k & Pair & Eq)]).
           ++ exists a. split; [now right|now left].
           ++ exists a. split; [now right|right;exists k;split;[now right|exact Eq]].
Qed.

Lemma fixed_or_bad : forall sc env es ms,
  let ws := prepared (value_unit refuse layout) ms (argument_operands sc env es) in
  Forall (fun u => kind u = Constant -> settled u) ws \/
  exists u, In u ws /\ kind u = Constant /\ always_bad u.
Proof.
  intros sc env es ms ws.
  assert (Each : forall u, In u ws -> kind u = Constant -> settled u \/ always_bad u).
  { intros u Here Role. destruct (prepared_member sc env es ms u Here) as (a & _ & [->|(m & _ & ->)]).
    - destruct (constant_total sc env a Role) as [[v Fixed]|Bad].
      + left. exists (RVal v). exact Fixed.
      + right. exact Bad.
    - now apply prepared_constant. }
  clearbody ws. induction ws as [|u ws IH]; [left;constructor|].
  destruct (IH (fun v H => Each v (or_intror H))) as [Rest|(v & InV & Role & Bad)].
  - destruct (kind u) eqn:Role.
    + destruct (Each u (or_introl eq_refl) Role) as [Fixed|Bad].
      * left. constructor; [intros;exact Fixed|exact Rest].
      * right. exists u. split; [now left|now split].
    + left. constructor; [congruence|exact Rest].
    + left. constructor; [congruence|exact Rest].
  - right. exists v. split; [now right|now split].
Qed.

Definition wrong_scalar sc env es ms d s :=
  exists e ty r, In e es /\ role_of e = Name /\ spent (operand_at sc env e) = [] /\
    In (operand_at sc env e, NativeCxxUnits.ByValue ty) (combine (argument_operands sc env es) ms) /\
    eval sc env e d s = Some (Returned s r) /\ malformed_scalar ty r s.

Lemma inspect_prepared : forall sc env es ms d s,
  let ws := prepared (value_unit refuse layout) ms (argument_operands sc env es) in
  changing ws = false -> Forall (NativeCxxReadOrder.inspection d s) ws.
Proof.
  intros sc env es ms d s ws.
  assert (Each : forall u, In u ws -> kind u <> Action -> spent u = [] ->
    NativeCxxReadOrder.inspection d s u).
  { intros u Here Plain Empty. destruct (prepared_member sc env es ms u Here) as (e & Input & [->|(m & Pair & ->)]).
    - destruct (kind _) eqn:Role; [|exact (clean_name _ _ _ d s Role Empty)|contradiction].
      destruct (constant_total sc env e Role) as [[v Fixed]|Bad]; [left;exists (RVal v);apply Fixed|right;apply Bad].
    - destruct (kind _) eqn:Role; [| |contradiction].
      + destruct (prepared_constant _ _ _ _ Role) as [[v Fixed]|Bad]; [left;exists v;apply Fixed|right;apply Bad].
      + destruct (prepared_name sc env e m d s Role Empty) as [Read|(ty & r & -> & Read & Wrong)]; [exact Read|].
        rewrite unit_shape in Role. cbn [kind NativeCxxUnits.unit_kind operand_of] in Role.
        destruct Wrong as [_ [NotSpan _]].
        change (NativeCxxUnits.parameter_role (role_of e) (NativeCxxUnits.ByValue ty) = Name) in Role.
        destruct ty, (role_of e); first [discriminate Role|exact (False_rect _ (NotSpan eq_refl))]. }
  clearbody ws. induction ws as [|u ws IH]; [intros;constructor|].
  cbn [changing]. destruct (kind u) eqn:Role, (spent u) eqn:Empty; try discriminate; intros Quiet.
  all: constructor; [exact (Each u (or_introl eq_refl) ltac:(congruence) Empty) |
      exact (IH (fun v H => Each v (or_intror H)) Quiet)].
Qed.

Lemma inspect_or_wrong : forall sc env es ms d s,
  let ws := prepared (value_unit refuse layout) ms (argument_operands sc env es) in
  changing ws = false -> Forall (NativeCxxReadOrder.inspection d s) ws \/ wrong_scalar sc env es ms d s.
Proof. intros sc env es ms d s ws H. left. exact (inspect_prepared sc env es ms d s H). Qed.

(* Any discrepancy before entry requires an invalid literal. *)
Theorem prepared_cases : forall A sc env es ms,
  let us := argument_operands sc env es in
  let ws := prepared (value_unit refuse layout) ms us in
  interfere ws = false -> forall order run, arranged A ws order run ->
  forall k d s, run k d s = argument_units refuse layout (Some ms) us k d s \/
  (concerned ws <= 1 /\ exists u, In u ws /\ kind u = Constant /\ always_bad u).
Proof.
  intros A sc env es ms us ws Quiet order run Plan k d s.
  rewrite argument_units_order. cbv zeta. fold ws. rewrite Quiet.
  destruct (le_dec (concerned ws) 1) as [Count|Many].
  - destruct (fixed_or_bad sc env es ms) as [Fixed|Bad]; [|right;now split].
    left. apply (NativeCxxSingleAction.single_action_order _ _ _ _ Plan).
    exact (at_most_one_action ws Count Fixed).
  - left. apply (NativeCxxReadOrder.inspect_order _ _ _ _ Plan).
    apply (inspect_prepared sc env es ms d s). fold ws.
    unfold interfere in Quiet. destruct (concerned ws) as [|[|]]; first [lia|exact Quiet].
Qed.

Theorem prepared_difference : forall A sc env es ms,
  let us := argument_operands sc env es in
  let ws := prepared (value_unit refuse layout) ms us in
  interfere ws = false -> forall order run, arranged A ws order run ->
  forall k d s, run k d s <> argument_units refuse layout (Some ms) us k d s ->
  (concerned ws <= 1 /\ exists u, In u ws /\ kind u = Constant /\ always_bad u) \/
  (2 <= concerned ws /\ changing ws = false /\ wrong_scalar sc env es ms d s).
Proof.
  intros A sc env es ms us ws Quiet order run Plan k d s Diff.
  destruct (prepared_cases A sc env es ms Quiet order run Plan k d s); [contradiction|now left].
Qed.

Corollary numbered_difference : forall sc env i es ms, modes env i es = Some ms ->
  let ws := prepared (value_unit refuse layout) ms (argument_operands sc env es) in
  interfere ws = false -> forall order run, arranged rv ws order run ->
  forall d s, run (call i) d s <> eval sc env (ECall (EFunction i) es) d s ->
  (concerned ws <= 1 /\ exists u, In u ws /\ kind u = Constant /\ always_bad u) \/
  (2 <= concerned ws /\ changing ws = false /\ wrong_scalar sc env es ms d s).
Proof.
  intros sc env i es ms Modes ws Quiet order run Plan d s.
  rewrite eval_numbered_call, Modes.
  exact (prepared_difference rv sc env es ms Quiet order run Plan (call i) d s).
Qed.

Lemma arranged_finished : forall A us order run, arranged A us order run ->
  forall k d s t v, run k d s = Some (Returned t v) ->
    exists q, in_turn false order (fun _ => ret v) d s = Some (Returned q v).
Proof.
  intros A us order run Plan. induction Plan as [|before u after rest sub Pick IH]; intros k d s t v Done.
  - now exists s.
  - unfold chain in Done. destruct (act u d s) as [[q x| | |]|] eqn:One; try discriminate Done.
    destruct (IH _ _ _ _ _ Done) as [z Next]. exists z.
    cbn [in_turn]. unfold chain at 1. now rewrite One.
Qed.

Lemma changing_permutation : forall us vs, Permutation us vs -> changing us = changing vs.
Proof.
  intros us vs P. induction P as [|u us vs P IH|u v us|us vs ws P IH Q J]; [reflexivity| | |congruence].
  - cbn [changing]. now rewrite IH.
  - cbn [changing]. destruct (kind u), (spent u), (kind v), (spent v); reflexivity.
Qed.

(* For every heap and every order, a quiet call returns exactly when the
   actual call does, with the same value, heap and counter. No premises about
   types, arity, successful initialization or the continuation are needed. *)
Theorem prepared_return : forall A sc env es ms,
  let us := argument_operands sc env es in
  let ws := prepared (value_unit refuse layout) ms us in
  interfere ws = false -> forall order run, arranged A ws order run ->
  forall k d s t v, run k d s = Some (Returned t v) <->
    argument_units refuse layout (Some ms) us k d s = Some (Returned t v).
Proof.
  intros A sc env es ms us ws Quiet order run Plan k d s t v.
  rewrite argument_units_order. cbv zeta. fold ws. rewrite Quiet.
  pose proof (arrangement_permutation _ _ _ _ Plan) as Perm.
  assert (Criteria : forall xs, Permutation xs ws -> forall K q x,
    @in_turn A false xs K d s = Some (Returned q x) ->
    run k d s = in_turn false ws k d s).
  { intros xs P K q x Done.
    destruct (finished_reads A xs K d s q x
      (Permutation_Forall (Permutation_sym P) (prepared_stable sc env es ms)) Done) as [Fixed Seen].
    unfold interfere in Quiet. destruct (concerned ws) as [|[|]] eqn:Count.
    1-2: apply (NativeCxxSingleAction.single_action_order _ _ _ _ Plan);
      apply at_most_one_action; [lia|exact (Permutation_Forall P Fixed)].
    apply (NativeCxxReadOrder.inspect_order _ _ _ _ Plan).
    exact (Permutation_Forall P (Seen (eq_trans (changing_permutation xs ws P) Quiet))). }
  split; intros Done.
  - destruct (arranged_finished _ _ _ _ Plan _ _ _ _ _ Done) as [q All].
    rewrite <- (Criteria _ Perm (fun _ => ret v) q v All). exact Done.
  - rewrite (Criteria _ (Permutation_refl ws) k t v Done). exact Done.
Qed.

Corollary numbered_return : forall sc env i es ms, modes env i es = Some ms ->
  let ws := prepared (value_unit refuse layout) ms (argument_operands sc env es) in
  interfere ws = false -> forall order run, arranged rv ws order run ->
  forall d s t v, run (call i) d s = Some (Returned t v) <->
    eval sc env (ECall (EFunction i) es) d s = Some (Returned t v).
Proof.
  intros sc env i es ms Modes ws Quiet order run Plan d s t v.
  rewrite eval_numbered_call, Modes.
  exact (prepared_return rv sc env es ms Quiet order run Plan (call i) d s t v).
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
