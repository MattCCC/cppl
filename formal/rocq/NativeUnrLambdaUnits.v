(* A lambda with competing parameters takes either references only,
   or a reference and an integer. When the first operand just hands
   over a place, the bind before the integer observes it without
   changing the store, the clock or the policy. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxInteger NativeCxxMachine NativeCxxParser NativeKernelCallSites NativeCxxSemantics NativeCxxOperands NativeCxxOrder
  NativeCxxOrderBridge NativeCxxTyping NativeCxxPermutations NativeKernelProgram NativeKernelSourceDispatch
  NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrRun
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrIntegrated NativeUnrIntegratedOrder NativeUnrIntegratedParameters NativeUnrArgumentPositions
  NativeUnrCallCoverage NativeUnrIntegratedExecution.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrMarks NativeUnrOrder
  NativeUnrEveryPlatform NativeUnrProgram NativeUnrCalls NativeUnrBufferSource NativeUnrHost NativeCxxUnits NativeUnrParameterOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module U := NativeCxxUnits.
Module D := NativeUnrParameterOrder.
Local Abbreviation eval_at := (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks).
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation run E rho c K own h := (Within point (E,(rho,PRunning c K own h))).

Definition attached (self : bool) sc rk ps b ls p t loc :=
  (par_name p,LRef t loc) ::
  (if self then ("self",LFun (Lambda self sc rk ps b ls))::ls else ls).

Definition supply names global layout tables marks sc rk b q j env (r : rv) : L.prog rv := fun ret =>
  T.on_hand layout None (U.ByValue (RInt j)) r
    (fun w => match w with
      | RVal v => Begin v (fun a =>
          T.body_in names global layout tables marks sc rk b ((par_name q,LObj (RInt j) a)::env) (fun x => Leave (ret x)))
      | _ => Stuck Construct end).

Local Abbreviation provision := (supply kernel_names kernel_global kernel_layout kernel_tables kernel_marks).

Definition delivered g r a c :=
  forall prior i sigma pi es E rho K own h ret,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (run E rho (Apply g [r;a] ret) K own h) ->
  let fs := es ++ [NativeUnrTarget.Action Control; NativeUnrTarget.Action Access] in
  let z := run E rho c (Caller ret :: K) own h in
  NativeUnrTarget.path H s fs z /\ finished prior (symbol i) i sigma pi fs z.

Local Opaque kernel_names kernel_tables kernel_marks kernel_global kernel_layout kernel_functions.
Local Opaque T.body_in L.into.

Local Lemma inspected : forall prior i sigma pi es E rho K own h loc (check : value -> bool) (c : L.prog rv),
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (run E rho
    (Peek loc (fun v => (if check v then c else L.fault Construct) Return)) K own h) ->
  NativeUnrTarget.path H s (es ++ [NativeUnrTarget.Action Access]) (run E rho (c Return) K own h).
Proof.
  intros prior i sigma pi es E rho K own h loc check c H s Start Here.
  pose proof (fun e z => client_step prior _ _ _ _ _ e z Start Here) as Next.
  unfold stepP, advance, ppace in Next. cbn [fst snd pstep pperform parranges] in Next.
  destruct (whole own loc).
  { exfalso. exact (proj1 (Next _ _ eq_refl)). }
  destruct (resolve NativeUnrBufferSource.kernel_anatomy own h loc) as [l|].
  2: { exfalso. exact (proj1 (Next _ _ eq_refl)). }
  destruct (spot_fetch h l) as [v|].
  2: { exfalso. exact (proj1 (Next _ _ eq_refl)). }
  destruct (check v).
  - exact (proj2 (Next _ _ eq_refl)).
  - exfalso. exact (proj1 (client_step prior _ _ _ _ _ (Fault Construct) (E,(rho,PStopped Undefined))
      Start (proj2 (Next _ _ eq_refl)) eq_refl)).
Qed.

Local Lemma through_reference : forall prior i sigma pi es E rho K own h
    (mark : option string) t loc (proceed : place -> L.prog rv),
  t <> RAny ->
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (run E rho
    (match mark with
      | Some _ => T.bind_present kernel_layout t (RLoc loc) proceed
      | None => L.bind_reference kernel_layout t (RLoc loc) proceed end Return)
      K own h) ->
  NativeUnrTarget.path H s (es ++ [NativeUnrTarget.Action Access])
    (run E rho (proceed loc Return) K own h).
Proof.
  intros prior i sigma pi es E rho K own h mark t loc proceed Non H s Start Enter.
  destruct mark.
  - assert (Bind : T.bind_present kernel_layout t (RLoc loc) proceed =
        L.sequel (L.anchor loc) (fun _ => proceed loc)).
    { destruct t; try contradiction; reflexivity. }
    rewrite Bind in Enter.
    pose proof (fun e z => client_step prior _ _ _ _ _ e z Start Enter) as Next.
    unfold stepP, advance, ppace in Next. cbn [L.anchor L.sequel fst snd pstep pperform parranges] in Next.
    destruct (lookup (root loc) (memory (client h))) as [c|]; [destruct (current loc c)|].
    + exact (proj2 (Next _ _ eq_refl)).
    + exfalso. exact (proj1 (Next _ _ eq_refl)).
    + exfalso. exact (proj1 (Next _ _ eq_refl)).
  - assert (Bind : L.bind_reference kernel_layout t (RLoc loc) proceed =
      L.sequel (L.peek loc) (fun v =>
        if has_type t v || match v with VMoved => true | _ => false end then proceed loc else L.fault Construct)).
    { destruct t; try contradiction; reflexivity. }
    rewrite Bind in Enter.
    exact (inspected prior _ _ _ _ _ _ _ _ _ loc
      (fun v => has_type t v || match v with VMoved => true | _ => false end)
      (proceed loc) Start Enter).
Qed.

Local Lemma enter_place : forall N global layout tables marks self sc rk p q b ls t j loc a,
  is_reference (par_type p) = true -> resolved N sc (par_type p) = Some t ->
  is_reference (par_type q) = false -> resolved N sc (par_type q) = Some (RInt j) ->
  let ps := [p;q] in let g := Lambda self sc rk ps b ls in
  let next := fun z => supply N global layout tables marks sc rk b q j (attached self sc rk ps b ls p t z) a in
  T.lambda_body N global layout tables marks g [RLoc loc;a] =
    (match NativeUnrMarks.named_class (NativeUnrMarks.mk_classes marks) (par_type p) with
    | Some _ => T.bind_present layout t (RLoc loc) next
    | None => L.bind_reference layout t (RLoc loc) next end Return).
Proof.
  intros * Ref Ty Value Int ps g next.
  cbn [T.lambda_body T.lambda_program g ps T.bind_params].
  unfold T.declare. rewrite Ty,Ref,Int,Value. reflexivity.
Qed.

Local Lemma open_step : forall prior i sigma pi es E rho K own h g args ret,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (run E rho (Apply g args ret) K own h) ->
  NativeUnrTarget.path H s (es ++ [NativeUnrTarget.Action Control])
    (run E rho (kernel_open g args) (Caller ret :: K) own h).
Proof.
  intros prior i sigma pi es E rho K own h g args ret H s Start Path.
  rewrite <- NativeUnrCalls.same_opened.
  exact (proj2 (client_step prior _ _ _ _ _ (NativeUnrTarget.Action Control)
    (E,(rho,PRunning (NativeUnrHost.opened captured g args) (Caller ret :: K) own h)) Start Path eq_refl)).
Qed.

Local Lemma open_reference : forall g loc a (mark : option string) t (proceed : place -> L.prog rv),
  t <> RAny ->
  kernel_open g [RLoc loc;a] =
    (match mark with
      | Some _ => T.bind_present kernel_layout t (RLoc loc) proceed
      | None => L.bind_reference kernel_layout t (RLoc loc) proceed end Return) ->
  delivered g (RLoc loc) a (proceed loc Return).
Proof.
  intros g loc a mark t proceed Non Eq prior i sigma pi es E rho K own h ret H s Start Path.
  pose proof (open_step prior _ _ _ _ _ _ _ _ _ _ _ _ Start Path) as Enter.
  rewrite Eq in Enter.
  replace (es ++ [NativeUnrTarget.Action Control; NativeUnrTarget.Action Access]) with
    ((es ++ [NativeUnrTarget.Action Control]) ++ [NativeUnrTarget.Action Access]) by now rewrite <- app_assoc.
  pose proof (through_reference prior _ _ _ _ _ _ _ _ _ mark t loc proceed Non Start Enter) as Run.
  exact (conj Run (proj2 (execute prior) _ _ _ _ _ _ Start Run)).
Qed.

Local Lemma through_place : forall self sc rk p q b ls t j loc a,
  is_reference (par_type p) = true -> resolved kernel_names sc (par_type p) = Some t ->
  t <> RAny ->
  is_reference (par_type q) = false -> resolved kernel_names sc (par_type q) = Some (RInt j) ->
  let ps := [p;q] in let g := Lambda self sc rk ps b ls in
  delivered g (RLoc loc) a (provision sc rk b q j (attached self sc rk ps b ls p t loc) a Return).
Proof.
  intros self sc rk p q b ls t j loc a Ref Ty Non Value Int ps g.
  exact (open_reference g loc a
    (NativeUnrMarks.named_class (NativeUnrMarks.mk_classes kernel_marks) (par_type p)) t
    (fun z => provision sc rk b q j (attached self sc rk ps b ls p t z) a) Non
    (enter_place kernel_names kernel_global kernel_layout kernel_tables kernel_marks self sc rk
      p q b ls t j loc a Ref Ty Value Int)).
Qed.

Local Transparent L.into.
Definition immediate sc q j a :=
  exists w, T.on_hand kernel_layout None (U.ByValue (RInt j)) a = L.done w /\
  forall X env k, @T.declare kernel_names kernel_layout kernel_marks X sc
         (par_type q) (par_name q) a env k =
    @T.declare kernel_names kernel_layout kernel_marks X sc (par_type q) (par_name q) w env k.

Local Lemma scalar : forall sc q j k z,
  is_reference (par_type q) = false -> resolved kernel_names sc (par_type q) = Some (RInt j) ->
  immediate sc q j (RVal (VInt k z)).
Proof.
  intros * Value Ty. exists (RVal (VInt j (convert j z))). split; [reflexivity|].
  intros X env h. unfold T.declare. rewrite Ty,Value.
  assert (I : forall k x, L.into kernel_layout (RInt j) (RVal (VInt k x)) = L.done (VInt j (convert j x)))
    by (intros; reflexivity).
  rewrite !I, U.convert_idem. reflexivity.
Qed.

Local Transparent kernel_names kernel_tables kernel_marks kernel_global kernel_layout kernel_functions.
Local Definition signature sc ps :=
  match ps with
  | [p;q] =>
    is_reference (par_type p) &&
    match resolved kernel_names sc (par_type p) with None | Some RAny => false | _ => true end &&
    negb (is_reference (par_type q)) &&
    match resolved kernel_names sc (par_type q) with Some (RInt _) => true | _ => false end
  | _ => false end.

Definition effective ps :=
  match ps with
  | Param _ x :: qs => if String.eqb x "self" then qs else ps
  | _ => ps end.

Local Definition local_name sc x :=
  negb (String.eqb x "std::is_same_v") &&
  negb (existsb (fun f => String.eqb (fld_name f) x) (fields_of_class kernel_names (sc_class sc))) &&
  match enumerator kernel_names sc x, scoped_lookup kernel_global sc x with
  | None,None => true | _,_ => false end.
Local Definition local_field sc e :=
  match e with
  | EMember (EId x _) m => local_name sc x &&
    match intern kernel_names m with Some _ => negb (member_of m (reference_fields kernel_tables)) | _ => false end
  | _ => false end.
Local Definition numeric sc e :=
  match e with
  | EInt _ _ => true
  | EBin BAdd (EId x _) (EInt _ _) => local_name sc x
  | _ => false end.
Local Definition literal e :=
  match e with EInt z suf => match literal_value z suf with Some _ => true | _ => false end | _ => false end.
Local Definition role e := T.operand_of e false (L.fault Control).
Local Definition appropriate sc args :=
  match args with
  | [a;b] => NativeUnrProgram.keeps a && NativeUnrProgram.keeps b && (local_field sc a || numeric sc b) &&
    (L.interfere [role a;role b] || literal b || (local_field sc a && local_field sc b))
  | _::_::_ => false
  | _ => true end.
Local Definition supported sc e :=
  match e with
  | ELambda _ ps _ _ =>
    let qs := effective ps in
    match qs with
    | _::_::_ => forallb (fun p => is_reference (par_type p)) qs || signature sc qs
    | _ => true end
  | ECall (EId x _) es =>
    is_library x || forallb (appropriate sc)
      (retained (filter (fun a => match a with EId y _ => negb (String.eqb x y) | _ => true end) es))
  | _ => true end.

Local Lemma all_supported : forallb (fun row => let f := snd row in
  forallb (supported (scope_of f)) (text f)) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma at_source : forall j f e, In (j,f) kernel_functions ->
  In e (text f) -> supported (scope_of f) e = true.
Proof.
  intros * Fn Site. pose proof (proj1 (forallb_forall _ _) all_supported _ Fn) as All.
  exact (proj1 (forallb_forall _ _) All _ Site).
Qed.

Local Lemma named : forall sc ls x ts, local_name sc x = true ->
  eval_at sc ls (EId x ts) = L.fault Control \/
  exists p, eval_at sc ls (EId x ts) = L.done (RLoc p).
Proof.
  intros * Name. unfold local_name in Name.
  apply andb_true_iff in Name as [Left Global].
  apply andb_true_iff in Left as [NotType Field]. apply negb_true_iff in NotType,Field.
  cbn [T.eval]. rewrite NotType. unfold T.variable_named. rewrite Field.
  destruct (enumerator kernel_names sc x), (scoped_lookup kernel_global sc x); try discriminate Global.
  destruct (assoc x ls) as [[]|]; first [now left|right; eexists; reflexivity].
Qed.

Local Lemma silent_left : forall sc ls e, local_field sc e = true ->
  eval_at sc ls e = L.fault Control \/ exists p, eval_at sc ls e = L.done (RLoc p).
Proof.
  intros sc ls e Quiet. destruct e; try discriminate Quiet. destruct e; try discriminate Quiet.
  apply andb_true_iff in Quiet as [Here Field].
  match type of Field with context [intern kernel_names ?m] => destruct (intern kernel_names m) as [f|] eqn:Found end; [|discriminate Field].
  apply negb_true_iff in Field.
  match goal with |- context [EMember (EId ?x ?ts) _] =>
    destruct (named sc ls x ts Here) as [Fault|[loc Good]] end.
  - left. cbn [T.eval] in Fault |- *. now rewrite Fault.
  - right. cbn [T.eval] in Good |- *. rewrite Good, Found, Field. eexists. reflexivity.
Qed.

Local Lemma numeral : forall sc ls e, numeric sc e = true ->
  forall (P : command -> Prop) h,
  (forall op, P (Stuck op)) ->
  (forall p k, (forall v, P (k v)) -> P (Load p k)) ->
  (forall k z, P (h (RVal (VInt k z)))) ->
  P (eval_at sc ls e h).
Proof.
  intros sc ls e Good P h Bad Read Done. destruct e; try discriminate Good.
  - cbn [T.eval L.given L.sequel].
    match goal with |- context [literal_value ?z ?s] =>
      destruct (literal_value z s) as [v|] eqn:Lit end; [|apply Bad].
    destruct (argument_integer _ _ _ Lit) as [k ->]. apply Done.
  - match goal with |- context [EBin ?op _ _] => destruct op end; try discriminate Good.
    destruct e1; try discriminate Good. destruct e2; try discriminate Good.
    match goal with |- context [EId ?x ?ts] =>
      destruct (named sc ls x ts Good) as [Fault|[loc Ready]] end.
    + cbn [T.eval] in Fault |- *. rewrite Fault. apply Bad.
    + cbn [T.eval] in Ready |- *. rewrite Ready.
      cbn [T.operand_of role_of names_object L.interfere L.concerned L.kind].
      apply Read. intros v. cbn [L.sequel L.given].
      match goal with |- context [literal_value ?z ?s] =>
        destruct (literal_value z s) as [w|] eqn:Lit end; [|apply Bad].
      destruct (argument_integer _ _ _ Lit) as [k ->].
      destruct v; try apply Bad. cbv beta iota delta [L.given L.read L.done L.sequel L.binary L.integer].
      match goal with |- context [arith ?op ?l ?x ?r ?y] =>
        destruct (arith op l x r y) as [[k' z']|]; [apply Done|apply Bad] end.
Qed.

Local Lemma applicable : forall j f x ts es ls g, In (j,f) kernel_functions ->
  In (ECall (EId x ts) es) (text f) ->
  is_library x = false -> assoc x ls = Some (LFun g) ->
  appropriate (scope_of f) (D.source_args ls es) = true.
Proof.
  intros * Fn Site Name Bound. pose proof (at_source _ _ _ Fn Site) as Here.
  cbn [supported] in Here. rewrite Name in Here. cbn [orb] in Here.
  apply (proj1 (forallb_forall _ _) Here).
  clear - Bound. induction es as [|e es IH]; [now left|].
  cbn [filter]. unfold D.source_args in *. cbn [filter] in *.
  destruct e; try (apply in_map; exact IH).
  destruct (String.eqb_spec x s) as [<-|Other].
  - cbn [filter T.drops_self]. now rewrite Bound.
  - cbn [negb retained]. apply in_or_app. cbn [filter].
    destruct (T.drops_self ls (EId s l)); [now left|right; now apply in_map].
Qed.

(* Include the declaration as seen by exec_stmt: only a first parameter
   named self is rebound to the closure. *)
Local Lemma parameters : forall j f cap ps r b, In (j,f) kernel_functions ->
  In (ELambda cap ps r b) (text f) ->
  let qs := effective ps in
  List.length qs < 2 \/
  (forall p, In p qs -> is_reference (par_type p) = true) \/
  exists p q t k, qs = [p;q] /\ is_reference (par_type p) = true /\
    resolved kernel_names (scope_of f) (par_type p) = Some t /\ t <> RAny /\
    is_reference (par_type q) = false /\ resolved kernel_names (scope_of f) (par_type q) = Some (RInt k).
Proof.
  intros * Fn Site qs. pose proof (at_source _ _ _ Fn Site) as Here.
  cbn [supported] in Here. fold qs in Here.
  destruct qs as [|p [|q ps']]; try (left; cbn [List.length]; lia).
  right. apply orb_true_iff in Here as [Refs|Pair].
  - left. exact (proj1 (forallb_forall _ _) Refs).
  - right. destruct ps'; [|discriminate Pair]. cbn [signature] in Pair.
    apply andb_true_iff in Pair as [Left Right]. apply andb_true_iff in Left as [PT V].
    apply andb_true_iff in PT as [P T]. apply negb_true_iff in V.
    destruct (resolved _ _ (par_type p)) as [t|] eqn:Ty; [|discriminate T].
    destruct (resolved _ _ (par_type q)) as [u|] eqn:Int; [|discriminate Right].
    destruct u; try discriminate Right.
    exists p,q,t. eexists. repeat split; try eassumption. intros ->. discriminate T.
Qed.

Local Abbreviation unit_at sc ls e :=
  (T.operand_of e (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls e)
     (eval_at sc ls e)).
Local Lemma quiet : forall sc ls a b,
  appropriate sc [a;b] = true ->
  let ws := [unit_at sc ls a;unit_at sc ls b] in
  L.interfere ws = false ->
  forall order, Permutation order (indexed 0 ws) -> forall k ret,
  NativeUnrOrder.arrangement ws order (A:=rv) k ret = L.in_turn ws k ret.
Proof.
  intros * Good ws Still order Perm k ret.
  apply andb_true_iff in Good as [_ Rest].
  change (L.interfere [role a;role b] = false) in Still.
  rewrite Still in Rest. cbn [orb] in Rest.
  unfold ws in *. cbn [indexed] in Perm.
  destruct (Permutation_length_2_inv (Permutation_sym Perm)) as [-> | ->]; [reflexivity|].
  cbn [NativeUnrOrder.arrangement L.each L.in_turn L.sequel L.act T.operand_of].
  apply orb_true_iff in Rest as [Constant|Pair].
  - destruct b; try discriminate Constant. unfold literal in Constant.
    match type of Constant with context [literal_value ?z ?s] =>
      destruct (literal_value z s) as [v|] eqn:Lit end; [|discriminate].
    cbn [T.eval]. rewrite Lit. reflexivity.
  - apply andb_true_iff in Pair as [A B].
    destruct (silent_left sc ls a A) as [One|[p One]];
    destruct (silent_left sc ls b B) as [Two|[q Two]]; rewrite One,Two; reflexivity.
Qed.

Definition initialization self sc rk p q b env t j r a :=
  immediate sc q j a \/ exists loc, r = RLoc loc /\
    let ps := [p;q] in let g := Lambda self sc rk ps b env in
    delivered g r a (provision sc rk b q j (attached self sc rk ps b env p t loc) a Return).

Local Lemma positioned : forall self sc rk p q b env t j ls x y,
  is_reference (par_type p) = true -> resolved kernel_names sc (par_type p) = Some t ->
  t <> RAny ->
  is_reference (par_type q) = false -> resolved kernel_names sc (par_type q) = Some (RInt j) ->
  appropriate sc [x;y] = true ->
  let g := Lambda self sc rk [p;q] b env in let ws := [unit_at sc ls x;unit_at sc ls y] in
  forall order, Permutation order (indexed 0 ws) -> forall ret (P : command -> Prop),
    (forall op, P (Stuck op)) ->
    (forall a k, (forall v, P (k v)) -> P (Load a k)) ->
    (forall e k, In e [x;y] -> (forall r, P (k r)) -> P (eval_at sc ls e k)) ->
    (forall r a, initialization self sc rk p q b env t j r a -> P (Apply g [r;a] ret)) ->
    P (NativeUnrOrder.arrangement ws order (T.apply g) ret).
Proof.
  intros * Ref Ty Non Val Int Good g ws order Perm ret P Bad Read Eval Last.
  set (R := fun n r => match n with
    | O => local_field sc x = true -> exists loc, r = RLoc loc
    | S _ => numeric sc y = true -> immediate sc q j r end).
  assert (Check : checked_positions R P (indexed 0 ws)).
  { intros n u [One|[One|[]]]; injection One as <- <-; intros k K; cbn [L.act T.operand_of].
    - destruct (local_field sc x) eqn:Field.
      + destruct (silent_left _ ls _ Field) as [->|[loc ->]]; [apply Bad|apply K; intros _; now exists loc].
      + apply Eval; [now left|]. intros r. apply K. unfold R. congruence.
    - destruct (numeric sc y) eqn:Number.
      + apply (numeral _ _ _ Number P k Bad Read). intros l z. apply K. intros _.
        exact (scalar _ _ _ _ _ Val Int).
      + apply Eval; [right; now left|]. intros a. apply K. unfold R. congruence. }
  destruct (each_order_chosen _ _ _ Perm) as [code Index]. rewrite indexed_length in Index.
  unfold NativeUnrOrder.arrangement. rewrite <- Index.
  apply (any_positions R P rv code ws (T.apply g) ret (Bad Control) Check).
  intros [|r [|a [|v rest]]] Len Ready; try discriminate Len.
  apply Last. destruct Ready as [First [Second _]].
  apply andb_true_iff in Good as [Types _]. apply andb_true_iff in Types as [_ Either].
  apply orb_true_iff in Either as [Place|Number]; [|left; exact (Second Number)].
  destruct (First Place) as [loc ->]. right. exists loc. split; [reflexivity|].
  exact (through_place _ _ _ _ _ _ _ _ _ _ _ Ref Ty Non Val Int).
Qed.

Definition ordered_callback sc ls x y g :=
  let ws := [unit_at sc ls x;unit_at sc ls y] in
  let asks := L.interfere ws in
  forall prior i sigma pi es E rho K own h ret,
    let H := integrated prior in
    start H source_octets (symbol i) (launch i sigma pi) ->
    NativeUnrTarget.path H (launch i sigma pi) es
      (run E rho (L.operands false ws (T.apply g) ret) K own h) ->
    forall order, Permutation order (indexed 0 ws) ->
    exists t init label, let j := ordered_call i t in let s := launch j init label in
      (forall n, asks = false \/ n <> next (client h) -> t n = turn (environment i) n) /\
      start H source_octets (symbol i) s /\
      completes H (NativeUnrEveryPlatform.answered j label) s /\
      let fs := if asks then es ++ [Tick] else es in
      let z := run (turning E t) rho (NativeUnrOrder.arrangement ws order (T.apply g) ret)
                 K own (if asks then ticked h else h) in
      NativeUnrTarget.path H s fs z /\ finished prior (symbol i) j init label fs z.

Local Lemma select_order : forall sc ls x y g, appropriate sc [x;y] = true ->
  ordered_callback sc ls x y g.
Proof.
  intros sc ls x y g Good. cbv beta delta [ordered_callback]. intros ws asks prior i sigma pi es E rho K own h ret H Start Path order Perm.
  unfold L.operands in Path. fold asks in Path.
  destruct asks eqn:Ask.
  - assert (Free : existsb L.spends ws = false).
    { apply andb_true_iff in Good as [G _]. apply andb_true_iff in G as [Kept _].
      apply andb_true_iff in Kept as [A B]. unfold NativeUnrProgram.keeps in A,B.
      unfold ws. cbn [existsb L.spends T.operand_of].
      destruct (moved_names x), (moved_names y); try discriminate; reflexivity. }
    rewrite Free in Path.
    destruct (every_order prior _ _ _ _ _ _ _ _ _ rv ws (T.apply g) ret false Start Path order Perm)
      as (t & init & label & Keep & Begin & Done & Walk).
    exists t,init,label. cbv zeta. split; [intros n [Bad|Other]; [discriminate|apply Keep; now right]|].
    exact (conj Begin (conj Done (conj Walk (proj2 (execute prior) _ _ _ _ _ _ Begin Walk)))).
  - rewrite (quiet _ _ _ _ Good Ask order Perm). cbn [andb] in Path.
    destruct (reschedule prior _ _ _ _ _ _ _ _ _ _ Start Path (turn (environment i)) rho
      ltac:(intros; reflexivity)) as (init & label & Begin & Done & Walk & _).
    exists (turn (environment i)),init,label. exact (conj (fun _ _ => eq_refl) (conj Begin (conj Done
      (conj Walk (proj2 (execute prior) _ _ _ _ _ _ Begin Walk))))).
Qed.

(* All direct lambda calls of the kernel, with the recursive self
   removed by the very environment from which the call is made. *)
Theorem callback_orders : forall f n cap ps r b self rk env x ts es ls,
  In (n,f) kernel_functions ->
  In (ELambda cap ps r b) (text f) ->
  In (ECall (EId x ts) es) (text f) -> is_library x = false ->
  let sc := scope_of f in let qs := effective ps in
  let g := Lambda self sc rk qs b env in
  assoc x ls = Some (LFun g) ->
  let args := D.source_args ls es in
  List.length qs < 2 \/
  (forall p, In p qs -> is_reference (par_type p) = true) \/
  List.length args < 2 \/
  exists p q t j u v,
    qs = [p;q] /\ args = [u;v] /\
    is_reference (par_type p) = true /\ resolved kernel_names sc (par_type p) = Some t /\
    is_reference (par_type q) = false /\ resolved kernel_names sc (par_type q) = Some (RInt j) /\
    let ws := roles sc ls es in
    ws = [unit_at sc ls u;unit_at sc ls v] /\
    eval_at sc ls (ECall (EId x ts) es) = L.operands false ws (T.apply g) /\
    ordered_callback sc ls u v g /\
    forall order, Permutation order (indexed 0 ws) -> forall ret (P : command -> Prop),
      (forall op, P (Stuck op)) ->
      (forall a k, (forall w, P (k w)) -> P (Load a k)) ->
      (forall e k, In e args -> (forall w, P (k w)) -> P (eval_at sc ls e k)) ->
      (forall a z, initialization self sc rk p q b env t j a z -> P (Apply g [a;z] ret)) ->
      P (NativeUnrOrder.arrangement ws order (T.apply g) ret).
Proof.
  intros f n cap ps r b self rk env x ts es ls Fn Decl Call Local sc qs g Bound args.
  destruct (parameters _ _ _ _ _ _ Fn Decl) as [Few|[Refs|(p & q & t & j & Params & Ref & Ty & Known & Value & Int)]].
  - now left.
  - right. now left.
  - right. right. pose proof (applicable _ _ _ _ _ _ _ Fn Call Local Bound) as Good.
    fold sc args in Good. fold qs in Params.
    assert (Roles : roles sc ls es = map (fun e => unit_at sc ls e) args).
    { unfold roles. now rewrite roles_filter. }
    destruct args as [|u [|v [|w rest]]]; try (left; cbn [List.length]; lia); [|discriminate Good].
    right. exists p,q,t,j,u,v. split; [exact Params|]. split; [reflexivity|].
    split; [exact Ref|]. split; [exact Ty|]. split; [exact Value|]. split; [exact Int|].
    intros ws. split; [exact Roles|]. split.
    + cbn [T.eval]. now rewrite Bound.
    + split; [now apply select_order|].
      unfold ws. rewrite Roles. unfold g. rewrite Params.
      exact (positioned self sc rk p q b env t j ls u v Ref Ty Known Value Int Good).
Qed.
