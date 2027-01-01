(* Ring addition and its finite helper graph. The reflected checks inspect
   captured syntax, while the conclusion covers every operand order and
   every execution length. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeCxxOperands NativeCxxOrder
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessBuiltins NativeUnrBufferAccessNames
  NativeUnrBufferAccessIndirect NativeUnrBufferAccessSelfReturn NativeUnrBufferAccessSpecial
  NativeUnrBufferAccessPlans NativeUnrBufferAccessBinding NativeUnrBufferAccessPrograms
  NativeUnrBufferDirect NativeUnrBufferAccessMaps
  NativeUnrBufferAccessFrame NativeUnrBufferAccessRing.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrCalls NativeUnrBufferEmplace
  NativeUnrBufferUpdateDeclaration.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Em := NativeUnrBufferEmplace.
Local Abbreviation sum_marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables sum_marks).
Local Abbreviation execute :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables sum_marks).

(* Each function may call only earlier entries. *)
Definition number_sites := [495;501;500;504;505;506;277;281;278;280;282]%positive.
Definition binder_form N M sc p :=
  match resolved N sc (par_type p), named_class (mk_classes M) (par_type p) with
  | Some t,None => local_type_ok t && (negb (is_reference (par_type p)) || String.eqb (par_name p) "type")
  | _,_ => false end.
Definition syntax prior sc := term 16 prior sc.
Definition returning sc e :=
  match e with EId x _ => negb (given_here sum_marks sc x) | _ => true end.
Definition sum_decl sc t e :=
  match resolved kernel_names sc t with
  | Some (RInt _) => negb (is_reference t) && match e with EInt _ _ => true | _ => false end
  | _ => false end.
(* Keep resolution of local declaration types out of the statement induction. *)
Fixpoint block_form (decl : scope -> cty -> expr -> bool) prior sc s :=
  match s with
  | SSkip => true
  | SSeq a b => block_form decl prior sc a && block_form decl prior sc b
  | SBlock a => block_form decl prior sc a
  | SDecl t x (IEq e) => decl sc t e && syntax prior sc AsValue e
  | SReturn (Some e) => returning sc e && syntax prior sc AsValue e
  | SIf _ SSkip (CExpr e) a b =>
      syntax prior sc AsTest e && block_form decl prior sc a && block_form decl prior sc b
  | _ => false end.
Definition block := block_form sum_decl.
Definition returning_type h t :=
  if Pos.eqb h 282 then owner_type t
  else if helper_mode h then match t with RInt _ => true | _ => false end
  else true.
Definition checked_function prior h f :=
  let sc := scope_of f in
  String.eqb (fn_class f) "" && negb (fn_noexcept f) &&
  forallb (fun d => match d with None => true | _ => false end) (fn_defaults f) &&
  forallb (binder_form kernel_names sum_marks sc) (fn_params f) &&
  match fn_body f, kind_of kernel_names sc (fn_return f) with
  | Some s,Some (ByValue t) => value_type_ok t && returning_type h t && block prior sc s
  | _,_ => false end.
Fixpoint closed_calls prior rest :=
  match rest with
  | [] => true
  | h::tail =>
      match kernel_function h with
      | Some f => checked_function prior h f && closed_calls (h::prior) tail
      | None => false end
  end.
Theorem captured_numbers : closed_calls [] number_sites = true.
Proof. vm_compute. reflexivity. Qed.

Section Sum.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n b : nat.
Variable q : place.
Variable j : nat.
Local Abbreviation run := (keeps_slot i a n b q j).
Local Abbreviation arg := (argument i a b).
Local Abbreviation good := (working i a b).
Local Abbreviation fresh := (younger i a b).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation valid := (fixed_value i a).
Local Abbreviation calls := (helper i a n b q j).
Local Abbreviation code := (checks i a n b q j).
Local Abbreviation outcome := (reply i a b).
Definition returns u c :=
  match c with
  | CReturn (RVal v) => valid u v
  | CReturn _ => False
  | _ => True end.

Lemma working_add : forall env x l, good env ->
  (match l with LObj _ p => fresh p | LRef _ p => x = "type" /\ reads p | _ => False end) ->
  good ((x,l)::env).
Proof.
  intros * Env Local y u. cbn [assoc].
  destruct (String.eqb_spec y x) as [->|]; [intro Eq; injection Eq as <-; exact Local|apply Env].
Qed.


Lemma parameter_form : forall N la M sc digit t p r env (body : links -> L.prog rv),
  resolved N sc (par_type p) = Some t ->
  named_class (mk_classes M) (par_type p) = None -> local_type_ok t = true ->
  Text.declare_handed N la M sc digit (par_type p) (par_name p) r env body =
  if is_reference (par_type p)
  then L.bind_reference la t r (fun x => body ((par_name p,LRef t x)::env))
  else L.sequel (L.into la t r) (fun v =>
      L.with_cell v (fun x => body ((par_name p,LObj t x)::env))).
Proof.
  intros * Ty Class Local. unfold Text.declare_handed,Text.declare.
  rewrite Ty,Class. destruct t; try discriminate Local; destruct digit, r; reflexivity.
Qed.

Lemma parameter_body : forall p r env (body : links -> L.prog rv) Q t,
  local_type_ok t = true -> (negb (is_reference (par_type p)) || String.eqb (par_name p) "type") = true ->
  arg r -> good env -> (forall ls, good ls -> run (body ls) Q) ->
  run (if is_reference (par_type p)
  then L.bind_reference kernel_layout t r (fun x => body ((par_name p,LRef t x)::env))
  else L.sequel (L.into kernel_layout t r) (fun v =>
      L.with_cell v (fun x => body ((par_name p,LObj t x)::env)))) Q.
Proof.
  intros * Local Name R Env More.
  assert (Val : value_type_ok t = true) by (destruct t; first [exact Local|reflexivity]).
  destruct (is_reference _) eqn:Ref.
  - cbn [negb orb] in Name. apply String.eqb_eq in Name.
    assert (Finish : forall x, reads x ->
      run (body ((par_name p,LRef t x)::env)) Q).
    { intros x Read. apply More,working_add; [exact Env|now split]. }
    destruct r as [v|x|x].
    + eapply frame_bind; [apply frame_init; [exact Val|exact R]|].
      intros w Fixed. apply frame_cell; [exact (proj1 Fixed)|exact (fixed_short _ _ _ _ Local Fixed)|].
      intros x H. apply Finish,writable_read. exact (proj1 H).
    + cbn [L.bind_reference]. destruct t; try discriminate Local.
      all: eapply frame_bind; [apply frame_peek; exact R|]; intros v _;
        destruct (_ || _); [apply Finish; exact R|apply frame_fault].
    + assert (Read := writable_read i a _ (proj1 R)).
      cbn [L.bind_reference]. destruct t; try discriminate Local.
      all: eapply frame_bind; [apply frame_peek; exact Read|]; intros v _;
        destruct (_ || _); [apply Finish; exact Read|apply frame_fault].
  - eapply frame_bind; [exact (frame_into i a n b q j _ _ Val R)|].
    intros w Fixed. apply frame_cell; [exact (proj1 Fixed)|exact (fixed_short _ _ _ _ Local Fixed)|].
    intros x X. apply More,working_add; [exact Env|exact X].
Qed.

Lemma binding_type : forall N M sc p, binder_form N M sc p = true ->
  exists t, resolved N sc (par_type p) = Some t /\
  named_class (mk_classes M) (par_type p) = None /\ local_type_ok t = true /\
  (negb (is_reference (par_type p)) || String.eqb (par_name p) "type") = true.
Proof.
  intros *; unfold binder_form.
  generalize (resolved N sc (par_type p)), (named_class (mk_classes M) (par_type p)).
  intros [t|] [c|] Bind; try discriminate.
  exists t. split; [reflexivity|]. split; [reflexivity|apply andb_prop; exact Bind].
Qed.

Lemma parameter_checked : forall N M sc p r env (body : links -> L.prog rv) Q digit,
  binder_form N M sc p = true -> arg r -> good env ->
  (forall ls, good ls -> run (body ls) Q) ->
  run (Text.declare_handed N kernel_layout M sc digit
    (par_type p) (par_name p) r env body) Q.
Proof.
  intros * Bind R Env More.
  destruct (binding_type _ _ _ _ Bind) as (t & Ty & Class & Local & Name).
  rewrite (parameter_form _ _ _ _ _ _ _ _ _ _ Ty Class Local).
  exact (parameter_body _ _ _ _ _ _ Local Name R Env More).
Qed.
Lemma parameters_checked : forall N M sc ps rs env (body : links -> L.prog rv) Q pos,
  Forall (fun p => binder_form N M sc p = true) ps -> Forall arg rs -> good env ->
  (forall ls, good ls -> run (body ls) Q) ->
  run (Text.bind_entry N kernel_layout M sc 0%N pos ps rs env body) Q.
Proof.
  intros N M sc ps. induction ps as [|p ps IH]; intros [|r rs] env body Q pos Test All Env More;
    try apply frame_fault; [now apply More|].
  pose proof (Forall_inv Test) as Bind. pose proof (Forall_inv_tail Test) as Rest.
  refine (parameter_checked N M sc p r env
    (fun ls => Text.bind_entry N kernel_layout M sc 0%N (S pos) ps rs ls body)
    Q (spanning M 0%N pos) Bind (Forall_inv All) Env _).
  intros ls Known. apply IH; [exact Rest|exact (Forall_inv_tail All)|exact Known|exact More].
Qed.
Lemma no_defaults : forall sc f rs (k : list rv -> L.prog rv) Q,
  forallb (fun d => match d with None => true | _ => false end) (fn_defaults f) = true ->
  run (k rs) Q ->
  run (Text.complete kernel_names kernel_global kernel_layout kernel_tables sum_marks sc f rs k) Q.
Proof.
  intros sc f. unfold Text.complete. induction (fn_defaults f) as [|[e|] ds IH];
    intros [|r rs] k Q Test Body;
      first [discriminate Test|apply frame_fault|exact Body|exact (IH rs (fun ys => k (r::ys)) Q Test Body)].
Qed.

Lemma declaration_type : forall sc t e, sum_decl sc t e = true ->
  exists k, resolved kernel_names sc t = Some (RInt k) /\ is_reference t = false /\
  match e with EInt _ _ => True | _ => False end.
Proof.
  intros *; unfold sum_decl. generalize (resolved kernel_names sc t).
  intros [u|] Test; [|discriminate]. destruct u; try discriminate.
  apply andb_prop in Test as [Ref Lit]. apply negb_true_iff in Ref.
  eexists. split; [reflexivity|]. split; [exact Ref|]. destruct e; first [exact I|discriminate].
Qed.

Lemma declaration_checked : forall sc t x e env (k : links -> L.prog control) u,
  good env -> sum_decl sc t e = true -> run (evaluate sc env e) arg ->
  (forall ls, good ls -> run (k ls) (returns u)) ->
  run (execute sc (ByValue u) None env (SDecl t x (IEq e)) k) (returns u).
Proof.
  intros * Env Decl Expr Next.
  destruct (declaration_type _ _ _ Decl) as (k0 & Ty & NotRef & Int).
  assert (Ty' : local_type kernel_names sc (Text.declared env) t = Some (RInt k0)).
  { unfold local_type. destruct t; try exact Ty. destruct l; try exact Ty.
    rewrite NativeUnrBufferUpdateDeclaration.declared_at.
    destruct (assoc _ _) as [[| | | |]|] eqn:Bound; first [exact Ty|exact (False_rect _ (Env _ _ Bound))]. }
  destruct e; try contradiction. cbn [Text.exec_stmt Text.init_value]. rewrite NotRef,Ty'.
  eapply frame_bind; [|intros w W].
  - eapply frame_bind; [exact Expr|]. intros r R. apply frame_into; [reflexivity|exact R].
  - apply frame_cell; [exact (proj1 W)|exact (fixed_short i a (RInt k0) _ eq_refl W)|].
    intros p Young. apply Next,working_add; [exact Env|exact Young].
Qed.

Lemma return_checked : forall sc env t e k,
  value_type_ok t = true -> good env -> returning sc e = true ->
  run (evaluate sc env e) arg ->
  run (execute sc (ByValue t) None env (SReturn (Some e)) k) (returns t).
Proof.
  intros * Ty Env Plain Expr.
  assert (ByExpression : run (L.sequel (evaluate sc env e) (Text.finish kernel_layout (ByValue t)))
      (returns t)).
  { eapply frame_bind; [exact Expr|]. intros r R. cbn [Text.finish].
    eapply frame_bind; [exact (frame_into i a n b q j _ _ Ty R)|].
    intros w W. apply frame_done. exact W. }
  destruct e; try exact ByExpression.
  cbn [Text.exec_stmt]. destruct (assoc _ _) as [[ty p| | | |]|] eqn:Bound; try exact ByExpression.
  apply negb_true_iff in Plain. unfold Text.leaving. rewrite Plain.
  eapply frame_bind; [apply frame_load; exact (writable_read i a _ (proj1 (Env _ _ Bound)))|].
  intros v V. eapply frame_bind; [now apply frame_init|]. intros w W. apply frame_done. exact W.
Qed.
Lemma after_statement : forall t p r,
  run p (returns t) -> run r (returns t) -> run (L.then_ p r) (returns t).
Proof.
  intros * P R. unfold L.then_. eapply frame_bind; [exact P|].
  intros c Good. destruct c; first [exact R|apply frame_done; exact Good].
Qed.

Lemma block_checked : forall decl,
  (forall sc u e, decl sc u e = true -> sum_decl sc u e = true) ->
  forall s prior sc t, value_type_ok t = true ->
  (forall h, In h prior -> calls h) -> block_form decl prior sc s = true ->
  forall env k, good env -> (forall ls, good ls -> run (k ls) (returns t)) ->
  run (execute sc (ByValue t) None env s k) (returns t).
Proof.
  intros decl Decl s.
  induction s as [|s1 I1 s2 I2|s IH| |u x init| | | |e| |cnd first _ test yes Then no Else| | | | | | | |];
    intros prior sc t Ty Calls Site env k Env Next; try discriminate Site.
  - exact (Next env Env).
  - apply andb_prop in Site as [A B]. cbn [Text.exec_stmt].
    apply (I1 prior sc t Ty Calls A); [exact Env|]. intros ls Local.
    exact (I2 prior sc t Ty Calls B ls k Local Next).
  - cbn [Text.exec_stmt]. apply after_statement; [|exact (Next env Env)].
    apply (IH prior sc t Ty Calls Site); [exact Env|]. intros. apply frame_done. exact I.
  - destruct init; try discriminate Site. apply andb_prop in Site as [Sum Init].
    apply declaration_checked; [exact Env|exact (Decl _ _ _ Sum)| |exact Next].
    exact (term_checked i a n b q j 16 prior sc env Env Calls _ _ Init).
  - destruct e; [|discriminate Site]. apply andb_prop in Site as [Plain Expr].
    apply return_checked; [exact Ty|exact Env|exact Plain|].
    exact (term_checked i a n b q j 16 prior sc env Env Calls _ _ Expr).
  - destruct first; try discriminate Site. destruct test; try discriminate Site.
    apply andb_prop in Site as [Left B]. apply andb_prop in Left as [C A].
    cbn [Text.exec_stmt Text.test]. apply after_statement; [|exact (Next env Env)].
    eapply frame_bind; [exact (term_checked i a n b q j 16 prior sc env Env Calls _ _ C)|].
    intros r R. eapply frame_bind; [now apply frame_truth|].
    intros d _. destruct d; [apply (Then prior sc t Ty Calls A)|apply (Else prior sc t Ty Calls B)];
      first [exact Env|intros; apply frame_done; exact I].
Qed.

Theorem body_checked : forall h prior sc t source env,
  (forall l, In l prior -> calls l) ->
  value_type_ok t = true -> returning_type h t = true ->
  block prior sc source = true -> good env ->
  run (Text.body_in kernel_names kernel_global kernel_layout kernel_tables sum_marks
    sc (ByValue t) source env) (outcome h).
Proof.
  intros * Calls Ty Return Site Env. unfold Text.body_in. eapply frame_bind.
  - apply (block_checked sum_decl (fun _ _ _ x => x) source prior sc t Ty Calls Site env); [exact Env|].
    intros. apply frame_done. exact I.
  - intros c Ok. destruct c; try apply frame_fault.
    + destruct t; first [discriminate Ty|apply frame_fault].
    + destruct r as [v|p|p]; try contradiction. apply frame_done.
      unfold reply,returning_type in *. destruct (Pos.eqb h 282).
      * exact (conj (proj1 Ok) (converted_self _ _ _ _ _ Return (proj2 Ok))).
      * destruct (helper_mode h); [|exact (proj1 Ok)].
        destruct t; try discriminate Return. exact (atomic_ok i a _ _ Ok).
Qed.
Lemma checked_list : forall A (check : A -> bool) xs, forallb check xs = true ->
  Forall (fun x => check x = true) xs.
Proof. intros * OK. apply Forall_forall. exact (proj1 (forallb_forall _ _) OK). Qed.
Lemma function_checked : forall prior h f,
  (forall l, In l prior -> calls l) -> kernel_function h = Some f ->
  checked_function prior h f = true -> calls h.
Proof.
  intros * Calls Found Check rs Values. unfold checked_function in Check.
  repeat rewrite andb_true_iff in Check. destruct Check as [[[[Class Noex] Def] Params] Body].
  apply negb_true_iff in Noex.
  destruct (fn_body f) as [s|] eqn:Source; [|discriminate].
  destruct (kind_of _ _ _) as [[t|]|] eqn:Kind; try discriminate.
  apply andb_prop in Body as [Both Code]. apply andb_prop in Both as [Ty Return].
  apply frame_call with (p:=Text.run_function kernel_names kernel_global kernel_layout
      kernel_tables sum_marks 0%N f rs).
  - rewrite NativeUnrCalls.same_entered.
    unfold NativeUnrRun.kernel_enter,Text.function_body,Text.function_program.
    destruct (NativeUnrRun.kernel_function_entry _ _ 0%N Found) as [Un Entry].
    pose proof (NativeUnrRun.kernel_entry_untabled _ _ 0%N Found) as Untabled.
    cbn [variant] in Un, Entry, Untabled. rewrite Un,Untabled,Entry. cbn [fst snd]. now rewrite Found.
  - unfold Text.run_function. rewrite Source, Kind, Noex, Class.
    apply no_defaults; [exact Def|].
    apply parameters_checked; [|exact Values|intros x l Bad; discriminate|].
    + exact (checked_list _ (binder_form kernel_names sum_marks (scope_of f)) (fn_params f) Params).
    + intros env Good. exact (body_checked _ _ _ _ _ _ Calls Ty Return Code Good).
Qed.
Theorem helpers_checked : forall rest prior, closed_calls prior rest = true ->
  (forall h, In h prior -> calls h) -> forall h, In h rest -> calls h.
Proof.
  induction rest as [|h tail IH]; intros prior Closed Prior r InList; [contradiction|].
  cbn [closed_calls] in Closed. destruct (kernel_function h) as [f|] eqn:Found; [|discriminate].
  apply andb_prop in Closed as [Check More].
  pose proof (function_checked _ _ _ Prior Found Check) as Head.
  destruct InList as [<-|InList]; [exact Head|].
  apply (IH _ More); [|exact InList]. intros x [<-|Member]; [exact Head|now apply Prior].
Qed.

(* The operands passed to ring_add include no moves. Any move in the
   callees must come from an automatic allocated after the saved pair. *)
Theorem ring_preserves : forall rs, Forall (sum_input i a) rs ->
  keeps_entry i a n b q j (Text.call 282 rs).
Proof.
  intros rs Inputs.
  refine (helpers_checked number_sites [] captured_numbers _ 282 _ rs _).
  - intros h [].
  - unfold number_sites. do 10 right. now left.
  - eapply Forall_impl; [|exact Inputs]. intros [v|p|p] [Good Stable]; first [exact Good|contradiction].
Qed.
End Sum.

(* No side condition on the call to ring_add remains. The ordinary
   expression and tail obligations are those of the caller's induction. *)
Theorem reader_assignment {refs : reference_policy} {focus : prefix_kind} :
  forall moving, forall z i a n f env p kind cur tail body,
  kernel_function (accumulate_id moving) = Some f -> comparisons i a n -> locals z i a (scope_of f) env ->
  binding_at env "into" p -> write_place i a p ->
  (forall e, In e (Em.emplace_args moving) ->
    delivers i a n (evaluate (scope_of f) env e) (permitted_result i a)) ->
  (forall b d, write_place i a (at_cell b) -> write_place i a (at_cell d) ->
    let ctx := combined_name (scope_of f) (Em.pair_names env b) d in
    locals z i a (scope_of f) ctx ->
    delivers i a n (evaluate (scope_of f) ctx sum_error) (permitted_result i a) /\
    bound_result i a n (execute (scope_of f) kind cur ctx tail body) (kind_control i a kind)) ->
  bound_result i a n (execute (scope_of f) kind cur env
    (SSeq (Em.entry_binding moving) (sum_sequence tail)) body) (kind_control i a kind).
Proof.
  intros * Found Calls Env Into Write Each Other.
  refine (stationary_update i a n moving z _ _ _ _ _ _ _ Found Calls Env Into Write Each _ Other).
  intros b q j flag rs _ _ _. exact (ring_preserves i a n b q j rs).
Qed.
