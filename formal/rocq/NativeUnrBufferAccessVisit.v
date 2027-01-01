(* Permissions for the two higher-order free functions. Each lambda sees
   the actual environment and projections selected by the library. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics NativeCxxTyping
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferVisible
  NativeUnrBufferDirect NativeUnrBufferLinks NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferReview NativeUnrMarks NativeUnrBufferAccessSteps
  NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms NativeUnrBufferAccessOperands
  NativeUnrBufferAccessLibrary NativeUnrBufferAccessArithmetic NativeUnrBufferAccessPlans
  NativeUnrBufferAccessBinding.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrCalls NativeUnrRun
  NativeUnrBufferAccessMembers NativeUnrBufferAccessNames NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Section Applications.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation yields := (delivers i a n).

Definition shorter_open f args :=
  forall m, m < n -> forall K ret, NativeUnrBufferDistance.catches i a m K ->
    (forall r, gives r -> protects i a m K (ret r)) ->
    protects i a m (Caller ret :: K) (open f args).

Lemma lambda_application : forall f args, shorter_open f args -> yields (Text.apply f args) gives.
Proof.
  intros * Run K k Catch ReturnTo. apply protect_apply. intros m Less.
  apply Run; [exact Less| |].
  - exact (catch_fewer _ _ _ _ _ (Nat.lt_le_incl _ _ Less) Catch).
  - intros r Good. exact (protect_fewer _ _ _ _ _ _ (Nat.lt_le_incl _ _ Less) (ReturnTo r Good)).
Qed.

Lemma lambda_entry : forall f args,
  (forall m, m < n -> bound_result i a m
    (Text.lambda_program kernel_names kernel_global kernel_layout kernel_tables marks f args) gives) ->
  shorter_open f args.
Proof.
  intros * Program m Less K ret Catch Next. rewrite NativeUnrCalls.same_opened.
  unfold NativeUnrRun.kernel_open, Text.lambda_body. apply Program; [exact Less| | |].
  - now apply catch_caller.
  - intros r Good. apply protect_return, Next. exact Good.
  - intro r. exact I.
Qed.

Lemma projection_result : forall p step, reads p ->
  yields (L.part p step) (fun q => reads q /\ exists g, q = extend g p step).
Proof.
  intros * Read K k _ Next. apply protect_part. intro g.
  apply Next. split; [exact (part_read _ _ _ _ _ (proj1 Read))|now exists g].
Qed.

Definition visitors sc env es :=
  forall j capture ps t body kind p g,
    nth_error es j = Some (ELambda capture ps t body) ->
    Text.lambda_result kernel_names sc t = Some kind ->
    reads p -> reads (extend g p (PAlt j)) ->
    shorter_open (Lambda false sc kind ps body env) [RLoc (extend g p (PAlt j))].

Lemma visit_at : forall sc env es p, reads p -> visitors sc env es ->
  yields (L.sequel (L.load p) (fun v =>
    match v with
    | VAlt j _ =>
        match nth_error (map (Text.instance kernel_names sc env) es) j with
        | Some run => L.sequel (L.part p (PAlt j)) run
        | None => L.fault Library
        end
    | _ => L.fault Library
    end)) gives.
Proof.
  intros * Read Calls. eapply bind_result; [apply load_result; exact Read|].
  intros v _. destruct v; try apply fault_result.
  rewrite nth_error_map. destruct (nth_error _ _) as [e|] eqn:At; [|apply fault_result].
  eapply bind_result; [apply projection_result; exact Read|]. intros q [Right [g ->]].
  destruct e; cbn [Text.instance]; try apply fault_result.
  destruct (Text.lambda_result _ _ _) as [kind|] eqn:Kind; [|apply fault_result].
  apply lambda_application. eapply Calls; [exact At|exact Kind|exact Read|exact Right].
Qed.

Theorem visit_result : forall sc env es r, gives r -> visitors sc env es ->
  yields (Text.visit_instances (map (Text.instance kernel_names sc env) es) r) gives.
Proof.
  intros sc env es [v|p|p] Good Calls.
  - intros K k Catch ReturnTo. apply protect_ordinary; [exact Good| |].
    + intros b (cl & j & h & _ & Eq & _). discriminate.
    + intros b W. apply (visit_at sc env es (at_cell b) (writable_read i a _ W) Calls);
        [now apply catch_automatic|].
      intros r R. apply protect_leave, ReturnTo. exact R.
  - exact (visit_at sc env es p Good Calls).
  - exact (visit_at sc env es p (writable_read i a _ Good) Calls).
Qed.

Theorem visit_call : forall sc env ts es, assoc "std::visit" env = None ->
  (forall arg fs, es = arg::fs -> yields (evaluated sc env arg) gives /\ visitors sc env fs) ->
  yields (evaluated sc env (ECall (EId "std::visit" ts) es)) gives.
Proof.
  intros sc env ts [|arg fs] Global Cases; unfold evaluated; cbn [Text.eval]; rewrite Global.
  - apply fault_result.
  - destruct (Cases arg fs eq_refl) as [Child Calls].
    eapply bind_result; [exact Child|]. intros r Good. now apply visit_result.
Qed.

(* The comparator receives the right row first and the left row second.
   Both are actual generation-stamped element projections. *)
Definition comparator sc env ps body :=
  Lambda false sc (ByValue (RInt KBool)) ps body env.
Definition comparisons_at f p q :=
  forall x y g h, reads (extend h q (PIdx y)) -> reads (extend g p (PIdx x)) ->
    shorter_open f [RLoc (extend h q (PIdx y)); RLoc (extend g p (PIdx x))].
Definition compare_at f (x y : place) :=
  L.sequel (Text.apply f [RLoc x; RLoc y]) (Text.truth (casts kernel_tables)).

Lemma merged_result : forall count f p q x y xs ys,
  reads p -> reads q -> comparisons_at f p q -> Forall results xs -> Forall results ys ->
  yields (L.merged count (compare_at f) p q x y xs ys) (Forall results).
Proof.
  induction count as [|count IH]; intros * Left Right Calls X Y; [apply fault_result|].
  cbn [L.merged]. destruct xs as [|u us], ys as [|v vs];
    try solve [apply done_result; assumption].
  eapply bind_result; [apply projection_result; exact Left|]. intros a' [A [g ->]].
  eapply bind_result; [apply projection_result; exact Right|]. intros b' [B [h ->]].
  unfold compare_at. eapply bind_result.
  { eapply bind_result; [apply lambda_application; exact (Calls x y g h B A)|].
    intros r R. now apply truth_result. }
  intros [] _.
  - eapply bind_result; [apply IH; [exact Left|exact Right|exact Calls|exact X|exact (Forall_inv_tail Y)]|].
    intros rows All. apply done_result. constructor; [exact (Forall_inv Y)|exact All].
  - eapply bind_result; [apply IH; [exact Left|exact Right|exact Calls|exact (Forall_inv_tail X)|exact Y]|].
    intros rows All. apply done_result. constructor; [exact (Forall_inv X)|exact All].
Qed.

Lemma push_all_result : forall p xs, writes p -> Forall results xs ->
  yields (L.push_all p xs) (fun _ => True).
Proof.
  intros p xs Place All. induction All as [|x xs X Rest IH]; [apply done_result; exact I|].
  cbn [L.push_all]. eapply bind_result; [apply append_result; [exact Place|intro; now apply copy_result]|].
  intros. exact IH.
Qed.

Definition merge_destination r := forall p, r = RVal (VPtr (Some p)) -> writes p.

Theorem merge_result : forall f x y out, gives x -> gives y -> merge_destination out ->
  (forall p q, x = RLoc p -> y = RLoc q -> comparisons_at f p q) ->
  yields (L.merge (compare_at f) x y out) gives.
Proof.
  intros f [|p|] [|q|] [z| |] X Y Output Less; try apply fault_result.
  destruct z; try apply fault_result. destruct p0 as [o|]; [|apply fault_result].
  specialize (Output o eq_refl).
  eapply bind_result; [apply load_result; exact X|]. intros x Xs.
  eapply bind_result; [apply load_result; exact Y|]. intros y Ys.
  eapply bind_result; [apply load_result, writable_read; exact Output|]. intros z _.
  destruct x; try apply fault_result. destruct y; try apply fault_result. destruct z; try apply fault_result.
  do 2 (eapply bind_result with (P := fun _ => True);
    [intros K k Catch ReturnTo; apply protect_inspect; intros; apply ReturnTo; exact I | intros [] _]).
  eapply bind_result.
  - apply merged_result; [exact X|exact Y|exact (Less _ _ eq_refl eq_refl)| |];
      eapply NativeUnrBufferAccessMembers.stored_elements; eassumption.
  - intros rows All. eapply bind_result; [exact (push_all_result _ _ Output All)|].
    intros. apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.

Theorem merge_call : forall sc env ts left right out capture ps t body,
  assoc "std::ranges::merge" env = None ->
  yields (evaluated sc env left) gives -> yields (evaluated sc env right) gives ->
  yields (evaluated sc env out) merge_destination ->
  (forall p q, reads p -> reads q -> comparisons_at (comparator sc env ps body) p q) ->
  yields (evaluated sc env (ECall (EId "std::ranges::merge" ts)
    [left;right;out;ELambda capture ps t body])) gives.
Proof.
  intros * Global Left Right Output Compare. unfold evaluated. cbn [Text.eval]. rewrite Global.
  eapply bind_result; [exact Left|]. intros x X.
  eapply bind_result; [exact Right|]. intros y Y.
  eapply bind_result; [exact Output|]. intros r R.
  apply (merge_result (comparator sc env ps body)); [exact X|exact Y|exact R|].
  intros p q -> ->. exact (Compare p q X Y).
Qed.
End Applications.

Definition output_iterator := ECall (EId "std::back_inserter" []) [EId "factors" []].

Lemma factors_iterator : forall sc env p, assoc "std::back_inserter" env = None ->
  binding_at env "factors" p ->
  evaluated sc env output_iterator = L.done (RVal (VPtr (Some p))).
Proof.
  intros * Global Link. unfold evaluated, output_iterator. cbn [Text.eval]. rewrite Global.
  cbn [Text.type_arguments Text.roles_in Text.drops_self].
  pose proof (eval_bound sc env "factors" p eq_refl Link) as Get.
  destruct Link as [t [Bound|Bound]]; rewrite Bound, Get; reflexivity.
Qed.

Definition inserter_form e :=
  match e with
  | ECall (EId b []) [EId x []] =>
      String.eqb b "std::back_inserter" && String.eqb x "factors"
  | _ => false end.

Lemma inserter_form_exact : forall e, inserter_form e = true -> e = output_iterator.
Proof.
  intros e Check. unfold inserter_form in Check.
  repeat lazymatch type of Check with
  | (match ?t with _ => _ end) = true => destruct t; try discriminate Check
  end.
  apply andb_prop in Check as [B X]. apply String.eqb_eq in B. apply String.eqb_eq in X.
  subst. reflexivity.
Qed.

Definition factor_name name e := match e with EId x [] => String.eqb x name | _ => false end.
Lemma factor_name_exact : forall name e, factor_name name e = true -> e = EId name [].
Proof.
  intros name [] Test; try discriminate Test. cbn [factor_name] in Test.
  destruct l; [|discriminate Test]. apply String.eqb_eq in Test. now subst.
Qed.

Definition merge_form j e :=
  match e with
  | ECall (EId name _) es =>
      negb (String.eqb name "std::ranges::merge") ||
      Pos.eqb j 297 &&
      match es with [x;y;o;ELambda _ _ _ _] => factor_name "left_factors" x &&
        factor_name "right_factors" y && inserter_form o | _ => false end
  | _ => true end.

Theorem captured_merge : forall j f ts es,
  kernel_function j = Some f -> In (ECall (EId "std::ranges::merge" ts) es) (function_expressions f) ->
  j = 297%positive /\ exists capture ps t body, es =
    [EId "left_factors" []; EId "right_factors" []; output_iterator; ELambda capture ps t body].
Proof.
  assert (Checked : forallb (fun row =>
    forallb (merge_form (fst row)) (function_expressions (snd row))) kernel_functions = true)
    by (vm_compute; reflexivity).
  intros * Found Here. pose proof (proj1 (W.function_uses _ _ Found)) as Member.
  apply forallb_forall with (x := (j,f)) in Checked; [|exact Member]. cbn [fst snd] in Checked.
  apply forallb_forall with (x := ECall (EId "std::ranges::merge" ts) es) in Checked; [|exact Here].
  cbn [merge_form] in Checked. rewrite String.eqb_refl in Checked. cbn [negb orb] in Checked.
  apply andb_prop in Checked as [At Test]. apply Pos.eqb_eq in At. split; [exact At|].
  destruct es as [|x [|y [|out [|cmp tail]]]]; try discriminate Test.
  destruct cmp; try discriminate Test. destruct tail; try discriminate Test.
  apply andb_prop in Test as [Inputs Out]. apply andb_prop in Inputs as [X Y].
  apply factor_name_exact in X as ->. apply factor_name_exact in Y as ->.
  apply inserter_form_exact in Out as ->. do 4 eexists. reflexivity.
Qed.

(* The row visitor binds the borrowed key inside its own lambda.
   The merge destination in the product loop is the owned vector. *)
Lemma factors_declaration : forall f, kernel_function 297 = Some f ->
  filter (fun b => String.eqb (fst b) "factors") (function_binders f) =
    [("factors",TyAuto); ("factors",TyName "std::vector" [TyName "Term" []])].
Proof.
  intros * Found.
  assert (Names : option_map (fun f => filter (fun b => String.eqb (fst b) "factors")
    (function_binders f)) (kernel_function 297) =
    Some [("factors",TyAuto); ("factors",TyName "std::vector" [TyName "Term" []])])
    by (vm_compute; reflexivity).
  rewrite Found in Names. now injection Names.
Qed.

Lemma unmarked_factor : forall sc x, In x ["left_factors";"right_factors";"factors"] ->
  W.named sc x = false.
Proof.
  intros * Name. destruct (W.named sc x) eqn:Test; [|reflexivity].
  destruct (W.direct_name sc (EId x []) Test) as (y & Eq & _ & Names & _).
  clear Test. injection Eq as <-. destruct Name as [<-|[<-|[<-|[]]]];
    destruct Names as [Eq|[Eq|[Eq|[]]]]; discriminate Eq.
Qed.

Section Sources.
Context {refs : reference_policy}.
Variable z : O.ghost * NativeUnrPlatforms.drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation yields := (delivers i a n).

(* A back inserter takes the same object as reserve. Reuse that
   receiver permission without trusting arbitrary pointer values. *)
Lemma insertion_target : forall sc env, assoc "std::back_inserter" env = None ->
  yields (evaluated sc env (EId "factors" [])) (receiver i a true) ->
  yields (evaluated sc env output_iterator) (merge_destination i a).
Proof.
  intros * Global Target. unfold evaluated, output_iterator. cbn [Text.eval]. rewrite Global.
  cbn [Text.type_arguments Text.roles_in].
  destruct (Text.drops_self env (EId "factors" [])); [apply fault_result|].
  change (yields (L.sequel (evaluated sc env (EId "factors" []))
    (fun r => match r with RLoc p => L.done (RVal (VPtr (Some p))) | _ => L.fault Library end))
    (merge_destination i a)).
  eapply bind_result; [exact Target|]. intros [|p|] Right; try apply fault_result.
  apply done_result. intros q Eq. injection Eq as <-. exact Right.
Qed.

Lemma local_factors : forall sc env t p, locals z i a sc env ->
  assoc "factors" env = Some (LObj t p) ->
  yields (evaluated sc env (EId "factors" [])) (receiver i a true).
Proof.
  intros * Env Bound.
  pose proof (proj2 Env _ _ Bound) as Local. cbn [local_right] in Local.
  rewrite (unmarked_factor sc "factors" (or_intror (or_intror (or_introl eq_refl)))) in Local.
  assert (Link : binding_at env "factors" p) by (exists t; now left).
  unfold evaluated. rewrite (eval_bound sc env "factors" p eq_refl Link). apply done_result. exact Local.
Qed.

Lemma bound_factors : forall f t r l env, kernel_function 297 = Some f ->
  In ("factors",t) (function_binders f) -> binding_right i a t r l ->
  assoc "factors" env = Some l -> locals z i a (scope_of f) env ->
  yields (evaluated (scope_of f) env (EId "factors" [])) (receiver i a true).
Proof.
  intros * Found Here Right Bound Env. destruct l; try contradiction.
  - exact (local_factors _ _ _ _ Env Bound).
  - destruct Right as [Ref _].
    assert (Occurs : In ("factors",t)
      (filter (fun b => String.eqb (fst b) "factors") (function_binders f))).
    { apply filter_In. split; [exact Here|reflexivity]. }
    rewrite (factors_declaration _ Found) in Occurs.
    destruct Occurs as [Eq|[Eq|[]]]; injection Eq as <-; discriminate Ref.
Qed.

Theorem product_merge : forall j f env ts es,
  kernel_function j = Some f -> In (ECall (EId "std::ranges::merge" ts) es) (function_expressions f) ->
  assoc "std::ranges::merge" env = None -> assoc "std::back_inserter" env = None ->
  locals z i a (scope_of f) env ->
  (j = 297%positive ->
    yields (evaluated (scope_of f) env (EId "factors" [])) (receiver i a true)) ->
  (forall capture ps t body p q, nth_error es 3 = Some (ELambda capture ps t body) ->
    reads p -> reads q -> comparisons_at i a n (comparator (scope_of f) env ps body) p q) ->
  yields (evaluated (scope_of f) env (ECall (EId "std::ranges::merge" ts) es)) gives.
Proof.
  intros * Found Here Global Inserter Env Target Compare.
  destruct (captured_merge _ _ _ _ Found Here) as [Id (cap & ps & t & body & ->)].
  apply merge_call; [exact Global| | |apply insertion_target; [exact Inserter|exact (Target Id)]|].
  - apply (NativeUnrBufferAccessNames.identifier_result z i a n); [exact Env|].
    apply unmarked_factor. now left.
  - apply (NativeUnrBufferAccessNames.identifier_result z i a n); [exact Env|].
    apply unmarked_factor. now right; left.
  - intros p q. exact (Compare cap ps t body p q eq_refl).
Qed.
End Sources.
