(* Include calls in omitted expressions and field initializers, and groups
   reduced by a self binding. The scheduling proof needs no arity guess. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxOrderBridge NativeKernelProgram NativeKernelCallSites
  NativeCxxTyping NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrRun
  NativeUnrAnswering NativeUnrBufferHost NativeUnrBufferEndpoint NativeUnrIntegrated
  NativeUnrIntegratedParameters.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrParameterOrder NativeUnrParameterHost
  NativeUnrParameterDefaults NativeUnrDeferredOrders NativeUnrMarks NativeUnrFreshHost NativeUnrBufferSorted.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module A := NativeUnrParameterDefaults.
Module T := NativeUnrSource.
Module D := NativeUnrParameterOrder.

Local Definition body f := match fn_body f with Some s => stmt_expressions s | None => [] end.
Local Definition outside f :=
  flat_map (fun d => match d with Some e => expressions e | None => [] end) (fn_defaults f)
  ++ flat_map (fun p => init_expressions (snd p)) (fn_inits f).
Local Definition fields f :=
  flat_map (fun x => init_expressions (fld_init x)) (fields_of_class kernel_names (fn_class f)).
Definition text f := function_expressions f ++ fields f.
Local Definition syntax f := body f ++ outside f ++ fields f.
Definition number head :=
  match head with EFunction i => Some (false,i) | EMethod _ _ _ i => Some (true,i) | _ => None end.
Local Definition group_at (methods functions : bool) e : list site :=
  match e with
  | ECall head ((_::_::_) as es) =>
      match number head with
      | Some (method,i) => if (if method then methods else functions) then [(i,es)] else []
      | None => [] end
  | _ => [] end.

Local Lemma numbered : forall method,
  D.sites method = flat_map (fun x => flat_map (group_at method (negb method)) (syntax (snd x))) kernel_functions.
Proof. destruct method; vm_compute; reflexivity. Qed.

Local Lemma combined : parameter_calls =
  flat_map (fun x => let f := snd x in
    if at_heap_level f then [] else flat_map (group_at false true) (body f)) kernel_functions ++
  flat_map (fun x => let f := snd x in
    flat_map (group_at true (at_heap_level f)) (body f) ++
    flat_map (group_at true true) (outside f ++ fields f)) kernel_functions.
Proof. vm_compute. reflexivity. Qed.

Local Definition plan_default f size j e :=
  match nth_error (fn_params f) j, A.raw e with
  | Some p, Some w =>
    match resolved kernel_names (scope_of f) (par_type p) with
    | Some RSpan => match e with EList [] => j <? size | _ => false end
    | Some t => A.settles t w
    | _ => false end
  | _,_ => false end.

Local Definition arity i f size args :=
  let n := List.length args in
  if n <? 2 then
    match fn_params f, skipn n (fn_defaults f) with
    | _::_::_,None::_ => true
    | _::_::_,_ => false
    | _,_ => true end
  else
    match skipn n (fn_defaults f) with
    | Some e :: ds => negb (at_heap_level f) &&
      match modes_for (param_kinds kernel_tables) i args with
      | None => true
      | Some _ => match ds with [] => plan_default f size n e | _ => false end end
    | _ => true end.

Local Definition valid e :=
  match e with
  | ECall head es =>
    match number head with
    | None => true
    | Some (_,i) =>
      match table_lookup i kernel_functions with
      | None => false
      | Some f => forallb (arity i f (List.length es)) (retained es) end end
  | _ => true end.

Local Lemma all_valid : forallb (fun x => forallb valid (syntax (snd x))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma scanned : forall j f head es method i,
  In (j,f) kernel_functions -> In (ECall head es) (syntax f) ->
  number head = Some (method,i) -> 2 <= List.length es ->
  In (i,es) (D.sites method) /\ In (i,es) parameter_calls.
Proof.
  intros * Fn Site Head Many.
  assert (Take : forall methods functions, (if method then methods else functions) = true ->
    In (i,es) (group_at methods functions (ECall head es))).
  { intros * Yes. destruct es as [|x [|y es]]; cbn [List.length] in Many; try lia.
    cbn [group_at]. rewrite Head,Yes. now left. }
  split.
  - rewrite numbered. apply in_flat_map. exists (j,f). split; [exact Fn|].
    apply in_flat_map. exists (ECall head es). split; [exact Site|].
    apply Take. now destruct method.
  - rewrite combined. unfold syntax in Site. apply in_app_iff in Site.
    destruct Site as [Here|Here].
    + destruct (orb method (at_heap_level f)) eqn:Extra.
      * apply in_or_app. right. apply in_flat_map. exists (j,f). split; [exact Fn|].
        cbn [snd]. apply in_or_app. left. apply in_flat_map. exists (ECall head es).
        split; [exact Here|apply Take; now destruct method].
      * apply orb_false_iff in Extra as [-> Plain]. apply in_or_app. left. apply in_flat_map.
        exists (j,f). split; [exact Fn|]. cbn [snd]. rewrite Plain.
        apply in_flat_map. exists (ECall head es). split; [exact Here|apply Take; reflexivity].
    + apply in_or_app. right. apply in_flat_map. exists (j,f). split; [exact Fn|].
      cbn [snd]. apply in_or_app. right. apply in_flat_map. exists (ECall head es).
      split; [exact Here|apply Take; now destruct method].
Qed.

Definition excluded {X} (p : L.prog X) := forall prior i sigma pi es E rho K own h ret,
  let H := integrated prior in
  let s := Calling point i sigma pi in
  start H source_octets (symbol i) s ->
  ~ NativeUnrTarget.path H s es (Within point (E,(rho,PRunning (p ret) K own h))).

(* Extend the original history through a concrete machine operation.
   The guard and the proof of definedness are for this same start. *)
Lemma client_step : forall prior i sigma pi es y e z,
  let H := integrated prior in
  let s := Calling point i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (Within point y) -> stepP y = Some (e,z) ->
  defined e /\ NativeUnrTarget.path H s (es ++ [e]) (Within point z).
Proof.
  intros prior i sigma pi es y e z H s Start Run Step.
  pose proof (NativeUnrFreshHost.launch_paths NativeUnrBufferSorted.sorted_buffer (NativeUnrIntegrated.enters prior)
    (reserve prior) (fixed prior) _ _ _ Run) as Walk.
  apply (proj1 (NativeUnrBufferSorted.same_buffer_paths _ _ (proj1 Start) _ _)) in Walk.
  assert (Move : transition H (Within point y) e (Within point z)).
  { left. split.
    - apply NativeUnrBufferSorted.live_buffer. exists (symbol i),(reserve prior s),es.
      exact (conj (proj1 Start) Walk).
    - exists z. exact (conj Step eq_refl). }
  assert (Longer : NativeUnrTarget.path H s (es ++ [e]) (Within point z)).
  { clear - Run Move. induction Run as [a|a b c op fs M W IH]; cbn [app].
    - econstructor; [exact Move|constructor].
    - econstructor; [exact M|now apply IH]. }
  split; [|exact Longer].
  assert (Pub : symbol i = entry_point \/ symbol i = define_point)
    by (destruct i; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 (integrated_refined prior) _ Pub) _ Start) as (a & _ & _ & _ & _ & Done).
  pose proof (proj1 (Done _ _ Longer)) as Safe. apply Forall_app in Safe as [_ Last]. now inversion Last.
Qed.

Local Lemma no_fault : forall X op, excluded (@L.fault X op).
Proof.
  intros X op prior i sigma pi es E rho K own h ret H s Start Path.
  exact (proj1 (client_step prior _ _ _ _ _ (Fault op) (E,(rho,PStopped Undefined)) Start Path eq_refl)).
Qed.

Definition unavailable f (args : list expr) := forall rs : list rv, List.length rs = List.length args ->
  forall X (k : list rv -> L.prog X) E call (h : list rv -> exec X),
  excluded (T.complete kernel_names kernel_global kernel_layout kernel_tables kernel_marks
     (scope_of f) f rs k) /\
  complete kernel_names kernel_global kernel_layout E kernel_tables call (scope_of f) f rs h = undefined.

Local Lemma short_call : forall i f size args,
  arity i f size args = true -> List.length args < 2 ->
  List.length (fn_params f) < 2 \/ unavailable f args.
Proof.
  intros * Valid Few. unfold arity in Valid.
  rewrite (proj2 (Nat.ltb_lt _ _) Few) in Valid.
  destruct (fn_params f) as [|p [|q ps]]; try (left; cbn [List.length]; lia).
  right. intros rs Len X k E call h. rewrite <- Len in Valid. clear Len.
  unfold T.complete, complete. revert k h Valid. generalize (fn_defaults f).
  induction rs as [|r rs IH]; intros [|d ds] k h Valid; try discriminate Valid.
  - destruct d; [discriminate Valid|split; [apply no_fault|reflexivity]].
  - destruct d; exact (IH ds (fun xs => k (r::xs)) (fun xs => h (r::xs)) Valid).
Qed.

(* An empty initializer of span type would require an identifier
   to have been dropped. Installing it would fault at that very
   declaration, which no complete host path can do. *)
Definition rejected_span f size (rs : list rv) e ds :=
  List.length rs < size /\ ds = (@nil (option expr)) /\ e = EList [] /\
  exists p, nth_error (fn_params f) (List.length rs) = Some p /\
    resolved kernel_names (scope_of f) (par_type p) = Some RSpan /\
    forall X code ls env E (k : links -> L.prog X) (h : NativeCxxSemantics.environment -> exec X),
    excluded (T.declare_handed kernel_names kernel_layout kernel_marks (scope_of f)
      code (par_type p) (par_name p) (RVal (VInit [])) ls k) /\
    declare kernel_names kernel_layout E (scope_of f)
      (par_type p) (par_name p) (RVal (VInit [])) env h = undefined.

Local Lemma supply : forall f size rs e,
  skipn (List.length rs) (fn_defaults f) = [Some e] ->
  plan_default f size (List.length rs) e = true ->
  A.default_delivery f rs e [] \/ rejected_span f size rs e [].
Proof.
  intros f size rs e Missing Good. unfold plan_default in Good.
  destruct (nth_error (fn_params f) (List.length rs)) as [p|] eqn:Here; [|discriminate].
  destruct (A.raw e) as [w|] eqn:Read; [|discriminate].
  destruct (resolved kernel_names (scope_of f) (par_type p)) as [t|] eqn:Ty; [|discriminate].
  assert (Case : t = RSpan \/ A.settles t w = true)
    by (destruct t; first [now left|right; exact Good]).
  destruct Case as [->|Settles].
  - right. destruct e; try discriminate Good. destruct l; [|discriminate Good].
    split; [now apply Nat.ltb_lt|]. split; [reflexivity|]. split; [reflexivity|].
    exists p. split; [exact Here|]. split; [exact Ty|].
    intros X code ls env E k h. destruct code; unfold T.declare_handed; cbv iota;
      unfold T.declare, declare; rewrite Ty; destruct (is_reference (par_type p));
      try destruct (NativeUnrMarks.named_class (NativeUnrMarks.mk_classes kernel_marks) (par_type p));
      (split; [apply no_fault|reflexivity]).
  - left. destruct (A.settled_value _ _ Settles) as [Span [v Conv]].
    destruct (A.silent_initialization _ _ _ _ Read Span Conv) as (Machine & Eval & Init & Pure).
    split; [reflexivity|]. exists p,t,w,v. split; [exact Here|]. split; [exact Ty|].
    split; [exact (A.completes_last f rs e w Missing Read)|].
    exact (conj Machine (conj Eval (A.default_installed f p t w v Ty Span Init Pure))).
Qed.

Definition defaults i f size (args : list expr) := forall rs, List.length rs = List.length args ->
  forall e ds, skipn (List.length rs) (fn_defaults f) = Some e :: ds ->
    kernel_function i = Some f /\ (A.default_delivery f rs e ds \/ rejected_span f size rs e ds).

Local Lemma all_defaults : forall i f size args, table_lookup i kernel_functions = Some f ->
  arity i f size args = true -> 2 <= List.length args ->
  defaults i f size args.
Proof.
  intros * Look Test Many rs Len e ds Missing.
  unfold arity in Test.
  rewrite (proj2 (Nat.ltb_ge _ _) Many), <- Len, Missing in Test.
  apply andb_true_iff in Test as [Live Plan]. apply negb_true_iff in Live.
  assert (Found : kernel_function i = Some f) by (unfold kernel_function; now rewrite Look,Live).
  split; [exact Found|]. destruct (modes_for _ _ _) as [ms|] eqn:Mode.
  - destruct ds; [exact (supply _ _ _ _ Missing Plan)|discriminate].
  - left. exact (NativeUnrParameterHost.at_default _ _ _ _ Found Many Mode Len _ _ Missing).
Qed.

(* Both rooted scans include default expressions, constructor initializers,
   lambda bodies and fields. Filtered arity comes from the actual links. *)
Theorem captured_orders : forall j f head es method i sc ls,
  In (j,f) kernel_functions ->
  In (ECall head es) (text f) ->
  number head = Some (method,i) ->
  let args := D.source_args ls es in
  let modes := modes_for (param_kinds kernel_tables) i args in
  exists g, table_lookup i kernel_functions = Some g /\
    if List.length args <? 2 then List.length (fn_params g) < 2 \/ unavailable g args
    else defaults i g (List.length es) args /\
      match modes with
      | Some ms => scheduled method sc ls i es modes ms
      | None => method = D.member g /\
        ((forall p, In p (fn_params g) -> is_reference (par_type p) = true) \/
        (kernel_function i = Some g /\ scheduled method sc ls i es modes (NativeUnrDeferredOrders.plan g args)))
      end.
Proof.
  intros j f head es method i sc ls Fn Site Head args modes.
  assert (Here : In (ECall head es) (syntax f)).
  { unfold syntax, body, outside.
    unfold text, function_expressions in Site.
    repeat rewrite in_app_iff in Site. repeat rewrite in_app_iff. tauto. }
  pose proof (proj1 (forallb_forall _ _) all_valid _ Fn) as All.
  pose proof (proj1 (forallb_forall _ _) All _ Here) as Test.
  cbn [valid] in Test. rewrite Head in Test.
  destruct (table_lookup i kernel_functions) as [g|] eqn:Look; [|discriminate].
  exists g. split; [reflexivity|].
  pose proof (proj1 (forallb_forall _ _) Test _ (D.possible_args ls es)) as Good.
  destruct (List.length args <? 2) eqn:Small.
  - apply Nat.ltb_lt in Small. exact (short_call _ _ _ _ Good Small).
  - apply Nat.ltb_ge in Small. split; [exact (all_defaults _ _ _ _ Look Good Small)|].
    assert (Many : 2 <= List.length es) by
      (pose proof (filter_length (fun e => negb (T.drops_self ls e)) es) as Len;
       rewrite <- Len; exact (Nat.le_trans _ _ _ Small (Nat.le_add_r _ _))).
    destruct (scanned _ _ _ _ _ _ Fn Here Head Many) as [One Both].
    pose proof (parameter_orders method sc ls i es) as Orders. cbv zeta in Orders. fold args modes in Orders.
    destruct modes as [ms|]; [exact (Orders Both)|].
    destruct (Orders One Small) as (h & Read & Rest).
    rewrite Look in Read. now injection Read as <-.
Qed.
