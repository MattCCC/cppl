(* An optional, expected or unique owner projects inside its own root.
   Structural replacements may change that root's generation. *)
From Stdlib Require Import List String Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics NativeCxxTyping
  NativeCxxLogic NativeCxxHeapLogic NativeKernelSelectorReplacement NativeKernelPathReplacement
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferCountOrigin
  NativeUnrBufferGeneration NativeUnrBufferRecovery NativeUnrBufferRepairShape
  NativeUnrBufferStoreSites NativeUnrBufferDamage NativeUnrBufferContainerView
  NativeUnrBufferEndpoint NativeUnrBufferVisible NativeUnrBufferLinks NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferReview NativeUnrMarks NativeUnrBufferAccessSteps
  NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms NativeUnrBufferAccessOperands
  NativeUnrBufferAccessArithmetic NativeUnrBufferAccessRoute.
From CppL Require NativeUnrBufferOperandOrigin NativeUnrBufferOperandHistory NativeCxxUnits NativeCxxUnitRules
  NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferDecl NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.

(* Only the outer value constrains this dereference. The payload
   may contain pointers or references to other roots. *)
Definition self_contained v :=
  match v with VOpt _ _ | VExp _ _ _ _ | VUniq _ => true | _ => container_tag v end.

Lemma self_container : forall v, container_value v -> self_contained v = true.
Proof. intros [] C; first [reflexivity|contradiction]. Qed.

Definition owner_type t := match t with ROpt _ | RExp _ _ | RUniq _ => true | _ => false end.

Lemma converted_self : forall layout n t v w, owner_type t = true ->
  coerce layout n t v = Some w -> self_contained w = true.
Proof.
  intros layout [|n] t v w Owner Co; [discriminate|].
  pose proof (NativeCxxUnitRules.coerce_not_braced _ _ _ _ _ Co) as NotList.
  pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Co 0) as Test.
  destruct t; try discriminate Owner.
  all: destruct w; try reflexivity.
  all: try match goal with xs : list value |- _ => exact (False_rect _ (NotList xs eq_refl)) end.
  all: cbn [coerce has_type] in Test; discriminate Test.
Qed.

Local Opaque conversion_depth.

Lemma changed_self : forall old b w, self_contained old = true ->
  changed old b w -> self_contained w = true.
Proof.
  intros * Tag Op. destruct (container_tag old) eqn:C.
  { apply self_container. exact (changed_container _ _ _ (proj1 (container_tag_spec _) C) Op). }
  destruct Op as [layout old v w Co|old v Ty|old Small| | |]; try reflexivity; try discriminate Tag.
  - destruct old; try discriminate Tag; try discriminate C.
    + exact (converted_self layout conversion_depth (ROpt t) v w eq_refl Co).
    + exact (converted_self layout conversion_depth (RExp t e) v w eq_refl Co).
    + discriminate Co.
  - destruct old; try discriminate Tag; try discriminate C; reflexivity.
Qed.

Lemma inner_self : forall st tail old w u, self_contained old = true ->
  path_set (st::tail) w old = Some u -> self_contained u = true.
Proof.
  intros * Tag SetAt. destruct (container_tag old) eqn:C.
  { apply self_container. exact (inner_container _ _ _ _ _ (proj1 (container_tag_spec _) C) SetAt). }
  apply path_write_parts in SetAt as (x & y & Read & _ & Put).
  destruct old; try discriminate Tag; try discriminate C; destruct st; try discriminate Read;
    first [destruct o|destruct good]; try discriminate Read; injection Put as <-; reflexivity.
Qed.

Lemma self_store : forall i G sigma K s b p w k M,
  owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  assign b (memory s) p w = Some M ->
  qualifies self_contained (fetch (memory s) (at_cell (root p))) = true ->
  qualifies self_contained (fetch M (at_cell (root p))) = true.
Proof.
  intros * Ow Run Put Before. unfold assign in Put.
  destruct (lookup (root p) (memory s)) as [old|] eqn:Read; [|discriminate].
  destruct (current _ _) eqn:Cur; [|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:SetAt; [|discriminate]. injection Put as <-.
  unfold fetch in Before |- *. cbn [root at_cell] in Before |- *.
  rewrite Read in Before. rewrite (lookup_update_same _ _ _ _ Read).
  change (self_contained u = true).
  destruct (NativeCxxValue.path p) as [|st tail] eqn:Route.
  2: { exact (inner_self _ _ _ _ _ Before SetAt). }
  injection SetAt as <-.
  destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Route) as [[_ Good]|(x & Look & Op)].
  - now apply self_container.
  - unfold fetch in Look. rewrite Read,Cur,Route in Look. injection Look as <-.
    exact (changed_self _ _ _ Before Op).
Qed.

Theorem allocated_self : forall i z a v h, checking i -> owed i ->
  self_contained v = true -> allocation i z a v h ->
  holds_at (at_cell a) self_contained z = true.
Proof.
  intros * Check Ow Tag (G & sigma & K & s & BeginAt & <- & Walk).
  set (u := (ghosted G (Running (Begin v h) K s),
    (sigma,Running (h (at_cell (next s))) (Automatic (next s)::K) (born v s)))) in *.
  assert (Start : prefix_at i u).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
      (sigma,Running (h (at_cell (next s))) (Automatic (next s)::K) (born v s)) BeginAt eq_refl). }
  assert (Good : holds_at (at_cell (next s)) self_contained u = true).
  { change (qualifies self_contained (fetch (memory (born v s)) (at_cell (next s))) = true).
    unfold fetch. cbn [at_cell root memory born lookup]. rewrite Nat.eqb_refl. exact Tag. }
  destruct (holds_at (at_cell (next s)) self_contained z) eqn:Final; [reflexivity|].
  destruct (first_loss _ (advances i) _ _ _ Walk Good Final)
    as (x & y & Prefix & Before & Edge & After & Rest).
  destruct (suffix_later _ _ _ Check Ow (followed_before _ _ _ _ _ Prefix) Start) as [Now Later].
  pose proof (Nat.lt_le_trans _ _ _ (Nat.lt_succ_diag_r (next s)) (O.later_bound _ _ Later)) as Below.
  destruct (projection_changed i (at_cell (next s)) self_contained _ _ Check Ow Now Below Edge Before After)
    as (H & tau & b & p & w & k & J & t & M & -> & -> & Root & Put).
  change (root p = next s) in Root. rewrite <- Root in Before,After.
  rewrite <- After. exact (self_store _ _ _ _ _ _ _ _ _ _ Ow Now Put Before).
Qed.

Section Indirect.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Variable path : NativeUnrBufferOperandOrigin.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation yields := (delivers i a n).
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables
  NativeUnrRun.kernel_marks).

(* The pending load and its source declaration must lie on one path.
   A common endpoint alone does not identify a local's allocation. *)
Definition self_birth b := exists v, self_contained v = true /\ recorded b v.

Lemma self_load : forall b, NativeUnrBufferOperandOrigin.linear i z path ->
  self_birth b -> writes (at_cell b) ->
  yields (L.load (at_cell b)) (fun v => self_contained v = true).
Proof.
  intros b Linear (v & Tag & h & J & t & H & tau & y & Birth & At) Right
    K k Catch Ret s G sigma Try.
  assert (Away : ~ access_at i a (G,(sigma,Running (Load (at_cell b) k) K s))).
  { intro Hit. destruct (proj2 (current_access _ _ _ _ _ _ _ Hit)) as (p & [-> _] & Root).
    exact (proj2 Right Root). }
  destruct (continue_prefix _ _ _ _ _ _ Try Away I) as (m & E & pick & ev & u & Le & Step & Pending).
  destruct (pending_load path z i a n b Right G sigma k K s Try) as (after & Edge).
  destruct Try as [Check [Ow _]].
  assert (Open : NativeUnrBufferOperandOrigin.on_path path (Running (Begin v h) J t)).
  { now exists H,tau,y. }
  pose proof (NativeUnrBufferOperandHistory.born_before_read _ _ _ _ _ _ _ _ _ _ v h
    Check Ow Linear Edge (ex_intro _ J (ex_intro _ t (conj Open At)))) as BirthAt.
  pose proof (allocated_self _ _ _ _ _ Check Ow Tag BirthAt) as Good.
  change (qualifies self_contained (fetch (memory s) (at_cell b)) = true) in Good.
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  cbn [NativeUnrMachine.step L.load perform] in Step.
  destruct (fetch (memory s) (at_cell b)) as [w|] eqn:Read;
    [|injection Step as _ <-; exact (no_stop _ _ _ _ _ _ Pending)].
  destruct w; try discriminate Good; injection Step as _ <-; exact (Ret _ Good s _ _ Pending).
Qed.

(* Both the operator-dispatch read and the pointee read are checked.
   With this shape only PSome or POwn can be returned. *)
Lemma indirect_result : forall b, NativeUnrBufferOperandOrigin.linear i z path ->
  self_birth b -> writes (at_cell b) ->
  yields (Text.dereference (stars kernel_tables) (RLoc (at_cell b)))
    (fun r => gives r /\ write_target i a r).
Proof.
  intros * Linear Birth Right. pose proof (self_load _ Linear Birth Right) as Read.
  assert (Part : yields (L.pointee (RLoc (at_cell b))) writes).
  { unfold L.pointee. eapply bind_result; [exact Read|]. intros w Good.
    destruct w; try discriminate Good; try apply fault_result;
      first [destruct o|destruct good]; first [apply writable_part; exact Right|apply fault_result]. }
  assert (Plain : yields (L.sequel (L.pointee (RLoc (at_cell b))) (fun q => L.done (RLoc q)))
    (fun r => gives r /\ write_target i a r)).
  { eapply bind_result; [exact Part|]. intros q Allowed. apply done_result.
    split; [now apply writable_read|intros p Eq; injection Eq as <-; exact Allowed]. }
  unfold Text.dereference. eapply bind_result; [exact Read|]. intros w Good.
  destruct w; first [discriminate Good|exact Plain].
Qed.

Theorem indirect_name : forall b sc env x, NativeUnrBufferOperandOrigin.linear i z path ->
  self_birth b -> writes (at_cell b) ->
  String.eqb x "std::is_same_v" = false -> binding_at env x (at_cell b) ->
  yields (evaluate sc env (EUn UDeref (EId x []))) (fun r => gives r /\ write_target i a r).
Proof.
  intros * Linear Birth Right Name Bind.
  change (yields (L.sequel (evaluate sc env (EId x [])) (Text.dereference (stars kernel_tables)))
    (fun r => gives r /\ write_target i a r)).
  rewrite (eval_bound sc env x _ Name Bind).
  exact (indirect_result _ Linear Birth Right).
Qed.
End Indirect.

(* Inspect each function separately, including declarations in nested
   lambdas. These names also occur at unrelated types in other scopes. *)
Definition indirect_uses e : list string :=
  match e with
  | ECall (EId "std::move" _) [EUn UDeref (EId x [])] => [x]
  | EUn UDeref (EId "system" []) => ["system"]
  | _ => [] end.

Definition indirect_declarations f :=
  (match fn_body f with Some s => simple_statements s | _ => [] end) ++
  flat_map (fun e => match e with ELambda _ _ _ s => simple_statements s | _ => [] end)
    (function_expressions f).

Definition self_call e :=
  match e with
  | ECall (EFunction j | EMethod _ _ _ j) _ =>
      match kernel_function j with
      | Some f => match kind_of kernel_names (scope_of f) (fn_return f) with
                  | Some (ByValue t) => owner_type t
                  | _ => false end
      | None => false end
  | _ => false end.

Definition self_initializer sc t rhs :=
  negb (is_reference t) && NativeUnrBufferDecl.fixed_type t &&
  match resolved kernel_names sc t, rhs with
  | Some (ROpt _), INone | Some (RMap _ _ _), INone => true
  | Some RAny, IEq e => self_call e
  | _, _ => false end.

Definition indirect_check (f : func) x :=
  negb (String.eqb x "std::is_same_v") &&
  existsb (fun s => match s with SDecl _ y _ => String.eqb x y | _ => false end)
    (indirect_declarations f) &&
  forallb (fun s => match s with SDecl t y rhs =>
    if String.eqb x y then self_initializer (scope_of f) t rhs else true | _ => true end)
    (indirect_declarations f).

Lemma indirect_capture : forallb (fun row =>
  forallb (indirect_check (snd row)) (flat_map indirect_uses (function_expressions (snd row))))
  kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem indirect_source : forall j f e x, kernel_function j = Some f ->
  In e (function_expressions f) -> In x (indirect_uses e) ->
  String.eqb x "std::is_same_v" = false /\
  (exists t rhs, In (SDecl t x rhs) (indirect_declarations f)) /\
  forall t rhs, In (SDecl t x rhs) (indirect_declarations f) ->
    self_initializer (scope_of f) t rhs = true.
Proof.
  intros * Found Part Name.
  pose proof (proj1 (forallb_forall _ _) indirect_capture _
    (proj1 (NativeUnrBufferWholeUses.function_uses _ _ Found))) as All.
  apply forallb_forall with (x:=x) in All; [|apply in_flat_map; now exists e].
  unfold indirect_check in All. cbn [snd] in All.
  apply andb_prop in All as [Before Sites]. apply andb_prop in Before as [Plain One].
  split; [now apply negb_true_iff|]. split.
  - apply existsb_exists in One as (s & Here & Match).
    destruct s; try discriminate Match. apply String.eqb_eq in Match. subst. eexists _,_. exact Here.
  - intros t rhs Here. apply forallb_forall with (x:=SDecl t x rhs) in Sites; [|exact Here].
    now rewrite String.eqb_refl in Sites.
Qed.

Section Initializing.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation yields := (delivers i a n).
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables
  NativeUnrRun.kernel_marks).
Local Abbreviation initial := (Text.init_value kernel_names kernel_global kernel_layout kernel_tables
  NativeUnrRun.kernel_marks).

Definition self_value v := results v /\ self_contained v = true.
Definition self_result r := match r with RVal v => self_value v | _ => False end.

Lemma initialize_self : forall t v, owner_type t = true -> results v ->
  yields (L.initialize kernel_layout t v) self_value.
Proof.
  intros * Owner Good.
  assert (Init : L.initialize kernel_layout t v =
    L.given Construct (coerce kernel_layout conversion_depth t v)).
  { destruct t; try discriminate Owner; destruct v; reflexivity. }
  rewrite Init. apply given_result. intros w Eq.
  exact (conj (permitted_conversion _ _ _ _ _ _ Eq Good) (converted_self _ _ _ _ _ Owner Eq)).
Qed.

Lemma into_self : forall t r, owner_type t = true -> gives r ->
  yields (L.into kernel_layout t r) self_value.
Proof.
  intros * Owner Good.
  assert (Into : L.into kernel_layout t r = L.sequel (L.obtain r) (L.initialize kernel_layout t)).
  { destruct t; try discriminate Owner; destruct r; reflexivity. }
  rewrite Into. eapply bind_result; [apply obtain_result; exact Good|].
  intros v Value. now apply initialize_self.
Qed.

Lemma auto_self : forall r, self_result r -> yields (L.into kernel_layout RAny r) self_value.
Proof.
  intros [v|p|p] Good; try contradiction Good. cbn [self_result] in Good.
  change (yields (L.initialize kernel_layout RAny v) self_value).
  assert (Init : L.initialize kernel_layout RAny v =
    L.given Construct (coerce kernel_layout conversion_depth RAny v)).
  { destruct v; reflexivity. }
  rewrite Init. apply given_result. generalize conversion_depth. intros [|d] w Eq; [discriminate|].
  destruct v; cbn [coerce] in Eq; try discriminate Eq; injection Eq as <-; exact Good.
Qed.

(* The auto cases need precisely a by-value result from the indicated
   numbered function. The explicit optional needs no call premise. *)
Theorem self_initial_value : forall sc env t rhs u,
  self_initializer sc t rhs = true -> local_type kernel_names sc (Text.declared env) t = Some u ->
  (forall e, rhs = IEq e -> self_call e = true -> yields (evaluate sc env e) self_result) ->
  yields (initial sc env u rhs) self_value.
Proof.
  intros * Checked Kind Call. unfold self_initializer in Checked.
  apply andb_prop in Checked as [Fixed Init]. apply andb_prop in Fixed as [_ Fixed].
  rewrite (NativeUnrBufferDecl.local_fixed _ _ _ Fixed) in Kind. rewrite Kind in Init.
  destruct u; try discriminate Init; destruct rhs; try discriminate Init.
  - apply done_result. split; [intros z [<-|[]]; exact I|reflexivity].
  - apply done_result. split.
    + intros z [<-|Empty]; [exact I|contradiction].
    + reflexivity.
  - cbn [Text.init_value]. eapply bind_result; [apply Call; [reflexivity|exact Init]|exact auto_self].
Qed.
End Initializing.
