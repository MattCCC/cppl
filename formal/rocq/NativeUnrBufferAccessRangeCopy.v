(* The two aggregate copies precede mutation of a container field.
   Remember the operand and the exact initial state of the new cell,
   including the fresh clock consumed by a storage request. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxPlatform NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms
  NativeUnrEveryPlatform NativeUnrScope
  NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDecl
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferControl NativeUnrBufferDispatch
  NativeUnrBufferStatements NativeUnrBufferAccessPrograms NativeUnrBufferAccessBinding
  NativeUnrBufferAccessFlow NativeUnrBufferAccessDispatch NativeUnrBufferAccessOperands
  NativeUnrBufferAccessSteps NativeUnrBufferAccessSpecial NativeUnrBufferAccessControl
  NativeUnrBufferEndpoint NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferOrigins NativeUnrBufferProjections NativeUnrBufferStructural.
From CppL Require NativeCxxUnitRules.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses
  NativeUnrBufferUpdateDeclaration NativeCxxUnits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module D := NativeUnrBufferUpdateDeclaration.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation regular := (@respects stack_only unobserved _).

Inductive copy_site := PolynomialResult | ExpressionResult.
Definition site_index s := match s with PolynomialResult => 301 | ExpressionResult => 462 end%positive.
Definition site_name s :=
  match s with PolynomialResult => "Polynomial" | ExpressionResult => "Expression" end.
Definition site_source s := match s with PolynomialResult => "polynomial" | ExpressionResult => "lhs" end.
Definition site_class s := match s with PolynomialResult => 5 | ExpressionResult => 88 end%positive.
Definition site_field s := match s with PolynomialResult => 101 | ExpressionResult => 131 end%positive.
Definition site_type s := TyName (site_name s) [].
Definition site_decl s := SDecl (site_type s) "result" (IEq (EId (site_source s) [])).
Definition result_env s env p := ("result", LObj (RClass (site_class s)) p)::env.

Lemma copy_capture : forall site f, kernel_function (site_index site) = Some f ->
  resolved kernel_names (scope_of f) (site_type site) = Some (RClass (site_class site)) /\
  destructor kernel_tables (RClass (site_class site)) = None /\
  String.eqb (site_source site) "std::is_same_v" = false.
Proof.
  intros * Found.
  assert (Test : match kernel_function (site_index site) with
    | Some g => resolved kernel_names (scope_of g) (site_type site) = Some (RClass (site_class site)) /\
      destructor kernel_tables (RClass (site_class site)) = None /\
      String.eqb (site_source site) "std::is_same_v" = false
    | None => False end) by (destruct site; vm_compute; repeat split).
  now rewrite Found in Test.
Qed.

Lemma copy_program : forall site f env src kind cur k,
  kernel_function (site_index site) = Some f ->
  assoc (site_name site) env = None -> binding_at env (site_source site) src ->
  execute (scope_of f) kind cur env (site_decl site) k =
  L.sequel (L.into kernel_layout (RClass (site_class site)) (RLoc src))
    (fun v => L.with_cell v (fun p => k (result_env site env p))).
Proof.
  intros * Found NoneAt Bind. destruct (copy_capture _ _ Found) as [Ty [No X]].
  assert (Local : local_type kernel_names (scope_of f) (Text.declared env) (site_type site)
    = Some (RClass (site_class site))).
  { unfold local_type,site_type. rewrite D.declared_at,NoneAt. exact Ty. }
  unfold site_decl.
  rewrite (D.declaration_form _ _ _ _ _ _ (IEq (EId (site_source site) [])) _ eq_refl).
  unfold D.decl_program. rewrite Local. cbn [site_type is_reference Text.init_value].
  rewrite (eval_bound _ _ _ _ X Bind). unfold Text.with_object. rewrite No. reflexivity.
Qed.

Definition after_copy s v := if owns_storage v then tick s else s.
Definition source_at z i a c q s v w :=
  exists G sigma k K,
    led i G (sigma,Running (Load q k) K s) /\
    follows i (G,(sigma,Running (Load q k) K s)) z /\
    NativeUnrBufferPermissions.read_place i a q /\
    fetch (memory s) q = Some v /\ copying v = CopyOk /\
    coerce kernel_layout conversion_depth (RClass c) v = Some w.

Section Local.
Context {refs : reference_policy} {track : route}.
Variable z : O.ghost * drawing.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation safe := (protects i a n).
Local Abbreviation here K c s := (excludes i a n (Running c K s)).
Local Abbreviation writes := (write_place i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation checked := (bound_result i a n).

Definition initially {A} (p : L.prog A) (Q : A -> Prop) s :=
  forall K k, caught K -> (forall v, Q v -> safe K (k v)) ->
    (forall v, @scoped stack_only unobserved K closed (k v)) -> here K (p k) s.

Lemma start_anywhere : forall A (p : L.prog A) Q, checked p Q -> forall s, initially p Q s.
Proof. intros * OK s K k Catch Next Tail. exact (OK K k Catch Next Tail s). Qed.

Lemma initially_then : forall P p q s, initially p (accepts P) s ->
  regular q -> checked q (accepts P) -> initially (L.then_ p q) (accepts P) s.
Proof.
  intros * First Scope Next K k Catch Return Tail. unfold L.then_, L.sequel.
  apply First; [exact Catch| |].
  - intros [] H; first [exact (Next K k Catch Return Tail)|exact (Return _ H)].
  - intros []; first [exact (Scope K k Tail)|exact (Tail _)].
Qed.

Lemma requested_copy : forall ds K k s, caught K ->
  here K k (tick s) -> here K (Acquire ds k) s.
Proof.
  intros * Catch Next G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  cbn [perform] in Step. destruct (serve _ _ _ _); injection Step as _ <-;
    [exact (Catch _ _ _ _ Pending)|exact (Next _ _ Pending)].
Qed.

Lemma fresh_copy : forall A v (body : place -> L.prog A) Q s, results v ->
  (forall p, regular (body p)) ->
  (writes (at_cell (next s)) -> NativeUnrBufferDistance.recorded (next s) v ->
     initially (body (at_cell (next s))) Q (born v s)) ->
  initially (L.with_cell v body) Q s.
Proof.
  intros * Good Scope Value K k Catch Next Tail G sigma Try.
  pose (h := fun p => body p (fun x => Leave (k x))).
  change (pending i a n G sigma (Running (Begin v h) K s)) in Try.
  pose proof Try as (_ & _ & _ & _ & Run & _).
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Good)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  assert (Plain : ~ builds (next s) v (h (at_cell (next s)))).
  { refine (no_open (Automatic (next s)::K) _ _ _ _).
    unfold h. apply Scope. intro x. exact (Tail x). }
  pose proof (ordinary_begin _ _ _ _ _ _ _ _ _ Pending G eq_refl Run Plain) as Right.
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  refine (Value Right (record_begin _ _ _ _ _ _ _ _ _ Try) (Automatic (next s)::K)
    (fun x => Leave (k x)) (catch_automatic _ _ _ _ _ Catch) _ _ _ _ Pending).
  - intros x X. apply protect_leave. exact (Next x X).
  - intro x. exact (Tail x).
Qed.

Lemma sourced_copy : forall A c q (body : value -> L.prog A) Q, reads q ->
  (forall s v w, source_at z i a c q s v w -> results w ->
     initially (body w) Q (after_copy s v)) ->
  checked (L.sequel (L.into kernel_layout (RClass c) (RLoc q)) body) Q.
Proof.
  intros * Read Value K k Catch Next Tail s G sigma Try.
  pose (h := fun v => L.copy v (fun old =>
    L.initialize kernel_layout (RClass c) old (fun w => body w k))).
  change (pending i a n G sigma (Running (Load q h) K s)) in Try.
  pose proof Try as (Check & Ow & _ & _ & Run & Heap & m & _ & End).
  destruct (read_next _ _ _ _ _ _ _ Check Ow Run) as (v & Get & _).
  pose proof (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap (proj1 Read) Get) as Good.
  refine (known_load i a n K q h s v Read Get _ _ _ Try).
  unfold h,L.copy. destruct (copying v) eqn:Copy.
  - assert (Ready : here K (L.initialize kernel_layout (RClass c) v
        (fun w => body w k)) (after_copy s v)).
    { cbn [L.initialize L.given]. destruct (coerce _ _ _ _) as [w|] eqn:Convert; [|apply protect_fault].
      destruct (distance_path i a _ _ End) as (dst & Walk & Eq & _). subst dst.
      refine (Value s v w _ (permitted_conversion _ _ _ _ _ _ Convert Good) K k Catch Next Tail).
      exists G,sigma,h,K. exact (conj Run (conj Walk (conj Read (conj Get (conj Copy Convert))))). }
    unfold after_copy in Ready. destruct (owns_storage v);
      [apply requested_copy; [exact Catch|exact Ready]|exact Ready].
  - apply protect_acquire; [exact Catch|now apply protect_raise].
  - apply protect_fault.
Qed.

Theorem copied_declaration : forall site f env src kind cur k Q,
  kernel_function (site_index site) = Some f ->
  assoc (site_name site) env = None -> binding_at env (site_source site) src -> reads src ->
  (forall p, regular (k (result_env site env p))) ->
  (forall s v w, source_at z i a (site_class site) src s v w -> results w ->
    let t := after_copy s v in
    writes (at_cell (next t)) -> NativeUnrBufferDistance.recorded (next t) w ->
    initially (k (result_env site env (at_cell (next t)))) Q (born w t)) ->
  checked (execute (scope_of f) kind cur env (site_decl site) k) Q.
Proof.
  intros * Found NoneAt Bind Read Scope Body.
  rewrite (copy_program _ _ _ _ _ _ _ Found NoneAt Bind).
  apply sourced_copy; [exact Read|]. intros s v w Source Good.
  apply fresh_copy; [exact Good|exact Scope|exact (Body _ _ _ Source Good)].
Qed.
End Local.

(* RClass can pass an existing object through directly or via a braced
   singleton. Building the fields of either captured aggregate instead
   enforces the declared vector or map conversion. *)
Definition member_type site :=
  match site with
  | PolynomialResult => RVec (RClass 4%positive)
  | ExpressionResult => RMap None (RInt (KU 32)) (RInt (KI 128)) end.
Definition field_layout site :=
  let saved := (site_field site, member_type site, @None value) in
  let last := (102%positive, RInt (KI 128), Some (V_wide 0)) in
  match site with
  | PolynomialResult => [(100%positive,RClass 73%positive,None);saved;last]
  | ExpressionResult => [saved;last] end.
Lemma copy_layout : forall site, kernel_layout (site_class site) = Some (field_layout site).
Proof. intros []; vm_compute; reflexivity. Qed.

Lemma field_conversion : forall site n v q f count,
  coerce kernel_layout n (member_type site) v <> Some (VSpan q f count).
Proof.
  intros site [|n] v q f count Eq; [discriminate|].
  pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Eq 0) as Test.
  destruct site; discriminate Test.
Qed.

Lemma copied_field : forall site n v fs q f count,
  coerce kernel_layout n (RClass (site_class site)) v = Some (VObj (site_class site) fs) ->
  field_get (site_field site) fs = Some (VSpan q f count) ->
  v = VObj (site_class site) fs \/ v = VInit [VObj (site_class site) fs].
Proof.
  intros site [|n] v fs q f count Co Field; [discriminate|].
  destruct v; try discriminate Co.
  - cbn [coerce] in Co. destruct (has_type _ _) in Co; [left; now injection Co as -> ->|discriminate].
  - cbn [coerce] in Co. rewrite copy_layout in Co.
    destruct xs as [|x [|y [|z [|d rest]]]].
    2: destruct (has_type _ _) in Co; [right; now injection Co as ->|].
    all: destruct site; cbn [field_layout] in Co;
      repeat lazymatch type of Co with
      | context [coerce _ _ ?t ?v] =>
        let C := fresh "Coerced" in destruct (coerce kernel_layout n t v) eqn:C; try discriminate Co
      end; try discriminate Co.
    all: injection Co as <-; cbn [field_get site_field] in Field; try discriminate Field.
    all: injection Field as ->; exfalso; eapply field_conversion; eassumption.
Qed.

Definition original_field site v q f count :=
  exists fs, (v = VObj (site_class site) fs \/ v = VInit [VObj (site_class site) fs]) /\
    field_get (site_field site) fs = Some (VSpan q f count).

Lemma copied_projection : forall site z i a src s v w q f count,
  source_at z i a (site_class site) src s v w ->
  let t := after_copy s v in
  fetch (memory (born w t))
      (NativeCxxValue.member (at_cell (next t)) (site_field site)) = Some (VSpan q f count) ->
  original_field site v q f count.
Proof.
  intros * (_ & _ & _ & _ & _ & _ & _ & _ & _ & Co) t Get.
  destruct (converted_class_shape _ _ _ _ _ _ (or_introl eq_refl) Co) as [fs ->].
  unfold fetch in Get.
  cbn [born memory NativeCxxValue.member at_cell root lookup] in Get. rewrite Nat.eqb_refl in Get.
  assert (Field : field_get (site_field site) fs = Some (VSpan q f count)).
  { cbn [current path_get step_get version app NativeCxxValue.path
      NativeCxxValue.member at_cell contents] in Get.
    destruct (field_get _ _); exact Get. }
  exists fs. split; [exact (copied_field _ _ _ _ _ _ _ Co Field)|exact Field].
Qed.

Lemma copied_lookup : forall i a s v w,
  let t := after_copy s v in
  write_place i a (at_cell (next t)) ->
  lookup a (memory (born w t)) = lookup a (memory s).
Proof.
  intros i a s v w t [_ Diff]. cbn [born memory lookup].
  change (next t <> a) in Diff. rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Diff)).
  unfold t, after_copy. destruct (owns_storage v); reflexivity.
Qed.
