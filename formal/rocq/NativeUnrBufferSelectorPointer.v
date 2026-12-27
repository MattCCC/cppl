(* An overwritten selector matters at a dereference only if its root
   received a different non-null pointer. Keep the actual edge causing
   the first such change, even after a null write or a no-op. *)
From Stdlib Require Import List String Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferWorld NativeUnrBufferCountOrigin
  NativeUnrBufferOperandOrigin NativeUnrBufferGeneration NativeUnrBufferRecovery
  NativeUnrBufferRepairShape NativeUnrBufferStoreSites NativeUnrBufferDamage NativeUnrBufferContainerView
  NativeUnrBufferOperandHistory NativeUnrBufferLexical NativeUnrBufferFactRows NativeUnrBufferFactSubject
  NativeUnrBufferExchangeRoots NativeUnrBufferClosures.
From CppL Require NativeUnrBufferRetained NativeUnrBufferPremise NativeUnrBufferFirst
  NativeUnrBufferSelected NativeUnrBufferFactPath NativeUnrBufferFields.
From CppL Require Import NativeCxxHeapLogic.
From CppL Require NativeUnrRun NativeUnrRunWithin NativeUnrLibrary NativeUnrSource NativeCxxOperands.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module R := NativeUnrBufferRetained.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module PF := NativeUnrBufferPremise.

Definition original q v :=
  container_tag v || NativeCxxOperands.value_same v (VPtr q) ||
  NativeCxxOperands.value_same v (VPtr None).

Lemma original_cases : forall q v, original q v = true <->
  container_value v \/ v = VPtr q \/ v = VPtr None.
Proof.
  intros. unfold original. rewrite !orb_true_iff, container_tag_spec,
    !NativeCxxOperands.value_same_iff. tauto.
Qed.

Lemma redirect_store : forall i G sigma K s b p w k M q,
  owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  assign b (memory s) p w = Some M ->
  qualifies (original q) (fetch (memory s) (at_cell (root p))) = true ->
  qualifies (original q) (fetch M (at_cell (root p))) = false ->
  O.whole p /\ b = false /\ exists old r,
    fetch (memory s) p = Some (VPtr old) /\ (old = q \/ old = None) /\
    w = VPtr (Some r) /\ Some r <> q.
Proof.
  intros * Ow Run Put Before After.
  destruct (qualifies container_tag (fetch (memory s) (at_cell (root p)))) eqn:Tag.
  { pose proof (container_store _ _ _ _ _ _ _ _ _ _ Ow Run Put Tag) as Kept.
    destruct (fetch M _) as [v|]; [|discriminate After].
    change (container_tag v = true) in Kept. change (original q v = false) in After.
    unfold original in After. rewrite Kept in After. discriminate. }
  unfold assign in Put. destruct (lookup _ _) as [[gen v]|] eqn:At; [|discriminate].
  destruct (current _ _) eqn:Current; [|discriminate].
  unfold fetch in Before,After,Tag. cbn [root at_cell] in Before,After,Tag.
  rewrite At in Before,Tag. change (original q v = true) in Before.
  assert (Old : exists old, v = VPtr old /\ (old = q \/ old = None)).
  { apply original_cases in Before as [C|[->| ->]].
    - apply container_tag_spec in C. change (container_tag v = false) in Tag. congruence.
    - exists q. auto.
    - exists None. auto. }
  destruct Old as (old & -> & Prior).
  destruct (NativeCxxValue.path p) as [|st tail] eqn:Whole; [|destruct st; discriminate Put].
  injection Put as <-. rewrite (lookup_update_same _ _ _ _ At) in After.
  change (original q w = false) in After.
  split; [exact Whole|].
  destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Whole) as [[_ Good]|(x & Read & Op)].
  { rewrite (proj2 (original_cases q w) (or_introl Good)) in After. discriminate. }
  assert (ReadOld : fetch (memory s) p = Some (VPtr old)).
  { unfold fetch. now rewrite At,Current,Whole. }
  rewrite ReadOld in Read. injection Read as <-.
  destruct (pointer_change _ _ _ Op) as [Flag [[r|] ->]].
  - split; [exact Flag|]. exists old,r. refine (conj ReadOld (conj Prior (conj eq_refl _))).
    intro Eq. rewrite (proj2 (original_cases q _) (or_intror (or_introl (f_equal VPtr Eq)))) in After.
    discriminate.
  - rewrite (proj2 (original_cases q _) (or_intror (or_intror eq_refl))) in After. discriminate.
Qed.

Definition redirected i z a q h :=
  exists G sigma p k K s M old r,
    let start := (G,(sigma,Running (Write false p (VPtr (Some r)) k) K s)) in
    let finish := (G,(sigma,Running k K (State M (next s)))) in
    led i G (snd start) /\ allocation i start a (VPtr q) h /\
    root p = a /\ O.whole p /\ fetch (memory s) p = Some (VPtr old) /\
    (old = q \/ old = None) /\ Some r <> q /\
    assign false (memory s) p (VPtr (Some r)) = Some M /\
    advances i start finish /\ follows i finish z.

Theorem selector_read : forall i z a q h s v,
  checking i -> owed i -> allocation i z a (VPtr q) h ->
  O.store_of (snd (snd z)) = Some s ->
  fetch (memory s) (at_cell a) = Some v ->
  (container_value v \/ v = VPtr q \/ v = VPtr None) \/ redirected i z a q h.
Proof.
  intros * Check Ow (G & sigma & K & u & BeginAt & <- & Walk) Store Read.
  destruct (original q v) eqn:Final; [left; now apply original_cases|right].
  pose (start := (ghosted G (Running (Begin (VPtr q) h) K u),
    (sigma,Running (h (at_cell (next u))) (Automatic (next u)::K) (born (VPtr q) u)))).
  assert (Ready : prefix_at i start).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell (VPtr q))
      (sigma,Running (h (at_cell (next u))) (Automatic (next u)::K) (born (VPtr q) u))
      BeginAt eq_refl). }
  assert (Good : holds_at (at_cell (next u)) (original q) start = true).
  { change (qualifies (original q) (fetch (memory (born (VPtr q) u)) (at_cell (next u))) = true).
    unfold fetch. cbn [at_cell root memory born lookup]. rewrite Nat.eqb_refl.
    exact (proj2 (original_cases q _) (or_intror (or_introl eq_refl))). }
  assert (Bad : holds_at (at_cell (next u)) (original q) z = false).
  { unfold holds_at. rewrite Store,Read. exact Final. }
  destruct (first_loss _ (advances i) _ _ _ Walk Good Bad)
    as (x & y & Prefix & Before & Edge & After & Rest).
  pose proof (followed_before _ _ _ _ _ Prefix) as Earlier.
  destruct (suffix_later _ _ _ Check Ow Earlier Ready) as [Run Later].
  pose proof (Nat.lt_le_trans _ _ _ (Nat.lt_succ_diag_r (next u)) (O.later_bound _ _ Later)) as Below.
  destruct (projection_changed i (at_cell (next u)) (original q) _ _ Check Ow Run Below Edge Before After)
    as (H & tau & b & p & w & k & J & t & M & -> & -> & Root & Put).
  change (root p = next u) in Root. rewrite <- Root in Before,After.
  destruct (redirect_store _ _ _ _ _ _ _ _ _ _ _ Ow Run Put Before After)
    as (Whole & -> & old & r & Seen & Prior & -> & Diff).
  exists H,tau,p,k,J,t,M,old,r. split; [exact Run|]. split.
  - exists G,sigma,K,u. exact (conj BeginAt (conj eq_refl Earlier)).
  - exact (conj Root (conj Whole (conj Seen (conj Prior (conj Diff
      (conj Put (conj Edge Rest))))))).
Qed.

(* Both arrow reads occur in the same store. Only a non-null
   pointer can pass from the closed alternatives to the field. *)
Theorem rule_redirect : forall i G sigma K s sc env x f ret a h q,
  let e := R.from_rule x f in
  let c := evaluated sc env e ret in
  let z := (G,(sigma,Running c K s)) in
  checking i -> owed i -> led i G (snd z) -> PF.fifth_form 321 sc e = true ->
  source_binding env x (at_cell a) -> allocation i z a (VPtr q) h ->
  (forall p v, PF.supplied_by (memory s) env e p v -> ~ argument_slot i p) ->
  redirected i z a q h \/
  exists p g, q = Some p /\ intern kernel_names f = Some g /\
    fetch (memory s) (at_cell a) = Some (VPtr (Some p)) /\
    (argument_slot i p -> R.unboxed (memory s) (NativeCxxValue.member p g)).
Proof.
  intros i G sigma K s sc env x f ret a h q e c z Check Ow Run Form Binding Alloc Outside.
  destruct (R.rule_dereferenced _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Form Binding)
    as (s' & w & E & Get & NotContainer). injection E as <-.
  destruct (R.rule_reads _ _ _ _ _ Form Binding) as (g & Field & Eq).
  unfold z,c,e in *. rewrite Eq in Run,Alloc |- *.
  unfold Text.arrow,L.pointee,L.read,L.sequel,L.load in Run,Alloc |- *.
  destruct (read_next _ _ _ _ _ _ _ Check Ow Run) as (v & Read & Next).
  rewrite Read in Get. injection Get as <-.
  destruct (selector_read _ _ _ _ _ _ _ Check Ow Alloc eq_refl Read)
    as [[Tag|[->| ->]]|Write]; [contradiction| | |now left].
  - destruct (read_next _ _ _ _ _ _ _ Check Ow Next) as (again & Again & Then).
    rewrite Read in Again. injection Again as <-. destruct q as [p|].
    + right. exists p,g. split; [reflexivity|]. split; [exact Field|].
      split; [exact Read|]. intro Slot.
      cbn [L.done Text.field_access Text.dereference L.sequel L.read L.load] in Then.
      destruct (read_next _ _ _ _ _ _ _ Check Ow Then) as (w & Get & _).
      exists w. split; [exact Get|]. intros u ->.
      exact (Outside p u (PF.InRule _ _ _ _ _ _ _ _ Binding Read Field Get) Slot).
    + exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow Then eq_refl)).
  - destruct (read_next _ _ _ _ _ _ _ Check Ow Next) as (again & Again & Then).
    rewrite Read in Again. injection Again as <-.
    exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow Then eq_refl)).
Qed.

Module Rows := NativeUnrBufferFactPath.
Module Slots := NativeUnrBufferSelected.
Module First := NativeUnrBufferFirst.

Lemma current_test : forall i G sigma c K s b v P, checking i -> owed i ->
  led i G (sigma,Running c K s) -> argument_slot i b -> test P ->
  fetch (memory s) b = Some v ->
  (forall z, fetch (memory (placed i)) b = Some z -> P z = true) -> P v = true.
Proof.
  intros * Check Ow Run Slot Which Read Init. destruct (P v) eqn:Bad; [reflexivity|].
  destruct (projection_loss _ _ _ _ _ _ _ _ _ Check Ow Run Slot Which Read Bad Init)
    as (H & tau & d & J & D & sig & p & w & k & L & t & N &
      _ & _ & Write & Root & Put & Before & After & _).
  pose proof (argument_preserved _ _ _ _ _ _ _ _ _ _ _ Check Ow Write Root Slot Which Put Before).
  congruence.
Qed.

Definition redirected_on i path parent :=
  exists x after a q h, path x after /\ from_node (on_path path) parent a q /\
    R.dereferenced a x /\ guarded_pointer h /\ redirected i x a q h.

Lemma row_or_redirect : forall i target path parent env,
  checking i -> owed i -> linear i target path -> argument_slot i parent ->
  watched (on_path path) parent env "fact" ->
  redirected_on i path parent \/ exists b, source_binding env "fact" b /\ argument_slot i b.
Proof.
  intros * Check Ow Whole Slot (b & Bind & a & q & Chosen & load & K & s & v &
    (G & sigma & y & There) & Read & NonNull & Other & Result).
  pose proof Chosen as (n & t & j & w & J & call & start & h & _ & _ & _ & _ & r & _ & Begin & Bound & Guard).
  pose proof (born_before_read i target path G sigma a load K s y (VPtr q) h
    Check Ow Whole There (ex_intro _ J (ex_intro _ r (conj Begin Bound)))) as Alloc.
  destruct (selector_read _ _ _ _ _ _ _ Check Ow Alloc eq_refl Read) as [[Container|[->|Null]]|Write].
  - contradiction.
  - right. exists b. split; [exists (RClass C_ArithmeticFact); now right|].
    destruct q as [q|]; [|contradiction].
    assert (RowsHere : Rows.rows_at path parent b).
    { exists a,q. exact (conj Chosen (Result q eq_refl)). }
    destruct (Rows.row_or_changed _ _ _ _ Check Ow Slot RowsHere) as [Changed|Index].
    + destruct (recover_rows _ _ _ _ Check Ow Whole Slot Changed)
        as (d & p & k & K' & s' & u & H & tau & after & Pick & At & Seen & Bad & _).
      pose proof (Slots.projected_slot _ _ _ Slot (Rows.node_projection _ _ _ _ Pick)) as Node.
      assert (Field : argument_slot i (NativeCxxValue.member p F_facts)).
      { apply (Slots.projected_slot _ _ _ Node). split; [reflexivity|]. exists [PField F_facts]. reflexivity. }
      pose proof (current_test _ _ _ _ _ _ _ _ _ Check Ow (proj1 (proj1 Whole _ _ At)) Field
        (or_introl eq_refl) Seen (placed_rows_kind _ _ Check Ow Node)).
      congruence.
    + exact (Rows.indexed_slot _ _ _ _ Slot Index).
  - contradiction.
  - left. do 5 eexists. refine (conj There (conj Chosen (conj _ (conj Guard Write)))).
    exists s,v. exact (conj eq_refl (conj Read Other)).
Qed.

Lemma intact_subject : forall i G sigma K s sc env e ret arg p g,
  checking i -> owed i -> led i G (sigma,Running (evaluated sc env e ret) K s) ->
  ~ passed_slot i arg ->
  (forall b, source_box env e (memory s) b -> fetch (memory s) b <> Some NativeKernelBoxes.empty_box) ->
  (forall b, source_box env e (memory s) b -> opens_part (memory s) b arg) ->
  source_box env e (memory s) (NativeCxxValue.member p g) -> argument_slot i p ->
  ~ R.unboxed (memory s) (NativeCxxValue.member p g).
Proof.
  intros * Check Ow Run Bad Nonempty Parts Here Slot Empty.
  destruct (damaged_subject _ _ _ _ _ _ _ Bad Nonempty Parts Here Slot Empty) as (w & Read & Invalid).
  assert (Field : argument_slot i (NativeCxxValue.member p g)).
  { apply (Slots.projected_slot _ _ _ Slot). split; [reflexivity|]. exists [PField g]. reflexivity. }
  pose proof (current_test _ _ _ _ _ _ _ _ subject Check Ow Run Field
    (or_intror eq_refl) Read (subject_at_entry _ _ Check Ow Field)) as Good.
  unfold subject in Good. rewrite Invalid in Good. destruct (pointer w); discriminate.
Qed.

(* Return to the first failed call, before an overwrite of the same
   value and an overwrite of a different pointer are conflated. *)
Theorem first_loss_redirect : forall i target, checking i -> owed i ->
  First.first_loss i target ->
  exists y path parent, linear i y path /\ argument_slot i parent /\ redirected_on i path parent.
Proof.
  intros * Check Ow (H & tau & j & args & call & J & t & arg & path &
        Run & [[Whole Trace] Valid] & Entry & Size & Position & Bad & _).
  destruct (source_event _ _ _ _ _ _ _ Entry (Trace (on_path path) (fun _ H => H))
    (frames_along _ _ _ Ow Run) Size arg Position)
    as [Good|(sc & env & e & Form & Lexical & Name & L & u & ret &
        (D & sig & after & At) & Source & Nonempty & Parts)]; [contradiction|].
  destruct (anchored_at _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Whole At Form Lexical)
    as (parent & Param & Proof & Local).
  pose proof (First.parent_intact _ _ _ Valid Param) as Parent.
  eexists _,path,parent. split; [exact Whole|]. split; [exact Parent|].
  assert (Outside : forall p v, PF.supplied_by (memory u) env e p v -> ~ argument_slot i p).
  { intros a w Has Slot.
    destruct (supplied_result _ _ _ _ _ _ Form Has Source) as (r & Eq & Sub & Read).
    apply Bad. exists r. exact (conj Eq (Slots.projected_slot _ _ _ Slot Sub)). }
  pose proof (proj1 (proj1 Whole _ _ At)) as Seen.
  pose proof (as_premise e sc Form) as Site.
  unfold argument_form in Form.
  repeat lazymatch type of Form with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Form
  end.
  - apply andb_prop in Form as [X F]. apply String.eqb_eq in X,F. subst.
    destruct (row_or_redirect _ _ _ _ _ Check Ow Whole Parent (proj2 Local))
      as [Change|(b & Bind & Slot)]; [exact Change|].
    pose proof (R.fact_loss _ _ _ _ _ _ _ _ _ Check Ow Seen Bind Outside Slot) as Empty.
    exfalso. refine (intact_subject _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Seen Bad Nonempty Parts _ Slot Empty).
    exists b. exact (conj Bind eq_refl).
  - destruct Local as (a & picked & init & Bind & Origin & Born & Guard).
    destruct (rule_redirect _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Seen Site Bind Born Outside)
      as [Change|(b & g & -> & Token & Read & Lost)].
    + eexists _,after,a,picked,init. refine (conj At (conj Origin (conj _ (conj Guard Change)))).
      exact (R.rule_dereferenced _ _ _ _ _ _ _ _ _ _ _ Check Ow Seen Site Bind).
    + pose proof (Slots.projected_slot _ _ _ Parent (Rows.node_projection _ _ _ _ Origin)) as Slot.
      exfalso. refine (intact_subject _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Seen Bad Nonempty Parts _ Slot (Lost Slot)).
      exists (at_cell a),b,g. exact (conj Bind (conj Read (conj Token eq_refl))).
Qed.

Theorem reserve_redirect : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists y path parent, linear i y path /\ argument_slot i parent /\ redirected_on i path parent.
Proof.
  intros * Check Ow Target.
  destruct (First.reserve_first _ _ _ _ _ _ _ _ Check Ow Target)
    as (q & v & h & _ & _ & _ & _ & Loss).
  exact (first_loss_redirect _ _ Check Ow Loss).
Qed.

(* Include shadowed names in the scan. The extra match for literal
   in 367 is harmless because its assignment is boolean. *)
Definition pointer_binding sc x (b : string * cty) :=
  String.eqb x (fst b) &&
    match resolved kernel_names sc (snd b) with Some RPtr => true | _ => false end.

Definition pointer_sites (row : positive * func) :=
  let '(j,f) := row in
  if at_heap_level f then [] else
  flat_map (fun e => match e with
    | EAssign (EId x []) rhs =>
        if existsb (pointer_binding (scope_of f) x) (function_binders f)
        then [(j,x,rhs)] else []
    | _ => [] end) (function_expressions f).

Definition next_argument := EUn UAddr
  (EIndex (EArrow (EId "primitive" []) "arguments") (EInt 0 SufNone)).

Lemma captured_pointer_sites :
  flat_map pointer_sites kernel_functions =
    [(326%positive,"lookup",ENull); (367%positive,"literal",EBool false);
     (475%positive,"term",next_argument)].
Proof. vm_compute. reflexivity. Qed.

Theorem no_local_assignment : forall f e a,
  kernel_function 321 = Some f -> In e (function_expressions f) -> NativeUnrBufferDirect.destination e <> Some a.
Proof.
  intros * Found Site Dest.
  assert (Pass : option_map (fun f => forallb (fun e =>
    match NativeUnrBufferDirect.destination e with Some _ => false | None => true end)
    (function_expressions f)) (kernel_function 321) = Some true) by (vm_compute; reflexivity).
  rewrite Found in Pass. injection Pass as Pass.
  pose proof (proj1 (forallb_forall _ _) Pass e Site) as Test.
  cbn beta in Test. rewrite Dest in Test. discriminate.
Qed.

Definition no_redirect p (k : rv -> command) c :=
  exists h, c = Peek p h /\ forall before,
    h (VPtr before) = Stuck Construct \/
    h (VPtr before) = Write false p (VPtr None) (k (RLoc p)).

Theorem pointer_assignment : forall j f x rhs t env p,
  kernel_function j = Some f -> In (EAssign (EId x []) rhs) (function_expressions f) ->
  In (x,t) (function_binders f) -> resolved kernel_names (scope_of f) t = Some RPtr ->
  binding_at env x p ->
  (j = 475%positive /\ x = "term" /\ rhs = next_argument) \/
  forall k, no_redirect p k (evaluated (scope_of f) env (EAssign (EId x []) rhs) k).
Proof.
  intros * Found Site Binder Kind Bound.
  assert (Hit : In (j,x,rhs) (flat_map pointer_sites kernel_functions)).
  { destruct (NativeUnrRunWithin.function_listed _ _ Found) as [Listed Level].
    apply in_flat_map. exists (j,f). split; [exact Listed|].
    unfold pointer_sites. rewrite Level. apply in_flat_map.
    exists (EAssign (EId x []) rhs). split; [exact Site|].
    assert (Mark : existsb (pointer_binding (scope_of f) x) (function_binders f) = true).
    { apply existsb_exists. exists (x,t). split; [exact Binder|].
      unfold pointer_binding. cbn [fst snd]. now rewrite String.eqb_refl,Kind. }
    rewrite Mark. now left. }
  rewrite captured_pointer_sites in Hit.
  destruct Hit as [Hit|[Hit|[Hit|[]]]]; injection Hit as <- <- <-.
  - right. intro k. unfold evaluated.
    rewrite (eval_assignment (scope_of f) env (EAssign (EId "lookup" []) ENull)
      (EId "lookup" []) "lookup" None p eq_refl eq_refl Bound).
    eexists. split; [reflexivity|]. intro. right. reflexivity.
  - right. intro k. unfold evaluated.
    rewrite (eval_assignment (scope_of f) env (EAssign (EId "literal" []) (EBool false))
      (EId "literal" []) "literal" None p eq_refl eq_refl Bound).
    eexists. split; [reflexivity|]. intro. left. reflexivity.
  - left. repeat split.
Qed.

(* The remaining term assignment is in predicate. Its by-value
   local is introduced immediately before entering the while loop. *)
Definition term_prefix body :=
  match body with
  | SBlock (SSeq _ (SSeq (SWhile c s) tail)) =>
      body = SBlock (SSeq (SDecl (TyPtr (TyConst (TyName "Term" []))) "term"
        (IEq (EUn UAddr (EId "condition" [])))) (SSeq (SWhile c s) tail))
  | _ => False end.

Theorem term_begin : forall f body env kind condition k,
  kernel_function 475 = Some f -> fn_body f = Some body ->
  binding_at env "condition" condition ->
  exists h, Text.body_in kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks (scope_of f) kind body env k = Begin (VPtr (Some condition)) h /\
    forall a, starts_loop (h (at_cell a)) = true.
Proof.
  intros * Found Body Bind.
  assert (Shape : match kernel_function 475 with
       | Some g => match fn_body g with Some s => term_prefix s | _ => False end
       | _ => False end) by (vm_compute; reflexivity).
  rewrite Found,Body in Shape. unfold term_prefix in Shape.
  repeat lazymatch type of Shape with
  | match ?s with _ => _ end => destruct s; try contradiction
  end.
  rewrite Shape. unfold Text.body_in.
  match goal with cond : NativeCxxSyntax.condition |- _ => destruct cond end.
  all: cbn [Text.exec_stmt Text.init_value Text.eval]; unfold Text.variable_named;
    destruct Bind as (t & [Bound|Bound]).
  all: rewrite Bound; eexists; split; [reflexivity|intros; reflexivity].
Qed.

(* Both a condition declaration and a standalone introduction followed
   by the null check have a first command other than Loop. *)
Lemma condition_guard : forall a k,
  starts_loop (Text.truth (casts kernel_tables) (RLoc (at_cell a)) k) = false.
Proof. reflexivity. Qed.

Lemma introduction_guard : forall env a k,
  starts_loop (evaluated check_scope (("introduction",LObj RPtr (at_cell a))::env)
    (EBin BEq (EId "introduction" []) ENull) k) = false.
Proof. reflexivity. Qed.

Lemma begin_before : forall i G sigma K s v h y z,
  let x := (G,(sigma,Running (Begin v h) K s)) in
  checking i -> owed i -> prefix_at i x -> advances i x y -> follows i y z ->
  next s < O.bound (world_at z).
Proof.
  intros i G sigma K s v h y z x Check Ow Run Edge Tail.
  pose proof (proj1 (suffix_later _ _ _ Check Ow (rt_step _ _ _ _ Edge) Run)) as Live.
  pose proof (proj2 (suffix_later _ _ _ Check Ow Tail Live)) as Later.
  destruct y as [H d]. destruct Edge as [Eq (a & e & Step)].
  cbn [snd] in Step. injection Step as _ <-. exact (O.later_bound _ _ Later).
Qed.

Theorem separate_begins : forall i target path v h K s w k J t,
  checking i -> owed i -> linear i target path ->
  on_path path (Running (Begin v h) K s) -> on_path path (Running (Begin w k) J t) ->
  starts_loop (h (at_cell (next s))) = false -> starts_loop (k (at_cell (next t))) = true ->
  next s <> next t.
Proof.
  intros * Check Ow [Along Order] (G & sigma & y & Left) (H & tau & z & Right) No Yes Same.
  destruct (Order _ _ _ _ Left Right) as [Eq|[A|B]].
  - injection Eq. intros. congruence.
  - destruct (Along _ _ Left) as (Run & Edge & _).
    pose proof (begin_before _ _ _ _ _ _ _ _ _ Check Ow Run Edge A) as Bound.
    change (next s < next t) in Bound. rewrite Same in Bound. exact (Nat.lt_irrefl _ Bound).
  - destruct (Along _ _ Right) as (Run & Edge & _).
    pose proof (begin_before _ _ _ _ _ _ _ _ _ Check Ow Run Edge B) as Bound.
    change (next t < next s) in Bound. rewrite Same in Bound. exact (Nat.lt_irrefl _ Bound).
Qed.
