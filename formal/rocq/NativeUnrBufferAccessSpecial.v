(* In the vector case each move projects the original parameter cell.
   The Reader uses an iterator obtained by map insertion. Its automatic
   binding stays in scope across the sum and the conditional update. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxOperands NativeCxxOrder NativeCxxSemantics NativeCxxTyping
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrScope NativeUnrMarks
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferActive NativeUnrBufferReview
  NativeUnrBufferStack NativeUnrBufferDecl
  NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferRangeShape NativeUnrBufferDistance
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessDispatch NativeUnrBufferAccessOperands
  NativeUnrBufferAccessControl NativeUnrBufferAccessSteps NativeUnrBufferAccessArithmetic
  NativeUnrBufferAccessLibrary NativeUnrBufferAccessMaps
  NativeUnrBufferAccessBuiltins NativeUnrBufferAccessPlans NativeUnrBufferAccessNames
  NativeUnrBufferAccessRoute
  NativeUnrBufferAccessIndirect NativeUnrBufferAccessBinding NativeUnrBufferStoreSites
  NativeUnrBufferAccessSelfReturn NativeUnrBufferAccessFlow
  NativeUnrBufferContainerView NativeUnrBufferSwapOperands.
From CppL Require NativeUnrArgumentPositions NativeUnrBufferAccessFrame NativeCxxUnits.
From CppL Require NativeCxxLogic NativeUnrBufferOperandOrigin NativeUnrBufferEmplace NativeUnrBufferSwap.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Module Args := NativeUnrArgumentPositions.
Module Frame := NativeUnrBufferAccessFrame.
Module Em := NativeUnrBufferEmplace.
Module Sw := NativeUnrBufferSwap.
Module Trace := NativeUnrBufferOperandOrigin.
Local Abbreviation regular := (@respects stack_only unobserved _).

Definition indexed_use j e :=
  match e with
  | ECall (EId ("std::move" | "std::forward") _) [EIndex (EId "operands" []) _] =>
      Pos.eqb j 313
  | _ => true end.

Lemma indexed_sites : forallb (fun jf =>
  forallb (indexed_use (fst jf)) (function_expressions (snd jf))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem indexed_move : forall j f name ts idx, kernel_function j = Some f ->
  In (ECall (EId name ts) [EIndex Sw.object idx]) (function_expressions f) ->
  (name = "std::move" \/ name = "std::forward") ->
  j = 313%positive.
Proof.
  intros * Found Here Name.
  pose proof (proj1 (W.function_uses _ _ Found)) as Member.
  pose proof (proj1 (forallb_forall _ _) indexed_sites _ Member) as Check.
  cbn [snd fst] in Check.
  pose proof (proj1 (forallb_forall _ _) Check _ Here) as Form.
  assert (Test : indexed_use j (ECall (EId "std::move" ts) [EIndex Sw.object idx]) = true).
  { destruct Name as [-> | ->]; exact Form. }
  exact (proj1 (Pos.eqb_eq j 313) Test).
Qed.

Lemma operands_parameter : forall f, kernel_function 313 = Some f ->
  nth_error (map (fun p => (par_name p, par_type p)) (fn_params f)) 2 =
    Some ("operands", Sw.operand_type) /\
  resolved kernel_names (scope_of f) Sw.operand_type = Some Sw.term_vector.
Proof.
  intros f Found.
  assert (Test : match kernel_function 313 with
    | Some g => nth_error (map (fun p => (par_name p, par_type p)) (fn_params g)) 2 =
        Some ("operands", Sw.operand_type) /\
        resolved kernel_names (scope_of g) Sw.operand_type = Some Sw.term_vector
    | None => False end) by (vm_compute; split; reflexivity).
  rewrite Found in Test. exact Test.
Qed.

Section Vectors.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation target := (fun r => gives r /\ write_target i a r).
Local Abbreviation own := (self_value i a).

Lemma copied_self : forall v, own v -> runs (L.copy v) own.
Proof.
  intros v Good K k Catch Ret. unfold L.copy, L.sequel.
  destruct (copying v).
  - destruct (owns_storage v); [apply protect_acquire; [exact Catch|]|]; exact (Ret _ Good).
  - apply protect_acquire; [exact Catch|apply protect_raise; exact Catch].
  - apply protect_fault.
Qed.

Lemma initialize_vector : forall t v, results v -> runs (L.initialize kernel_layout (RVec t) v) own.
Proof.
  intros t v Good.
  assert (Conversion : runs (L.given Construct (coerce kernel_layout conversion_depth (RVec t) v)) own).
  { apply given_result. intros w Eq. split.
    - exact (permitted_conversion _ _ _ _ _ _ Eq Good).
    - apply self_container. exact (proj2 (converted_vector _ _ _ _ _ Eq)). }
  unfold L.initialize.
  repeat lazymatch goal with
  | |- runs (L.given _ _) _ => exact Conversion
  | |- runs (L.sequel (L.given _ _) _) _ => eapply bind_result; [exact Conversion|exact copied_self]
  | |- runs (L.sequel (L.load _) _) _ =>
    eapply bind_result; [apply load_result; exact (range_base _ _ _ _ _ Good)|];
    intros w W; destruct w; try apply fault_result;
    apply copied_self; split; first [eapply vector_result; exact W|eapply row_result; exact W|reflexivity]
  | |- runs (match ?u with _ => _ end) _ => destruct u
  end.
Qed.

Lemma vector_into : forall t r, gives r -> runs (L.into kernel_layout (RVec t) r) own.
Proof.
  intros t r Good. eapply bind_result; [apply obtain_result; exact Good|].
  intros v V. now apply initialize_vector.
Qed.

Lemma location_target : forall p, writes p -> target (RLoc p).
Proof.
  intros p Write. split; [now apply writable_read|intros q Eq; injection Eq as <-; exact Write].
Qed.

Lemma mapped_target : forall p j, writes p ->
  runs (L.sequel (L.part p (PRow j)) (fun q =>
    L.done (RLoc (NativeCxxValue.member q s_second)))) target.
Proof.
  intros * Write. eapply bind_result; [apply writable_part; exact Write|].
  intros q Allowed. apply done_result, location_target.
  eapply write_projection; [exact Allowed|split; [reflexivity|now exists [PField s_second]]].
Qed.

Lemma map_target : forall less p k, orders i a n less -> writes p -> results k ->
  runs (L.map_subscript kernel_layout less p k) target.
Proof.
  intros * Order Place Key. unfold L.map_subscript.
  eapply bind_result; [apply as_map_result, writable_read; exact Place|]. intros [[[o t] u] rows] All.
  eapply bind_result; [apply conversion_result; exact Key|]. intros x X.
  eapply bind_result; [apply position_result; assumption|]. intros at_ _.
  eapply bind_result with (P := fun _ => True); [|intros; now apply mapped_target].
  destruct (snd at_); [apply done_result; exact I|].
  eapply bind_result; [apply blank_result|]. intros v V.
  eapply bind_result; [apply acquire_result|]. intros _ _. now apply insert_result.
Qed.

(* Return the actual iterator on both a hit and an insertion. *)
Definition iterator_on p r :=
  exists g j flag, r = RVal (VPair (VIter
    (Place (root p) (Some g) (NativeCxxValue.path p)) j) (VBool flag)).

Lemma exact_iterator : forall p j flag,
  runs (L.sequel (L.iterator p j) (fun it => L.done (RVal (VPair it (VBool flag))))) (iterator_on p).
Proof.
  intros * K k Catch Ret. apply protect_anchor. intro g. apply Ret. now exists g,j,flag.
Qed.

Lemma compared_iterator : forall less p arg row, orders_at i a n less -> writes p -> gives arg ->
  runs row results -> runs (L.compared_emplace kernel_layout less p arg row) (iterator_on p).
Proof.
  intros * Order Place Good Row. unfold L.compared_emplace.
  pose proof (writable_read _ _ _ Place) as Read.
  eapply bind_result; [apply as_map_result; exact Read|]. intros [[[o t] u] rows] All.
  apply keyed_result; [exact Good| |].
  - intros b v k. apply search_not_ctor. intros (cl & j & ret & _ & Eq & _). discriminate.
  - intros key q Key Q.
    eapply bind_result; [apply find_row_result; assumption|]. intros at_ _.
    destruct (snd at_); [apply exact_iterator|].
    eapply bind_result; [apply acquire_result|]. intros _ _.
    eapply bind_result; [apply obtain_result; exact Key|]. intros x X.
    eapply bind_result; [apply conversion_result; exact X|]. intros y Y.
    eapply bind_result; [exact Row|]. intros v V.
    eapply bind_result; [apply conversion_result; exact V|]. intros w W.
    eapply bind_result; [apply again_result; assumption|]. intros _ _.
    eapply bind_result; [apply insert_result; assumption|]. intros _ _. apply exact_iterator.
Qed.

Lemma unborrowed_indexed : forall p key,
  writes p -> gives key -> comparisons i a n ->
  runs (L.load p) (fun v => no_span v = true) ->
  runs (Text.index_any kernel_layout (functors kernel_tables) (RLoc p) key) target.
Proof.
  intros * Place Good Calls Load.
  assert (Sequence : runs (L.sequel (L.read key) (L.subscript (RLoc p))) target).
  { eapply bind_result; [apply read_result; exact Good|]. intros v _. unfold L.subscript.
    eapply bind_result with (P := fun _ => True); [apply given_result; intros; exact I|].
    intros j _. eapply bind_result; [exact Load|]. intros w Shape.
    destruct w; try discriminate Shape; try apply fault_result.
    - destruct (String.get _ _); [|apply fault_result].
      apply done_result. split; [apply O.every_leaf; [reflexivity|exact I]|intros; discriminate].
    - destruct (Nat.ltb _ _); [|apply fault_result].
      eapply bind_result; [apply writable_part; exact Place|]. intros q Allowed.
      apply done_result. exact (location_target _ Allowed). }
  unfold Text.index_any. eapply bind_result; [exact Load|].
  intros v V. destruct v; try exact Sequence. destruct order as [c|].
  - destruct key; try apply fault_result.
    all: eapply bind_result;
      [apply compared_iterator; [now apply compare_result|exact Place|exact Good|apply blank_result]|];
      intros pair (g & j & flag & ->); apply mapped_target;
      eapply write_projection; [exact Place|split; [reflexivity|exists []; now rewrite app_nil_r]].
  - eapply bind_result; [apply obtain_result; exact Good|]. intros x X.
    unfold Text.with_order. eapply bind_result; [apply as_map_result, writable_read; exact Place|].
    intros table _. apply map_target; [now apply map_order_result|exact Place|exact X].
Qed.

Lemma writable_indexed : forall p key,
  writes p -> gives key -> comparisons i a n ->
  runs (L.load p) (fun v => self_contained v = true) ->
  runs (Text.index_any kernel_layout (functors kernel_tables) (RLoc p) key) target.
Proof.
  intros * Place Good Calls Load.
  apply unborrowed_indexed; [exact Place|exact Good|exact Calls|].
  eapply widen_result; [exact Load|]. intros [] Shape; first [reflexivity|discriminate Shape].
Qed.
End Vectors.

Section Bound.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation target := (fun r => gives r /\ write_target i a r).

Lemma indexed_cell : forall b sc env x key, Trace.linear i z path ->
  self_birth z path b -> writes (at_cell b) -> binding_at env x (at_cell b) ->
  String.eqb x "std::is_same_v" = false ->
  Text.object_class marks sc env (EId x []) = None ->
  comparisons i a n -> runs (evaluate sc env key) gives ->
  runs (evaluate sc env (EIndex (EId x []) key)) target.
Proof.
  intros * Linear Birth Place Bind Name Plain Calls Key.
  cbn [Text.eval]. rewrite Plain.
  change (runs (L.sequel (evaluate sc env (EId x [])) (fun r =>
    L.sequel (evaluate sc env key) (fun j =>
      Text.table_call marks (table_here marks sc (EId x [])) Subscripts r [j]
        (Text.index_any kernel_layout (functors kernel_tables) r j)))) target).
  rewrite (eval_bound sc env x _ Name Bind).
  change (runs (L.sequel (evaluate sc env key) (fun j =>
    Text.table_call marks (table_here marks sc (EId x [])) Subscripts (RLoc (at_cell b)) [j]
      (Text.index_any kernel_layout (functors kernel_tables) (RLoc (at_cell b)) j))) target).
  eapply bind_result; [exact Key|]. intros j Good.
  apply table_choice; [|intros; reflexivity].
  apply writable_indexed; [exact Place|exact Good|exact Calls|].
  exact (self_load z path i a n b Linear Birth Place).
Qed.

Theorem indexed_operand : forall b sc env key, Trace.linear i z path ->
  self_birth z path b -> writes (at_cell b) -> binding_at env "operands" (at_cell b) ->
  comparisons i a n -> runs (evaluate sc env key) gives ->
  runs (evaluate sc env (EIndex Sw.object key)) target.
Proof.
  intros * Linear Birth Place Bind Calls Key.
  exact (indexed_cell b sc env "operands" key Linear Birth Place Bind eq_refl
    (proj1 (ordinary_operands sc env)) Calls Key).
Qed.

Theorem bind_operands : forall B f code env r (body : links -> L.prog B) Q,
  kernel_function 313 = Some f -> gives r ->
  (forall p, regular (body (("operands",LObj Sw.term_vector p)::env))) ->
  (forall b, writes (at_cell b) -> self_birth z path b ->
    checked (body (("operands",LObj Sw.term_vector (at_cell b))::env)) Q) ->
  checked (Text.declare_handed kernel_names kernel_layout marks (scope_of f) code
    Sw.operand_type "operands" r env body) Q.
Proof.
  intros * Found Value Scoped Body.
  pose proof (proj2 (operands_parameter _ Found)) as Ty.
  assert (Hand : Text.declare_handed kernel_names kernel_layout marks (scope_of f) code
      Sw.operand_type "operands" r env body =
    L.sequel (L.into kernel_layout Sw.term_vector r) (fun v =>
      L.with_cell v (fun p => body (("operands",LObj Sw.term_vector p)::env)))).
  { unfold Text.declare_handed. rewrite Ty. destruct code,r; unfold Text.declare; rewrite Ty; reflexivity. }
  rewrite Hand. eapply open_bind; [apply vector_into; exact Value|].
  intros v [Good Shape]. apply recorded_cell; [exact Good|exact Scoped|].
  intros b Write Birth. exact (Body b Write (ex_intro _ v (conj Shape Birth))).
Qed.
End Bound.

Section Pair.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation target := (fun r => gives r /\ write_target i a r).

Lemma natural_iterator : forall p k row, writes p -> results k ->
  runs row results -> runs (L.map_emplace kernel_layout L.natural_order p k row) (iterator_on p).
Proof.
  intros * Place Key Row. unfold L.map_emplace.
  eapply bind_result; [apply as_map_result, writable_read; exact Place|]. intros [[[o t] u] rows] All.
  eapply bind_result; [apply conversion_result; exact Key|]. intros x X.
  eapply bind_result; [apply position_result; [apply natural_result|exact X|exact All]|]. intros at_ _.
  destruct (snd at_); [apply exact_iterator|].
  eapply bind_result; [exact Row|]. intros v V.
  eapply bind_result; [apply conversion_result; exact V|]. intros w W.
  eapply bind_result; [apply acquire_result|]. intros _ _.
  eapply bind_result; [apply insert_result; assumption|]. intros _ _. apply exact_iterator.
Qed.

Lemma emplace_iterator : forall p args, comparisons i a n -> writes p ->
  List.length args <= 2 -> Forall gives args ->
  runs (Text.map_method kernel_layout (functors kernel_tables) "try_emplace" (RLoc p) args)
    (iterator_on p).
Proof.
  intros * Calls Write Len All. cbn [Text.map_method L.located]. unfold Text.by_order.
  eapply bind_result; [apply as_map_result, writable_read; exact Write|].
  intros [[[[c|] t] u] rows] _.
  - destruct args as [|x [|y [|z more]]]; try apply fault_result.
    + apply compared_iterator; [now apply compare_result|exact Write|exact (Forall_inv All)|].
      apply obtain_result. exact (Forall_inv (Forall_inv_tail All)).
    + exact (False_rect _ (Nat.nle_succ_0 _ (le_S_n _ _ (le_S_n _ _ Len)))).
  - destruct args as [|x [|y [|z more]]]; try apply fault_result.
    + eapply bind_result; [apply obtain_result; exact (Forall_inv All)|]. intros. apply fault_result.
    + eapply bind_result; [apply obtain_result; exact (Forall_inv All)|]. intros key Key.
      eapply bind_result; [apply obtain_result; exact (Forall_inv (Forall_inv_tail All))|]. intros v V.
      apply natural_iterator; [exact Write|exact Key|now apply done_result].
    + exact (False_rect _ (Nat.nle_succ_0 _ (le_S_n _ _ (le_S_n _ _ Len)))).
Qed.

Variable moving : bool.
Local Abbreviation emplace_args := (Em.emplace_args moving).

Theorem emplace_source : forall f env p,
  kernel_function (accumulate_id moving) = Some f -> comparisons i a n ->
  binding_at env "into" p -> writes p ->
  (forall e, In e emplace_args -> runs (evaluate (scope_of f) env e) gives) ->
  runs (evaluate (scope_of f) env (Em.emplace_expr moving))
    (iterator_on (NativeCxxValue.member p F_terms)).
Proof.
  intros * Found Calls Bind Write Each.
  pose proof (proj2 (Em.reader_binding moving _ Found)) as Table.
  assert (Field : named_slot Em.into_terms = Some ("into",Some F_terms)) by (vm_compute; reflexivity).
  change (runs (L.sequel (evaluate (scope_of f) env Em.into_terms)
    (fun r => L.operands false (Text.roles_in (Text.drops_self env)
      (Text.rests kernel_names kernel_global kernel_layout kernel_tables (scope_of f) env)
      (evaluate (scope_of f) env) emplace_args)
      (Text.table_method kernel_layout kernel_tables marks
        (table_here marks (scope_of f) Em.into_terms) "try_emplace" r)))
    (iterator_on (NativeCxxValue.member p F_terms))).
  rewrite (eval_named_slot _ _ _ _ _ _ Field Bind),Table.
  apply roles_result; [exact Each|]. intros rs Len All.
  apply emplace_iterator; [exact Calls| |exact Len|exact All].
  eapply write_projection; [exact Write|split; [reflexivity|now exists [PField F_terms]]].
Qed.

Local Abbreviation here K c s := (excludes i a n (Running c K s)).
Local Abbreviation safe := (protects i a n).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).

(* A load keeps its state, including the fields of a structured binding. *)
Lemma known_load : forall K p k s v, NativeUnrBufferPermissions.read_place i a p ->
  fetch (memory s) p = Some v -> here K (k v) s -> here K (Load p k) s.
Proof.
  intros * [_ Other] Next More G sigma Try.
  assert (Away : forall q, reads_writes (Load p k) q -> root q <> a).
  { intros q [-> Whole]. exact (Other Whole). }
  destruct (continue_command _ _ _ _ _ _ _ _ Try Away I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  cbn [perform] in Step. rewrite Next in Step.
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  destruct v; injection Step as _ <-; first [exact (no_stop _ _ _ _ _ _ Pending)|exact (More _ _ Pending)].
Qed.

Definition iterator_slot := Frame.bound_slot.

Definition after_binding b q j (m : L.prog control) (Q : control -> Prop) :=
  forall K k, catch K -> (forall c, Q c -> safe K (k c)) ->
    (forall c, @scoped stack_only unobserved K closed (k c)) ->
    forall s, iterator_slot b q j s -> here K (m k) s.

Lemma bound_iterator : forall sc env body q j flag Q, writes q ->
  (forall b, writes (at_cell b) -> recorded b (VPair (VIter q j) (VBool flag)) ->
    after_binding b q j (body (Em.pair_names env b)) Q) ->
  checked (Text.declare_names kernel_layout sc TyAuto ["entry"; "inserted"]
    (RVal (VPair (VIter q j) (VBool flag))) env body) Q.
Proof.
  intros * Write Body K k Catch Next Tail s G sigma Try.
  pose (v := VPair (VIter q j) (VBool flag)).
  pose (h := fun p => L.members_of p (fun ps =>
    Text.bind_names ["entry"; "inserted"] ps env body (fun u => Leave (k u)))).
  change (pending i a n G sigma (Running (Begin v h) K s)) in Try.
  pose proof Try as (_ & _ & _ & _ & Run & _).
  assert (Value : results v).
  { intros r [<- | [<-| [<-| []]]]; [apply pair_range|exact (writable_read i a _ Write)|exact I]. }
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Value)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  assert (Plain : ~ builds (next s) v (h (at_cell (next s)))).
  { intros (t & u & r & Eq & _). discriminate Eq. }
  pose proof (ordinary_begin _ _ _ _ _ _ _ _ _ Pending G eq_refl Run Plain) as Right.
  pose proof (record_begin _ _ _ _ _ _ _ _ _ Try) as Birth.
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  assert (Get : fetch (memory (born v s)) (at_cell (next s)) = Some v).
  { unfold at_cell. cbn [born memory]. rewrite NativeCxxLogic.fetch_here. reflexivity. }
  refine (known_load _ _ _ _ _ (writable_read i a _ Right) Get _ _ _ Pending).
  apply (Body _ Right Birth); [now apply catch_automatic| | |].
  - intros c C. apply protect_leave. exact (Next c C).
  - intro c. exact (Tail c).
  - split; [apply Nat.lt_succ_diag_r|]. unfold Em.first_field, NativeCxxValue.member, at_cell.
    cbn [born memory]. rewrite NativeCxxLogic.fetch_here. reflexivity.
Qed.

Theorem entry_binding : forall f env p kind current body Q,
  kernel_function (accumulate_id moving) = Some f -> comparisons i a n ->
  binding_at env "into" p -> writes p ->
  (forall e, In e emplace_args -> runs (evaluate (scope_of f) env e) gives) ->
  (forall b q j flag, writes (at_cell b) -> writes q ->
    recorded b (VPair (VIter q j) (VBool flag)) ->
    after_binding b q j (body (Em.pair_names env b)) Q) ->
  checked (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks
    (scope_of f) kind current env (Em.entry_binding moving) body) Q.
Proof.
  intros * Found Calls Bind Write Each Body. cbn [Em.entry_binding Text.exec_stmt].
  eapply open_bind; [exact (emplace_source _ _ _ Found Calls Bind Write Each)|].
  intros r (g & j & flag & ->).
  assert (Field : writes (NativeCxxValue.member p F_terms)).
  { eapply write_projection; [exact Write|split; [reflexivity|now exists [PField F_terms]]]. }
  apply bound_iterator.
  - eapply write_projection; [exact Field|split; [reflexivity|exists []; now rewrite app_nil_r]].
  - intros b Right Birth. eapply Body; [exact Right| |exact Birth].
    eapply write_projection; [exact Field|split; [reflexivity|exists []; now rewrite app_nil_r]].
Qed.

Lemma same_part : forall K p st k s,
  (forall g, here K (k (extend g p st)) s) -> here K (Part p st k) s.
Proof.
  intros * Next G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  cbn [perform] in Step. destruct (lookup _ _) as [c|]; [destruct (current p c)|];
    injection Step as _ <-; first [exact (Next _ _ _ Pending)|exact (no_stop _ _ _ _ _ _ Pending)].
Qed.

Lemma same_load : forall K p k s, NativeUnrBufferPermissions.read_place i a p ->
  (forall v, here K (k v) s) -> here K (Load p k) s.
Proof.
  intros * Read Next G sigma Try.
  pose proof Try as (Check & Ow & _ & _ & Run & _).
  pose proof (checking_fault _ _ _ _ _ _ Access Check Ow Run) as No.
  cbn [perform] in No. destruct (fetch (memory s) p) as [v|] eqn:Get; [|contradiction].
  exact (known_load _ _ _ _ _ Read Get (Next v) _ _ Try).
Qed.

Definition stationary r := match r with RMove _ => False | _ => True end.
Definition sum_input r := gives r /\ stationary r.

Lemma entry_location : forall f env b q j K k s, kernel_function (accumulate_id moving) = Some f ->
  binding_at env "entry" (Em.first_field b) -> writes (at_cell b) ->
  writes q -> iterator_slot b q j s ->
  (forall p, writes p -> here K (k (RLoc p)) s) ->
  here K (evaluate (scope_of f) env entry_arrow k) s.
Proof.
  intros * Found Bind Pair Place [_ Get] Ret.
  rewrite (entry_access moving _ _ _ _ Found Bind).
  pose proof (part_read i a (at_cell b) 0 (PField s_first) (proj1 Pair)) as Read.
  apply (known_load _ _ _ _ _ Read Get), (known_load _ _ _ _ _ Read Get).
  apply same_load; [now apply writable_read|]. intro v.
  assert (Project : forall st,
      here K (L.part q st (fun p => k (RLoc (NativeCxxValue.member p s_second)))) s).
  { intros st. apply same_part. intro g. apply Ret.
    eapply write_projection; [exact Place|split; [reflexivity|]].
    exists [st; PField s_second]. cbn [NativeCxxValue.member extend NativeCxxValue.path].
    now rewrite <- app_assoc. }
  destruct v; try apply protect_fault.
  - destruct (Nat.ltb _ _); [apply Project|apply protect_fault].
  - apply Project.
Qed.

Lemma entry_target : forall f env b q j K k s, kernel_function (accumulate_id moving) = Some f ->
  binding_at env "entry" (Em.first_field b) -> writes (at_cell b) ->
  writes q -> iterator_slot b q j s ->
  (forall r, target r -> here K (k r) s) ->
  here K (evaluate (scope_of f) env entry_arrow k) s.
Proof.
  intros * Found Bind Pair Place Slot Ret.
  refine (entry_location _ _ _ _ _ _ _ _ Found Bind Pair Place Slot _).
  intros p Write. exact (Ret _ (location_target i a p Write)).
Qed.

Definition update_entry := EAssign entry_arrow (EUn UDeref (EId "combined" [])).

Definition present v :=
  match v with VExp _ _ true _ | VOpt _ (Some _) | VUniq (Some _) => true | _ => false end.

Lemma owner_part : forall p K k s v, writes p -> fetch (memory s) p = Some v ->
  present v = true -> (forall st g, here K (k (RLoc (extend g p st))) s) ->
  here K (Text.dereference (stars kernel_tables) (RLoc p) k) s.
Proof.
  intros * Cell Get Has Ret.
  apply (known_load _ _ _ _ _ (writable_read i a _ Cell) Get).
  destruct v; try discriminate Has; cbn [present] in Has;
    repeat match type of Has with
    | context [match ?r with _ => _ end] => destruct r
    end; try discriminate Has;
    apply (known_load _ _ _ _ _ (writable_read i a _ Cell) Get), same_part; apply Ret.
Qed.

Lemma update_result : forall f env b q j d K k s v,
  kernel_function (accumulate_id moving) = Some f -> binding_at env "entry" (Em.first_field b) ->
  binding_at env "combined" (at_cell d) -> writes (at_cell b) -> writes q ->
  iterator_slot b q j s -> writes (at_cell d) ->
  fetch (memory s) (at_cell d) = Some v -> present v = true ->
  catch K -> (forall r, gives r -> safe K (k r)) ->
  here K (evaluate (scope_of f) env update_entry k) s.
Proof.
  intros * Found Bind Local Pair Place Slot Cell Get Has Catch Ret.
  change (here K (evaluate (scope_of f) env (EId "combined" []) (fun val =>
    Text.dereference (stars kernel_tables) val (fun rhs =>
      evaluate (scope_of f) env entry_arrow (fun lhs =>
        match lhs with RLoc p => L.assign_from kernel_layout p rhs | _ => L.fault Access end k)))) s).
  rewrite (eval_bound (scope_of f) env "combined" _ eq_refl Local).
  apply (owner_part _ _ _ _ _ Cell Get Has). intros st g.
  apply (entry_target _ _ _ _ _ _ _ _ Found Bind Pair Place Slot).
  intros [w|r|r] [Good Access]; try apply protect_fault.
  eapply assign_result; [exact (Access r eq_refl) |exact (part_read i a _ g st (proj1 Cell))|
    exact Catch|intros z ->; exact (Ret _ Good)].
Qed.

Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Definition sum_args := [EId "type_" []; entry_arrow; EId "coefficient" []].
Definition sum_call := ECall (EFunction 282) sum_args.
Definition sum_error := ECall (EId "std::unexpected" [])
  [ECall (EMember (EId "combined" []) "error") []].
Definition sum_after tail := SSeq
  (SIf false SSkip (CExpr (EUn UNot (EId "combined" [])))
    (SBlock (SReturn (Some sum_error))) SSkip)
  (SSeq (SExpr update_entry) tail).
Definition sum_sequence tail := SSeq (SDecl TyAuto "combined" (IEq sum_call)) (sum_after tail).
Definition combined_name sc env d :=
  ("combined",LObj (declared_type kernel_names kernel_global kernel_tables sc
    (Text.declared env) RAny (IEq sum_call)) (at_cell d))::env.

Lemma sum_finish : forall kind r c k,
 L.then_ (L.then_ (Text.finish kernel_layout kind r) (L.done CNext)) c k =
 Text.finish kernel_layout kind r k.
Proof. intros [] [| |]; reflexivity. Qed.

Lemma sum_branch : forall f env b q j d v kind cur tail body K k s,
  kernel_function (accumulate_id moving) = Some f -> writes (at_cell b) -> writes q ->
  iterator_slot b q j s -> writes (at_cell d) ->
  fetch (memory s) (at_cell d) = Some v -> self_contained v = true ->
  let ctx := combined_name (scope_of f) (Em.pair_names env b) d in
  runs (evaluate (scope_of f) ctx sum_error) gives ->
  checked (execute (scope_of f) kind cur ctx tail body) (kind_control i a kind) ->
  catch K -> (forall c, kind_control i a kind c -> safe K (k c)) ->
  (forall c, @scoped stack_only unobserved K closed (k c)) ->
  here K (execute (scope_of f) kind cur ctx (sum_after tail) body k) s.
Proof.
  intros * Found Pair Place Slot Cell Get Shape ctx Error Tail Catch Next Scope.
  unfold sum_after. cbn [Text.exec_stmt Text.test Text.eval].
  eapply (known_load _ _ _ _ _ (writable_read i a _ Cell) Get).
  assert (Yes : present v = true -> here K (evaluate (scope_of f) ctx update_entry
      (fun _ => execute (scope_of f) kind cur ctx tail body k)) s).
  { intro Has. refine (update_result f ctx b q j d K _ s v Found _ _ Pair Place Slot Cell Get Has Catch _).
    - eexists. right. reflexivity.
    - eexists. left. reflexivity.
    - intros _ _. exact (Tail K k Catch Next Scope). }
  assert (No : safe K (evaluate (scope_of f) ctx sum_error
     (fun r => L.then_ (L.then_ (Text.finish kernel_layout kind r) (L.done CNext))
       (execute (scope_of f) kind cur ctx (SSeq (SExpr update_entry) tail) body) k))).
  { apply Error; [exact Catch|]. intros r Good. rewrite sum_finish.
    exact (finish_kind i a n kind r Good K k Catch Next Scope). }
  destruct v; try discriminate Shape; try apply protect_fault;
    cbn [present] in Yes;
    repeat match type of Yes with
    | context [match ?x with _ => _ end = true -> _] => destruct x
    end; first [exact (Yes eq_refl)|exact (No s)].
Qed.

(* The only state fact needed across the call is the first field of
   the binding. The result uses the usual by-value owner contract. *)
Definition keeps_entry b q j (m : L.prog rv) :=
  forall K k, catch K ->
    (forall r, self_result i a r -> forall s, iterator_slot b q j s -> here K (k r) s) ->
    forall s, iterator_slot b q j s -> here K (m k) s.

Lemma into_auto : forall v, self_contained v = true ->
  L.into kernel_layout RAny (RVal v) = L.done v.
Proof. intros [] Shape; first [discriminate Shape|reflexivity]. Qed.

Theorem combined_path : forall f env b q j kind cur tail body,
  kernel_function (accumulate_id moving) = Some f -> writes (at_cell b) -> writes q ->
  let bound := Em.pair_names env b in
  keeps_entry b q j (evaluate (scope_of f) bound sum_call) ->
  (forall d, writes (at_cell d) ->
    let ctx := combined_name (scope_of f) bound d in
    runs (evaluate (scope_of f) ctx sum_error) gives /\
    checked (execute (scope_of f) kind cur ctx tail body) (kind_control i a kind)) ->
  after_binding b q j (execute (scope_of f) kind cur bound (sum_sequence tail) body)
    (kind_control i a kind).
Proof.
  intros * Found Pair Place bound Sum Other K k Catch Next Scope.
  unfold sum_sequence. cbn [Text.exec_stmt Text.init_value].
  apply Sum; [exact Catch|]. intros [v|p|p] Good; try contradiction.
  destruct Good as [Value Shape]. rewrite (into_auto v Shape).
  intros s Slot G sigma Try.
  pose (h := fun p => execute (scope_of f) kind cur
    (("combined",LObj (declared_type kernel_names kernel_global kernel_tables (scope_of f)
      (Text.declared bound) RAny (IEq sum_call)) p)::bound)
    (sum_after tail) body (fun c => Leave (k c))).
  change (pending i a n G sigma (Running (Begin v h) K s)) in Try.
  pose proof Try as (_ & _ & _ & _ & Run & _).
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Value)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  assert (Plain : ~ builds (next s) v (h (at_cell (next s)))).
  { intros (t & u & r & Eq & Start & _). discriminate Start. }
  pose proof (ordinary_begin _ _ _ _ _ _ _ _ _ Pending G eq_refl Run Plain) as Right.
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  destruct (Other (next s) Right) as [Error Tail].
  refine (sum_branch f env b q j (next s) v kind cur tail body (Automatic (next s)::K)
    (fun c => Leave (k c)) (born v s) Found Pair Place _ Right _ Shape Error Tail _ _ _ _ _ Pending).
  - destruct Slot as [Early Get]. split; [now apply Nat.lt_lt_succ_r|].
    cbn [born memory]. rewrite NativeCxxLogic.fetch_there; [exact Get|exact (Nat.lt_neq _ _ Early)].
  - unfold at_cell. cbn [born memory]. rewrite NativeCxxLogic.fetch_here. reflexivity.
  - now apply catch_automatic.
  - intros c C. apply protect_leave. exact (Next c C).
  - intro c. exact (Scope c).
Qed.

Theorem reader_sequence : forall f, kernel_function (accumulate_id moving) = Some f ->
  exists a b tail, fn_body f = Some (SBlock (SSeq a
    (SSeq b (SSeq (Em.entry_binding moving) (sum_sequence tail))))).
Proof.
  intros f Found.
  assert (Test : match kernel_function (accumulate_id moving) with
    | Some g => exists a b tail, fn_body g = Some (SBlock (SSeq a
      (SSeq b (SSeq (Em.entry_binding moving) (sum_sequence tail)))))
    | None => False end) by (destruct moving; vm_compute; do 3 eexists; reflexivity).
  rewrite Found in Test. exact Test.
Qed.

Lemma tick_choose : forall K k s, (forall v, here K (k v) (tick s)) -> here K (Choose k) s.
Proof. exact (Frame.tick_choose i a n). Qed.
Lemma same_arrange : forall K k s, (forall v, here K (k v) s) -> here K (Arrange k) s.
Proof. exact (Frame.same_arrange i a n). Qed.

Lemma name_location : forall z sc env x K k s, locals z i a sc env ->
  String.eqb x "std::is_same_v" = false -> W.named sc x = false ->
  member_of x (reference_fields kernel_tables) = false ->
  (forall r, sum_input r -> here K (k r) s) ->
  here K (evaluate sc env (EId x []) k) s.
Proof.
  intros * Env Plain Name Field Next.
  cbn [Text.eval]. rewrite Plain. unfold Text.variable_named.
  destruct (assoc x env) as [[t p|t p| | |]|] eqn:Bound; try apply protect_fault.
  - apply Next; split; [|exact I]. pose proof (proj2 Env _ _ Bound) as Local.
    cbn [local_right] in Local. rewrite Name in Local. exact (writable_read i a _ Local).
  - apply Next; split; [|exact I]. pose proof (proj2 Env _ _ Bound) as Local.
    cbn [local_right] in Local. now rewrite Name in Local.
  - destruct (existsb _ _).
    + destruct (Text.this_place env) as [p|] eqn:This; [|apply protect_fault].
      destruct (intern _ _) as [field|]; [|apply protect_fault].
      rewrite Field. apply Next; split; [|exact I].
      eapply projected_read; [exact (this_right _ _ _ _ _ _ Env This)|].
      split; [reflexivity|now exists [PField field]].
    + destruct (enumerator _ _ _) as [v|] eqn:E.
      * apply Next; split; [|exact I]. exact (constant_result _ _ _ _ _ _ (proj2 static_values) E).
      * destruct (scoped_lookup _ _ _) as [v|] eqn:G; [|apply protect_fault].
        apply Next; split; [|exact I]. exact (constant_result _ _ _ _ _ _ (proj1 static_values) G).
Qed.

Lemma same_name : forall z sc env x K k s, locals z i a sc env ->
  String.eqb x "std::is_same_v" = false -> W.named sc x = false ->
  member_of x (reference_fields kernel_tables) = false ->
  (forall r, gives r -> here K (k r) s) ->
  here K (evaluate sc env (EId x []) k) s.
Proof.
  intros * Env Plain Name Field Next.
  refine (name_location _ _ _ _ _ _ _ Env Plain Name Field _).
  intros r Input. exact (Next r (proj1 Input)).
Qed.

Lemma sum_names : forall f, kernel_function (accumulate_id moving) = Some f ->
  W.named (scope_of f) "type_" = false /\ W.named (scope_of f) "coefficient" = false.
Proof.
  intros f Found.
  assert (Test : match kernel_function (accumulate_id moving) with
    | Some g => W.named (scope_of g) "type_" = false /\ W.named (scope_of g) "coefficient" = false
    | None => False end) by (destruct moving; vm_compute; split; reflexivity).
  rewrite Found in Test. exact Test.
Qed.

Definition sum_modes env := modes_for (param_kinds kernel_tables) 282
  (filter (fun e => negb (Text.drops_self env e)) sum_args).

Lemma sum_parameter : forall env code b q j d r, sum_input r ->
  Frame.keeps_slot i a n b q j
    (fun h => Args.passing kernel_layout marks code (sum_modes env) d r h) sum_input.
Proof.
  intros * Good.
  assert (Kept : Frame.keeps_slot i a n b q j (L.done r) sum_input)
    by (apply Frame.frame_done; exact Good).
  assert (Taken : Frame.keeps_slot i a n b q j
    (L.sequel (L.into kernel_layout (RInt (KI 128)) r) (fun v => L.done (RVal v))) sum_input).
  { assert (Ready : Frame.argument i a b r).
    { destruct Good as [G H]. destruct r; first [exact G|contradiction]. }
    eapply Frame.frame_bind; [apply Frame.frame_into; [reflexivity|exact Ready]|].
    intros v [V _]. apply Frame.frame_done. exact (conj V I). }
  unfold sum_modes, sum_args. cbn [filter].
  change (Text.drops_self env entry_arrow) with false.
  destruct (Text.drops_self env (EId "type_" [])), (Text.drops_self env (EId "coefficient" []));
    destruct d as [|[|[|[]]]]; first [exact Kept | exact Taken].
Qed.

(* Choosing the operand order can consume a fresh identifier. Neither
   that tick nor evaluating any of the three arguments changes memory. *)
Theorem stationary_arguments : forall z f env b q j, kernel_function (accumulate_id moving) = Some f ->
  binding_at env "entry" (Em.first_field b) -> locals z i a (scope_of f) env ->
  writes (at_cell b) -> writes q ->
  (forall rs, Forall sum_input rs -> keeps_entry b q j (Text.call 282 rs)) ->
  keeps_entry b q j (evaluate (scope_of f) env sum_call).
Proof.
  intros * Found Bind Env Pair Place Call K ret Catch Next.
  assert (Hand : Text.handed marks (scope_of f) env 282 sum_args = 0%N).
  { unfold Text.handed. assert (No : spans_of marks 282 = []) by (vm_compute; reflexivity).
    rewrite No. destruct (filter _ _); reflexivity. }
  unfold sum_call. cbn [Text.eval]. rewrite Hand.
  apply (Args.unit_positions (fun _ => sum_input)
    (fun c => forall s, iterator_slot b q j s -> here K c s)).
  - intros s _. apply protect_fault.
  - intros k Safe s [Before Get]. apply tick_choose. intros m.
    apply Safe. split; [now apply Nat.lt_lt_succ_r|exact Get].
  - intros k Safe s Slot. apply same_arrange. intros m. exact (Safe m s Slot).
  - intros l u At.
    apply nth_error_In in At. rewrite filtered_roles in At.
    apply in_map_iff in At as [e [<- H]]. apply filter_In in H as [Arg _].
    intros h Done s Slot.
    let code := constr:(Text.conversion_code marks (scope_of f) env 282 sum_args) in
    change (here K (evaluate (scope_of f) env e
      (fun r => Args.passing kernel_layout marks code (sum_modes env) l r h)) s).
    assert (Pass : forall r, sum_input r ->
        here K (Args.passing kernel_layout marks
          (Text.conversion_code marks (scope_of f) env 282 sum_args) (sum_modes env) l r h) s).
    { intros r Good. exact (sum_parameter env _ b q j l r Good K h Catch Done s Slot). }
    destruct Arg as [<-|[<-|[<-|[]]]].
    + refine (name_location z _ _ "type_" _ _ _ Env eq_refl (proj1 (sum_names f Found)) eq_refl _).
      intros r V. exact (Pass r V).
    + refine (entry_location _ _ _ _ _ _ _ _ Found Bind Pair Place Slot _).
      intros p V. exact (Pass (RLoc p) (conj (proj1 (location_target i a p V)) I)).
    + refine (name_location z _ _ "coefficient" _ _ _ Env eq_refl (proj2 (sum_names f Found)) eq_refl _).
      intros r V. exact (Pass r V).
  - intros rs _ Good. refine (Call rs _ K ret Catch Next).
    apply Forall_forall. intros x Here. apply In_nth_error in Here as [j' At].
    exact (Args.at_position _ _ _ _ _ Good At).
Qed.

Theorem sum_arguments : forall z f env b q j, kernel_function (accumulate_id moving) = Some f ->
  binding_at env "entry" (Em.first_field b) -> locals z i a (scope_of f) env ->
  writes (at_cell b) -> writes q ->
  (forall rs, Forall gives rs -> keeps_entry b q j (Text.call 282 rs)) ->
  keeps_entry b q j (evaluate (scope_of f) env sum_call).
Proof.
  intros * Found Bind Env Pair Place Call.
  refine (stationary_arguments z _ _ _ _ _ Found Bind Env Pair Place _).
  intros rs Inputs. apply Call. eapply Forall_impl; [|exact Inputs].
  intros r R. exact (proj1 R).
Qed.

Lemma reader_locals : forall z f env b,
  kernel_function (accumulate_id moving) = Some f -> locals z i a (scope_of f) env -> writes (at_cell b) ->
  let bound := Em.pair_names env b in
  locals z i a (scope_of f) bound /\ forall d, writes (at_cell d) ->
    locals z i a (scope_of f) (combined_name (scope_of f) bound d).
Proof.
  intros * Found Env Pair bound.
  assert (Names : match kernel_function (accumulate_id moving) with
    | Some g => W.named (scope_of g) "entry" = false /\ W.named (scope_of g) "inserted" = false /\
        W.named (scope_of g) "combined" = false
    | None => False end) by (destruct moving; vm_compute; repeat split).
  rewrite Found in Names. destruct Names as [Entry [Inserted Combined]].
  assert (Extended : locals z i a (scope_of f) bound).
  { unfold bound,Em.pair_names. apply locals_cons; [|exact I|].
    - apply locals_cons; [exact Env|exact I|]. cbn [local_right]. rewrite Entry.
      exact (part_read i a (at_cell b) 0 (PField s_first) (proj1 Pair)).
    - cbn [local_right]. rewrite Inserted.
      exact (part_read i a (at_cell b) 0 (PField s_second) (proj1 Pair)). }
  split; [exact Extended|]. intros d Cell. apply locals_cons; [exact Extended|exact I|].
  cbn [local_right]. now rewrite Combined.
Qed.

Theorem stationary_update : forall z f env p kind cur tail body,
  kernel_function (accumulate_id moving) = Some f -> comparisons i a n -> locals z i a (scope_of f) env ->
  binding_at env "into" p -> writes p ->
  (forall e, In e emplace_args -> runs (evaluate (scope_of f) env e) gives) ->
  (forall b q j flag rs, writes (at_cell b) -> writes q ->
    recorded b (VPair (VIter q j) (VBool flag)) ->
    Forall sum_input rs -> keeps_entry b q j (Text.call 282 rs)) ->
  (forall b d, writes (at_cell b) -> writes (at_cell d) ->
    let ctx := combined_name (scope_of f) (Em.pair_names env b) d in
    locals z i a (scope_of f) ctx ->
    runs (evaluate (scope_of f) ctx sum_error) gives /\
    checked (execute (scope_of f) kind cur ctx tail body) (kind_control i a kind)) ->
  checked (execute (scope_of f) kind cur env
    (SSeq (Em.entry_binding moving) (sum_sequence tail)) body) (kind_control i a kind).
Proof.
  intros * Found Calls Env Into Write Each Add Other.
  refine (entry_binding f env p kind cur
    (fun env' => execute (scope_of f) kind cur env' (sum_sequence tail) body)
    _ Found Calls Into Write Each _).
  intros b q j flag Pair Place Birth.
  destruct (reader_locals z f env b Found Env Pair) as [Bound Extended].
  apply combined_path; [exact Found|exact Pair|exact Place| |].
  - eapply stationary_arguments; [exact Found| |exact Bound|exact Pair|exact Place|].
    + eexists. right. reflexivity.
    + intros rs. exact (Add b q j flag rs Pair Place Birth).
  - intros d Cell. exact (Other b d Pair Cell (Extended d Cell)).
Qed.

Theorem reader_update : forall z f env p kind cur tail body,
  kernel_function (accumulate_id moving) = Some f -> comparisons i a n -> locals z i a (scope_of f) env ->
  binding_at env "into" p -> writes p ->
  (forall e, In e emplace_args -> runs (evaluate (scope_of f) env e) gives) ->
  (forall b q j flag rs, writes (at_cell b) -> writes q ->
    recorded b (VPair (VIter q j) (VBool flag)) ->
    Forall gives rs -> keeps_entry b q j (Text.call 282 rs)) ->
  (forall b d, writes (at_cell b) -> writes (at_cell d) ->
    let ctx := combined_name (scope_of f) (Em.pair_names env b) d in
    locals z i a (scope_of f) ctx ->
    runs (evaluate (scope_of f) ctx sum_error) gives /\
    checked (execute (scope_of f) kind cur ctx tail body) (kind_control i a kind)) ->
  checked (execute (scope_of f) kind cur env
    (SSeq (Em.entry_binding moving) (sum_sequence tail)) body) (kind_control i a kind).
Proof.
  intros * Found Calls Env Into Write Each Add Other.
  refine (stationary_update z _ _ _ _ _ _ _ Found Calls Env Into Write Each _ Other).
  intros b q j flag rs Pair Place Birth Inputs. apply (Add b q j flag rs Pair Place Birth).
  eapply Forall_impl; [|exact Inputs]. intros r R. exact (proj1 R).
Qed.
End Pair.
