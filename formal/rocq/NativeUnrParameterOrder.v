(* On the path with no unit plan the only by-value input competing
   with another argument is an integer literal. The conclusion below
   applies at its actual position after removal of lambda self names. *)
From Stdlib Require Import List String Bool Arith ZArith Lia FMapPositive.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics
  NativeKernelProgram NativeKernelCallSites NativeUnrTarget NativeUnrMachine NativeUnrRun
  NativeUnrArgumentPositions NativeUnrRealize NativeKernelBindingContinuations NativeKernelFunctionBindings.
From CppL Require NativeCxxUnits NativeKernelImmediateExpression NativeUnrProgram
  NativeUnrSource NativeUnrLibrary NativeUnrBufferPremise NativeUnrMarks.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module U := NativeCxxUnits.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Local Abbreviation evaluate := (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks).

Definition value_resolved (q : bool * option rty) :=
  match q with (false,None) => false | _ => true end.
Lemma value_parameters : forall i f, kernel_function i = Some f ->
  forall p, In p (fn_params f) -> is_reference (par_type p) = false ->
  exists t, resolved kernel_names (scope_of f) (par_type p) = Some t.
Proof.
  intros i f Found p Here Value.
  assert (All : forallb (fun q => forallb value_resolved (parameter_kinds kernel_names (snd q)))
    kernel_functions = true) by (vm_compute; reflexivity).
  assert (Look : table_lookup i kernel_functions = Some f).
  { unfold kernel_function in Found. revert Found. generalize (table_lookup i kernel_functions).
    intros [g|] H; [|discriminate H]. destruct (at_heap_level g); [discriminate H|exact H]. }
  pose proof (proj1 (forallb_forall _ _) All _ (lookup_member _ _ _ Look)) as Kinds.
  unfold parameter_kinds in Kinds. cbn [snd] in Kinds.
  pose proof (proj1 (forallb_forall _ _) Kinds _ (in_map _ _ _ Here)) as Yes.
  cbv beta in Yes. rewrite Value in Yes.
  destruct (resolved kernel_names (scope_of f) (par_type p)) as [t|]; [now exists t|discriminate].
Qed.

(* Dispatch selects every nonliteral by-value argument, regardless of
   whether another operand is a reference or is going to throw. *)
Lemma parameter_plan : forall i f args j p e,
  kernel_function i = Some f -> nth_error (fn_params f) j = Some p ->
  nth_error args j = Some e -> is_reference (par_type p) = false ->
  exists t, resolved kernel_names (scope_of f) (par_type p) = Some t /\
    match modes_for (param_kinds kernel_tables) i args with
    | Some ms => nth_error ms j = Some (U.ByValue t)
    | None => List.length args <= 1 \/
       exists z suf k, e = EInt z suf /\ t = RInt k
    end.
Proof.
  intros * Found Param At Value.
  destruct (value_parameters _ _ Found _ (nth_error_In _ _ Param) Value) as [t Ty].
  exists t. split; [exact Ty|].
  destruct args as [|a [|b es]]; [left; apply Nat.le_0_l|left; reflexivity|].
  set (args := a :: b :: es) in *.
  set (ps := parameter_kinds kernel_names f).
  assert (Slot : nth_error (combine ps args) j = Some (false,Some t,e)).
  { rewrite (NativeUnrBufferPremise.parameter_slot _ _ _ _ At).
    unfold ps, parameter_kinds. rewrite nth_error_map, Param. cbn [option_map]. now rewrite Value, Ty. }
  unfold modes_for. unfold args at 1. rewrite (NativeKernelImmediateExpression.active_parameters i f Found).
  cbv beta iota zeta. fold args ps. destruct (existsb needs_unit (combine ps args)) eqn:Needs.
  - rewrite nth_error_map, Slot. reflexivity.
  - assert (Pure : needs_unit (false,Some t,e) = false).
    { destruct (needs_unit _) eqn:Step; [|reflexivity]. exfalso.
      apply Bool.diff_true_false. rewrite <- Needs. symmetry. apply existsb_exists.
      eexists. exact (conj (nth_error_In _ _ Slot) Step). }
    right. destruct t; try discriminate Pure. destruct e; try discriminate Pure.
    do 3 eexists. now split.
Qed.

(* Replace just the literal conversions by their early results. References
   and unmatched arguments retain their original value and provenance. *)
Definition converted f p r :=
  match is_reference (par_type p), resolved kernel_names (scope_of f) (par_type p), r with
  | false, Some (RInt k), RVal (VInt _ z) => RVal (VInt k (convert k z))
  | _,_,_ => r
  end.

(* Both implementations reduce this parameter to a value without
   observing a heap or advancing a counter. The declaration is identical
   in any later environment, even if other arguments changed it. *)
Definition inert (f : func) (p : param) (e : expr) (r : rv) : Prop :=
  exists k z suf v,
    e = EInt z suf /\ r = RVal v /\ literal_value z suf = Some v /\
    resolved kernel_names (scope_of f) (par_type p) = Some (RInt k) /\
    let early := converted f p r in
    (forall sc ls code still,
      L.act (T.machine_unit kernel_layout code (T.operand_of e still (evaluate sc ls e)) (U.ByValue (RInt k))) =
        L.done early) /\
    (forall A code env h,
      @T.declare_handed kernel_names kernel_layout kernel_marks A (scope_of f) code
        (par_type p) (par_name p) r env h =
      @T.declare_handed kernel_names kernel_layout kernel_marks A (scope_of f) code
        (par_type p) (par_name p) early env h) /\
    (forall E call sc env d s,
      act (value_unit E kernel_layout
        (operand_of kernel_names kernel_global kernel_tables sc env e
          (eval kernel_names kernel_global kernel_layout E kernel_tables call sc env e))
        (U.ByValue (RInt k))) d s = Some (Returned s early)) /\
    forall E A env h,
      @declare kernel_names kernel_layout E A (scope_of f) (par_type p) (par_name p) r env h =
      @declare kernel_names kernel_layout E A (scope_of f) (par_type p) (par_name p) early env h.

Lemma literal_inert : forall f p k z suf v,
  is_reference (par_type p) = false ->
  resolved kernel_names (scope_of f) (par_type p) = Some (RInt k) ->
  literal_value z suf = Some v -> inert f p (EInt z suf) (RVal v).
Proof.
  intros * Value Ty Read. exists k,z,suf,v.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Read|]. split; [exact Ty|].
  assert (Early : converted f p (RVal v) = RVal (VInt k (convert k z))).
  { unfold converted. rewrite Value, Ty. destruct (argument_integer _ _ _ Read) as [u ->]. reflexivity. }
  cbv zeta. rewrite Early. split.
  - intros. rewrite NativeUnrProgram.machine_literal_unit, Read. reflexivity.
  - split.
    + intros. exact (NativeUnrProgram.machine_literal_declaration _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ty Value Read).
    + split.
      * intros. rewrite literal_unit, Read. reflexivity.
      * intros. exact (literal_declaration _ _ _ _ _ _ _ _ _ _ _ _ _ Ty Value Read).
Qed.

Definition ready_at f (args : list expr) j r :=
  forall p e, nth_error (fn_params f) j = Some p ->
    nth_error args j = Some e -> is_reference (par_type p) = false -> inert f p e r.

Lemma unplanned_positions : forall i f sc ls es,
  let args := filter (fun e => negb (T.drops_self ls e)) es in
  kernel_function i = Some f -> 2 <= List.length args ->
  modes_for (param_kinds kernel_tables) i args = None ->
  forall P : command -> Prop, P (Stuck Integer) ->
  (forall j e, nth_error args j = Some e ->
    (forall p, nth_error (fn_params f) j = Some p -> is_reference (par_type p) = true) ->
    forall h, (forall r, P (h r)) -> P (evaluate sc ls e h)) ->
  checked_positions (ready_at f args) P (indexed 0
    (T.roles_in (T.drops_self ls) (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls)
      (evaluate sc ls) es)).
Proof.
  intros * Found Size Modes P Bad Other. rewrite roles_filter. fold args.
  intros j u InU. apply indexed_in in InU as [_ At]. rewrite Nat.sub_0_r, nth_error_map in At.
  destruct (nth_error args j) as [e|] eqn:Here; [|discriminate].
  injection At as <-. intros h Next. cbn [T.operand_of L.act].
  destruct (nth_error (fn_params f) j) as [p|] eqn:Slot.
  + destruct (is_reference (par_type p)) eqn:Ref.
    * apply (Other j e Here); [intros; congruence|].
      intros r. apply Next. intros p0 e0 Param At V. congruence.
    * destruct (parameter_plan _ _ _ _ _ _ Found Slot Here Ref) as (t & Ty & Init).
      rewrite Modes in Init. destruct Init as [Few|(z & suf & kind & -> & ->)]; [lia|].
      cbn [T.eval]. destruct (literal_value z suf) as [v|] eqn:Read; [|exact Bad].
      apply Next. intros p0 e0 Param At V. rewrite Slot in Param. injection Param as <-.
      rewrite Here in At. injection At as <-. exact (literal_inert _ _ _ _ _ _ Ref Ty Read).
  + apply (Other j e Here); [intros; congruence|].
    intros r. apply Next. intros p0 e0 Param At V. congruence.
Qed.

(* The position invariant is consumed by the ordinary continuation
   after the selected order has been gathered. This covers Choose,
   Arrange and the source-order path of operands, including failures. *)
Theorem unplanned_units : forall i f sc ls es code,
  let args := filter (fun e => negb (T.drops_self ls e)) es in
  kernel_function i = Some f -> 2 <= List.length args ->
  modes_for (param_kinds kernel_tables) i args = None ->
  forall A (P : command -> Prop) (k : list rv -> L.prog A) ret,
  P (Stuck Control) -> P (Stuck Integer) ->
  (forall h, (forall n, P (h n)) -> P (Choose h)) ->
  (forall h, (forall n, P (h n)) -> P (Arrange h)) ->
  (forall j e, nth_error args j = Some e ->
    (forall p, nth_error (fn_params f) j = Some p -> is_reference (par_type p) = true) ->
    forall h, (forall r, P (h r)) -> P (evaluate sc ls e h)) ->
  (forall rs, List.length rs = List.length args ->
    positions (ready_at f args) 0 rs -> P (k rs ret)) ->
  P (T.parameter_units kernel_layout kernel_marks code
    (modes_for (param_kinds kernel_tables) i args)
    (T.roles_in (T.drops_self ls) (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls)
      (evaluate sc ls) es) k ret).
Proof.
  intros * Found Size Modes A P k ret Fail Bad ChooseAt ArrangeAt Other Done.
  rewrite Modes. cbn [T.parameter_units].
  apply (operand_positions (ready_at f args) P _ false _ k ret Fail ChooseAt ArrangeAt).
  - exact (unplanned_positions i f sc ls es Found Size Modes P Bad Other).
  - intros rs Len. rewrite roles_filter, length_map in Len. exact (Done rs Len).
Qed.

Fixpoint earlier f ps rs :=
  match ps,rs with
  | p :: ps, r :: rs => converted f p r :: earlier f ps rs
  | _,_ => rs
  end.

Local Lemma earlier_length : forall f ps rs, List.length (earlier f ps rs) = List.length rs.
Proof.
  intros f ps. induction ps as [|p ps IH]; intros [|r rs]; try reflexivity.
  cbn [earlier List.length]. now rewrite IH.
Qed.

(* Complete still evaluates every omitted argument, in the same store
   and with the same callers. It only appends results to the two prefixes. *)
Local Lemma with_defaults : forall E call sc f rs ss,
  List.length rs = List.length ss -> forall (k h : list rv -> exec rv),
  (forall tail d s, k (rs ++ tail) d s = h (ss ++ tail) d s) ->
  forall d s,
    complete kernel_names kernel_global kernel_layout E kernel_tables call sc f rs k d s =
    complete kernel_names kernel_global kernel_layout E kernel_tables call sc f ss h d s.
Proof.
  intros E call sc f. unfold complete. generalize (fn_defaults f).
  intros ds. induction ds as [|[e|] ds IH]; intros [|r rs] [|v ss] Len k h Same d s;
    cbn beta iota; try discriminate Len; try reflexivity.
  - exact (Same [] d s).
  - apply chain_pointwise. intros a.
    apply (IH [] [] eq_refl (fun xs => k (a :: xs)) (fun xs => h (a :: xs))).
    intros xs. exact (Same (a :: xs)).
  - apply (IH rs ss (Nat.succ_inj _ _ Len) (fun xs => k (r :: xs)) (fun xs => h (v :: xs))).
    exact Same.
  - apply (IH rs ss (Nat.succ_inj _ _ Len) (fun xs => k (r :: xs)) (fun xs => h (v :: xs))).
    exact Same.
Qed.

Local Lemma at_entry : forall f args rs,
  List.length rs = List.length args -> positions (ready_at f args) 0 rs ->
  forall E tail env (k : NativeCxxSemantics.environment -> exec rv) d s,
    bind_params kernel_names kernel_layout E (scope_of f) (fn_params f)
      (earlier f (fn_params f) rs ++ tail) env k d s =
    bind_params kernel_names kernel_layout E (scope_of f) (fn_params f) (rs ++ tail) env k d s.
Proof.
  intros f args rs Len Ready E.
  assert (Same : forall j p r,
    nth_error (fn_params f) j = Some p -> nth_error rs j = Some r ->
    forall env (h : NativeCxxSemantics.environment -> exec rv),
      declare kernel_names kernel_layout E (scope_of f) (par_type p) (par_name p) (converted f p r) env h =
      declare kernel_names kernel_layout E (scope_of f) (par_type p) (par_name p) r env h).
  { intros j p r Param At env h.
    destruct (is_reference (par_type p)) eqn:Value; [unfold converted; now rewrite Value|].
    destruct (nth_error args j) as [e|] eqn:Here.
    2: { apply nth_error_None in Here. rewrite <- Len in Here.
         apply nth_error_None in Here. congruence. }
    destruct (at_position _ _ _ _ _ Ready At p e Param Here Value) as
      (k & z & suf & v & _ & _ & _ & _ & _ & _ & _ & Late).
    symmetry. apply Late. }
  clear Len Ready. revert rs Same. generalize (fn_params f). intros ps.
  induction ps as [|p ps IH]; intros [|r rs] Same tail env k d s; try reflexivity.
  cbn [earlier app bind_params]. rewrite (Same 0 p r eq_refl eq_refl).
  apply declare_pointwise. intros. apply IH. intros j. exact (Same (S j)).
Qed.

Definition member f :=
  negb (String.eqb (fn_class f) "" || fn_static f ||
    String.eqb (fn_name f) (String.append (fn_class f) "::constructor")).
Definition actual (method : bool) (this : rv) (rs : list rv) := if method then this :: rs else rs.

(* Defaults, construction, receiver acquisition, unwinding and cleanup stay
   in run_function, with its one original continuation and allocator. *)
Theorem deferred_result : forall f args rs,
  List.length rs = List.length args -> positions (ready_at f args) 0 rs ->
  2 <= List.length rs -> forall E call this d s,
  run_function kernel_names kernel_global kernel_layout E kernel_tables call f
    (actual (member f) this (earlier f (fn_params f) rs)) d s =
  run_function kernel_names kernel_global kernel_layout E kernel_tables call f
    (actual (member f) this rs) d s.
Proof.
  intros f args rs Len Ready Many E call this d s.
  pose proof (at_entry _ _ _ Len Ready E) as Bind.
  pose proof (earlier_length f (fn_params f) rs) as Size.
  unfold run_function. cbv zeta.
  destruct (fn_body f) as [body|].
  2: { (* A defaulted special member can only accept one argument. *)
    clear Bind. generalize dependent (earlier f (fn_params f) rs).
    intros [|a [|b vs]] Size; cbn [List.length] in Size; try lia.
    destruct rs as [|r [|v rs]]; cbn [List.length] in Many; try lia.
    destruct (defaulted_constructor f); [|reflexivity].
    destruct (member f); unfold actual;
      destruct (parameter_types kernel_names f) as [|[t md] [|p ps]]; try destruct md;
        try reflexivity; destruct r; destruct a; reflexivity. }
  destruct (kind_of kernel_names (scope_of f) (fn_return f)); [|reflexivity].
  assert (Guard : forall m n : exec rv,
    (forall d s, m d s = n d s) ->
    (if fn_noexcept f then quiet m else m) d s =
    (if fn_noexcept f then quiet n else n) d s).
  { intros m n Eq. destruct (fn_noexcept f); [unfold quiet; now rewrite Eq|apply Eq]. }
  apply Guard. intros depth st. unfold member, actual.
  destruct (String.eqb (fn_class f) "" || fn_static f).
  - apply with_defaults; [exact Size|intros; apply Bind].
  - destruct (String.eqb (fn_name f) (String.append (fn_class f) "::constructor")).
    + destruct (intern kernel_names (fn_class f)); [|reflexivity].
      apply with_defaults; [exact Size|]. intros. apply receiver_pointwise. intros. apply Bind.
    + destruct this; cbn [orb negb located]; try (apply receiver_pointwise; intros);
        (apply with_defaults; [exact Size|intros; apply Bind]).
Qed.

(* Preserve the distinction between EFunction and EMethod that gets
   erased by parameter_calls. The original scan visits all four sources. *)
Definition sites (method : bool) :=
  let direct := negb method in
  flat_map (fun fn =>
    let f := snd fn in
    (match fn_body f with Some s => Scan.statement_sites method direct s | None => [] end) ++
    flat_map (fun o => match o with Some e => Scan.expression_sites method direct e | _ => [] end)
      (fn_defaults f) ++
    flat_map (fun fi => Scan.initializer_sites method direct (snd fi)) (fn_inits f) ++
    flat_map (fun field => Scan.initializer_sites method direct (fld_init field))
      (fields_of_class kernel_names (fn_class f))) kernel_functions.

Definition source_args ls es := filter (fun e => negb (T.drops_self ls e)) es.

Local Lemma possible_args : forall ls es, In (source_args ls es) (retained es).
Proof.
  intros ls es. induction es as [|e es IH]; [now left|].
  unfold source_args in *. cbn [filter retained]. destruct (T.drops_self ls e) eqn:D; cbn [negb].
  - destruct e; try discriminate D. apply in_or_app. now left.
  - destruct e; try (apply in_map; exact IH).
    apply in_or_app. right. now apply in_map.
Qed.

Definition shape (method : bool) (x : site) :=
  let i := fst x in
  match table_lookup i kernel_functions with
  | None => false
  | Some f => Bool.eqb method (member f) &&
      (negb (at_heap_level f) ||
       forallb (fun args =>
         match args, modes_for (param_kinds kernel_tables) i args with
         | _ :: _ :: _,None => forallb (fun p => is_reference (par_type p)) (fn_params f)
         | _,_ => true end) (retained (snd x)))
  end.

(* Even the functions delegated to the heap have been checked. In a
   competing unplanned group their parameters are all references. *)
Theorem dispatch_shape : forall method i es ls,
  In (i,es) (sites method) ->
  2 <= List.length (source_args ls es) ->
  modes_for (param_kinds kernel_tables) i (source_args ls es) = None ->
  exists f, table_lookup i kernel_functions = Some f /\ method = member f /\
   (kernel_function i = Some f \/
    (at_heap_level f = true /\ forall p, In p (fn_params f) -> is_reference (par_type p) = true)).
Proof.
  intros method i es ls Site Many Modes.
  assert (All : forallb (shape method) (sites method) = true)
    by (destruct method; vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) All _ Site) as Here.
  unfold shape in Here. cbn [fst snd] in Here.
  destruct (table_lookup i kernel_functions) as [f|] eqn:Look; [|discriminate Here].
  apply andb_true_iff in Here as [Form Active]. rewrite Bool.eqb_true_iff in Form.
  exists f. split; [reflexivity|]. split; [exact Form|].
  destruct (at_heap_level f) eqn:Heap.
  - right. split; [reflexivity|]. cbn [negb orb] in Active.
    pose proof (proj1 (forallb_forall _ _) Active _ (possible_args ls es)) as Good.
    destruct (source_args ls es) as [|a [|b es0]]; cbn [List.length] in Many; try lia.
    rewrite Modes in Good. exact (proj1 (forallb_forall _ _) Good).
  - left. unfold kernel_function. now rewrite Look, Heap.
Qed.

Local Abbreviation dispatch method i c this code :=
  (if method then T.call_member c i this else
     T.call (NativeUnrMarks.variant (NativeUnrMarks.mk_limit kernel_marks) i code)).

(* In the very same call, the interpreter can take the converted
   arguments and the machine can still take the original ones. *)
Theorem deferred_entry : forall i f args rs,
  kernel_function i = Some f ->
  List.length rs = List.length args -> positions (ready_at f args) 0 rs ->
  2 <= List.length rs -> forall E near depth c this code,
  let C := kernel_at (choosing_as E) depth in
  realizes E kernel_enter kernel_open near
    ((if member f then call_member C c i this else C i) (earlier f (fn_params f) rs))
    (dispatch (member f) i c this code rs).
Proof.
  intros i f args rs Found Len Ready Many E near depth c this code C.
  assert (Result : forall d s,
    C i (actual (member f) this (earlier f (fn_params f) rs)) d s =
    C i (actual (member f) this rs) d s).
  { unfold C. destruct depth; [reflexivity|]. cbn [kernel_at]. unfold kernel_body. rewrite Found.
    exact (deferred_result _ _ _ Len Ready Many _ _ this). }
  destruct (member f); unfold actual in Result.
  - assert (Same : forall d s,
      call_member C c i this (earlier f (fn_params f) rs) d s = call_member C c i this rs d s).
    { unfold call_member. apply chain_pointwise. intros v. destruct v; try reflexivity.
      destruct (Pos.eqb _ _); [exact Result|reflexivity]. }
    intro s. rewrite Same. exact (NativeUnrProgram.realizes_call_member E kernel_enter
      kernel_names kernel_global kernel_layout kernel_tables kernel_marks near C
      (kernel_entered E near depth) c i this rs s).
  - intro s. rewrite Result. exact (kernel_entered E near depth i code rs s).
Qed.

(* The exact continuation of EFunction and EMethod after evaluating
   its receiver. All exceptions or failure of a previous argument keep
   the same outstanding continuation. *)
Theorem ordinary_parameter_orders : forall method i es sc ls,
  In (i,es) (sites method) ->
  let args := source_args ls es in
  2 <= List.length args ->
  modes_for (param_kinds kernel_tables) i args = None ->
  exists f, table_lookup i kernel_functions = Some f /\ method = member f /\
  if at_heap_level f then forall p, In p (fn_params f) -> is_reference (par_type p) = true
  else
  forall c this (P : command -> Prop) ret,
  let code := T.handed kernel_marks sc ls i es in
  let k := dispatch method i c this code in
  P (Stuck Control) -> P (Stuck Integer) ->
  (forall h, (forall n, P (h n)) -> P (Choose h)) ->
  (forall h, (forall n, P (h n)) -> P (Arrange h)) ->
  (forall j e, nth_error args j = Some e ->
    (forall p, nth_error (fn_params f) j = Some p -> is_reference (par_type p) = true) ->
    forall h, (forall r, P (h r)) -> P (evaluate sc ls e h)) ->
  (forall rs, List.length rs = List.length args ->
    positions (ready_at f args) 0 rs ->
    (forall E near depth, let C := kernel_at (choosing_as E) depth in
      realizes E kernel_enter kernel_open near
        ((if method then call_member C c i this else C i) (earlier f (fn_params f) rs))
        (k rs)) ->
    P (k rs ret)) ->
  P (T.parameter_units kernel_layout kernel_marks
      (if method then None else T.conversion_code kernel_marks sc ls i es)
      (modes_for (param_kinds kernel_tables) i args)
      (T.roles_in (T.drops_self ls) (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls)
        (evaluate sc ls) es) k ret).
Proof.
  intros method i es sc ls Site args Many Modes.
  destruct (dispatch_shape _ _ _ _ Site Many Modes) as (f & Look & Form & Case).
  exists f. split; [exact Look|]. split; [exact Form|].
  destruct Case as [Found|[Heap Refs]]; [|now rewrite Heap].
  assert (Heap : at_heap_level f = false).
  { unfold kernel_function in Found. rewrite Look in Found.
    destruct (at_heap_level f); [discriminate Found|reflexivity]. }
  rewrite Heap. intros c this P ret code k Fail Bad ChooseAt ArrangeAt Other Done.
  apply (unplanned_units i f sc ls es _ Found Many Modes _ P k ret Fail Bad ChooseAt ArrangeAt Other).
  intros rs Len Ready. apply (Done rs Len Ready). intros E near depth. unfold k. rewrite Form.
  exact (deferred_entry i f _ _ Found Len Ready (eq_ind_r (fun n => 2 <= n) Many Len)
    E near depth c this code).
Qed.
