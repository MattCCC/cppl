(* A single explicit operand can still have a second parameter at entry.
   Classify actual omissions using the original mode test and the final
   default expression. Keep invalid arities as failures. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics
  NativeKernelProgram NativeKernelCallSites NativeUnrTarget NativeUnrMachine NativeUnrRun
  NativeUnrParameterOrder.
From CppL Require NativeCxxUnits NativeCxxUnitRules NativeUnrProgram NativeUnrMarks
  NativeUnrSource NativeUnrLibrary.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition raw (e : expr) :=
  match e with EInt z suf => literal_value z suf | EList [] => Some (VInit []) | _ => None end.

Definition settles (t : rty) (w : value) :=
  match coerce kernel_layout conversion_depth t w with
  | Some _ => match t with RSpan => false | _ => true end | None => false end.

Definition requires_plan f j :=
  match nth_error (fn_params f) j with
  | Some p => negb (is_reference (par_type p)) &&
      match resolved kernel_names (scope_of f) (par_type p) with
      | Some (RInt _) | None => false | _ => true end
  | None => false
  end.

Definition suffix f j :=
  match skipn j (fn_defaults f) with
  | None :: _ | [] => true
  | [Some e] =>
    ((2 <=? j) && existsb (requires_plan f) (seq 0 j)) ||
    match nth_error (fn_params f) j, raw e with
    | Some p, Some w =>
      match resolved kernel_names (scope_of f) (par_type p) with
      | Some t => settles t w | None => false end
    | _,_ => false end
  | _ => false end.

Lemma defaults_checked : forallb (fun row => let g := snd row in
  implb (2 <=? List.length (fn_params g))
    (forallb (suffix g) (seq 0 (List.length (fn_defaults g))))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque conversion_depth.

Local Lemma settled_value : forall t w, settles t w = true ->
  t <> RSpan /\ exists v, coerce kernel_layout conversion_depth t w = Some v.
Proof.
  intros t w Yes. unfold settles in Yes.
  destruct (coerce kernel_layout conversion_depth t w) as [v|]; [|discriminate Yes].
  split; [intros ->; discriminate Yes|now exists v].
Qed.

(* This includes the one-explicit-argument case. In particular a span
   default cannot be deferred where the preceding span required a plan. *)
Lemma default_at : forall i f args e ds, kernel_function i = Some f ->
  2 <= List.length (fn_params f) ->
  modes_for (param_kinds kernel_tables) i args = None ->
  skipn (List.length args) (fn_defaults f) = Some e :: ds ->
  ds = [] /\ exists p t w v, nth_error (fn_params f) (List.length args) = Some p /\
   resolved kernel_names (scope_of f) (par_type p) = Some t /\ raw e = Some w /\
   t <> RSpan /\ coerce kernel_layout conversion_depth t w = Some v.
Proof.
  intros * Found Many Modes Missing.
  pose proof defaults_checked as All.
  assert (Look : table_lookup i kernel_functions = Some f).
  { unfold kernel_function in Found. revert Found. generalize (table_lookup i kernel_functions).
    intros [g|] H; [|discriminate H]. destruct (at_heap_level g); [discriminate H|exact H]. }
  pose proof (proj1 (forallb_forall _ _) All _ (lookup_member _ _ _ Look)) as Check.
  cbn [snd] in Check. rewrite (proj2 (Nat.leb_le _ _) Many) in Check. cbn [implb] in Check.
  assert (Idx : In (List.length args) (seq 0 (List.length (fn_defaults f)))).
  { apply in_seq. pose proof (length_skipn (List.length args) (fn_defaults f)) as Len.
    rewrite Missing in Len. cbn [List.length] in Len. lia. }
  pose proof (proj1 (forallb_forall _ _) Check _ Idx) as Good.
  unfold suffix in Good. rewrite Missing in Good. destruct ds; [|discriminate Good].
  split; [reflexivity|]. apply orb_true_iff in Good as [Forced|Good].
  - apply andb_true_iff in Forced as [Long Has]. apply Nat.leb_le in Long.
    apply existsb_exists in Has as (j & Index & Plan). apply in_seq in Index.
    unfold requires_plan in Plan.
    destruct (nth_error (fn_params f) j) as [p|] eqn:Here; [|discriminate Plan].
    apply andb_true_iff in Plan as [Value Needed]. apply negb_true_iff in Value.
    destruct (nth_error args j) as [a|] eqn:At; [|apply nth_error_None in At; lia].
    destruct (parameter_plan _ _ _ _ _ _ Found Here At Value) as (t & Ty & Skip).
    rewrite Modes in Skip. destruct Skip as [Few|(_ & _ & k & _ & ->)]; [lia|].
    rewrite Ty in Needed. discriminate Needed.
  - destruct (nth_error (fn_params f) (List.length args)) as [p|]; [|discriminate Good].
    destruct (raw e) as [w|]; [|discriminate Good].
    destruct (resolved kernel_names (scope_of f) (par_type p)) as [t|] eqn:Ty; [|discriminate Good].
    destruct (settled_value _ _ Good) as [Span [v Conv]].
    exists p,t,w,v. exact (conj eq_refl (conj Ty (conj eq_refl (conj Span Conv)))).
Qed.

Lemma silent_expression : forall e w, raw e = Some w ->
  (forall sc ls, T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks
     sc ls e = L.done (RVal w)) /\
  (forall E call sc env, eval kernel_names kernel_global kernel_layout E kernel_tables
     call sc env e = ret (RVal w)) /\
  (w = VInit [] \/ exists k z, w = VInt k z).
Proof.
  intros e w Read. destruct e; try discriminate Read.
  - cbn [raw] in Read. split.
    + intros. cbn [T.eval]. rewrite Read. reflexivity.
    + split; [intros; cbn [eval]; rewrite Read; reflexivity|].
      destruct (argument_integer _ _ _ Read) as [k ->]. right. now do 2 eexists.
  - destruct l; [|discriminate Read]. injection Read as <-. repeat split; try reflexivity. now left.
Qed.

Lemma silent_initialization : forall e w t v,
  raw e = Some w -> t <> RSpan -> coerce kernel_layout conversion_depth t w = Some v ->
  (forall sc ls code still,
    L.act (T.machine_unit kernel_layout code (T.operand_of e still
      (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc ls e))
      (U.ByValue t)) = L.done (RVal v)) /\
  (forall E call sc env d s,
    act (value_unit E kernel_layout
      (operand_of kernel_names kernel_global kernel_tables sc env e
       (eval kernel_names kernel_global kernel_layout E kernel_tables call sc env e))
      (U.ByValue t)) d s = Some (Returned s (RVal v))) /\
  L.initialize kernel_layout t w = L.done v /\
  (forall E, initialize E kernel_layout t w = ret v).
Proof.
  intros e w t v Read Span Conv.
  destruct (silent_expression _ _ Read) as [Machine [Eval Kind]].
  assert (Init : L.initialize kernel_layout t w = L.done v /\
                 forall E, initialize E kernel_layout t w = ret v).
  { assert (Eq : L.initialize kernel_layout t w =
      L.given Construct (coerce kernel_layout conversion_depth t w) /\
      forall E, initialize E kernel_layout t w =
        of_option (coerce kernel_layout conversion_depth t w)).
    { destruct Kind as [->|(k & z & ->)]; destruct t; split; intros; reflexivity. }
    now rewrite Conv in Eq. }
  split; [|split; [|exact Init]].
  - intros. rewrite Machine.
    assert (One : L.act (T.machine_unit kernel_layout code
       (T.operand_of e still (L.done (RVal w))) (U.ByValue t)) =
      L.sequel (L.initialize kernel_layout t w) (fun u => L.done (RVal u))).
    { destruct t; try reflexivity. contradiction. }
    rewrite One, (proj1 Init). reflexivity.
  - intros. rewrite Eval.
    assert (One : act (value_unit E kernel_layout
       (operand_of kernel_names kernel_global kernel_tables sc env e (ret (RVal w)))
       (U.ByValue t)) d s =
      chain (initialize E kernel_layout t w) (fun u => ret (RVal u)) d s).
    { destruct t; try reflexivity. contradiction. }
    rewrite One, (proj2 Init). reflexivity.
Qed.

(* At entry the raw result and the result of initialization at the
   argument position install the same cell. The fresh identifier is
   consumed exactly once, in the environment that actually binds it. *)
Lemma default_installed : forall f p t w v,
  resolved kernel_names (scope_of f) (par_type p) = Some t ->
  t <> RSpan ->
  L.initialize kernel_layout t w = L.done v ->
  (forall E, initialize E kernel_layout t w = ret v) ->
  forall E A code ls env k h d s,
  @T.declare_handed kernel_names kernel_layout kernel_marks A (scope_of f) code
    (par_type p) (par_name p) (RVal w) ls k =
  @T.declare_handed kernel_names kernel_layout kernel_marks A (scope_of f) code
    (par_type p) (par_name p) (RVal v) ls k /\
  @declare kernel_names kernel_layout E A (scope_of f) (par_type p) (par_name p) (RVal w) env h d s =
  @declare kernel_names kernel_layout E A (scope_of f) (par_type p) (par_name p) (RVal v) env h d s.
Proof.
  intros * Ty Span Init Pure E A code ls env k h d s.
  assert (Ready : U.settle E kernel_layout (U.ByValue t) (RVal w) d s =
                   Some (Returned s (RVal v))).
  { unfold U.settle, chain. rewrite NativeCxxUnitRules.into_value, Pure. reflexivity. }
  destruct (NativeUnrProgram.completed_parameter _ _ E kernel_marks A _ code _ _ (par_name p)
     _ _ _ _ _ env ls h k Ty Ready) as [Eval Machine].
  split.
  - rewrite Machine.
    assert (Plain : @T.declare_handed kernel_names kernel_layout kernel_marks A (scope_of f)
      code (par_type p) (par_name p) (RVal w) ls k =
      @T.declare kernel_names kernel_layout kernel_marks A (scope_of f)
        (par_type p) (par_name p) (RVal w) ls k) by (destruct code; reflexivity).
    rewrite Plain. unfold T.declare. rewrite Ty. destruct (is_reference _).
    + destruct (NativeUnrMarks.named_class _ _); cbn [T.bind_present L.bind_reference]; now rewrite Init.
    + assert (Into : L.into kernel_layout t (RVal w) = L.done v).
      { rewrite <- Init. destruct t; reflexivity. }
      destruct t; try contradiction; cbv beta iota; rewrite Into; reflexivity.
  - rewrite Eval. unfold declare. rewrite Ty. destruct (is_reference _).
    + cbn [bind_reference]. rewrite Pure. reflexivity.
    + assert (Into : into E kernel_layout t (RVal w) = ret v).
      { rewrite <- (Pure E). destruct t; reflexivity. }
      destruct t; try contradiction; cbv beta iota; rewrite Into; reflexivity.
Qed.

(* Neither interpreter invents an extra argument or discards one. *)
Lemma completes_last : forall f rs e w, skipn (List.length rs) (fn_defaults f) = [Some e] ->
  raw e = Some w ->
  forall E call A (k : list rv -> L.prog A) (h : list rv -> exec A),
  T.complete kernel_names kernel_global kernel_layout kernel_tables kernel_marks
    (scope_of f) f rs k = k (rs ++ [RVal w]) /\
  complete kernel_names kernel_global kernel_layout E kernel_tables call
    (scope_of f) f rs h = h (rs ++ [RVal w]).
Proof.
  intros f rs e w Missing Read E call A.
  destruct (silent_expression _ _ Read) as [Machine [Eval _]].
  unfold T.complete, complete. revert rs Missing. generalize (fn_defaults f).
  intros defaults rs. revert defaults. induction rs as [|r rs IH]; intros defaults Missing k h.
  - cbn [List.length skipn] in Missing. subst defaults.
    cbn beta iota. rewrite Machine, Eval. split; reflexivity.
  - destruct defaults as [|x ds]; [discriminate Missing|].
    destruct x; exact (IH ds Missing (fun xs => k (r::xs)) (fun xs => h (r::xs))).
Qed.

Definition default_delivery f (rs : list rv) e (ds : list (option expr)) :=
  ds = [] /\ exists p t w v, nth_error (fn_params f) (List.length rs) = Some p /\
    resolved kernel_names (scope_of f) (par_type p) = Some t /\
    (forall E call A (k : list rv -> L.prog A) (h : list rv -> exec A),
      T.complete kernel_names kernel_global kernel_layout kernel_tables kernel_marks
        (scope_of f) f rs k = k (rs ++ [RVal w]) /\
      complete kernel_names kernel_global kernel_layout E kernel_tables call
        (scope_of f) f rs h = h (rs ++ [RVal w])) /\
    (forall sc ls code still,
      L.act (T.machine_unit kernel_layout code (T.operand_of e still
        (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc ls e))
        (U.ByValue t)) = L.done (RVal v)) /\
    (forall E call sc env d s,
      act (value_unit E kernel_layout
        (operand_of kernel_names kernel_global kernel_tables sc env e
         (eval kernel_names kernel_global kernel_layout E kernel_tables call sc env e))
        (U.ByValue t)) d s = Some (Returned s (RVal v))) /\
    forall E A code ls env k h d s,
    @T.declare_handed kernel_names kernel_layout kernel_marks A (scope_of f) code
      (par_type p) (par_name p) (RVal w) ls k =
    @T.declare_handed kernel_names kernel_layout kernel_marks A (scope_of f) code
      (par_type p) (par_name p) (RVal v) ls k /\
    @declare kernel_names kernel_layout E A (scope_of f) (par_type p) (par_name p) (RVal w) env h d s =
    @declare kernel_names kernel_layout E A (scope_of f) (par_type p) (par_name p) (RVal v) env h d s.

Theorem remaining_default : forall i f args rs e ds, kernel_function i = Some f ->
  2 <= List.length (fn_params f) ->
  modes_for (param_kinds kernel_tables) i args = None ->
  List.length rs = List.length args ->
  skipn (List.length rs) (fn_defaults f) = Some e :: ds ->
  default_delivery f rs e ds.
Proof.
  intros * Found Enough NoneChosen Len Missing.
  unfold default_delivery.
  rewrite Len in Missing |- *.
  destruct (default_at _ _ _ _ _ Found Enough NoneChosen Missing) as
    (-> & p & t & w & v & Param & Ty & Read & Span & Conv).
  destruct (silent_initialization _ _ _ _ Read Span Conv) as (Machine & Eval & Init & Pure).
  split; [reflexivity|]. exists p,t,w,v. split; [exact Param|]. split; [exact Ty|].
  split; [apply (completes_last f rs e w); [now rewrite Len|exact Read]|].
  exact (conj Machine (conj Eval (default_installed f p t w v Ty Span Init Pure))).
Qed.
