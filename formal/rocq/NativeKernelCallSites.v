(* Calls with at least two explicit arguments. Direct-call ordering
   uses function bodies. Initialization also visits methods, defaults,
   constructor initializer lists and the initializers of fields. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry.
From CppL Require NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition site := (positive * list expr)%type.

Module Scan.
Section Sites.
Variables methods functions : bool.
Fixpoint expression_sites (e : expr) : list site :=
  match e with
  | ECall f es =>
    let nested := expression_sites f ++ flat_map expression_sites es in
    match f, es with
    | EFunction i, _ :: _ :: _ => if functions then (i, es) :: nested else nested
    | EMethod _ _ _ i, _ :: _ :: _ => if methods then (i, es) :: nested else nested
    | _, _ => nested
    end
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ =>
      expression_sites a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b =>
      expression_sites a ++ expression_sites b
  | EBraced _ es | EList es => flat_map expression_sites es
  | ECond c a b => expression_sites c ++ expression_sites a ++ expression_sites b
  | ELambda _ _ _ body => statement_sites body
  | _ => []
  end
with statement_sites (s : stmt) : list site :=
  match s with
  | SSeq a b => statement_sites a ++ statement_sites b
  | SBlock a => statement_sites a
  | SExpr e | SBind _ _ e | SReturn (Some e) | SThrow (Some e) => expression_sites e
  | SDecl _ _ i => initializer_sites i
  | SReturnList es => flat_map expression_sites es
  | SIf _ head c a b =>
      statement_sites head ++ condition_sites c ++ statement_sites a ++ statement_sites b
  | SWhile c a => condition_sites c ++ statement_sites a
  | SFor head c e a => statement_sites head ++ expression_sites c ++ expression_sites e ++ statement_sites a
  | SForRange _ _ e a => expression_sites e ++ statement_sites a
  | SSwitch e gs => expression_sites e ++ flat_map (fun g => statement_sites (snd g)) gs
  | STry a hs => statement_sites a ++ flat_map (fun h => statement_sites (snd h)) hs
  | _ => []
  end
with initializer_sites (i : init) : list site :=
  match i with
  | INone => []
  | IEq e => expression_sites e
  | IParen es | IBrace es => flat_map expression_sites es
  end
with condition_sites (c : condition) : list site :=
  match c with CExpr e | CDecl _ _ e => expression_sites e end.
End Sites.
End Scan.

Definition expression_sites := Scan.expression_sites false true.
Definition statement_sites := Scan.statement_sites false true.
Definition initializer_sites := Scan.initializer_sites false true.
Definition condition_sites := Scan.condition_sites false true.

Definition body_sites (f : func) :=
  if at_heap_level f then [] else
    match fn_body f with Some s => statement_sites s | None => [] end.
Definition direct_calls := flat_map (fun fn => body_sites (snd fn)) kernel_functions.

Definition additional_sites (f : func) :=
  (match fn_body f with Some s => Scan.statement_sites true (at_heap_level f) s | None => [] end) ++
  flat_map (fun o => match o with Some e => Scan.expression_sites true true e | _ => [] end) (fn_defaults f) ++
  flat_map (fun fi => Scan.initializer_sites true true (snd fi)) (fn_inits f) ++
  flat_map (fun field => Scan.initializer_sites true true (fld_init field)) (fields_of_class kernel_names (fn_class f)).
Definition parameter_calls := direct_calls ++ flat_map (fun fn => additional_sites (snd fn)) kernel_functions.

(* A lambda's self argument is dropped only at an identifier. Cover
   every such filtering, even combinations no environment realizes. *)
Fixpoint retained (es : list expr) : list (list expr) :=
  match es with
  | [] => [[]]
  | e :: xs =>
      let suffixes := retained xs in
      let kept := map (cons e) suffixes in
      match e with EId _ _ => suffixes ++ kept | _ => kept end
  end.
Lemma retained_roles : forall env es,
  In (filter (fun e => negb (drops_self env e)) es) (retained es).
Proof.
  intros env es. induction es as [|e es IH]; [now left|].
  cbn [filter retained]. destruct (drops_self env e) eqn:D; cbn [negb].
  - destruct e; try discriminate D. apply in_or_app. now left.
  - destruct e; try (apply in_map; exact IH).
    apply in_or_app. right. now apply in_map.
Qed.
Definition literal_arguments (p : site) :=
  forallb (fun es => match modes_for (param_kinds kernel_tables) (fst p) es with
                     | Some ms => parameter_tokens es ms | None => true end) (retained (snd p)).
Lemma captured_tokens : forall i es, In (i,es) parameter_calls -> forall env ms,
  modes_for (param_kinds kernel_tables) i (filter (fun e => negb (drops_self env e)) es) = Some ms ->
  parameter_tokens (filter (fun e => negb (drops_self env e)) es) ms = true.
Proof.
  intros i es Here env ms Modes.
  assert (Check : forallb literal_arguments parameter_calls = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) Check (i,es) Here) as Valid.
  unfold literal_arguments in Valid. cbn [fst snd] in Valid.
  pose proof (proj1 (forallb_forall _ _) Valid _ (retained_roles env es)) as Good.
  cbv beta in Good. now rewrite Modes in Good.
Qed.

(* The same schedule code works for every continuation and starting
   state.  A group that omits the choice is exact on every exit. *)
Theorem captured_initialization : forall A E call sc env i es ms,
  In (i,es) parameter_calls ->
  modes_for (param_kinds kernel_tables) i (filter (fun e => negb (drops_self env e)) es) = Some ms ->
  let us := call_roles kernel_names kernel_global kernel_layout E kernel_tables call sc env es in
  let ws := prepared (value_unit E kernel_layout) ms us in
  forall order run, arranged A ws order run -> exists code,
  forall k d s, (interfere ws = true ->
    ordered (List.length ws) (turn E (next s)) (indexed 0 ws) =
    ordered (List.length ws) code (indexed 0 ws)) ->
    argument_units E kernel_layout (Some ms) us k d s = run k d (NativeCxxOrderBridge.begun ws s).
Proof.
  intros A E call sc env i es ms Here Modes us ws order run Plan.
  destruct (NativeCxxOrderBridge.arranged_chosen _ _ _ _ Plan) as [code Pick].
  exists code. intros k d s Choice. unfold NativeCxxOrderBridge.begun.
  destruct (interfere ws) eqn:Decision.
  - rewrite argument_units_order. cbv zeta. fold ws.
    rewrite Decision. cbv beta.
    transitivity (in_any_order code ws (spread ws k) d (State (memory s) (S (next s)))).
    + unfold in_any_order. now rewrite (Choice eq_refl).
    + rewrite Pick.
    apply (NativeCxxOrderBridge.arranged_lengths _ _ _ _ Plan).
    intros rs t Len. rewrite (spread_applies _ _ _ _ (eq_sym Len)). reflexivity.
  - symmetry. exact (quiet_parameters kernel_names kernel_global kernel_layout E kernel_tables
      call sc env A es ms (captured_tokens i es Here env ms Modes) Decision order run Plan k d s).
Qed.

Corollary direct_argument_units : forall E call sc env i es ms,
  In (i,es) direct_calls ->
  modes_for (param_kinds kernel_tables) i (filter (fun e => negb (drops_self env e)) es) = Some ms ->
  let us := call_roles kernel_names kernel_global kernel_layout E kernel_tables call sc env es in
  let ws := prepared (value_unit E kernel_layout) ms us in
  forall order run, arranged rv ws order run -> exists code,
  forall d s, (interfere ws = true ->
    ordered (List.length ws) (turn E (next s)) (indexed 0 ws) =
    ordered (List.length ws) code (indexed 0 ws)) ->
    eval kernel_names kernel_global kernel_layout E kernel_tables call sc env (ECall (EFunction i) es) d s =
    run (call i) d (NativeCxxOrderBridge.begun ws s).
Proof.
  intros E call sc env i es ms Here Modes us ws order run Plan.
  assert (Member : In (i,es) parameter_calls) by (exact (in_or_app direct_calls _ _ (or_introl Here))).
  destruct (captured_initialization rv E call sc env i es ms Member Modes order run Plan)
    as [code Exact].
  exists code. rewrite direct_with_modes, Modes. exact (Exact (call i)).
Qed.

Definition simple_site (p : site) := forallb simple_argument (snd p).
Definition read_calls := filter simple_site direct_calls.
Definition remaining_calls := filter (fun p => negb (simple_site p)) direct_calls.

Lemma site_partition : Permutation direct_calls (read_calls ++ remaining_calls).
Proof.
  unfold read_calls, remaining_calls. generalize direct_calls. intros calls.
  induction calls as [|p calls IH]; [constructor|].
  cbn [filter]. destruct (simple_site p); [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Theorem read_call_order : forall i es, In (i, es) read_calls ->
  forall platform call sc env order,
  let us := call_roles kernel_names kernel_global kernel_layout platform kernel_tables call sc env es in
  Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> forall d s,
    run (call i) d s =
    call_with_modes kernel_names kernel_global kernel_layout platform kernel_tables call sc env None i es d s.
Proof.
  intros i es Member platform call sc env order us Perm.
  unfold read_calls in Member. apply filter_In in Member as [_ Args].
  exact (simple_call_order _ _ _ _ _ _ _ _ _ _ Args order Perm).
Qed.

Lemma lookup_member : forall (fs : list (sym * func)) i f,
  table_lookup i fs = Some f -> In (i, f) fs.
Proof.
  induction fs as [|[j g] fs IH]; intros i f H; [discriminate|].
  cbn [table_lookup] in H. destruct (Pos.eqb_spec i j) as [->|Ne].
  - injection H as <-. now left.
  - right. now apply IH.
Qed.

Lemma public_calls_included : forall f, kernel_function entry_point = Some f ->
  incl (guards f) read_calls.
Proof.
  intros f H p Member. apply filter_In. split.
  - apply in_flat_map. exists (entry_point, f). split.
    + unfold kernel_function in H.
      destruct (table_lookup entry_point kernel_functions) as [g|] eqn:Found; [|discriminate].
      destruct (at_heap_level g); [discriminate|]. injection H as <-. now apply lookup_member.
    + change (In p (body_sites f)). injection H as <-.
      vm_compute in Member |- *. tauto.
  - destruct (check_guards _ H) as [_ All]. now apply forallb_forall with (x := p) in All.
Qed.
