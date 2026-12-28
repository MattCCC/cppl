(* The two monomial loops in Builder::value start with the same call.
   The single-factor fast path obtains the same reference using front. *)
From Stdlib Require Import String List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine NativeCxxSemantics
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableStored NativeUnrTableMachine NativeUnrTableTree
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrPlatforms NativeUnrTableAgreement NativeUnrTableSites NativeUnrTablePickedHost
  NativeUnrTableProjection NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments
  NativeUnrTableDepth NativeUnrTableClientPath NativeUnrTableRegistrationInput
  NativeUnrTablePathStep NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTableRegistrationFlow NativeUnrTableRegistrationPhysical
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationNext NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathRepeat NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeCxxOperands NativeKernelLinear NativeKernelTrees
  NativeKernelLinearValues NativeKernelLinearValueModel NativeKernelLinearSystemMain
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrSource NativeUnrRun
  NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearLevels
  NativeKernelLinearSteps NativeKernelCheckRefinement Normalize
  NativeUnrMarks NativeUnrBufferJoin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

Definition monomials_expr := EArrow (EId "read" []) "monomials".
Definition factor_declaration base := SDecl TyAuto "factor"
  (IEq (ECall (EMethod EThis true C_Builder 443)
    [EId "type" []; EMember base "factors"])).
Definition monomial_decl := TyRef (TyConst (TyName "Monomial" [])).
Definition factor_loop tail := SForRange monomial_decl ["monomial"] monomials_expr
  (SBlock (SSeq (factor_declaration (EId "monomial" [])) tail)).
Definition first_factor := factor_declaration (ECall (EMember monomials_expr "front") []).
Definition value_cases empty constant fast straight exact_kind exact_body exact_tail
    wrap_body wrap_tail :=
  SIf false SSkip empty constant
    (SIf false SSkip fast (SBlock (SSeq first_factor straight))
      (SIf false SSkip exact_kind
        (SBlock (SSeq (factor_loop exact_body) exact_tail))
        (SBlock (SSeq (factor_loop wrap_body) wrap_tail)))).

Lemma value_sites : exists f normalized checked key cached read checked_poly expr empty constant
    fast straight exact_kind exact_body exact_tail wrap_body wrap_tail rest,
  kernel_function (linear_function "Builder::value" 0) = Some f /\ scope_of f = division_scope /\
  fn_body f = Some (scope_prefix (SSeq normalized (SSeq checked (SSeq key
    (SSeq cached (SSeq read (SSeq checked_poly (SSeq expr
      (SSeq (value_cases empty constant fast straight exact_kind exact_body exact_tail
        wrap_body wrap_tail) rest))))))))).
Proof.
  let decl := eval vm_compute in (kernel_function (linear_function "Builder::value" 0)) in
  let code := match decl with Some ?f => f end in
  exists code. do 17 eexists. split; [vm_compute; reflexivity|]. split; reflexivity.
Qed.

Definition value_env a ty term frame norm key read expression ft nt rt :=
  [("expression", LObj (RClass C_Expression) expression); ("read", LObj rt read);
   ("key", LObj (RClass C_TypedTerm) key); ("normalized", LObj nt norm);
   ("frame", LObj ft frame); ("type", LRef (RClass C_IntType) ty);
   ("term", LRef (RClass C_Term) term); ("this", LRef RAny (at_cell a))].
Definition monomial_body env kind current tail p :=
  NativeUnrSource.declare kernel_names kernel_layout NativeUnrRun.kernel_marks division_scope
    monomial_decl "monomial" (RLoc p) env
    (fun env => run_statement kind current env
      (SBlock (SSeq (factor_declaration (EId "monomial" [])) tail)) (fun _ => done CNext)).
Definition loop_head env kind current tail p ps ret :=
  for_each (p :: ps) (monomial_body env kind current tail) ret.

Local Ltac first_command :=
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.

Definition factor_type env base :=
  declared_type kernel_names kernel_global kernel_tables division_scope
    (NativeUnrSource.declared env) RAny
    (IEq (ECall (EMethod EThis true C_Builder 443) [EId "type" []; EMember base "factors"])).
Definition factor_resume env kind current base tail ret result :=
  into kernel_layout RAny result (fun v =>
    NativeUnrSource.with_object kernel_tables NativeUnrRun.kernel_marks None RAny v
      (fun p => run_statement kind current (("factor",LObj (factor_type env base) p)::env)
        tail (fun _ => done CNext))
      (fun u => match u with CNext => done CNext | _ => done u end ret)).
Definition loop_return env kind current tail ps ret u :=
  match u with
  | CBreak => done CNext
  | CReturn r => done (CReturn r)
  | CNext | CContinue => for_each ps (monomial_body env kind current tail)
  end ret.
Definition loop_resume env kind current tail p ps ret :=
  factor_resume (("monomial",LRef (RClass NativeKernelLinear.C_Monomial) p)::env)
    kind current (EId "monomial" []) tail (loop_return env kind current tail ps ret).
Definition front_resume env kind current tail ret :=
  factor_resume env kind current (ECall (EMember monomials_expr "front") []) tail ret.

Lemma loop_variable_call : forall E a ty term frame norm key read expression ft nt rt
    kind current tail p ps ret K M c fs coefficient fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) ->
  let env := value_env a ty term frame norm key read expression ft nt rt in
  passage E [] (Running (loop_head env kind current tail p ps ret) K (State M c))
    (Running (borrow_call a ty (factor_slot p) (loop_resume env kind current tail p ps ret)) K (State M c)).
Proof.
  intros * Builder Read env. first_command.
  eapply pass_peek; [exact Read|reflexivity|]. first_command.
  eapply pass_peek; [exact Builder|reflexivity|]. apply resting.
Qed.

Lemma loop_reaches_variable : forall E a ty term frame norm key read expression ft nt rt
    kind current tail p ps ret K M c fs coefficient fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) ->
  let env := value_env a ty term frame norm key read expression ft nt rt in
  exists k, passage E [] (Running (loop_head env kind current tail p ps ret) K (State M c))
    (Running (borrow_call a ty (factor_slot p) k) K (State M c)).
Proof. intros * Builder Read env. eexists. eapply loop_variable_call; eassumption. Qed.

(* #124 installs a temporary iterator at m. The read itself therefore
   starts with m, while its caller resumes with the next free slot. *)
Definition hit_continuation i origin a D m slot gen vt cq gq t :=
  exists plan history sigma own h k K M d dt g A B method j z node ix,
    let start := (sigma,Running (k (as_index ix)) K (State M d)) in
    nth_error (cells vt) z = Some node /\
    reads_index (actual i) D m node ix /\
    carrying i origin plan history sigma own h (k (as_index ix)) K M d
      a 0 D (S m) slot gen vt cq gq t dt g A B method j /\
    next_registration i origin start a D (S m) slot gen vt cq gq t dt A B method j.

Lemma after_arrow : forall i origin a D m slot gen vt cq gq t,
  owed i -> covered vt t -> index_returned i origin a 0 D m slot gen vt cq gq t ->
  hit_continuation i origin a D m slot gen vt cq gq t.
Proof.
  intros * Ow Names (plan & history & sigma & own & h & k & K & M & d & dt & g & A &
    B & method & j & z & vg & node & ix & saved & fuel & N & es & events & final & ret & F &
    Here & Read & _ & _ & _ & _ & _ & _ & _ & Run & At & Link & Count & Table & Low & Vars).
  assert (Current : carrying i origin plan (history ++ es) sigma own final
    (ret (as_index ix)) F N (S (S d)) a 0 D (S m) slot gen vt cq gq t dt g A B method j).
  { split; [exact Run|]. split; [exact At|]. split; [exact Link|]. split; [exact Count|].
    exact (conj Table (conj (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)) Vars)). }
  exists plan,(history ++ es),sigma,own,final,ret,F,N,(S (S d)),dt,g,A,B,method,j,z,node,ix.
  split; [exact Here|]. split; [exact Read|]. split; [exact Current|].
  eapply next_with_names; [exact Ow|exact Current|now apply matching_names].
Qed.

Definition read_object w s poly :=
  VExp (RClass NativeKernelLinear.C_Polynomial) (RClass C_CoreError) true
    (NativeKernelLinear.enc_polynomial w s poly).
Definition items_at b g :=
  NativeCxxValue.member (extend g (at_cell b) PSome) NativeKernelLinear.F_monomials.
Definition item_at b g index := extend g (items_at b g) (PIdx index).

Lemma read_items : forall M b g w s poly,
  lookup b M = Some (Cell g (read_object w s poly)) ->
  fetch M (items_at b g) = Some (VVec (RClass NativeKernelLinear.C_Monomial)
    (map NativeKernelLinear.enc_monomial (fst poly))).
Proof.
  intros * Get. unfold fetch. change (root (items_at b g)) with b. rewrite Get.
  cbn [current items_at version extend is_dynamic at_cell member generation].
  now rewrite Nat.eqb_refl.
Qed.

Lemma read_item : forall M b g w s poly index mono,
  lookup b M = Some (Cell g (read_object w s poly)) ->
  nth_error (fst poly) index = Some mono ->
  fetch M (item_at b g index) = Some (NativeKernelLinear.enc_monomial mono).
Proof.
  intros * Get Position. unfold item_at.
  refine (NativeCxxLogic.fetch_extend M (items_at b g) (PIdx index) _ _ _ Get (read_items _ _ _ _ _ _ Get) _).
  cbn [step_get]. now rewrite nth_error_map, Position.
Qed.

(* This is the heap of the existing wp_each_element invariant in
   NativeKernelLinearValue, with its element and polynomial slots above
   the two enclosing locals. *)
Definition value_heap (N : NativeCxxLogic.heap) un u key kv b g poly expr tag terms constant :=
  (expr, Cell tag (enc_expression terms constant)) :: (b, Cell g poly) :: (key,kv) :: (un,u) :: N.

Lemma value_locals : forall N lower un u key kv b g poly expr tag terms constant,
  NativeCxxLogic.below lower N -> lower <= un -> un < key -> key < b -> b < expr ->
  let M := value_heap N un u key kv b g poly expr tag terms constant in
  NativeCxxLogic.extends N M /\ lookup b M = Some (Cell g poly).
Proof.
  intros * Low U K B X M. split.
  - unfold M, value_heap.
    do 4 (eapply NativeCxxLogic.extends_cons; [|exact Low|lia]).
    apply NativeCxxLogic.extends_refl.
  - unfold M, value_heap. cbn [lookup]. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ X)). now rewrite Nat.eqb_refl.
Qed.

Definition front_head env kind current tail ret :=
  run_statement kind current env (SBlock (SSeq first_factor tail)) (fun _ => done CNext) ret.

Lemma front_variable_call : forall E a ty term frame norm key b expression ft nt rt
    kind current tail ret K M c fields g w s mono,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  lookup b M = Some (Cell g (read_object w s ([mono],0%Z))) ->
  let env := value_env a ty term frame norm key (at_cell b) expression ft nt rt in
  passage E [] (Running (front_head env kind current tail ret) K (State M c))
    (Running (borrow_call a ty (factor_slot (item_at b g 0)) (front_resume env kind current tail ret)) K (State M (S c))).
Proof.
  intros * Builder Read env.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read) as Found.
  pose proof (read_items _ _ _ _ _ _ Read) as Items.
  unfold front_head, run_statement, first_factor, monomials_expr. remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Mark : NativeUnrMarks.iterator_here marks division_scope (EId "read" []) = false /\
    NativeUnrMarks.table_here marks division_scope (EArrow (EId "read" []) "monomials") = false)
    by (rewrite Marks; vm_compute; split; reflexivity).
  destruct Mark as [Arrow Vec].
  first_command. eapply pass_order. intro pick.
  lazymatch goal with |- context [in_any_order _ ?us _ _] =>
    let head := eval hnf in us in
    let args := lazymatch head with ?first :: ?tail =>
         let rest := eval hnf in tail in
         lazymatch rest with ?second :: _ => constr:([first;second]) end end in
    change us with args
  end.
  assert (Order : pick mod 2 = 0 \/ pick mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound pick 2 ltac:(discriminate)); lia).
  unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out].
  all: first_command; rewrite Arrow; first_command; eapply pass_load; [exact Found|reflexivity|reflexivity|].
  all: first_command; eapply pass_load; [exact Found|reflexivity|reflexivity|].
  all: first_command; eapply pass_part; [exact Read|reflexivity|].
  all: first_command; rewrite Vec; first_command; eapply pass_inside_load; [exact Items|reflexivity|discriminate|].
  all: first_command; eapply pass_part;
    [exact Read|cbn [NativeCxxValue.current items_at version extend is_dynamic at_cell member generation]; apply Nat.eqb_refl|].
  all: first_command; eapply pass_peek; [exact Builder|reflexivity|rewrite Marks; apply resting].
Qed.

Lemma front_reaches_variable : forall E a ty term frame norm key b expression ft nt rt
    kind current tail ret K M c fields g w s mono,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  lookup b M = Some (Cell g (read_object w s ([mono],0%Z))) ->
  let env := value_env a ty term frame norm key (at_cell b) expression ft nt rt in
  exists k, passage E [] (Running (front_head env kind current tail ret) K (State M c))
    (Running (borrow_call a ty (factor_slot (item_at b g 0)) k) K (State M (S c))).
Proof. intros * Builder Read env. eexists. eapply front_variable_call; eassumption. Qed.

Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).

(* The row listed here is the next logical row of the loop. The
   enclosing expression inserts it only after the method returns. *)
Definition variable_result i ds L G budget St prior w s ms index fs coefficient ts terms
    a M c es u (r : ending rv) :=
  (exists cell, memory u = update a cell M) /\ c <= next u /\
  match r with
  | Normal v =>
      (exists ix U, v = as_index ix /\
        NativeKernelLinear.builder_at (memory u) a ds L G budget U /\
        accounted U /\ value_growth 0 St U /\ value_growth 0 prior U /\ fits_index ix /\
        NativeKernelLinear.eventually (fun n =>
          Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth L)) n St w s fs) (U,ix) /\
        NativeKernelLinear.has_key ix terms = false /\
        progress_at ds L G prior w s ms (S index) U
          (ts ++ [(ix,Linear.centered w coefficient)])
          (insert_at (NativeKernelLinear.below_count ix terms) (ix,Linear.centered w coefficient) terms)) \/
      (exists err, v = RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false err) /\
        core_error err /\ NativeKernelLinear.level_at (memory u) a budget)
  | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) es e /\
      NativeKernelLinear.level_at (memory u) a budget
  end.

(* Lift the already checked method WP at the specific call. No replay
   of its control flow, comparisons or recursive calls is required. *)
Lemma variable_response_body : forall i plan sigma own h k K M c a ty p ds L G budget St prior w s
    poly index fs coefficient ts terms,
  let cmd := borrow_call a ty (factor_slot p) k in
  let start := (sigma,Running cmd K (State M c)) in
  client_at i (at_host i sigma own h cmd K) start ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  accounted prior -> progress_at ds L G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  exists es tau u r,
    through_call i start (table_reply i plan) es (tau,ends k K u r) /\
    (exists cl, client_at i
      (response_point (actual i) tau own (replaced a cl (next u) h) k K r 0) (tau,ends k K u r)) /\
    variable_result i ds L G budget St prior w s (fst poly) index fs coefficient ts terms
      a M c es u r /\
    exists body, es = Action Control :: body /\
      course drawing reply event count (NativeUnrEveryPlatform.stepping i) (table_reply i plan)
        (sigma,Running (NativeUnrRun.kernel_enter 443 [RLoc (at_cell a);RLoc ty;RLoc (factor_slot p)]) []
          (State M c)) body (tau, Stopped (NativeUnrTableStack.returned u r)).
Proof.
  intros * At Builder Before Past (_ & _ & Elements & Unique) Position Nonempty Ty Away Mono Far OK.
  destruct (every_nth _ _ _ _ _ Elements Position) as (Size & Fit & Small & _).
  assert (Arg : fetch M (factor_slot p) = Some (VVec (RClass C_Term) (map enc_of_term fs)))
    by (eapply NativeCxxLogic.fetch_member; [exact Mono|reflexivity]).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  set (pi := table_reply i plan).
  set (E := replying (environment i) pi).
  pose proof (NativeKernelLinearLevels.variable_at ds L G (NativeUnrRun.choosing_as E)
    NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer budget
    M c a St (RLoc ty) (RLoc (factor_slot p)) w s fs Low Earlier Builder Ty Away OK
    (or_introl Arg) Far Nonempty Size Fit) as Method.
  destruct Method as ([[N f] v|[N f] e| |] & (d & Stop) & Post); try contradiction.
  - destruct Post as (cell & Changed & Later & Good).
    pose proof (evaluated_report E 443 [RLoc (at_cell a);RLoc ty;RLoc (factor_slot p)]
      d (State M c) (State N f) (Normal v) (Stop d (le_n d))) as Report.
    destruct (project_body i pi sigma own h 443 _ k K M c _ a _ _ N f _ At Obj
      (ex_intro _ cell Changed) Later Report) as (es & tau & cl & _ & Run & Back & Body).
    exists es,tau,(State N f),(Normal v). split; [exact Run|]. split; [now exists cl|].
    split; [|exact Body]. split; [now exists cell|]. split; [exact Later|]. destruct Good as [(x & U & -> & Next & ix & -> & Var)|Bad].
    + left. exists ix,U.
      destruct (proj1 Past) as [l Steps].
      pose proof (accounted_each _ _ _ _ l w s _ _ _ _ (Steps l (le_n l)) Before) as Now.
      assert (Updated : accounted U).
      { destruct Var as [r Result]. exact (accounted_variable _ _ _ _ _ _ _ _ _ _ _ (Result r (le_n r)) Now). }
      assert (Growth : value_growth 0 St U).
      { destruct Var as [r Result].
        exact (proj2 (proj1 (proj2 (translation_accounts _ _ _ _ r)) _ _ _ _ _ _
          (Result r (le_n r)) (proj1 Now))). }
      assert (Total : value_growth 0 prior U).
      { pose proof (proj2 (each_accounts _ _ _ _ l w s _ _ _ _
          (proj1 (proj2 (translation_accounts _ _ _ _ l))) (Steps l (le_n l)) (proj1 Before))) as Prefix.
        unfold value_growth in *. lia. }
      pose proof (NativeKernelLinearSteps.variable_fits _ _ _ _ _ _ _ _ _ _
        (proj1 Now) (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Next) Var) as Fits.
      split; [unfold as_index; now rewrite (NativeKernelLinearMembers.convert_index _ Fits)|].
      split; [exact Next|]. split; [exact Updated|].
      split; [exact Growth|]. split; [exact Total|]. split; [exact Fits|]. split; [exact Var|].
      exact (NativeKernelLinearValueModel.gathered_next _ _ _ _ _ _ _ _ (proj1 Before) Unique
        _ _ _ _ _ _ _ _ Past Position Var Fits (NativeKernelLinearSteps.centered_wide _ _ _
          OK (NativeKernelLinearSteps.residue_wide _ _ _ OK Small))).
    + now right.
  - destruct Post as (cell & Changed & Later & Storage & Level).
    pose proof (evaluated_report E 443 [RLoc (at_cell a);RLoc ty;RLoc (factor_slot p)]
      d (State M c) (State N f) (Thrown e) (Stop d (le_n d))) as Report.
    destruct (project_body i pi sigma own h 443 _ k K M c _ a _ _ N f _ At Obj
      (ex_intro _ cell Changed) Later Report) as (es & tau & cl & Charge & Run & Back & Body).
    exists es,tau,(State N f),(Thrown e). split; [exact Run|]. split; [now exists cl|].
    split; [|exact Body]. split; [now exists cell|]. split; [exact Later|]. split; [exact Storage|]. split; [|exact Level].
    destruct (Charge e eq_refl Storage) as (stamp & j & ns & In & Fault).
    exists stamp,j,ns. exact (conj (asked_for _ _ _ _ In) Fault).
Qed.

Lemma variable_response : forall i plan sigma own h k K M c a ty p ds L G budget St prior w s
    poly index fs coefficient ts terms,
  let cmd := borrow_call a ty (factor_slot p) k in
  let start := (sigma,Running cmd K (State M c)) in
  client_at i (at_host i sigma own h cmd K) start ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  accounted prior -> progress_at ds L G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  exists es tau u r,
    through_call i start (table_reply i plan) es (tau,ends k K u r) /\
    (exists cl, client_at i
      (response_point (actual i) tau own (replaced a cl (next u) h) k K r 0) (tau,ends k K u r)) /\
    variable_result i ds L G budget St prior w s (fst poly) index fs coefficient ts terms
      a M c es u r.
Proof.
  intros * At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK.
  destruct (variable_response_body i plan sigma own h k K M c a ty p ds L G budget St prior w s
    poly index fs coefficient ts terms At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK)
    as (es & tau & u & r & Run & Seen & Post & _).
  exists es,tau,u,r. exact (conj Run (conj Seen Post)).
Qed.

Lemma variable_returns : forall i plan sigma own h k K M c a ty p ds L G budget St prior w s
    poly index fs coefficient ts terms,
  let cmd := borrow_call a ty (factor_slot p) k in
  let start := (sigma,Running cmd K (State M c)) in
  client_at i (at_host i sigma own h cmd K) start ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  accounted prior -> progress_at ds L G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  exists es tau u r,
    through_call i start (table_reply i plan) es (tau,ends k K u r) /\
    variable_result i ds L G budget St prior w s (fst poly) index fs coefficient ts terms
      a M c es u r.
Proof.
  intros * At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK.
  destruct (variable_response i plan sigma own h k K M c a ty p ds L G budget St prior w s
    poly index fs coefficient ts terms At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK)
    as (es & tau & u & r & Run & _ & Post).
  exists es,tau,u,r. exact (conj Run Post).
Qed.

(* The call may update the Builder. Recover the exact frame even on
   failure, so an enclosing loop can reuse the same local places. *)
Lemma restore_local : forall i ds L G budget St prior w s ms index fs cf ts terms a M c es P d r slot cl,
  a < slot ->
  variable_result i ds L G budget St prior w s ms index fs cf ts terms
    a ((slot,cl)::M) c es (State P d) r ->
  exists N, P = (slot,cl)::N /\
    variable_result i ds L G budget St prior w s ms index fs cf ts terms a M c es (State N d) r.
Proof.
  intros * Low ((cell & Changed) & Later & Tail).
  cbn [memory update] in Changed.
  rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Low)) in Changed. subst P.
  exists (update a cell M). split; [reflexivity|]. split; [now exists cell|]. split; [exact Later|].
  pose proof (proj1 (NativeKernelLinearConstraints.level_there slot cl (update a cell M)
    a budget (Nat.lt_neq _ _ Low))) as Level.
  destruct r as [v|e].
  - destruct Tail as [(ix & U & Return & Builder & More)|(err & Return & Fault & Held)].
    + left. exists ix,U. split; [exact Return|]. split; [|exact More].
      exact (NativeKernelLinearConstraints.builder_at_pop ds L G slot cl _ a budget U Builder Low).
    + right. exists err. exact (conj Return (conj Fault (Level Held))).
  - destruct Tail as (Storage & Price & Held). exact (conj Storage (conj Price (Level Held))).
Qed.


(* Both the first call and any later call use the same heap and the
   same method proof. Only front consumes an operand-order choice. *)
Definition value_entry route env kind current tail ret b g index :=
  match route with
  | None => front_head env kind current tail ret
  | Some ps => loop_head env kind current tail (item_at b g index) ps ret
  end.
Definition entry_clock (route : option (list place)) c :=
  match route with None => S c | Some _ => c end.

Definition value_branch (route : option (list place)) ds L G prior w s poly index St ts terms fs cf :=
  match route with
  | None => Linear.single (fst poly) (snd poly) = Some fs /\
      index = 0 /\ cf = 1%Z /\ St = prior /\ ts = [] /\ terms = []
  | Some _ =>
      progress_at ds L G prior w s (fst poly) index St ts terms /\
      nth_error (fst poly) index = Some (fs,cf)
  end.

Lemma value_entry_text : forall E route a ty term frame norm key b expression ft nt rt kind
    current tail ret K M c fields g ds L G prior w s poly index St ts terms fs cf,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  lookup b M = Some (Cell g (read_object w s poly)) ->
  value_branch route ds L G prior w s poly index St ts terms fs cf ->
  let env := value_env a ty term frame norm key (at_cell b) expression ft nt rt in
  let code := value_entry route env kind current tail ret b g index in
  progress_at ds L G prior w s (fst poly) index St ts terms /\
  nth_error (fst poly) index = Some (fs,cf) /\
  exists k, passage E [] (Running code K (State M c))
    (Running (borrow_call a ty (factor_slot (item_at b g index)) k) K (State M (entry_clock route c))).
Proof.
  intros * Builder Read Branch env code. destruct route as [ps|].
  - destruct Branch as [Past At]. split; [exact Past|]. split; [exact At|].
    exact (loop_reaches_variable E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ps ret K M c _ _ _
      Builder (read_item _ _ _ _ _ _ _ _ Read At)).
  - destruct Branch as (Single & -> & -> & -> & -> & ->).
    destruct poly as [ms constant]. cbn [fst snd] in Single.
    destruct (NativeKernelLinearValueModel.single_shape _ _ _ Single) as [-> ->].
    split; [apply NativeKernelLinearValueModel.gathered_none|].
    split; [reflexivity|]. exact (front_reaches_variable E _ _ _ _ _ _ _ _ _ _ _ _ _ _ ret K M c _
      _ _ _ _ Builder Read).
Qed.

Definition physical_factor i origin a D m slot gen vt cq gq t w s fs :=
  forall op x y, fs = [Syntax.Prim op w s [x;y]] ->
  op = Syntax.OQuot \/ op = Syntax.ORem ->
  follows i origin a m slot gen vt cq gq t /\
  (ended_early i origin \/ delivered i origin full_message \/
   hit_continuation i origin a D m slot gen vt cq gq t \/
   borrowed_insertion i origin a D m slot gen vt cq gq t w s (Syntax.Prim op w s [x;y])).

Theorem value_registration : forall i origin plan history sigma own h route
    a ty term frame un u key kv b g expr tag constant ft nt rt kind current tail ret K
    N lower c ds L G prior w s poly normalized index St ts terms fs cf budget
    D m slot gen vt cq gq t A B method j,
  let M := value_heap N un u key kv b g (read_object w s poly) expr tag terms constant in
  let env := value_env a ty term frame (at_cell un) (at_cell key) (at_cell b) (at_cell expr) ft nt rt in
  let code := value_entry route env kind current tail ret b g index in
  let start := (sigma,Running code K (State M c)) in
  owed i -> through_call i origin (table_reply i plan) history start ->
  client_at i (at_host i sigma own h code K) start ->
  NativeCxxLogic.below lower N -> lower <= un -> un < key -> key < b -> b < expr ->
  NativeKernelLinear.builder_at N a ds L G budget St ->
  fetch N ty = Some (type_value w s) -> root ty <> a ->
  accounted prior -> poly = Normalize.read w s normalized ->
  NativeKernelLinear.polynomial_fits w s poly -> Syntax.int_ty_ok w s = true ->
  value_branch route ds L G prior w s poly index St ts terms fs cf ->
  variable_link a N D m slot gen vt ->
  table_in (memory B) cq gq t -> NativeCxxLogic.below (next B) (memory B) ->
  fetch N (divisions_field a) = Some (map_value T_divisions (rows t)) ->
  exists k es events saved dt vg,
    let monomial := item_at b g index in
    let cmd := borrow_call a ty (factor_slot monomial) k in
    let d := entry_clock route c in
    let site := (sigma,Running cmd K (State M d)) in
    requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h code K) events (at_host i sigma own saved cmd K) /\
    carrying i origin plan (history ++ es) sigma own saved cmd K M d
      a 0 D m slot gen vt cq gq t dt vg A B method j /\
    (forall policy, exists qs tau N' d' r,
      let result := State (value_heap N' un u key kv b g (read_object w s poly)
        expr tag terms constant) d' in
      through_call i origin (table_reply i (combine_turns site plan policy))
        ((history ++ es) ++ qs) (tau,ends k K result r) /\
      NativeCxxLogic.below lower N' /\ NativeKernelLinearMembers.away a N N' /\
      variable_result i ds L G budget St prior w s (fst poly) index fs cf ts terms
        a N d qs (State N' d') r) /\
    physical_factor i origin a D m slot gen vt cq gq t w s fs.
Proof.
  intros * Ow Run At Low U Key Fresh Older Builder Ty Away Before Poly Fit OK Branch
    (Table & Bound & Vars) Nodes Space Divs.
  destruct (value_locals N lower un u key kv b g (read_object w s poly) expr tag terms constant
    Low U Key Fresh Older) as [Ext Read].
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  change (a < lower) in Earlier.
  assert (Far : root (item_at b g index) <> a) by (change (b <> a); lia).
  destruct (value_entry_text (actual i) route a ty term frame (at_cell un) (at_cell key) b
    (at_cell expr) ft nt rt kind current tail ret K M c fields g ds L G prior w s poly
    index St ts terms fs cf (NativeCxxLogic.fetch_extends _ _ _ _ Obj Ext) Read Branch)
    as (Past & Position & k & Head).
  set (p := item_at b g index). set (cmd := borrow_call a ty (factor_slot p) k).
  set (d := entry_clock route c).
  destruct (client_progress i origin history plan sigma own h code K M c (fun _ => cmd)
    K (State M d) (Normal (RVal VUnit)) [] Run At Head)
    as (es & events & saved & Quiet & Free & Walk & Through & Caller).
  pose proof (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Builder Ext) as Full.
  pose proof (NativeCxxLogic.fetch_extends _ _ _ _ Ty Ext) as TypeAt.
  pose proof (read_item _ _ _ _ _ _ _ _ Read Position) as Item.
  destruct (proj1 Past) as [l Steps].
  pose proof (accounted_each _ _ _ _ l w s _ _ _ _ (Steps l (le_n l)) Before) as After.
  destruct (active_tables i origin plan (history ++ es) sigma own saved cmd K M d a D m slot gen vt
    cq gq t A B method j ds L G budget St Through Caller Full After
    (conj Table (conj Bound (NativeCxxLogic.fetch_extends _ _ _ _ Vars Ext))) Nodes Space
    (NativeCxxLogic.fetch_extends _ _ _ _ Divs Ext)) as (_ & Names & dt & vg & Current).
  exists k,es,events,saved,dt,vg.
  split; [exact Quiet|]. split; [exact Free|]. split; [exact Walk|]. split; [exact Current|].
  split.
  - intros policy. assert (Nonempty : fs <> []).
    { apply (NativeKernelLinearValueModel.read_monomial w s normalized fs cf).
      rewrite <- Poly. exact (nth_error_In _ _ Position). }
    destruct (variable_returns i policy sigma own saved k K M d a ty p ds L G budget St prior w s
      poly index fs cf ts terms Caller Full Before Past Fit Position Nonempty TypeAt Away Item Far OK)
      as (qs & tau & result & r & Return & Post).
    destruct result as [P f]. unfold M,value_heap in Post.
    destruct (restore_local i ds L G budget St prior w s (fst poly) index fs cf ts terms
      a _ d qs P f r expr _ ltac:(lia) Post) as (P1 & E1 & Step1).
    destruct (restore_local i ds L G budget St prior w s (fst poly) index fs cf ts terms
      a _ d qs P1 f r b _ ltac:(lia) Step1) as (P2 & E2 & Step2).
    destruct (restore_local i ds L G budget St prior w s (fst poly) index fs cf ts terms
      a _ d qs P2 f r key _ ltac:(lia) Step2) as (P3 & E3 & Step3).
    destruct (restore_local i ds L G budget St prior w s (fst poly) index fs cf ts terms
      a _ d qs P3 f r un _ ltac:(lia) Step3) as (N' & E4 & Back).
    rewrite E1,E2,E3,E4 in Return.
    exists qs,tau,N',f,r. split.
    + exact (join_same _ _ _ _ _ _ _ _ Through Return ltac:(destruct r; intros [Bad|Bad]; discriminate)).
    + destruct (proj1 Back) as [cell Put]. cbn [memory] in Put. subst N'.
      destruct (NativeKernelLinearMembers.builder_cell ds L G N a budget St Builder) as [old Look].
      exact (conj (NativeCxxHeapLogic.below_update _ _ _ _ Low)
        (conj (NativeKernelLinearMembers.away_update a cell old N Look) Back)).
  - intros op x y -> Ops.
    destruct (projected_factors _ _ _ _ _ _ _ _ _ _ Fit Position Item) as (X & Y & Input & Path).
    destruct (borrowed_registration i origin plan (history ++ es) sigma own saved k K M d
      a D m slot gen vt cq gq t dt vg A B method j ty (factor_slot p) w s op x y ds L G budget St
      Ow Names Current Full TypeAt Away Input Far Path OK X Y Ops) as (Next & Progress).
    split; [exact Next|]. destruct Progress as [Early|[Error|[Hit|Insert]]].
    + now left.
    + right. now left.
    + right. right. left. exact (after_arrow _ _ _ _ _ _ _ _ _ _ _ Ow Names Hit).
    + right. right. now right.
Qed.
