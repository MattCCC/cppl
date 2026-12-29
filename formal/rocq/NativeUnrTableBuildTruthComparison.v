From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTablePathGuard NativeUnrTablePathReturn.
From CppL Require NativeUnrBufferStack.
Local Abbreviation actual_plan i := (turn (actual i)).
From CppL Require Import NativeUnrTableBuildTruthTests NativeUnrTableBuildNormalCompare NativeUnrTableBuildFactCompare
  NativeUnrTableBuildNormalized NativeUnrTableBuildDiffer NativeUnrTableBuildQuotient
  NativeUnrTableTree NativeUnrTablePathEqualityCall.
From CppL Require NativeKernelLiteral.
From CppL Require Import NativeUnrTableBuildTruthCall NativeUnrTableRegistrationConstrain.
From CppL Require NativeKernelCheckRefinement NativeKernelSizes.
Local Opaque NativeCxxInteger.convert.
From CppL Require Import NativeUnrTableBuildTruthEntry NativeUnrTableIndexGuard NativeUnrTableBuildBoundsReturn.

From CppL Require Import NativeUnrTableBuildTruthNegation NativeUnrTableBuildTruthDispatch
  NativeUnrTableStored NativeUnrTableMachine NativeUnrTableBuildWrapTools
  NativeUnrTableBuildSameSign NativeUnrTableBuildEither NativeUnrTableBuildLiteral.
From CppL Require NativeUnrTablePathBefore.

Definition comparison_statements := Eval vm_compute in match comparison_code with
  | SSeq (SIf _ _ _ (SBlock b) _) rest => b | _ => SSkip end.
Definition comparison_exit a p n c :=
  then_ (done c) (done CNext)
    (fun z => then_ (done z)
      (run_statement division_kind None (prim_env a p n) representable_code (fun _ => done CNext))
      (fun u => Leave (truth_exit u))).
Definition compare_lhs a p n :=
  operand_local (prim_env a p n) comparison_statements "lhs" (comparison_exit a p n).
Definition compare_lhs_slot a p n f :=
  let env := prim_env a p n in
  let init := match comparison_statements with
  | SSeq (SDecl _ _ init) _ => init | _ => IEq EThis end in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
       (NativeUnrSource.declared env) RAny init in
  ("lhs",LObj ty (at_cell f))::env.
Definition compare_rhs a p n f :=
  let body := match comparison_statements with
  | SSeq _ (SSeq _ body) => body | _ => SSkip end in
  operand_local (compare_lhs_slot a p n f) body "rhs" (fun u => Leave (comparison_exit a p n u)).

Local Ltac value_at_index E idx b cl Ptr Args At Live Builder Plain Vector Field :=
  apply pass_order;let digit := fresh "digit" in intro digit;cbv beta;
  bounds_arguments E digit [RLoc (value_argument b cl idx);RLoc (NativeCxxValue.member b F_type)];
  [apply Forall2_cons;[intro|apply Forall2_cons;[intro|constructor]];
    expose_source;rewrite Plain;expose_source;
    do 2 (eapply pass_load;[exact Ptr|reflexivity|reflexivity|expose_source]);
    [rewrite Vector;expose_source;
      do 2 (eapply pass_inside_load;[exact Args|reflexivity|exact Field|expose_source]);
      eapply pass_part;[exact At|exact Live|apply resting]
    |apply resting]
  |expose_source;eapply pass_peek;[exact Builder|reflexivity|apply resting]].

Lemma compare_first : forall E a p cl M n h o w s x y K d,
  let b := primitive_pointer p cl in let N := primitive_heap M n h p cl in
  primitive_data a p cl M n h o w s [x;y] ->
  passage E [] (Running (branch_truth a p n comparison_code true) K (State N d))
    (Running (value_call (at_cell a) b cl 0 (compare_lhs a p n)) K (State N (S d))).
Proof.
  intros * Data. unfold primitive_data in Data. destruct Data as (At & Live & Prim & Flag & fields & Builder).
  assert (Ptr : fetch N (at_cell (S (S n))) = Some (VPtr (Some b)))
    by apply (NativeCxxLogic.fetch_here _ _ _ [] _).
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) = Some (VVec (RClass C_Term)
      [enc_of_term x;enc_of_term y])) by (eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]).
  destruct (primitive_marks b) as (Plain & Vector & Field).
  expose_source. value_at_index E 0 b cl Ptr Args At Live Builder Plain Vector Field.
Qed.

Lemma compare_second : forall E a p cl M n K b f lhs z fields x y,
  let N := held_sub f lhs z M in
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  fetch N (at_cell (S (S n))) = Some (VPtr (Some b)) ->
  lookup (root b) N = Some cl -> current b cl = true ->
  fetch N (NativeCxxValue.member b F_arguments) = Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]) ->
  passage E [] (Running (compare_lhs a p n (successful lhs z)) K (State M f))
    (Running (value_call (at_cell a) b cl 1 (compare_rhs a p n f)) (Automatic f :: K) (State N (S (S f)))).
Proof.
  intros * Builder Ptr At Live Args.
  destruct (primitive_marks b) as (Plain & Vector & Field).
  expose_source. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  value_at_index E 1 b cl Ptr Args At Live Builder Plain Vector Field.
Qed.
Definition compare_frames n K pos :=
  match pos with
  | LeftValue => Automatic (S (S n)) :: Automatic n :: K
  | RightValue f _ _ => Automatic f :: Automatic (S (S n)) :: Automatic n :: K
  end.
Definition compare_callback a p n pos :=
  match pos with
  | LeftValue => compare_lhs a p n
  | RightValue f _ _ => compare_rhs a p n f
  end.
Lemma reject_comparison : forall E a p n M h cl K f err pos,
  core_error err ->
  passage E (rejection_cost f err)
    (Running (compare_callback a p n pos (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)))
      (compare_frames n K pos) (State (value_locals pos (primitive_heap M n h p cl)) f))
    (ends Return K (State M (rejection_clock f err)) (rejected_type E f err)).
Proof.
  intros E a p n M h cl K f err [];revert err.
  - reject_operand "lhs" 3.
  - reject_operand "rhs" 4.
Qed.

Definition order_arguments a l r margin :=
  Invoke 456 [RLoc (at_cell a);RLoc (expression_pointer l);RLoc (expression_pointer r);RVal (VInt (KI 32) margin)].
Definition comparison_action o (holds : bool) a f d :=
  match o with
  | Syntax.OEq => compare_operands (negb holds) a (expression_pointer f) (expression_pointer d)
  | Syntax.ONe => compare_operands holds a (expression_pointer f) (expression_pointer d)
  | Syntax.OLt => if holds then order_arguments a f d 1 else order_arguments a d f 0
  | Syntax.OLe => if holds then order_arguments a f d 0 else order_arguments a d f 1
  | Syntax.OGt => if holds then order_arguments a d f 1 else order_arguments a f d 0
  | Syntax.OGe => if holds then order_arguments a d f 0 else order_arguments a f d 1
  | _ => order_arguments a f d 0
  end.

Local Ltac switch_order E f d m Left Right Obj :=
  apply pass_order;let digit := fresh "digit" in intro digit;cbv beta;
  bounds_arguments E digit [RLoc (expression_pointer f);RLoc (expression_pointer d);RVal (VInt (KI 32) m)];
  [constructor;[intro k;bounds_deref Left|constructor;[intro k;bounds_deref Right|
     constructor;[intro k;apply resting|constructor]]]
  |expose_source;eapply pass_peek;[exact Obj|reflexivity|apply resting]].
Local Ltac switch_equal E f d Left Right Obj :=
  apply pass_order;let digit := fresh "digit" in intro digit;cbv beta;
  bounds_arguments E digit [RLoc (expression_pointer f);RLoc (expression_pointer d)];
  [constructor;[intro k;bounds_deref Left|constructor;[intro k;bounds_deref Right|constructor]]
  |expose_source;eapply pass_peek;[exact Obj|reflexivity|apply resting]].

Lemma switch_call : forall E a p n f d K M lhs x rhs y fields b o holds,
  let N := held_sub f lhs x M in
  let L := held_sub d rhs y N in
  fetch L (at_cell a) = Some (VObj C_Builder fields) -> f < d ->
  fetch L (at_cell (S (S n))) = Some (VPtr (Some b)) ->
  fetch L (NativeCxxValue.member b F_op) = Some (encoded_op o) ->
  fetch L (at_cell n) = Some (VBool holds) -> Linear.is_comparison o = true ->
  exists ret, comparison_return ret /\
  passage E [] (Running (compare_rhs a p n f (successful rhs y))
    (Automatic f :: K) (State N d))
    (Running (comparison_action o holds a f d ret)
      (Automatic d :: Automatic f :: K) (State L (S (S d)))).
Proof.
  intros * Obj Before Ptr Op Flag Comp.
  destruct (primitive_marks b) as (Plain & _).
  assert (Left : lookup f L = Some (Cell 0
    (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression lhs x)))).
  { unfold L,held_sub. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Right : lookup d L = Some (Cell 0
    (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rhs y)))).
  { apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct o;try discriminate Comp.
  all: destruct holds.
  all: eexists;split;[shelve|].
  all: expose_source;apply pass_begin;expose_source;
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
    rewrite Plain;expose_source;
    do 2 (eapply pass_load;[exact Ptr|reflexivity|reflexivity|expose_source]);
    eapply pass_load;[exact Op|reflexivity|reflexivity|expose_source];
    eapply pass_load;[exact Flag|reflexivity|reflexivity|expose_source];
    cbn [comparison_action];
    lazymatch goal with
    | |- passage _ _ _ (Running (order_arguments _ ?l ?r ?m _) _ _) =>
      first [constr_eq l f;switch_order E f d m Left Right Obj
            |constr_eq l d;switch_order E d f m Right Left Obj]
    | _ => switch_equal E f d Left Right Obj
    end.
  Unshelve. all: intros [] v;reflexivity.
Qed.

Lemma ordered_pair : forall i plan sigma own h k K M n a f d lhs x rhs y tag H ds cs margin,
  let c := order_arguments a f d margin k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell tag (around (with_disjunctions H ds) cs)) ->
  lookup f M = Some (Cell 0 (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression lhs x))) ->
  lookup d M = Some (Cell 0 (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rhs y))) ->
  fits_wide margin -> received_terms lhs x -> received_terms rhs y -> client_at i first site ->
  bounds_exit i site first plan sigma own k K a M H.

Proof.
  intros * Get Left Right Wide Lhs Rhs At.
  destruct (expression_donor _ _ _ _ n Left Lhs) as (Read & _ & D & l & Older & Held & Small & _).
  destruct (expression_donor _ _ _ _ n Right Rhs) as (View & Size & Y & r & _ & Terms & Room & _).
  destruct (NativeUnrTablePathBefore.before_invoked i plan sigma own h K M n a
    (expression_pointer f) (expression_pointer d) lhs rhs x y (RVal (VInt (KI 32) margin)) (KI 32) margin
    k D (Auto (expression_pointer f)) l r Y tag (with_disjunctions H ds) cs
    Get Read View eq_refl Wide Size Older Held Small Terms Room At)
    as (ready & es & events & top & clock & Q & result & _ & Path & Same & After & End & _ & Update & _).
  destruct (changed_constraints _ _ _ _ _ _ _ _ Get Update) as ((new & xs & Written) & Unit).
  exists es,top,Q,clock,result. split;[exists events; now split |]. split;[exact After|].
  split;[exact End|]. split;[exact Unit|]. exists new,ds,xs. exact Written.
Qed.

Lemma selected_pair : forall i plan sigma own h k K M n a f d lhs x rhs y tag H ds cs o holds,
  let c := comparison_action o holds a f d k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell tag (around (with_disjunctions H ds) cs)) ->
  lookup f M = Some (Cell 0 (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression lhs x))) ->
  lookup d M = Some (Cell 0 (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rhs y))) ->
  Linear.is_comparison o = true -> a < f -> f < d -> received_terms lhs x -> received_terms rhs y -> client_at i first site ->
  bounds_exit i site first plan sigma own k K a M H.

Proof.
  intros i plan sigma own h k K M n a f d lhs x rhs y tag H ds cs o holds.
  intros * Get Left Right Comp Early Late Lhs Rhs At.
  destruct o;try discriminate Comp.
  all: destruct holds.
  1,4: exact (fact_compare i plan sigma own h k K M n a f d lhs x rhs y tag H ds cs
    Get Left Right Early Late Lhs Rhs At).
  1,2: exact (goal_compare i plan sigma own h k K M n a f d lhs x rhs y tag H ds cs
    Get Left Right Early Late Lhs Rhs At).
  1,3,6,8: eapply (ordered_pair i plan sigma own h k K M n a f d lhs x rhs y tag H ds cs _
    Get Left Right _ Lhs Rhs At).
  all: eapply (ordered_pair i plan sigma own h k K M n a d f rhs y lhs x tag H ds cs _
    Get Right Left _ Rhs Lhs At).
  Unshelve. all: vm_compute;split;discriminate || reflexivity.
Qed.

Lemma compare_declined : forall i sigma own h k K M n holds a p ds limits G r St o w s x y
    plan pre picks entry q L f pos prior slot gen cq gq xc xg rc rg,
  let c := ask_truth a p holds k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.Prim o w s [x;y] in
  let ret := compare_callback a p n pos in let J := compare_frames n (Caller k::K) pos in
  let R := value_locals pos (primitive_heap L n holds p q) in
  let node := (picks,ends ret J (State R f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  owed i -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_term P) -> root p <> a -> NativeKernelTrees.term_fits P ->
  (exists cmd frame0 frames heap clock, S (S n) < clock /\
    passage (actual i) [] (Running (ask_truth a p holds Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap clock))) ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre node ->
  client_at i point node -> (early_value prior \/ exists e, prior = Thrown e) ->
  completed_unit i own site first k K M n a ds limits G r
     (truth_post ds limits G St P holds) slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow At Builder Input Away Size Intro Copy Run Seen Early.
  set (F := compare_frames n [] pos).
  assert (Frames : F ++ Caller k :: K = J) by (destruct pos;reflexivity).
  assert (Scope : scope_on (S n) (snd node)).
  { destruct prior,pos;cbn [node J compare_frames ends snd scope_on NativeUnrBufferStack.automatics];
      first [now left|right;now left]. }
  assert (Stop : exists price t result,
    passage (actual i) price (ends ret F (State R f) prior) (ends Return [] t result) /\
    result <> Normal (accepted VUnit)).
  { destruct prior as [v|e].
    - destruct Early as [(err & -> & Error)|(e & Bad)];[|discriminate Bad].
      exists (rejection_cost f err),(State L (rejection_clock f err)),(rejected_type (actual i) f err).
      split;[exact (reject_comparison _ a p n L holds q [] f err pos Error)|apply rejected_guard].
    - exists [],(State L f),(Thrown e). split;[|discriminate].
      destruct pos;cbn [ends F R compare_frames value_locals primitive_heap prim_heap holds_heap held_sub];
        repeat apply pass_drop;apply resting. }
  destruct Stop as (price & t & result & Exit & Bad).
  eapply (truth_finish i sigma own h k K M n a p ds limits G r St P holds (S n)
    plan pre picks entry ret F R f prior price t result);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|lia|exact Intro|
     rewrite Frames;exact Copy|rewrite Frames;exact Run|rewrite Frames;exact Seen|rewrite Frames;exact Scope|
     exact Exit|intros Accept;contradiction].
Qed.

Lemma comparison_done : forall i sigma own h k K M n holds a p ds limits G r St o w s x y
    plan pre picks entry q R f d lhs z rhs v slot gen cq gq xc xg rc rg U,
  let c := ask_truth a p holds k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.Prim o w s [x;y] in
  let ret := compare_rhs a p n f in let J := Automatic f :: prim_frames n k K in
  let L := held_sub f lhs z (primitive_heap R n holds p q) in
  let node := (picks,Running (ret (successful rhs v)) J (State L d)) in
  let point := at_host i picks own entry (ret (successful rhs v)) J in
  Linear.is_comparison o = true -> owed i -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_term P) -> root p <> a -> NativeKernelTrees.term_fits P ->
  (exists cmd frame0 frames heap clock, S (S n) < clock /\
    passage (actual i) [] (Running (ask_truth a p holds Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap clock))) ->
  root p < n -> fetch R (primitive_pointer p q) = Some (NativeKernelLinear.enc_prim o w s [x;y]) ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre node ->
  client_at i point node -> a < n -> S (S n) < f -> f < d ->
  NativeKernelLinear.builder_at L a ds limits G r U ->
  builder_links a L slot gen cq gq xc xg rc rg ->
  received_terms lhs z -> received_terms rhs v ->
  completed_unit i own site first k K M n a ds limits G r
     (truth_post ds limits G St P holds) slot gen cq gq xc xg rc rg.
Proof.
  intros * Compare Ow At Builder Input Away Size Intro Below Prim Copy Run Seen Earlier Later Last Model Links Left Right.
  destruct (ready_bounds _ _ _ _ _ _ _ Model) as (tag & H & old & cs & Get).
  set (N := held_sub d rhs v L).
  assert (Current : lookup a N = Some (Cell tag (around (with_disjunctions H old) cs))).
  { unfold N,held_sub. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  destruct (bounds_builder _ _ _ _ _ Current) as (fields & Obj).
  set (b := primitive_pointer p q).
  assert (Ptr : fetch N (at_cell (S (S n))) = Some (VPtr (Some b))).
  { unfold N,L,held_sub. do 2 rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Flag : fetch N (at_cell n) = Some (VBool holds)).
  { unfold N,L,held_sub,primitive_heap,prim_heap. do 3 rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Op : fetch N (NativeCxxValue.member b F_op) = Some (encoded_op o)).
  { assert (Read : fetch N b = Some (NativeKernelLinear.enc_prim o w s [x;y])).
    { unfold N,L,held_sub,primitive_heap,prim_heap,holds_heap.
      do 4 rewrite NativeCxxLogic.fetch_there by (change (root b) with (root p);lia). exact Prim. }
    eapply NativeCxxLogic.fetch_member;[exact Read|reflexivity]. }
  destruct (switch_call (actual i) a p n f d (prim_frames n k K) (primitive_heap R n holds p q)
    lhs z rhs v fields b o holds Obj Last Ptr Op Flag Compare) as (call & Exit & Text).
  set (cmd := comparison_action o holds a f d call).
  set (F := [Automatic d;Automatic f;Automatic (S (S n));Automatic n]).
  set (Stack := Automatic d :: J).
  destruct (client_progress i site pre plan picks own entry _ J L d (fun _ => cmd) Stack (State N (S (S d)))
    (Normal (RVal VUnit)) [] Run Seen Text) as (es & out & live & Cost & Paid & Step & End & Here).
  destruct (selected_pair i plan picks own live call Stack N (S (S d)) a f d lhs z rhs v tag H old cs o holds
    Current ltac:(unfold N,held_sub;rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;apply NativeCxxHeapLogic.lookup_cons_eq)
    ltac:(apply NativeCxxHeapLogic.lookup_cons_eq) Compare ltac:(lia) Last Left Right Here)
    as (qs & saved & T & clock & answer & Path & InCall & Back & Unit & new & ns & xs & ->).
  set (cl := Cell new (around (with_disjunctions H ns) xs)).
  set (B := update a cl R).
  assert (Shape : update a cl N = held_sub d rhs v (held_sub f lhs z (primitive_heap B n holds p q))).
  { unfold N,L,held_sub,primitive_heap,prim_heap,holds_heap. do 4 rewrite update_cons_ne by lia. reflexivity. }
  assert (Preserve : builder_links a B slot gen cq gq xc xg rc rg).
  { unfold L,held_sub,primitive_heap,prim_heap,holds_heap in Get,Links.
    do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne in Get by lia.
    apply (compared_links a R tag H old cs new ns xs slot gen cq gq xc xg rc rg Get).
    do 3 (apply links_below in Links;[|lia]). exact Links. }
  eapply (truth_finish i sigma own h k K M n a p ds limits G r St P holds (S n)
    plan ((pre ++ es) ++ qs) picks saved call F (update a cl N) clock answer [] (State B clock) answer);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|lia|exact Intro| | |exact Back| | |intros;exact Preserve].
  - eapply copy_join;[|apply followed_copy;exact Path].
    eapply copy_join;[exact Copy|]. apply followed_copy.
    exists out. exact (conj (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))).
  - apply keep_course;[eapply course_app;[exact (proj1 End)|exact (proj1 InCall)]|].
    destruct answer;intros [Lost|Lost];discriminate Lost.
  - destruct answer;cbn [F snd ends app scope_on NativeUnrBufferStack.automatics];right;right;now left.
  - rewrite Shape. destruct answer.
    + destruct Unit as (ok & value & ->). cbn [ends]. rewrite Exit. do 4 apply pass_leave. apply resting.
    + do 4 apply pass_drop. apply resting.
Qed.


Lemma comparison_next : forall i origin first plan pre sigma own h k K M n holds a p q c o ds limits G r St
    x y w s slot gen cq gq xc xg rc rg extra L f lhs z,
  let N := primitive_heap M n holds p q in let F := prim_frames n k K in
  let ret := compare_lhs a p n in
  let here := at_host i sigma own h (ret (successful lhs z)) F in
  let node := (sigma,Running (ret (successful lhs z)) F (State L f)) in
  owed i -> fit (environment i) -> copy_walk (actual i) first pre here ->
  through_call i origin (table_reply i plan) pre node -> client_at i here node ->
  value_state (NativeKernelLinearMembers.value_good ds limits G St x w s)
    N (S c) a ds limits G r St slot gen cq gq xc xg rc rg L f (Normal (successful lhs z)) ->
  cache_room extra St -> (Z.of_nat (extra + 1) <= 3 * 2 ^ 63)%Z ->
  primitive_data a p q M n holds o w s [x;y] -> root p <> a -> root p < n -> a < n -> S (S n) < c ->
  NativeKernelTrees.term_fits y -> fits_width w ->
  received_terms lhs z /\ exists U,
  complete_value i own origin first (compare_rhs a p n f) (Automatic f :: F)
    (held_sub f lhs z L) (S (S f)) a ds limits G r U y w s slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit Copy Path At Post Room Bound Data Off Back Earlier Later Size Width.
  destruct (received_expression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post)
    as (Terms & U & Model & Acc & Growth & Links).
  split;[exact Terms|]. exists U.
  pose proof Post as (Time & (cl & Changed) & _).
  set (b := primitive_pointer p q). set (R := held_sub f lhs z L).
  destruct Data as (Here & Live & Read & _).
  assert (AtB : lookup (root b) R = Some q).
  { unfold R,held_sub. rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (root b) with (root p);lia).
    rewrite Changed. rewrite NativeCxxHeapLogic.lookup_update_other by exact Off. exact Here. }
  assert (Prim : fetch R b = Some (NativeKernelLinear.enc_prim o w s [x;y])).
  { unfold fetch. rewrite AtB. unfold fetch in Read. rewrite Here in Read. exact Read. }
  assert (Args : fetch R (NativeCxxValue.member b F_arguments) =
      Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y])).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  assert (Ptr : fetch R (at_cell (S (S n))) = Some (VPtr (Some b))).
  { unfold R,held_sub. rewrite NativeCxxLogic.fetch_there by (cbn;lia). rewrite Changed.
    unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by (cbn;lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  eapply (linked_operand i origin first plan pre sigma own h (ret (successful lhs z)) F L f
    _ (Automatic f :: F) R (S (S f)) a (value_argument b q 1) (NativeCxxValue.member b F_type)
    ds limits G r U y w s slot gen cq gq xc xg rc rg (extra + 1));
    [exact Ow|exact Fit|exact Copy|exact Path|exact At| | | |exact Acc| |exact Bound| |exact Off|exact Size|
     |exact Off|exact Width].
  - apply (compare_second _ a p q L n F b f lhs z fields x y);[|exact Ptr|exact AtB|exact Live|exact Args].
    unfold held_sub. rewrite NativeCxxLogic.fetch_there by (cbn;lia). exact Obj.
  - apply builder_above;[exact Model|lia].
  - apply links_above;[exact Links|lia].
  - exact (cache_after _ _ _ _ Room Growth).
  - eapply NativeCxxLogic.fetch_extend;[exact AtB|exact Args|reflexivity].
  - eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity].
Qed.

Theorem comparison_truth : forall i own a ds limits G r slot gen cq gq xc xg rc rg o w s x y,
  Linear.is_comparison o = true ->
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg (Syntax.Prim o w s [x;y]).
Proof.
  intros * Compare sigma h k K M n St p holds extra cmd site first
    Ow Fit At Builder Links Acc Room Bound Input Away Size.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Early. change (a < n) in Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low) as Back.
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (b := primitive_pointer p cl). set (N := primitive_heap M n holds p cl).
  set (F := prim_frames n k K). set (c := S (S (S (S (S n))))).
  pose proof Size as (Width & Count & X & Y & _).
  pose proof (primitive_fields a p cl M n holds o w s [x;y] fields Back Found Live Input Early Obj) as Data.
  pose proof (select_truth (actual i) a p cl M n holds o w s [x;y] k K Back Found Live Input
    Data Count (andb_false_r _)) as Dispatch.
  unfold selected_command,selected_clock,compares in Dispatch. rewrite Compare in Dispatch.
  pose proof (compare_first (actual i) a p cl M n holds o w s x y F c Data) as NextCall.
  assert (Intro : exists cmd frame0 frames heap clock, S (S n) < clock /\
    passage (actual i) [] (Running (ask_truth a p holds Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap clock))).
  { exists (prim_body a p n),(Automatic (S (S n))),[Automatic n;Caller Return],N,(S (S (S n))).
    split;[lia|]. exact (prim_enter (actual i) a p Return [] M n _ holds cl 3
      (NativeKernelLinear.enc_prim o w s [x;y]) Back Found Live Input eq_refl eq_refl). }
  pose proof Data as (Slot & _ & Prim & _).
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) =
      Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y])).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  assert (LeftCall : complete_value i own site first (compare_lhs a p n) F N (S c)
      a ds limits G r St x w s slot gen cq gq xc xg rc rg).
  { eapply (linked_operand i site first (actual_plan i) [] sigma own h cmd K M n _ F N (S c)
      a (value_argument b cl 0) (NativeCxxValue.member b F_type) ds limits G r St x w s
      slot gen cq gq xc xg rc rg extra);
      [exact Ow|exact Fit| | |exact At| | | |exact Acc|exact Room|lia| |exact Away|exact X| |exact Away|exact Width].
    - apply followed_copy. exists []. split;[apply physical_client;constructor|reflexivity].
    - apply keep_course;[constructor|intros [Lost|Lost];discriminate Lost].
    - exact (passage_join _ _ _ _ _ _ Dispatch NextCall).
    - unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder.
    - unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply links_above;[|lia]). exact Links.
    - eapply NativeCxxLogic.fetch_extend;[exact Slot|exact Args|reflexivity].
    - eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  destruct LeftCall as
    (plan & pre & picks & entry & L & f & prior & Copy & Run & Seen & _ & Post).
  pose proof Post as (Time & (cellA & Changed) & _).
  set (B := update a cellA M).
  assert (Shape : L = primitive_heap B n holds p cl).
  { rewrite Changed. unfold N,primitive_heap,prim_heap,holds_heap. do 2 rewrite update_cons_ne by lia. reflexivity. }
  rewrite Shape in Run, Seen, Post.
  destruct (operand_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post) as [Bad|(lhs & z & ->)].
  - exact (compare_declined i sigma own h k K M n holds a p ds limits G r St o w s x y
      plan pre picks entry cl B f LeftValue prior slot gen cq gq xc xg rc rg
      Ow At Builder Input Away Size Intro Copy Run Seen Bad).
  - unfold c in Time.
    destruct (comparison_next i site first plan pre picks own entry k K M n holds a p cl c o ds limits G r St
      x y w s slot gen cq gq xc xg rc rg extra _ f lhs z Ow Fit Copy Run Seen Post Room ltac:(lia)
      Data Away Back Early ltac:(unfold c;lia) Y Width)
      as (Left & U & base & head & tau & held & T & d & answer & Walk & Path & LiveR & _ & Next).
    pose proof Next as (Later' & (cell & Result) & _).
    set (R := update a cell B).
    assert (Stack : T = held_sub f lhs z (primitive_heap R n holds p cl)).
    { rewrite Result. unfold held_sub,N,primitive_heap,prim_heap,holds_heap. do 3 rewrite update_cons_ne by lia. reflexivity. }
    rewrite Stack in Path,LiveR,Next.
    destruct (operand_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next) as [Bad|(rhs & v & ->)].
    + exact (compare_declined i sigma own h k K M n holds a p ds limits G r St o w s x y
       base head tau held cl R d (RightValue f lhs z) answer slot gen cq gq xc xg rc rg
       Ow At Builder Input Away Size Intro Walk Path LiveR Bad).
    + destruct (received_expression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next)
        as (Right & V & Model & _ & _ & Kept).
      assert (Base : fetch R b = Some (NativeKernelLinear.enc_prim o w s [x;y])).
      { unfold R,B,fetch. do 2 rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
        unfold N,primitive_heap,prim_heap,holds_heap in Prim.
        do 2 rewrite NativeCxxLogic.fetch_there in Prim by (cbn;lia). exact Prim. }
      exact (comparison_done i sigma own h k K M n holds a p ds limits G r St o w s x y
        base head tau held cl R f d lhs z rhs v slot gen cq gq xc xg rc rg V
        Compare Ow At Builder Input Away Size Intro Back Base Walk Path LiveR Early ltac:(lia) ltac:(lia) Model Kept Left Right).
Qed.
