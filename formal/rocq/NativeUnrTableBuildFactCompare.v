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
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildBoundsReturn
  NativeUnrTableBuildSameSign NativeUnrTableBuildLiteral NativeUnrTableBuildEither
  NativeUnrTablePathEqualityText NativeUnrTablePathEqualityCall NativeUnrTablePathEquality
  NativeUnrTableBuildEntry NativeUnrTablePathConvertText NativeUnrTableRegistrationBound
  NativeUnrTableBuildCacheRestore NativeUnrTableBuildRemainderInsert NativeUnrTableBuildOperands
  NativeUnrTableBuildInvocation NativeUnrTableSubtractResult NativeUnrTableSubtractCopy
  NativeUnrTableBuildConstrain NativeUnrTableTree.

Definition compare_operands (refute : bool) a p q :=
  Invoke (if refute then 458 else 457) [RLoc (at_cell a);RLoc p;RLoc q].
Definition expression_pointer f := extend 0 (at_cell f) PSome.
Definition comparison_return (ret : rv -> command) :=
  forall ok v, let result := RVal (VExp RUnit (RClass C_CoreError) ok v) in
  ret result = Leave (Leave (Leave (Leave (Return result)))).

Lemma call_compare : forall E refute a p n f d K M lhs x rhs y fields,
  let N := held_sub f lhs x M in
  let L := held_sub d rhs y N in
  fetch L (at_cell a) = Some (VObj C_Builder fields) -> f < d ->
  exists ret, comparison_return ret /\
  passage E [] (Running (proposition_rhs refute a p n f (successful rhs y))
    (Automatic f :: K) (State N d))
    (Running (compare_operands refute a (expression_pointer f) (expression_pointer d) ret)
      (Automatic d :: Automatic f :: K) (State L (S (S d)))).
Proof.
  intros * Obj Before.
  assert (Left : lookup f L = Some (Cell 0
    (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression lhs x)))).
  { unfold L,held_sub. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Right : lookup d L = Some (Cell 0
    (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rhs y)))).
  { apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct refute; eexists; split.
  2,4: expose_source;apply pass_begin;expose_source;
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
    apply pass_order;intro digit;cbv beta;
    bounds_arguments E digit [RLoc (expression_pointer f);RLoc (expression_pointer d)];
    [constructor;[intro k;bounds_deref Left|constructor;[intro k;bounds_deref Right|constructor]]
    |expose_source;eapply pass_peek;[exact Obj|reflexivity|apply resting]].
  all: intros [] v;reflexivity.
Qed.

From CppL Require Import NativeUnrTableStored NativeUnrTableMachine NativeUnrTableBuildWrapTools.

Lemma expression_donor : forall M f rs z c,
  lookup f M = Some (Cell 0 (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rs z))) ->
  received_terms rs z ->
  fetch M (expression_pointer f) = Some (enc_expression rs z) /\ fits_wide z /\
  exists D tree, spot_fetch D (Auto (expression_pointer f)) = Some (expression_at tree z) /\
    holds_terms (memory (blocks D)) tree rs /\ NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) /\
    next (client D) = c.
Proof.
  intros * Get Rows. split.
  { unfold fetch. change (root _) with f. rewrite Get. reflexivity. }
  destruct (received_rows _ _ Rows) as (Wide & A & tree & Held & Small).
  set (bits := VExp (RClass C_Expression) (RClass C_CoreError) true (expression_at tree z)).
  set (D := HStore (State [] c) (State (update f (Cell 0 bits) M) c) (blocks A) (operation A) (asked A)).
  split;[exact Wide|]. exists D,tree. split;[|exact (conj Held (conj Small eq_refl))].
  change (fetch (update f (Cell 0 bits) M) (expression_pointer f) = Some (expression_at tree z)).
  unfold fetch. change (root _) with f.
  rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). reflexivity.
Qed.

Definition comparison_invoked refute :=
  forall i plan sigma own h k K M n a f d lhs x rhs y tag H ds cs,
  let c := compare_operands refute a (expression_pointer f) (expression_pointer d) k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell tag (around (with_disjunctions H ds) cs)) ->
  lookup f M = Some (Cell 0 (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression lhs x))) ->
  lookup d M = Some (Cell 0 (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rhs y))) ->
  a < f -> f < d -> received_terms lhs x -> received_terms rhs y -> client_at i first site ->
  bounds_exit i site first plan sigma own k K a M H.

Theorem fact_compare : comparison_invoked false.
Proof.
  intros i plan sigma own h k K M n a f d lhs x rhs y tag H ds cs c site first
    Get Left Right Early Later Lhs Rhs At.
  destruct (expression_donor _ _ _ _ n Left Lhs) as (Read & Wide & D & l & Older & Held & Small & _).
  destruct (expression_donor _ _ _ _ n Right Rhs) as (View & Size & Y & r & Newer & Terms & Room & _).
  destruct (equality_invoked i plan sigma own h K M n a (expression_pointer f) (expression_pointer d)
    lhs rhs x y k D (Auto (expression_pointer f)) l Y (Auto (expression_pointer d)) r tag
    (with_disjunctions H ds) cs Get Read View ltac:(change (f <> a);lia) ltac:(change (d <> a);lia)
    Wide Size Older Held Small Newer Terms Room At)
    as (Q & clock & result & Effect & qs & events & top & Path & Same & After & End & Charge).
  destruct (NativeUnrTablePathEqualityCall.equality_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Effect)
    as ([new [xs Written]] & Unit).
  exists qs,top,Q,clock,result. split;[exists events;now split|]. split;[exact After|].
  split;[exact End|]. split;[exact Unit|]. exists new,ds,xs. exact Written.
Qed.

From CppL Require Import NativeUnrTableBuildFactReturn NativeUnrTablePathReturn
  NativeUnrTableBuildQuotient.
From CppL Require NativeUnrBufferStack.

Lemma compared_links : forall a M g H ds cs tag ns xs slot gen cq gq xc xg rc rg,
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  builder_links a (update a (Cell tag (around (with_disjunctions H ns) xs)) M)
    slot gen cq gq xc xg rc rg.
Proof.
  intros * Get (D & m & vt & B & tree & X & mx & xt & C & mc & ct & Vars & Div & Small & Read & Cache & Range).
  set (cl := Cell tag (around (with_disjunctions H ns) xs)).
  pose proof (NativeCxxHeapLogic.lookup_update_same a cl M _ Get) as New.
  assert (Kept : retained a M (update a cl M)).
  { apply retain_fields;unfold fetch;change (root _) with a;rewrite Get,New;reflexivity. }
  destruct Kept as (CX & CR & CV & _ & CD).
  exists D,m,vt,B,tree,X,mx,xt,C,mc,ct.
  split;[exact (CV _ _ _ _ _ Vars)|]. split;[exact Div|]. split;[exact Small|].
  split;[exact (eq_trans CD Read)|].
  exact (conj (CX _ _ _ _ _ Cache) (CR _ _ _ _ _ Range)).
Qed.

Lemma finish_comparison : forall i sigma own h k K M n refute a p ds limits G r St w s x y
    plan pre picks entry q R f d lhs z rhs v slot gen cq gq xc xg rc rg U,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt w s) x y in
  let ret := proposition_rhs refute a p n f in let J := Automatic f :: NativeUnrTableBuildFactOperands.equality_frame n (Caller k::K) in
  let L := held_sub f lhs z (eq_store R n q w s) in
  let node := (picks,Running (ret (successful rhs v)) J (State L d)) in
  let point := at_host i picks own entry (ret (successful rhs v)) J in
  comparison_invoked refute -> owed i -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre node ->
  client_at i point node -> a < n -> S n < f -> f < d ->
  NativeKernelLinear.builder_at L a ds limits G r U ->
  builder_links a L slot gen cq gq xc xg rc rg ->
  received_terms lhs z -> received_terms rhs v ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg.
Proof.
  intros * Compare Ow At Builder Input Away Size Copy Run Seen Earlier Later Last Model Links Left Right.
  destruct (ready_bounds _ _ _ _ _ _ _ Model) as (tag & H & old & cs & Get).
  set (N := held_sub d rhs v L).
  assert (Current : lookup a N = Some (Cell tag (around (with_disjunctions H old) cs))).
  { unfold N,held_sub. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  destruct (bounds_builder _ _ _ _ _ Current) as (fields & Obj).
  destruct (call_compare (actual i) refute a p n f d (NativeUnrTableBuildFactOperands.equality_frame n (Caller k::K)) (eq_store R n q w s)
    lhs z rhs v fields Obj Last) as (call & Exit & Text).
  set (cmd := compare_operands refute a (expression_pointer f) (expression_pointer d) call).
  set (F := [Automatic d;Automatic f;Automatic (S n);Automatic n]).
  set (Stack := Automatic d :: J).
  destruct (client_progress i site pre plan picks own entry _ J L d (fun _ => cmd) Stack (State N (S (S d)))
    (Normal (RVal VUnit)) [] Run Seen Text) as (es & out & live & Cost & Paid & Step & End & Here).
  destruct (Compare i plan picks own live call Stack N (S (S d)) a f d lhs z rhs v tag H old cs
    Current ltac:(unfold N,held_sub;rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;apply NativeCxxHeapLogic.lookup_cons_eq)
    ltac:(apply NativeCxxHeapLogic.lookup_cons_eq) ltac:(lia) Last Left Right Here)
    as (qs & saved & T & clock & answer & Path & InCall & Back & Unit & new & ns & xs & ->).
  set (cl := Cell new (around (with_disjunctions H ns) xs)).
  set (B := update a cl R).
  assert (Shape : update a cl N = held_sub d rhs v (held_sub f lhs z (eq_store B n q w s))).
  { unfold N,L,held_sub,eq_store,eq_memory. do 4 rewrite update_cons_ne by lia. reflexivity. }
  assert (Preserve : builder_links a B slot gen cq gq xc xg rc rg).
  { unfold L,held_sub,eq_store,eq_memory in Get,Links.
    do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne in Get by lia.
    apply (compared_links a R tag H old cs new ns xs slot gen cq gq xc xg rc rg Get).
    destruct Links as (D & m & vt & D2 & tree & X & mx & xt & C & mc & ct & All).
    exists D,m,vt,D2,tree,X,mx,xt,C,mc,ct.
    unfold variable_link,cache_link,range_link in All.
    repeat (setoid_rewrite NativeCxxLogic.fetch_there in All; [|..]; try solve [cbn;lia]).
    exact All. }
  eapply (proposition_finish i sigma own h k K M n refute a p ds limits G r St w s x y
    plan ((pre ++ es) ++ qs) picks saved call F (update a cl N) clock answer [] (State B clock) answer);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size| | |exact Back| | |intros;exact Preserve].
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

Lemma operand_cases : forall post M n a ds limits G r prior slot gen cq gq xc xg rc rg N f result,
  value_state post M n a ds limits G r prior slot gen cq gq xc xg rc rg N f result ->
  (early_value result \/ exists e, result = Thrown e) \/ exists rs z, result = Normal (successful rs z).
Proof.
  intros * (_ & _ & _ & [Early|[Error|(rs & z & full & dc & fresh & U & D & m & vt & B & tree &
    X & mx & xt & C & mc & ct & Eq & _)]]);[left;now left|left;now right|right;now exists rs,z].
Qed.

Theorem compared_operands : forall i sigma own h k K M n refute a p ds limits G r St w s x y
    slot gen cq gq xc xg rc rg q c extra,
  let cmd := proposition_call refute a p k in let site := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in let P := Syntax.PEq (Syntax.TInt w s) x y in
  comparison_invoked refute -> owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  cache_room extra St -> (Z.of_nat (extra + 1) <= 3 * 2 ^ 63)%Z ->
  fetch M q = Some (eq_value w s x y) -> root q <> a -> root q < n -> a < n -> S n < c ->
  lhs_execution i own site first k K M n refute a p q c ds limits G r St x w s slot gen cq gq xc xg rc rg ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg.
Proof.
  intros * Compare Ow Fit At Builder Input Away Size Room Bound EqObj Off Back Earlier Later
    (plan & pre & picks & entry & L & f & prior & Copy & Run & Seen & _ & Post).
  pose proof Post as (Time & (cl & Changed) & _).
  set (B := update a cl M).
  assert (Shape : L = eq_store B n q w s).
  { rewrite Changed. unfold eq_store,eq_memory. do 2 rewrite update_cons_ne by lia. reflexivity. }
  rewrite Shape in Run, Seen, Post.
  destruct (operand_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post) as [Bad|(lhs & z & ->)].
  - exact (operand_declined i sigma own h k K M n refute a p ds limits G r St w s x y
      plan pre picks entry q B f LeftValue prior slot gen cq gq xc xg rc rg
      Ow At Builder Input Away Size Copy Run Seen Bad).
  - pose proof Size as (Width & _ & Fits).
    destruct (equality_rhs i site first plan pre picks own entry k K M n refute a p q c ds limits G r St
      x y w s slot gen cq gq xc xg rc rg extra _ f lhs z Ow Fit Copy Run Seen Post Room Bound
      EqObj Off Back Earlier Later Fits Width)
      as (Left & U & base & head & tau & held & T & d & answer & Walk & Path & Live & _ & Next).
    pose proof Next as (Later' & (cell & Result) & _).
    set (R := update a cell B).
    assert (Stack : T = held_sub f lhs z (eq_store R n q w s)).
    { rewrite Result. unfold held_sub,eq_store,eq_memory. do 3 rewrite update_cons_ne by lia. reflexivity. }
    rewrite Stack in Path,Live,Next.
    destruct (operand_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next) as [Bad|(rhs & v & ->)].
    + exact (operand_declined i sigma own h k K M n refute a p ds limits G r St w s x y
       base head tau held q R d (RightValue f lhs z) answer slot gen cq gq xc xg rc rg
       Ow At Builder Input Away Size Walk Path Live Bad).
    + destruct (received_expression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next)
        as (Right & V & Model & _ & _ & Links).
      exact (finish_comparison i sigma own h k K M n refute a p ds limits G r St w s x y
        base head tau held q R f d lhs z rhs v slot gen cq gq xc xg rc rg V
        Compare Ow At Builder Input Away Size Walk Path Live Earlier ltac:(lia) ltac:(lia) Model Links Left Right).
Qed.

(* This is the branch taken before either normalizer is called. The Boolean
   fallthrough rejoins at compared_operands with a later allocation clock. *)
Definition direct_equation refute :=
  forall i sigma own h k K M n a p ds limits G r St x y w s slot gen cq gq xc xg rc rg Fs,
  let cmd := proposition_call refute a p k in let site := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in let P := Syntax.PEq (Syntax.TInt w s) x y in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun d => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) d Linear.empty Fs) St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  (Nat.eqb w 1 && negb s) = false ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg.

Lemma compare_direct : forall refute, comparison_invoked refute -> direct_equation refute.
Proof.
  intros refute Compare i sigma own h k K M n a p ds limits G r St x y w s slot gen cq gq xc xg rc rg Fs
    cmd site first P Ow Fit At Builder Links Size Prefix Input Away Fits Bit.
  destruct (equality_from_facts i sigma own h k K M n refute a p ds limits G r St
    x y w s slot gen cq gq xc xg rc rg Fs Ow Fit At Builder Links Size Prefix Input Away Fits Bit)
    as (cl & Get & EqObj & Left).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  destruct (prefix_count _ _ _ _ _ _ Prefix) as (_ & Room).
  eapply (compared_operands i sigma own h k K M n refute a p ds limits G r St w s x y
    slot gen cq gq xc xg rc rg (equality_part p cl) (S (S n)) (3 * List.length Fs));
    [exact Compare|exact Ow|exact Fit|exact At|exact Builder|exact Input|exact Away|exact Fits|exact Room|
     |exact EqObj|exact Away|exact (NativeCxxLogic.fetch_root _ _ _ _ Input Low)|
     exact (NativeCxxLogic.fetch_root _ _ _ _ Obj Low)|lia|exact Left].
  unfold fits_size in Size. rewrite Nat2Z.inj_add,Nat2Z.inj_mul. lia.
Qed.

Theorem fact_direct : direct_equation false.
Proof. exact (compare_direct false fact_compare). Qed.
