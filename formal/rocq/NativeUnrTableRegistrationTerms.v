(* Physical coefficient insertions in Builder::variable and
   Builder::scaled, including the nested call of Builder::bound. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTableDispatch NativeUnrTablePickedPolicy NativeUnrTablePickedWalk
  NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient
  NativeUnrTableSource NativeUnrSpecialSource NativeUnrTableCode NativeUnrSpecialCode.
From CppL Require NativeUnrSource NativeUnrRunWithin NativeUnrRun NativeUnrMarks NativeUnrTableSites
  NativeUnrTableMembers NativeCxxOperands
  Syntax NativeCxxLogic NativeCxxHeapLogic NativeCxxInteger NativeKernelLinear NativeKernelLinearConstraints
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrCalls NativeUnrTableStack.
From CppL Require Import NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).

Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Local Abbreviation actual_table := NativeUnrTableSites.natural_table.
Local Abbreviation terms_args p variable product := ([RLoc p; RLoc variable; RLoc product]).
Local Abbreviation physical_args slot variable product :=
  ([HLoc (Slot (at_cell slot)); HLoc (Auto variable); HLoc (Auto product)]).
Local Abbreviation call_state C M n B :=
  (HStore (State C n) (State M n) B 0 0).
Local Abbreviation term_arguments slot variable arg :=
  ([HLoc (Slot (at_cell slot)); HLoc (Auto variable); arg]).

Lemma enter_emplace : forall E h slot variable arg k K Q,
  twp E kernel_table (code_137 false T_terms (kernel_ops false T_terms)
    (Slot (at_cell slot)) (HLoc (Auto variable)) arg) h Q ->
  exists events ns h' a,
    truns E kernel_special
      (TRunning (TCall false T_terms 137 (term_arguments slot variable arg) k) K h)
      events ns (lands k K h' a) /\ Forall defined events /\ Q ns h' a.
Proof.
  intros * Body.
  pose proof (table_called E false T_terms 137 (term_arguments slot variable arg)
    _ h Q k K (fun ms y => exists h' a, y = lands k K h' a /\ Q ms h' a)
    eq_refl (enters_137 _ _ _ _ _) Body) as Real.
  specialize (Real ltac:(intros ns h' a Good; apply reach_here; rewrite app_nil_r;
    exists h',a; split; [reflexivity|exact Good])).
  destruct Real as (es & ms & y & Steps & Defined & h' & a & -> & Paid).
  exists es,ms,h',a. exact (conj Steps (conj Defined Paid)).
Qed.

(* A product and the variable whose coefficient it multiplies are
   both lvalues. Run the actual emplace body on the physical stack
   and then dispatch the same call on the marked library stack. *)
Theorem terms_emplace : forall i base sigma C M n B slot gq t keys g p variable product ix z k K resume stack,
  let pi := table_reply i base in
  let h := call_state C M n B in
  let s := State M n in
  let call := Invoke 137 (terms_args p variable product) k in
  let start := (sigma,Running call K s) in
  let enter := TRunning (TCall false T_terms 137 (physical_args slot variable product) resume) stack h in
  NativeCxxLogic.below n M -> actual_table T_terms h slot gq t keys ->
  map_at T_terms (rows t) g s p -> own_object p ->
  fetch M variable = Some (V_index ix) -> fits_index ix ->
  fetch M product = Some (V_wide z) -> fits_wide z ->
  exists events ns h' a es tau s' r t' keys' g',
    truns (actual i) kernel_special enter events ns (lands resume stack h' a) /\
    Forall defined events /\
    through_call i start pi es (tau, ends k K s' r) /\
    requests es = wanted ns /\ next s' = next (client h') /\
    actual_table T_terms h' slot gq t' keys' /\
    map_at T_terms (rows t') g' s' p /\
    left_with T_terms (rows t) (rows t') p s (next s') s' /\
    ends_alike t' (stamped g' p) a r.
Proof.
  intros * Low Table Map Own Var Fit Product Wide.
  set (E := replying (environment i) pi).
  assert (Key : NativeUnrTableSites.index_at h (Auto variable) ix).
  { split; [exact (NativeCxxLogic.fetch_root _ _ _ _ Var Low)|].
    split; [reflexivity|]. exact (conj Fit Var). }
  assert (Coerce : coerce kernel_layout conversion_depth (i_value T_terms) (V_wide z) = Some (V_wide z)).
  { exact (coerce_int (KI 128) z (proj2 (NativeKernelLinear.wide_in_kind z) Wide)). }
  pose proof (emplace_object_agrees (actual i) E run_entry run_open T_terms h slot gq t keys
    (Auto variable) ix (Auto product) (V_wide z) g s p variable product
    (fun _ _ _ => eq_refl) Table Key (NativeUnrTableSites.simple_wide z Wide)
    (NativeCxxLogic.fetch_root _ _ _ _ Product Low) eq_refl Product Coerce
    Map Own eq_refl Var Product) as Body.
  destruct (enter_emplace _ _ _ _ _ resume stack _ Body)
    as (events & ns & h' & a & Steps & Defined & s' & r & Member & Clock & t' & keys' & g' &
      Physical & Logical & Diff & Match).
  assert (Go : arrives E run_entry run_open (Invoke 137 (terms_args p variable product)) s (wanted ns) s' r).
  { pose proof (insert_entry "emplace" 137 (RLoc variable) (RLoc product)
      (or_introl (conj eq_refl eq_refl))) as Entry.
    eapply invoke_table; [exact (Marks.table_entry_found _ _ _ _ Entry)|].
    unfold NativeUnrSource.table_program. rewrite Entry, Pos.eqb_refl.
    change (arrives E run_entry run_open (NativeUnrSource.map_method kernel_layout (functors kernel_tables)
      "emplace" (RLoc p) [RLoc variable; RLoc product]) s (wanted ns) s' r).
    unfold NativeUnrSource.map_method. cbn [located]. unfold NativeUnrSource.by_order.
    eapply arrives_next; [exact (as_map_arrives _ _ _ _ _ _ _ _ Map)|].
    exact Member. }
  destruct (leads_course i pi _ _ _ (Go k K) sigma) as (es & tau & Path & Asked).
  exists events,ns,h',a,es,tau,s',r,t',keys',g'.
  split; [exact Steps|]. split; [exact Defined|]. split.
  - apply keep_course; [exact Path|destruct r; intros [Bad|Bad]; discriminate].
  - exact (conj Asked (conj Clock (conj Physical (conj Logical (conj Diff Match))))).
Qed.

Definition table_end h (a : ending hrv) :=
  TStopped (match a with Normal v => Returned h v | Thrown e => Raised h e end).

Lemma table_exit : forall E enter x es ns h a,
  truns E enter x es ns (lands TReturn [] h a) ->
  exists events, truns E enter x events ns (table_end h a).
Proof.
  intros * Run. destruct a as [v|e].
  - exists (es ++ [Action Control]). rewrite <- app_nil_r with (l := ns).
    eapply truns_trans; [exact Run|]. refine (TNext _ _ _ _ _ [] _ _ _ _); [reflexivity|constructor].
  - exists (es ++ [Action Unwind]). rewrite <- app_nil_r with (l := ns).
    eapply truns_trans; [exact Run|]. refine (TNext _ _ _ _ _ [] _ _ _ _); [reflexivity|constructor].
Qed.

Local Abbreviation term_need := ([Row (RInt (KU 32)) (RInt (KI 128))]).

(* The singleton uses a prvalue coefficient. The nested insertion
   uses an lvalue. In both cases the destination is empty. *)
Lemma fresh_coefficient : forall E C M n B slot ix z ns h' a,
  let h := call_state C M n B in
  NativeUnrTableSites.put_natural E T_terms ix (V_wide z)
    (fun addr => HVal (NativeUnrTableMembers.emplaced (Some (at_cell addr)) 0)) made_answer h slot 0 Leaf [] ns h' a ->
  let denial := serve E n 0 term_need in
  ns = [Acquired n term_need denial] /\ client h' = State C (S n) /\ memory (autos h') = M /\
  match denial with
  | Some err => a = Thrown err /\ blocks h' = B
  | None =>
      a = Normal (made_answer (next B)) /\ next (blocks h') = S (next B) /\
      exists t', actual_table T_terms h' slot 0 t' [ix] /\
        rows t' = [(V_index ix,V_wide z)] /\ cells t' = [next B]
  end.
Proof.
  intros * Paid denial.
  destruct Paid as (Keep & _ & _ & _ & pos & [(u & _ & Miss & _)|([Le _] & Cost & Clock & Result)]).
  - destruct pos; discriminate Miss.
  - assert (pos = 0) by (cbn [List.length] in Le; lia). subst pos.
    split; [exact Cost|]. split; [exact Clock|]. split; [exact Keep|].
    change (serve E (next (client h)) 0 [Row (i_key T_terms) (i_value T_terms)]) with denial in Result.
    destruct denial; [exact Result|]. destruct Result as (Answer & More & _ & _ & Rows).
    exact (conj Answer (conj More Rows)).
Qed.

(* Specialize the insertion contract to the initially empty result.
   The comparison-free path makes exactly one row request. *)
Lemma terms_receipt : forall E C M n B slot variable product ix events ns h' a,
  let h := call_state C M n B in
  let enter := TRunning (TCall false T_terms 137 (physical_args slot variable product) TReturn) [] h in
  NativeCxxLogic.below n M -> actual_table T_terms h slot 0 Leaf [] ->
  fetch M variable = Some (V_index ix) -> fits_index ix ->
  fetch M product = Some (V_wide (-1)) ->
  truns E kernel_special enter events ns (table_end h' a) ->
  let denial := serve E n 0 term_need in
  ns = [Acquired n term_need denial] /\ client h' = State C (S n) /\ memory (autos h') = M /\
  match denial with
  | Some err => a = Thrown err /\ blocks h' = B
  | None =>
      a = Normal (made_answer (next B)) /\ next (blocks h') = S (next B) /\
      exists t', actual_table T_terms h' slot 0 t' [ix] /\
        rows t' = [(V_index ix,V_wide (-1))] /\ cells t' = [next B]
  end.
Proof.
  intros * Low Table Var Fit Product Run denial.
  assert (Key : NativeUnrTableSites.index_at h (Auto variable) ix).
  { split; [exact (NativeCxxLogic.fetch_root _ _ _ _ Var Low)|].
    split; [reflexivity|]. exact (conj Fit Var). }
  pose proof (NativeUnrTableSites.emplace_object E T_terms h slot 0 Leaf []
      (Auto variable) ix (Auto product) (V_wide (-1)) Table Key
      (NativeUnrTableSites.simple_wide (-1) ltac:(unfold fits_wide; lia))
      (NativeCxxLogic.fetch_root _ _ _ _ Product Low) eq_refl Product) as Recorded.
  destruct (enter_emplace _ _ _ _ _ TReturn [] _ Recorded)
    as (es & ms & h0 & r & Steps & _ & Paid).
  destruct (table_exit _ _ _ _ _ _ _ Steps) as (fs & Exit).
  destruct (truns_split _ _ _ _ _ _ Run eq_refl _ _ _ Exit)
    as (rest & more & _ & Notes & Last).
  assert (Same : h0 = h' /\ r = a /\ ns = ms).
  { inversion Last as [Eq|? ? ? ? ? ? Next _]; [|discriminate].
    subst more. rewrite app_nil_r in Notes. destruct r,a; repeat split; congruence. }
  destruct Same as [-> [-> ->]].
  exact (fresh_coefficient _ _ _ _ _ _ _ _ _ _ _ Paid).
Qed.

(* Run the value overload on a fresh table. It must instantiate the
   temporary before constructing the node, including on a denial. *)
Lemma literal_coefficient : forall E C M n variable ix z,
  let B := blocks (placed (table_object Leaf) (header_storage n)) in
  let h := call_state C M n B in
  let args := term_arguments 0 variable (HVal (V_wide z)) in
  let enter := TRunning (TCall false T_terms 137 args TReturn) [] h in
  NativeCxxLogic.below n M -> fetch M variable = Some (V_index ix) -> fits_index ix -> fits_wide z ->
  let denial := serve E n 0 term_need in
  exists events h' a, truns E kernel_special enter events [Acquired n term_need denial] (table_end h' a) /\
    client h' = State C (S n) /\ memory (autos h') = M /\
    match denial with
    | Some err => a = Thrown err /\ blocks h' = B
    | None =>
        a = Normal (made_answer (next B)) /\ next (blocks h') = S (next B) /\
        exists t', actual_table T_terms h' 0 0 t' [ix] /\
          rows t' = [(V_index ix,V_wide z)] /\ cells t' = [next B]
    end.
Proof.
  intros * Low Var Fit Wide denial.
  assert (Natural : actual_table T_terms h 0 0 Leaf []).
  { destruct (divisions_header (header_storage n) (NativeCxxLogic.below_nil 0)) as [Table Bound].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Table|].
    split; [|exact Bound]. split; [reflexivity|]. split; constructor. }
  assert (Key : NativeUnrTableSites.index_at h (Auto variable) ix).
  { split; [exact (NativeCxxLogic.fetch_root _ _ _ _ Var Low)|].
    split; [reflexivity|]. exact (conj Fit Var). }
  pose proof (NativeUnrTableSites.emplace_value E T_terms h 0 0 Leaf []
      (Auto variable) ix (V_wide z) Natural Key (NativeUnrTableSites.simple_wide z Wide)) as Put.
  destruct (enter_emplace _ _ _ _ _ TReturn [] _ Put)
    as (es & ms & h' & a & Steps & _ & Paid).
  destruct (table_exit _ _ _ _ _ _ _ Steps) as (events & Run).
  destruct (fresh_coefficient _ _ _ _ _ _ _ _ _ _ _ Paid) as [-> Rest].
  exists events,h',a. exact (conj Run Rest).
Qed.

Local Abbreviation active n ix M :=
  (State ((n,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) (S (S (S n)))).



Import BodySteps.
Local Opaque NativeUnrMarks.given_here.

(* The early return for mathematical integers does not enter scaled.
   On a machine integer the width and signedness tests consume no
   allocations or automatic slots, including the short-circuit case. *)
Lemma machine_test : forall E s ty w sign k K,
  fetch (memory s) ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  goes E run_entry run_open [] (Running (Invoke 500 [RLoc ty] k) K s)
    (Running (k (RVal (VBool true))) K s).
Proof.
  intros * Get OK. apply passage_source. exact (machine_passage _ _ _ _ _ _ _ Get OK).
Qed.

(* Keep the marked call lookup opaque during symbolic execution of
   scaled. Only these entries of the captured table are needed. *)
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry.

Lemma terms_marks :
  Marks.table_here NativeUnrRun.kernel_marks division_scope
    (EMember (EId "expression" []) "terms") = true /\
  Marks.table_here NativeUnrRun.kernel_marks division_scope
    (EMember (EId "result" []) "terms") = true /\
  Marks.table_entry NativeUnrRun.kernel_marks (Marks.Calls "begin") [] = Some 133%positive /\
  Marks.table_entry NativeUnrRun.kernel_marks (Marks.Calls "end") [] = Some 134%positive /\
  Marks.table_entry NativeUnrRun.kernel_marks Marks.Reads [] = Some 123%positive /\
  Marks.table_entry NativeUnrRun.kernel_marks Marks.Advances [] = Some 125%positive.
Proof. exact range_marks. Qed.

Local Abbreviation runs E := (arrives E run_entry run_open).

Lemma terms_range : forall E s p rs g,
  map_at T_terms rs g s p ->
  let q := stamped g p in
  runs E (Invoke 133 [RLoc p]) s [] s (Normal (RVal (VIter q 0))) /\
  runs E (Invoke 134 [RLoc p]) s [] s (Normal (RVal (VIter q (List.length rs)))) /\
  runs E (Invoke 123 [RVal (VIter q 0)]) s [] s (Normal (RLoc (NativeUnrSource.row_at q 0))).
Proof.
  intros * Map q. destruct (range_passage E _ _ _ _ Map) as (First & Last & Row & _).
  split; [|split]; intros k K; apply passage_source.
  - exact (First k K).
  - exact (Last k K).
  - exact (Row k K).
Qed.

Definition term_variable n :=
  NativeCxxValue.member (NativeUnrSource.row_at (stamped 1 (terms n)) 0) F_first.
Definition terms_memory n ix M c :=
  (S (S c), Cell 0 (V_wide (-1))) :: (S c, Cell 0 (enc_expression [] 0)) ::
  (c, Cell 0 (V_wide (-1))) :: (n, Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M.
Definition terms_tick c := S (S (S (S (S (S c))))).

(* The two choices are the arguments of scaled and the arguments of
   the checked multiplication. Both are accounted for in the clock.
   The variable stays a field of the original row throughout. *)

Definition coefficient_argument M arg z :=
  arg = RVal (V_wide z) \/ exists p, arg = RLoc p /\ fetch M p = Some (V_wide z).
Definition coefficient_result E s f ix z :=
  match serve E (next s) 0 term_need with
  | Some err => (tick s, Thrown err)
  | None =>
      let M := update f (Cell 1 (enc_expression [(ix,z)] 0)) (memory s) in
      (State M (S (next s)),Normal (put_answer (stamped 1 (terms f)) 0 true))
  end.

Lemma coefficient_passage : forall E s f index ix arg z,
  lookup f (memory s) = Some (Cell 0 (enc_expression [] 0)) ->
  fetch (memory s) index = Some (V_index ix) -> fits_index ix ->
  coefficient_argument (memory s) arg z -> fits_wide z ->
  let '(t,result) := coefficient_result E s f ix z in
  table_path E 137 [RLoc (terms f);RLoc index;arg] s [(next s,0,term_need)] t result.
Proof.
  intros * Old Index Fit Arg Wide.
  assert (Map : map_at T_terms [] 0 s (terms f)).
  { exists (enc_expression [] 0). exact (conj Old (conj (or_introl eq_refl) eq_refl)). }
  pose proof (insert_entry "emplace" 137 (RLoc index) arg (or_introl (conj eq_refl eq_refl))) as Entry.
  destruct (coefficient_result E s f ix z) as [t result] eqn:Reply.
  intros k K. apply pass_invoke; [vm_compute; reflexivity|].
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (Marks.table_entry_found _ _ _ _ Entry)).
  unfold NativeUnrSource.table_program. rewrite Entry, Pos.eqb_refl.
  expose_source. eapply pass_load; [exact (map_fetch _ _ _ _ _ Map)|reflexivity|reflexivity|].
  expose_source. eapply pass_load; [exact Index|reflexivity|reflexivity|].
  expose_source.
  destruct Arg as [->|(p & -> & Read)]; expose_source.
  2: eapply pass_load; [exact Read|reflexivity|reflexivity|expose_source].
  all: eapply pass_load; [exact (map_fetch _ _ _ _ _ Map)|reflexivity|reflexivity|].
  all: expose_source; apply pass_acquire; unfold coefficient_result in Reply;
    change [Row (i_key T_terms) (i_value T_terms)] with term_need;
    destruct (serve E (next s) 0 term_need) as [err|] eqn:Serve;
    injection Reply as <- <-; cbn [ends].
  all: try solve [refine (crossing _ _ (Action Unwind) _ _ _ _ _ (resting _ _)); [exact I|intros; reflexivity]].
  all: expose_source; rewrite (NativeCxxInteger.convert_in_kind _ _ (index_kind _ Fit)),
    (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide)).
  all: eapply pass_write; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old)|reflexivity| |].
  all: try solve [unfold assign; change (root (terms f)) with f; cbn [tick memory]; rewrite Old; reflexivity].
  all: expose_source; eapply pass_anchor;
    [exact (NativeCxxHeapLogic.lookup_update_same f (Cell 1 (enc_expression [(ix,z)] 0)) _ _ Old)|reflexivity|].
  all: expose_source; step_control; apply resting.
Qed.

Lemma negated_flow : forall E M n ix, NativeCxxLogic.below n M ->
  let c := S (S (S (S n))) in
  let H := terms_memory n ix M c in
  let f := terms_tick c in
  let p := terms (S c) in
  let product := at_cell (S (S c)) in
  let start := Running (run_entry 461 [RLoc (at_cell n)]) [] (active n ix M) in
  exists m F,
    let site := Running (Invoke 137 (terms_args p (term_variable n) product) m) F (State H f) in
    passage E [] start site /\
    NativeCxxLogic.below f H /\ map_at T_terms [] 0 (State H f) p /\
    fetch H (term_variable n) = Some (V_index ix) /\ fetch H product = Some (V_wide (-1)) /\
    (forall (_ : fits_index ix), exists d r,
      passage E [(f,0,term_need)] site (Stopped (NativeUnrTableStack.returned
        (State (memory (active n ix M)) d) r)) /\ S (S (S n)) <= d /\
      r = match serve E f 0 term_need with
          | Some err => Thrown err | None => Normal (negated_reply ix) end).
Proof.
  intros * Low c H f p product start.
  do 2 eexists. cbv zeta. split.
  - unfold start. source_body.
    expose_source. eapply pass_peek; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|].
    expose_source. apply pass_order. intro digit. cbv beta. binary_arguments.
    expose_source.
    lazymatch goal with |- passage _ _ (Running (Invoke _ ?args _) _ _) _ =>
      change args with [RLoc (at_cell n);RVal (VInt (KI 32) (-1))]
    end.
    call_number 454%positive.
    expose_source. eapply pass_peek; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|].
    expose_source. change (NativeCxxInteger.convert (KI 128) (-1)) with (-1)%Z.
    apply pass_begin. expose_source. apply pass_begin.
    assert (NoClass : NativeUnrSource.constructed_class NativeUnrRun.kernel_marks (TyName "Expression" []) INone = None)
      by (vm_compute; reflexivity).
    assert (NoDtor : destructor kernel_tables (RClass C_Expression) = None) by (vm_compute; reflexivity).
    rewrite NoClass, NoDtor. expose_source.
    destruct terms_marks as (Input & Output & First & Past & Star & Bump).
    lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
      lazymatch cmd with context [Marks.table_here _ ?sc _] => change sc with division_scope end
    end.
    rewrite Input, First, Past, Star, Bump. expose_source.
    set (P := (n,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M).
    set (L := (S c, Cell 0 (enc_expression [] 0)) :: (c, Cell 0 (V_wide (-1))) :: P).
    set (s0 := State L (S (S c))).
    assert (Map : map_at T_terms [(V_index ix,V_wide 1)] 1 s0 (terms n)).
    { exists (enc_expression [(ix,1%Z)] 0). split.
      - unfold s0, L. cbn [memory root terms member at_cell].
        rewrite !NativeCxxHeapLogic.lookup_cons_ne by (unfold c; lia).
        exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _).
      - split; [now left|reflexivity]. }
    lazymatch goal with |- passage _ _ (Running _ _ ?s) _ => change s with s0 end.
    eapply pass_load; [exact (map_fetch _ _ _ _ _ Map)|reflexivity|reflexivity|].
    destruct (range_passage E _ _ _ _ Map) as (Begin & End & Deref & _).
    expose_source. eapply (passage_join _ [] _ _ [] _ (Begin _ _)).
    cbn [ends]. expose_source. eapply (passage_join _ [] _ _ [] _ (End _ _)).
    cbn [ends]. expose_source. eapply (passage_join _ [] _ _ [] _ (Deref _ _)).
    cbn [ends].
    set (q := NativeUnrSource.row_at (stamped 1 (terms n)) 0).
    assert (Row : fetch L q = Some (VPair (V_index ix) (V_wide 1))).
    { unfold fetch. change (root q) with n.
      unfold L. rewrite !NativeCxxHeapLogic.lookup_cons_ne by (unfold c; lia).
      unfold P. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
    expose_source. eapply pass_load; [exact Row|reflexivity|reflexivity|].
    expose_source. change (NativeCxxInteger.convert (KI 128) 0) with 0%Z.
    apply pass_begin.
    expose_source.
    lazymatch goal with |- passage _ _ (Running (Invoke _ ?args _) _ _) _ =>
      change args with (terms_args (NativeCxxValue.member q F_second) (at_cell c) (at_cell (S (S c))))
    end.
    call_number 425%positive.
    pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide 1) Row eq_refl) as Coeff.
    expose_source. eapply pass_load.
    { cbn [born memory next s0]. rewrite NativeCxxLogic.fetch_there; [exact Coeff|].
      change (n <> S (S c)). unfold c. lia. }
    { reflexivity. } { reflexivity. }
    expose_source. change (NativeCxxInteger.convert (KI 128) 1) with 1%Z. apply pass_begin.
    expose_source. eapply pass_load.
    { cbn [born memory next s0]. unfold L.
      rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. } { reflexivity. }
    expose_source. change (NativeCxxInteger.convert (KI 128) (-1)) with (-1)%Z. apply pass_begin.
    expose_source. eapply pass_peek.
    { cbn [born memory next s0].
      rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. }
    expose_source. apply pass_order. intro digit2. cbv beta. triple_arguments.
    expose_source. eapply pass_load.
    { cbn [tick born memory next s0].
      rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. } { reflexivity. }
    expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. eapply pass_peek.
    { cbn [tick born memory next s0].
      rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. }
    expose_source. change (NativeCxxInteger.convert (KI 128) (1 * -1)) with (-1)%Z.
    eapply pass_write.
    { cbn [tick born memory next s0 root at_cell].
      rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. }
    { unfold assign. cbn [tick born memory next s0 root at_cell].
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
      rewrite NativeCxxHeapLogic.lookup_cons_eq.
      reflexivity. }
    rewrite !NativeUnrTableTree.update_cons_ne by lia. rewrite NativeUnrTableTree.update_cons_eq.
    expose_source. apply pass_leave. expose_source. apply pass_leave.
    expose_source. step_control.
    expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. rewrite Output.
    lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
      lazymatch cmd with context [Marks.table_entry _ _ (NativeUnrSource.forms [?x;?y])] =>
        rewrite (insert_entry "emplace" 137 x y (or_introl (conj eq_refl eq_refl)))
      end
    end.
    expose_source. apply resting.

  - assert (LowTerms : NativeCxxLogic.below f H /\ map_at T_terms [] 0 (State H f) p /\
      fetch H (term_variable n) = Some (V_index ix) /\ fetch H product = Some (V_wide (-1))).
    { unfold H, f, terms_tick, p. split.
    + unfold terms_memory. cbn [memory].
      apply NativeCxxLogic.below_cons.
      * apply NativeCxxLogic.below_cons.
        -- apply NativeCxxLogic.below_cons.
           ++ apply NativeCxxLogic.below_cons.
              ** eapply NativeCxxLogic.below_later; [exact Low|unfold c; lia].
              ** unfold c. lia.
           ++ lia.
        -- lia.
      * lia.
    + split.
      * exists (enc_expression [] 0). split.
        -- unfold terms_memory. cbn [memory root terms member at_cell].
           rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
           exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _).
        -- split; [now left|reflexivity].
      * split.
        -- unfold fetch. change (root (term_variable n)) with n.
           unfold terms_memory.
           rewrite !NativeCxxHeapLogic.lookup_cons_ne by (unfold c; lia).
           rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity.
        -- exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    destruct LowTerms as (Below & Map & Var & Product).
    split; [exact Below|]. split; [exact Map|]. split; [exact Var|]. split; [exact Product|].
    intro Fit.
    assert (Old : lookup (S c) H = Some (Cell 0 (enc_expression [] 0))).
    { unfold H, terms_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
      exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _). }
    pose proof (coefficient_passage E (State H f) (S c) (term_variable n) ix (RLoc product) (-1)
      Old Var Fit (or_intror (ex_intro _ product (conj eq_refl Product)))
      ltac:(unfold fits_wide; lia)) as Insert.
    unfold coefficient_result in Insert. cbn [memory next] in Insert.
    destruct (serve E f 0 term_need) as [err|] eqn:Serve.
    all: do 2 eexists; split;
      [eapply (passage_join _ [(f,0,term_need)] _ _ [] _ (Insert _ _)); cbn [ends]|].

    + instantiate (1 := Thrown err). instantiate (1 := S f).
      do 3 (lazymatch goal with |- passage _ _ (Unwound _ (Automatic ?a :: _) _) _ =>
              refine (crossing _ _ (EndCell a) _ _ [] _ _ _);
              [exact I|intros; cbn [step NativeUnrMachine.unwind release tick born memory next H terms_memory]; now rewrite Nat.eqb_refl|]
            end).
      do 2 (refine (crossing _ _ (Action Unwind) _ _ [] _ _ _); [exact I|intros; reflexivity|]).
      apply resting.
    + split; [unfold f, terms_tick, c; lia|reflexivity].
    + unfold H, terms_memory.
      rewrite NativeUnrTableTree.update_cons_ne by lia. rewrite NativeUnrTableTree.update_cons_eq.
      expose_source. apply pass_leave. expose_source.

      destruct terms_marks as (_ & _ & _ & _ & _ & Bump).
      apply pass_invoke; [vm_compute; reflexivity|].
      rewrite (NativeUnrRun.kernel_tabled _ _ _ (Marks.table_entry_found _ _ _ _ Bump)).
      expose_source. step_control. expose_source.

      lazymatch goal with |- passage _ _ (Running (Invoke _ ?args _) _ _) _ =>
        change args with (terms_args (NativeCxxValue.member (at_cell n) F_constant) (at_cell c)
          (NativeCxxValue.member (at_cell (S c)) F_constant))
      end.
      call_number 425%positive.
      expose_source. eapply pass_load.
      { cbn [memory]. rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell]; unfold c; lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [PField F_constant] _). }
      { reflexivity. } { reflexivity. }
      expose_source. change (NativeCxxInteger.convert (KI 128) 0) with 0%Z. apply pass_begin.
      expose_source. eapply pass_load.
      { cbn [memory born next]. rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; unfold f, terms_tick; lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
      { reflexivity. } { reflexivity. }
      expose_source. change (NativeCxxInteger.convert (KI 128) (-1)) with (-1)%Z. apply pass_begin.
      expose_source. eapply pass_peek.
      { cbn [memory born next]. rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell]; unfold f, terms_tick; lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [PField F_constant] _). }
      { reflexivity. }

      expose_source. apply pass_order. intro digit. cbv beta. triple_arguments.
      expose_source. eapply pass_load.
      { cbn [tick born memory next]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
      { reflexivity. } { reflexivity. }
      expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
      expose_source. eapply pass_peek.
      { cbn [tick born memory next].
        rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell]; unfold f, terms_tick; lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [PField F_constant] _). }
      { reflexivity. }
      expose_source. change (NativeCxxInteger.convert (KI 128) (0 * -1)) with 0%Z.
      eapply pass_write.
      { cbn [tick born memory next root at_cell member].
        rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; unfold f, terms_tick; lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
      { reflexivity. }
      { unfold assign. cbn [tick born memory next root member at_cell].
        rewrite !NativeCxxHeapLogic.lookup_cons_ne by (unfold f, terms_tick; lia).
        rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
      rewrite !NativeUnrTableTree.update_cons_ne by (unfold f, terms_tick; lia).
      rewrite NativeUnrTableTree.update_cons_eq.
      expose_source. apply pass_leave. expose_source. apply pass_leave.
      expose_source. step_control. expose_source.

      assert (Move : Marks.given_here NativeUnrRun.kernel_marks division_scope "result" = true)
        by (vm_compute; reflexivity).
      lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
        lazymatch cmd with context [Marks.given_here _ ?sc _] => change sc with division_scope end
      end.
      assert (Give : Marks.table_entry NativeUnrRun.kernel_marks Marks.Gives [true] = Some 129%positive)
        by (vm_compute; reflexivity).
      rewrite Move, Give. expose_source. apply pass_invoke; [vm_compute; reflexivity|].
      rewrite (NativeUnrRun.kernel_tabled _ _ _ (Marks.table_entry_found _ _ _ _ Give)).
      expose_source. eapply pass_load;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
      expose_source. step_control.
      expose_source. apply pass_leave. expose_source. apply pass_leave.
      expose_source. step_control. expose_source.
      instantiate (1 := Normal (negated_reply ix)).
      step_control. apply resting.
    + split; [cbn [next born tick]; unfold f, terms_tick, c; lia|reflexivity].
Qed.

(* The mathematical-integer test takes the early return. Its trace
   makes no requests and reaches neither negated nor scaled. *)
Lemma zero_body : forall E M n a ty sign ix,
  NativeCxxLogic.below n M -> fetch M ty = Some (type_value 0 sign) ->
  passage E [] (Running (run_entry 455 (terms_args (at_cell a) (at_cell n) ty)) [] (active n ix M))
    (Stopped (Returned (active n ix M) (accepted VUnit))).
Proof.
  intros * Low Ty.
  assert (Read : fetch (memory (active n ix M)) ty = Some (type_value 0 sign)).
  { cbn [memory]. rewrite NativeCxxLogic.fetch_there; [exact Ty|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Low)). }
  pose proof (NativeCxxLogic.fetch_member _ _ F_width _ (VInt (KU 16) 0) Read eq_refl) as Width.
  source_body.
  expose_source. eapply pass_peek; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|].
  expose_source. eapply pass_peek; [exact Read|reflexivity|].
  call_number 500%positive. expose_source. eapply pass_peek; [exact Read|reflexivity|].
  call_number 495%positive. expose_source. eapply pass_peek; [exact Read|reflexivity|].
  expose_source. eapply pass_load; [exact Width|reflexivity|reflexivity|].
  do 3 (expose_source; step_control). apply resting.
Qed.

Lemma bound_zero : forall E M n a ty sign ix,
  NativeCxxLogic.below n M -> fetch M ty = Some (type_value 0 sign) ->
  runs E (Invoke 455 (terms_args (at_cell a) (at_cell n) ty)) (active n ix M) []
    (active n ix M) (Normal (accepted VUnit)).
Proof.
  intros * Low Ty k K. apply passage_source.
  apply passage_call; [intro own; apply outside_number; vm_compute; reflexivity|].
  exact (zero_body _ _ _ _ _ _ _ Low Ty).
Qed.

Lemma bound_body_terms : forall E M n a ty w sign ix,
  NativeCxxLogic.below n M -> fetch M ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  let c := S (S (S (S n))) in
  let H := terms_memory n ix M c in
  let f := terms_tick c in
  let p := terms (S c) in
  let product := at_cell (S (S c)) in
  exists m F,
    goes E run_entry run_open []
      (Running (run_entry 455 (terms_args (at_cell a) (at_cell n) ty)) [] (active n ix M))
      (Running (Invoke 137 (terms_args p (term_variable n) product) m) F (State H f)) /\
    NativeCxxLogic.below f H /\ map_at T_terms [] 0 (State H f) p /\
    fetch H (term_variable n) = Some (V_index ix) /\ fetch H product = Some (V_wide (-1)).
Proof.
  intros * Low Ty OK c H f p product.
  destruct (bound_machine_entry E M n a ty w sign ix Low Ty OK) as (k & Start & _).
  destruct (negated_flow E M n ix Low) as (m & F & Go & Below & Map & Var & Product & _).
  exists m,(F ++ [Caller k]). split; [|exact (conj Below (conj Map (conj Var Product)))].
  apply passage_source. eapply (passage_join E [] _ _ [] _ Start).
  apply pass_invoke; [vm_compute; reflexivity|].
  exact (passage_stack E _ _ _ k [] Go).
Qed.

Definition bound_requests E n w ix ns r :=
  match w with
  | 0 => ns = [] /\ r = Normal (accepted VUnit)
  | S _ =>
      let tick := terms_tick (S (S (S (S n)))) in
      exists rest, ns = (tick,0,term_need) :: rest /\
        match serve E tick 0 term_need with
        | Some e => rest = [] /\ r = Thrown e
        | None => reads_bounds E ix rest r
        end
  end.

Theorem bound_recorded : forall E M n a ty w sign ix h g cs,
  NativeCxxLogic.below n M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w sign) -> root ty <> a ->
  Syntax.int_ty_ok w sign = true -> fits_index ix ->
  recorded_body E (Running (run_entry 455 (terms_args (at_cell a) (at_cell n) ty)) [] (active n ix M))
    (bound_requests E n w ix).
Proof.
  intros * Low Old Ty Other OK Fit. destruct w as [|w].
  - exists [],(active n ix M),(Normal (accepted VUnit)).
    split; [exact (zero_body _ _ _ _ _ sign _ Low Ty)|now split].
  - destruct (bound_machine_entry E M n a ty w sign ix Low Ty OK) as (k & Start & Finish).
    destruct (negated_flow E M n ix Low) as (m & F & Prefix & _ & _ & _ & _ & Body).
    destruct (Body Fit) as (d & r & Suffix & Time & ->).
    pose proof (passage_join _ _ _ _ _ _ Prefix Suffix) as Through.
    eapply recorded_step; [exact Start|].
    eapply recorded_step; [eapply passage_call; [intro own; apply outside_number; vm_compute; reflexivity|exact Through]|].
    cbn [bound_requests app].
    destruct (serve E (terms_tick (S (S (S (S n))))) 0 term_need) as [err|] eqn:Serve; cbn [ends].
    + apply recorded_throw. exists []. repeat split.
    + destruct (Finish d h g cs Time Old Other Fit) as (qs & u & r & Steps & Calls).
      exists qs,u,r. split; [exact Steps|]. exists qs. exact (conj eq_refl Calls).
Qed.

Theorem bound_complete : forall E M n a ty w sign ix h g cs,
  NativeCxxLogic.below n M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w sign) -> root ty <> a ->
  Syntax.int_ty_ok w sign = true -> fits_index ix ->
  completed_path E (Running (run_entry 455 (terms_args (at_cell a) (at_cell n) ty)) [] (active n ix M)).
Proof.
  intros * Low Old Ty Other OK Fit.
  destruct (bound_recorded E M n a ty w sign ix h g cs Low Old Ty Other OK Fit) as (rs & s & r & Path & _).
  exists rs,s,r. exact Path.
Qed.

(* A body prefix cannot pass a return to this caller. Until the
   return, each live configuration has the additional Caller frame.
   The same argument applies when the body raises. *)
Lemma before_return : forall i pi d es z,
  source i pi d es z -> ~ lost z -> forall k K full tau u r,
  source i pi (under_caller k K d) full (tau, ends k K u r) ->
  exists rest, full = es ++ rest /\
    source i pi (under_caller k K z) rest (tau, ends k K u r).
Proof.
  intros i pi d es z Run. induction Run as [d|d e v es z Step Run IH].
  - intros * Live k K full tau u r Done. exists full. now split.
  - intros Live k K full tau u r Done.
    assert (Different : under_caller k K d <> (tau, ends k K u r)).
    { destruct d as [sigma [c F s|err F s|o]]; [| |discriminate Step].
      all: destruct r; unfold under_caller; cbn [fst snd NativeUnrTableStack.suspend ends];
        intros Bad; try discriminate; injection Bad; intros; subst.
      all: match goal with Eq : _ ++ Caller _ :: _ = _ |- _ =>
        apply (f_equal (@List.length frame)) in Eq; rewrite length_app in Eq; cbn in Eq; lia end. }
    assert (Head : source i pi d [e] v) by (econstructor; [exact Step|constructor]).
    destruct (suspend_course _ _ _ _ _ Head (proj1 (course_interval _ _ _ _ _ Run Live)) k K) as [Path _].
    inversion Path as [|? e1 v1 ? ? One Stop]; subst. inversion Stop; subst.
    inversion Done as [|? e2 v2 fs ? Two More]; subst; [exfalso; apply Different; unfold under_caller; now f_equal|].
    rewrite One in Two. injection Two as <- <-.
    destruct (IH Live k K fs tau u r More) as (rest & -> & End).
    exists rest. exact (conj eq_refl End).
Qed.

Lemma nested_return : forall j args k r, k r <> Invoke j args k.
Proof.
  intros j args k r.
  enough (NoCycle : forall c, c = Invoke j args k -> k r <> c).
  { exact (NoCycle _ eq_refl). }
  induction c; intros Eq Bad; try discriminate Eq.
  injection Eq as <- <- <-. eapply H; [exact Bad|reflexivity].
Qed.

Lemma invocation_prefix : forall i pi sigma j args k K s full tau u r es z,
  let d := (sigma,Running (Invoke j args k) K s) in
  let body := (sigma,Running (run_entry j args) [] s) in
  source i pi d full (tau, ends k K u r) ->
  source i pi body es z -> ~ lost z ->
  exists rest, full = Action Control :: es ++ rest /\
    source i pi (under_caller k K z) rest (tau, ends k K u r).
Proof.
  intros * Path Prefix Live.
  assert (First : on drawing reply event count (stepping i) pi d =
      Some (Action Control,under_caller k K body)).
  { unfold stepping. rewrite pace_on, NativeUnrCalls.same_entered, NativeUnrCalls.same_opened. reflexivity. }
  assert (Different : d <> (tau, ends k K u r)).
  { destruct r as [v|e]; [|discriminate]. intros Bad.
    change ((sigma,Running (Invoke j args k) K s) = (tau,Running (k v) K u)) in Bad.
    apply (nested_return j args k v). now injection Bad as _ -> _. }
  inversion Path as [|? e v fs ? Head Tail]; subst;
    [exfalso; apply Different; unfold d; now f_equal|].
  rewrite First in Head. injection Head as <- <-.
  destruct (before_return _ _ _ _ _ Prefix Live k K fs tau u r Tail) as (rest & -> & End).
  exists rest. exact (conj eq_refl End).
Qed.

Lemma single_reply : forall t p b r,
  cells t = [b] -> ends_alike t p (Normal (made_answer b)) r ->
  r = Normal (put_answer p 0 true).
Proof.
  intros t p b [v|e] Cells Same; [|contradiction].
  unfold made_answer,ends_alike in Same. inversion Same as [|i a inserted At| | | |]; subst.
  rewrite Cells in At. destruct i as [|[|i]]; try discriminate.
  destruct inserted; [reflexivity|discriminate].
Qed.

Definition nested_terms i base sigma entry M f K a k ty ix es target :=
  let c := S (S (S (S f))) in
  let H := terms_memory f ix M c in
  let n := terms_tick c in
  let C := memory (client entry) in
  let B := blocks (placed (table_object Leaf) (header_storage n)) in
  let pi := table_reply i base in
  let start := (sigma,Running (bound_code a ty f k) K (active f ix M)) in
  let p := terms (S c) in
  let variable := term_variable f in
  let product := at_cell (S (S c)) in
  let denial := serve (actual i) n 0 term_need in
  let invoke := TCall false T_terms 137 (physical_args 0 variable product) TReturn in
  let initial := TRunning invoke [] (call_state C H n B) in
  exists pre sub rest rho m F tau s r physical h' answer t keys g,
    let stack := F ++ Caller k :: K in
    let at_call := (rho,Running (Invoke 137 (terms_args p variable product) m) stack (State H n)) in
    let at_return := (tau, ends m stack s r) in
    es = Action Control :: (pre ++ sub) ++ rest /\
    requests pre = [] /\ requests sub = [(n,0,term_need)] /\
    through_call i start pi (Action Control :: pre) at_call /\
    through_call i at_call pi sub at_return /\ through_call i at_return pi rest target /\
    truns (actual i) kernel_special initial physical [Acquired n term_need denial] (table_end h' answer) /\
    requests physical = requests sub /\ Forall defined physical /\ memory (autos h') = H /\
    client h' = State C (S n) /\ next s = S n /\
    actual_table T_terms h' 0 0 t keys /\ map_at T_terms (rows t) g s p /\
    left_with T_terms [] (rows t) p (State H n) (next s) s /\
    ends_alike t (stamped g p) answer r /\
    match denial with
    | Some err => answer = Thrown err /\ r = Thrown err /\ blocks h' = B /\ t = Leaf
    | None =>
        answer = Normal (made_answer (next B)) /\ r = Normal (put_answer (stamped 1 p) 0 true) /\
        next (blocks h') = S (next B) /\ actual_table T_terms h' 0 0 t [ix] /\
        rows t = [(V_index ix,V_wide (-1))] /\ cells t = [next B]
    end.

(* The physical call is a subtrace of every completing execution of
   bound. No path, product value, successful allocation, or continuation
   specific to the table is supplied as a hypothesis. *)
Theorem reached_terms : forall i base sigma entry M f K a k ty ix w sign es picks u outcome,
  let pi := table_reply i base in
  let start := (sigma,Running (bound_code a ty f k) K (active f ix M)) in
  let target := (picks,ends k K u outcome) in
  NativeCxxLogic.below f M -> fetch M ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true -> fits_index ix ->
  source i pi start es target -> nested_terms i base sigma entry M f K a k ty ix es target.
Proof.
  intros * Low Ty OK Fit Full.
  set (c := S (S (S (S f)))).
  set (H := terms_memory f ix M c).
  set (n := terms_tick c).
  set (C := memory (client entry)).
  set (B := blocks (placed (table_object Leaf) (header_storage n))).
  set (p := terms (S c)).
  set (variable := term_variable f).
  set (product := at_cell (S (S c))).
  set (h := call_state C H n B).
  set (args := terms_args (at_cell a) (at_cell f) ty).
  destruct (bound_body_terms (replying (environment i) pi) M f a ty w sign ix Low Ty OK)
    as (m & F & Go & Below & Map & Var & Product).
  destruct (leads_course i pi _ _ _ Go sigma) as (pre & rho & Before & Free).
  assert (Own : own_object p).
  { split; [reflexivity|]. constructor; [eexists; reflexivity|constructor]. }
  assert (Natural : actual_table T_terms h 0 0 Leaf []).
  { destruct (divisions_header (header_storage n) (NativeCxxLogic.below_nil 0)) as [Table Bound].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Table|].
    split; [|exact Bound]. split; [reflexivity|]. split; constructor. }
  destruct (terms_emplace i base rho C H n B 0 0 Leaf [] 0 p variable product ix (-1) m F TReturn []
      Below Natural Map Own Var Fit Product ltac:(unfold fits_wide; lia))
    as (events & ns & h' & answer & sub & tau & s & r & t & keys & g &
       Walk & _ & Run & Cost & Clock & End & Saved & Diff & Match).
  destruct (table_exit _ _ _ _ _ _ _ Walk) as (physical & Real).
  destruct (terms_receipt (actual i) C H n B 0 variable product ix physical ns h' answer
      Below Natural Var Fit Product Real) as (-> & Client & Autos & Exit).
  rewrite Client in Clock.
  assert (Live : ~ lost (tau, ends m F s r)) by (destruct r; intros [Bad|Bad]; discriminate).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Before (proj1 Run)) as Prefix.
  destruct (invocation_prefix i pi sigma 455 args k K (active f ix M)
      es picks u outcome _ _ Full Prefix Live) as (rest & Trace & After).
  unfold nested_terms. cbv zeta.
  exists pre,sub,rest,rho,m,F,tau,s,r,physical,h',answer,t,keys,g.
  split; [exact Trace|]. split; [exact Free|]. split; [exact Cost|].
  split.
  { apply keep_course; [|intros [Bad|Bad]; discriminate].
    eapply NativeUnrAdaptive.Go.
    2: { exact (proj1 (suspend_course _ _ _ _ _ Before ltac:(intros [Bad|Bad]; discriminate) k K)). }
    unfold stepping. rewrite pace_on, NativeUnrCalls.same_entered, NativeUnrCalls.same_opened.
    reflexivity. }
  split.
  { apply keep_course; [|destruct r; intros [Bad|Bad]; discriminate].
    pose proof (proj1 (suspend_course _ _ _ _ _ (proj1 Run) Live k K)) as Suspended.
    destruct r; exact Suspended. }
  split.
  { apply keep_course; [|destruct outcome; intros [Bad|Bad]; discriminate].
    destruct r; exact After. }
  split; [exact Real|]. split.
  { exact (eq_trans (truns_questions _ _ _ _ _ _ Real) (eq_sym Cost)). }
  split.
  { apply (truns_defined _ _ _ _ _ _ Real). destruct answer; discriminate. }
  split; [exact Autos|]. split; [exact Client|]. split; [exact Clock|].
  split; [exact End|]. split; [exact Saved|]. split; [exact Diff|]. split; [exact Match|].
  pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 End)))) as Current.
  fold c H n C B p variable product.
  destruct (serve (actual i) n 0 term_need) as [err|] eqn:Serve.
  - destruct Exit as [-> Blocks]. split; [reflexivity|]. split.
    + destruct r; [contradiction|]. unfold ends_alike in Match. now subst.
    + split; [exact Blocks|]. rewrite Blocks in Current.
      pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Natural)))) as Old.
      change (read_table (memory B) 0 = Some Leaf) in Old. congruence.
  - destruct Exit as (-> & More & t' & Table & Rows & Cells).
    pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))) as New.
    rewrite New in Current. injection Current as <-.
    split; [reflexivity|]. split; [|exact (conj More (conj Table (conj Rows Cells)))].
    assert (Generation : g = 1).
    { destruct Diff as [[Empty _]|(N & Written & StateEq)]; [rewrite Rows in Empty; discriminate|].
      assert (Here : map_at T_terms [] 0 (State H n) p) by exact Map.
      destruct (map_written _ _ _ _ _ Here Own (rows t')) as (N' & Put & Updated).
      rewrite Written in Put. injection Put as <-.
      destruct Saved as (v & Look & _).
      destruct (Updated (next s)) as (w' & Found & _).
      rewrite StateEq in Look. rewrite Found in Look. now injection Look. }
    subst g. exact (single_reply _ _ _ _ Cells Match).
Qed.
