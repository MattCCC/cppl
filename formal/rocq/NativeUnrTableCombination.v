From Stdlib Require Import Sorting.Sorted List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps NativeUnrTableSubtractResult
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableScaleMultiply NativeUnrTableScaleProduct.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
From CppL Require Import NativeUnrTableLoan.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation wide z := (NativeCxxInteger.in_kind (KI 128) z).

Definition term_body_text := Eval vm_compute in
  match kernel_function 317 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq
        (SFor _ _ _ (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq
          (SForRange _ _ _ body) _)))))) _))))) => body
    | _ => SSkip end
  | _ => SSkip end.
Definition sum_kind := ByValue (RExp RUnit RStr).
Definition sum_env pos ix c ty a sum this :=
  [("position",pos);("index",ix);("constant",c);("coefficients",LObj ty (at_cell a));("sum",sum);("this",this)].
Definition sum_scope env ct m :=
  ("constraint",ct) :: ("multiplier", LRef RAny m) :: env.
Definition term_scope env ct m d :=
  ("coefficient",LRef RAny (coefficient_field d)) ::
  ("variable",LRef RAny (variable_field d)) :: sum_scope env ct m.
Definition sum_term env ct m d :=
  NativeUnrSource.declare_names kernel_layout checker_scope (TyRef (TyConst TyAuto))
    ["variable";"coefficient"] (RLoc d) (sum_scope env ct m)
    (fun scope => combine_run sum_kind None scope term_body_text (fun _ => done CNext)).
Definition left_scaled (ret : control -> command) c := Leave (then_ (done c) (done CNext) ret).
Definition add_scaled env ct m d p ret :=
  combine_run sum_kind None (with_scaled (term_scope env ct m d) (at_cell p))
    combine_tail (fun _ => done CNext) (left_scaled ret).
Definition scaled_failure ret :=
  combine_next sum_kind (left_scaled ret) false.
Local Abbreviation product_heap a z M := (product_memory M a z).
Local Opaque NativeCxxInteger.convert NativeUnrMarks.table_here NativeUnrMarks.table_entry.
Lemma scale_term : forall E M n pos ix c ty a sum this ct m d v x y ret K,
  let env := sum_env pos ix c ty a sum this in
  let z := NativeCxxInteger.convert (KI 128) (x*y) in
  let next := if wide (x*y)%Z then add_scaled env ct m d n ret else scaled_failure ret in
  NativeCxxLogic.below n M ->
  fetch M d = Some (VPair (V_index v) (V_wide x)) -> fetch M m = Some (V_wide y) ->
  NativeKernelObjects.fits_wide x -> NativeKernelObjects.fits_wide y ->
  passage E [] (Running (sum_term env ct m d ret) K (State M n))
    (Running next (Automatic n :: K) (State (product_heap n z M) (product_clock n))).
Proof.
  intros * Low Pair Mul X Y.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide x) Pair eq_refl) as Coeff.
  pose proof (NativeCxxLogic.below_later n (S n) M Low (Nat.le_succ_diag_r _)) as Later.
  pose proof (@multiply_local ClientOnly E M (S (S n)) n x y
    (NativeCxxLogic.below_later _ _ _ Later (Nat.le_succ_diag_r _)) ltac:(lia) X Y) as Call.
  expose_source. eapply pass_load; [exact Pair|reflexivity|reflexivity|].
  expose_source.
  change (NativeCxxInteger.convert (KI 128) 0) with 0%Z. apply pass_begin.
  expose_source. eapply (product_order (coefficient_field d) m (at_cell n) x y).
  1-3: intro; reflexivity.
  { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Coeff Low)). exact Coeff. }
  { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Mul Low)). exact Mul. }
  { exact X. } { exact Y. }
  expose_source.
  lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 425%positive end.
  eapply (passage_join _ [] _ _ _ _ (Call _ _)).
  cbn [ends]. unfold next. destruct (wide (x*y)%Z) eqn:Safe.
  - apply resting.
  - expose_source. apply resting.
Qed.


Definition table_cell g rs := Cell g (coefficient_table rs).
Lemma coefficient_heap : forall own h saved M n scaled a g g' t' N L f v rs acc z,
  a <> n -> lookup a M = Some (table_cell g rs) -> tabulates rs acc ->
  term_saved own h saved (product_heap n scaled M) N (at_cell a) g g' t' ->
  map_at T_terms (rows t') g' (State N f) (at_cell a) ->
  rows t' = enc_terms (NativeKernelCertificate.row_set v (coeff_at v acc) rs) ->
  assign false N (referenced_term (at_cell a) g' (rows_before v rs)) (V_wide z) = Some L ->
  L = product_heap n scaled (update a (table_cell g' (NativeKernelCertificate.row_set v z rs)) M).
Proof.
  intros * Apart At Tab Saved Map Rows Put.
  pose proof (proj2 (Nat.eqb_neq _ _) Apart) as Far.
  set (base := product_heap n scaled M).
  assert (First : lookup a base = Some (table_cell g rs)).
  { unfold base,product_memory. cbn [lookup]. now rewrite Far. }
  destruct Map as (w & CellAt & _ & Whole).
  rewrite Rows in Whole.
  change (Some w = Some (coefficient_table (NativeKernelCertificate.row_set v (coeff_at v acc) rs)))
    in Whole.
  injection Whole as ->.
  change (lookup a N = Some (table_cell g' (NativeKernelCertificate.row_set v (coeff_at v acc) rs))) in CellAt.
  change (assign false N (NativeCxxValue.member (Place a (Some g') [PRow (rows_before v rs)]) s_second)
     (V_wide z) = Some L) in Put.
  rewrite (NativeKernelCertificate.table_assign _ _ _ _ _ _ _ z CellAt
    (row_set_at v (coeff_at v acc) rs (proj1 Tab))) in Put.
  injection Put as <-. rewrite (set_row_set _ _ _ _ (proj1 Tab)).
  unfold term_saved,row_saved in Saved. destruct (Nat.eqb g' g).
  - rewrite (proj2 Saved). cbn [product_memory update]. now rewrite Far.
  - destruct Saved as [_ Write]. unfold assign in Write.
    change (lookup (root (at_cell a)) (product_heap n scaled M)) with (lookup a base) in Write.
    rewrite First in Write. cbn [current at_cell version contents path_set NativeCxxValue.path table_cell] in Write.
    injection Write as <-. cbn [root at_cell]. rewrite Far.
    cbn [update]. now rewrite Far,NativeCxxHeapLogic.update_update.
Qed.

Definition sum_report :=
  CReturn (RVal (VExp RUnit RStr false (VStr NativeUnrTableCoefficients.overflow))).
Definition report_need := [Text (String.length NativeUnrTableCoefficients.overflow)].
Definition computation_end E n (r : ending bool) : ending control :=
  match r with
  | Normal true => Normal CNext
  | Normal false => match serve E n 0 report_need with
                    | Some e => Thrown e | None => Normal sum_report end
  | Thrown e => Thrown e
  end.
Definition sum_return (ret : control -> command) (a : bool) :=
  combine_next sum_kind (left_scaled ret) a.
Definition end_clock (n : nat) (r : ending bool) := match r with Normal false => S n | _ => n end.
Definition end_reqs (n : nat) (r : ending bool) := match r with Normal false => [(n,0,report_need)] | _ => [] end.
Definition sum_reply (r : ending control) :=
  match r with Normal c => Normal (RVal VUnit) | Thrown e => Thrown e end.
Definition sum_resumed ret (r : ending control) (_ : rv) : command :=
  match r with Normal c => ret c | Thrown _ => ret CNext end.
Lemma retire_scaled : forall E ret K M a z n (r : ending bool),
  let f := computation_end E n r in
  let s := State (product_heap a z M) n in
  let F := Automatic a :: K in
  passage E (end_reqs n r)
    (match r with Normal b => Running (sum_return ret b) F s | Thrown e => Unwound e F s end)
    (ends (sum_resumed ret f) K (State M (end_clock n r)) (sum_reply f)).
Proof.
  intros *.
  destruct r as [[|]|e].
  - apply pass_leave. apply resting.
  - unfold sum_return,combine_next. apply pass_acquire.
    unfold f,s. cbn [next computation_end]. unfold report_need.
    destruct (serve E n 0 [Text (String.length NativeUnrTableCoefficients.overflow)]).
    + apply pass_drop. apply resting.
    + apply pass_leave. apply resting.
  - apply pass_drop. apply resting.
Qed.

Lemma fitted_coefficient : forall rs acc v z, tabulates rs acc -> rows_fit rs -> fits_index v ->
  rows_fit (NativeKernelCertificate.row_set v (NativeCxxInteger.convert (KI 128) z) rs).
Proof.
  intros * Tab Fit V. unfold rows_fit in *. rewrite every_forall in *.
  apply Forall_forall. intros [u y] Row.
  apply (row_set_in _ _ _ (proj1 Tab)) in Row. destruct Row as [[-> ->]|[_ Row]].
  - split; [exact V|]. replace z with (z-0)%Z by lia. apply converted_wide.
  - exact ((proj1 (Forall_forall _ _)) Fit _ Row).
Qed.

Definition terms_run a cq before x es after y :=
  physical_path x es y /\
  walk (bool * segment)%type event loan_step
    (false,AtClient (stored_at (at_cell a) cq before) x) es
    (false,AtClient (stored_at (at_cell a) cq after) y).

Lemma terms_client : forall a cq full x es y,
  walk NativeUnrBufferEndpoint.point event non_table_step x es y ->
  terms_run a cq full x es full y.
Proof.
  intros * Run. split; [exact (physical_client _ _ _ Run)|exact (loan_client _ _ _ _ Run)].
Qed.

Lemma terms_join : forall a cq A x es B y fs C z,
  terms_run a cq A x es B y -> terms_run a cq B y fs C z -> terms_run a cq A x (es ++ fs) C z.
Proof.
  intros * [One Start] [Two End]. split.
  - exact (physical_join _ _ _ _ _ One Two).
  - exact (loan_join _ _ _ _ _ Start End).
Qed.

(* Record the first access while the coefficient slot still holds the
   leaf installed by the declaration. Segments without table calls carry
   that same leaf forward, including on an exceptional exit. *)
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation visible own h :=
  (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Definition coefficient_at a rs (p : NativeUnrBufferEndpoint.point) :=
  match snd (snd p) with
  | NativeUnrBufferHost.PRunning cmd _ own h =>
      let M := memory (visible own h) in
      fetch M (at_cell a) = Some (map_value T_terms rs) /\
      ((exists k, cmd = Invoke 133 [RLoc (at_cell a)] k) \/
       exists env q scale kind cur ret v y,
         let scope := with_scaled env scale in
         let cont := after_coefficient kind cur scope (fun _ => done CNext) ret in
         cmd = Invoke 138 [RLoc (at_cell a);RLoc q] cont /\
         coefficient_bindings scope (at_cell a) q /\ assoc "std::unexpected" env = None /\
         root scale <> a /\ fetch M q = Some (V_index v) /\ fits_index v /\
         fetch M scale = Some (V_wide y) /\ NativeKernelObjects.fits_wide y)
  | _ => False
  end.

Definition coefficient_access a := coefficient_at a [].

Definition coefficient_path a cq before x es after y :=
  terms_run a cq before x es after y /\
  (read_table (memory (blocks before)) cq = Some Leaf ->
    (host_walk x es y /\ read_table (memory (blocks after)) cq = Some Leaf) \/
    exists pre p, host_walk x pre p /\ coefficient_access a p).

Lemma coefficient_client : forall a cq full x es y,
  host_walk x es y -> coefficient_path a cq full x es full y.
Proof.
  intros * Walk. split;[exact (terms_client _ _ _ _ _ _ Walk)|]. intro. left. now split.
Qed.

Lemma coefficient_join : forall a cq A x es B y fs C z,
  coefficient_path a cq A x es B y -> coefficient_path a cq B y fs C z ->
  coefficient_path a cq A x (es ++ fs) C z.
Proof.
  intros * [One Front] [Two Back]. split;[exact (terms_join _ _ _ _ _ _ _ _ _ _ One Two)|].
  intro LeafAt. destruct (Front LeafAt) as [[Steps Next]|Found];[|now right].
  destruct (Back Next) as [[More Last]|(pre & p & Prefix & Access)].
  - left. exact (conj (NativeUnrTableArguments.walks_together _ _ _ Steps _ _ More) Last).
  - right. exists (es ++ pre),p. split;[|exact Access].
    exact (NativeUnrTableArguments.walks_together _ _ _ Steps _ _ Prefix).
Qed.

Lemma coefficient_here : forall a cq full x es last y,
  (read_table (memory (blocks full)) cq = Some Leaf -> coefficient_access a x) ->
  terms_run a cq full x es last y -> coefficient_path a cq full x es last y.
Proof.
  intros * First Path. split;[exact Path|]. intro Empty.
  right. exists [],x. split;[constructor|exact (First Empty)].
Qed.

(* Host steps following a subscript use the clock, value and store
   selected by the source. Keep the table rows between calls without
   requiring equal node addresses at different dispatch sites. *)
Local Abbreviation point := NativeUnrBufferEndpoint.point.
Local Abbreviation running := NativeUnrBufferHost.PRunning.
Definition settled_sum a cq full (y : point) :=
  match snd (snd y) with
  | running _ _ own h =>
    exists t, read_table (memory (blocks full)) cq = Some t /\
      fetch (memory (visible own h)) (at_cell a) = Some (map_value T_terms (rows t))
  | _ => False
  end.

Inductive coefficient_flow (a cq : nat) : hstore -> point -> hstore -> point -> Prop :=
| FlowClient : forall full x es y, host_walk x es y -> coefficient_flow a cq full x full y
| FlowJoin : forall A x B y C z,
    coefficient_flow a cq A x B y -> coefficient_flow a cq B y C z -> coefficient_flow a cq A x C z
| FlowAdd : forall E sigma own h k K q ix t keys g saved N f r tree next_keys gen physical reqs first last y,
    let p := at_cell a in let start := visible own h in
    let x := ((E,(sigma,running (Invoke 138 [RLoc p;RLoc q] k) K own h)) : point) in
    let back := response_point E sigma own (at_clock saved f) k K r 0 in
    read_table (memory (blocks first)) cq = Some t ->
    coefficient_at a (rows t) x -> (exists seq, rows t = enc_terms seq) ->
    indexed t keys -> map_at T_terms (rows t) g start p ->
    fetch (memory start) q = Some (V_index ix) -> fits_index ix ->
    term_saved own h saved (memory start) N p g gen tree ->
    term_change E (next start) p g t keys ix false f tree next_keys gen physical r reqs ->
    (match r with
     | Normal _ => exists events l v, host_walk back events y /\
         effects events = [ChangeCell false l v] /\ settled_sum a cq last y
     | Thrown _ => y = back /\ read_table (memory (blocks last)) cq = Some t
     end) ->
    coefficient_flow a cq first x last y
| FlowScan : forall full x last y t,
    read_table (memory (blocks full)) cq = Some t ->
    coefficient_at a (rows t) x ->
    (exists E sigma own h k K, x = (E,(sigma,running (Invoke 133 [RLoc (at_cell a)] k) K own h))) ->
    coefficient_flow a cq full x last y.

Definition coefficient_course a cq before x es after y :=
  coefficient_path a cq before x es after y /\ coefficient_flow a cq before x after y.

Lemma coefficient_local : forall a cq full x es y,
  host_walk x es y -> coefficient_course a cq full x es full y.
Proof.
  intros * Run. split;[exact (coefficient_client _ _ _ _ _ _ Run)|exact (FlowClient _ _ _ _ _ _ Run)].
Qed.

Lemma coefficient_append : forall a cq A x es B y fs C z,
  coefficient_course a cq A x es B y -> coefficient_course a cq B y fs C z ->
  coefficient_course a cq A x (es ++ fs) C z.
Proof.
  intros * [One Front] [Two Back].
  exact (conj (coefficient_join _ _ _ _ _ _ _ _ _ _ One Two) (FlowJoin _ _ _ _ _ _ _ _ Front Back)).
Qed.

Lemma running_view : forall i tau own h cmd K s,
  client_at i (at_host i tau own h cmd K) (tau,Running cmd K s) -> visible own h = s.
Proof. intros * ([_ Base] & _). cbn [snd] in Base. inversion Base. reflexivity. Qed.

Definition term_path := nat -> nat -> hstore -> NativeUnrBufferEndpoint.point ->
  list event -> hstore -> NativeUnrBufferEndpoint.point -> Prop.

Definition path_client (R : term_path) := forall a cq full x es y,
  host_walk x es y -> R a cq full x es full y.

Definition path_join (R : term_path) := forall a cq A x es B y fs C z,
  R a cq A x es B y -> R a cq B y fs C z -> R a cq A x (es ++ fs) C z.

(* Member temporaries are gone at receipt. Keep the suspended locals
   and take the blocks and the request counters from the returned store. *)
Definition taken_back A h := HStore (client h) A (blocks h) (operation h) (asked h).

Definition term_ready_on (R : term_path) i u sigma own K M a cq gq ret origin initial before (post : list (nat * Z) -> Prop) :=
  exists es events h f full t keys g rs r,
    let target := (sigma,step_finish ret K (State (update a (table_cell g rs) M) f) r) in
    natural_table T_terms full cq gq t keys /\ rows t = enc_terms rs /\ rows_fit rs /\
    StronglySorted (fun x y => fst x < fst y) rs /\
    (match r with Normal CNext => post rs | Normal c => c = sum_report | Thrown _ => True end) /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    R a cq before initial events full (step_client i sigma own h ret K r) /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i (step_client i sigma own h ret K r) target.

Definition term_ready := term_ready_on terms_run.

Lemma finish_term_on : forall R, path_join R -> path_client R ->
  forall i u sigma own K M a cq gq ret origin initial before (post : list (nat * Z) -> Prop)
    full t keys g rs pre prefix h f n z (r : ending bool),
  let L := update a (table_cell g rs) M in
  let F := Automatic n :: K in let s := State (product_heap n z L) f in
  let cont := fun _ : rv => sum_return ret (match r with Normal b => b | _ => false end) in
  let prior := match r with Normal _ => Normal (RVal VUnit) | Thrown e => Thrown e end in
  let point := response_point (actual i) sigma own h cont F prior 0 in
  let now := (sigma,ends cont F s prior) in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  StronglySorted (fun x y => fst x < fst y) rs ->
  (r = Normal true -> post rs) -> NativeUnrTableStack.charged (actual i) r (requests pre) ->
  R a cq before initial prefix full point -> requests prefix = requests pre ->
  through_call i origin (table_reply i u) pre now -> client_at i point now ->
  term_ready_on R i u sigma own K M a cq gq ret origin initial before post.
Proof.
  intros R Join Client. intros * Table Rows Fit Sorted Ok Cost Walk Free Trace At.
  set (result := computation_end (actual i) f r).
  set (out := State L (end_clock f r)).
  assert (Exit : passage (actual i) (end_reqs f r) (snd now)
    (ends (sum_resumed ret result) K out (sum_reply result))).
  { pose proof (retire_scaled (actual i) ret K L n z f r) as Path.
    destruct r; exact Path. }
  destruct (response_progress i origin pre u sigma own h cont F (product_heap n z L) f prior
    (sum_resumed ret result) K out (sum_reply result) _ Trace At Exit)
    as (es & events & last & Paid & Bill & Steps & Together & End).
  exists (pre ++ es),(prefix ++ events),last,(end_clock f r),full,t,keys,g,rs,result.
  split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|]. split; [exact Sorted|].
  split.
  { unfold result,computation_end. destruct r as [[|]|err]; [now apply Ok| |exact I].
    destruct (serve _ _ _ _); [exact I|reflexivity]. }
  split.
  { unfold result,computation_end. destruct r as [[|]|err].
    - intros e Bad. discriminate.
    - apply paid_tail. rewrite Paid. destruct (serve (actual i) f 0 report_need) as [denied|] eqn:Serve.
      + intros e Eq _. injection Eq as <-. do 3 eexists. split; [left; reflexivity|exact Serve].
      + intros e Bad. discriminate.
    - intros e Eq Storage. injection Eq as <-. destruct (Cost err eq_refl Storage) as (c & j & ask & Told & Rejected).
      exists c,j,ask. split; [unfold requests; rewrite flat_map_app; apply in_or_app; now left|exact Rejected]. }
  pose proof (Join _ _ _ _ _ _ _ _ _ _ Walk (Client _ _ _ _ _ _ Steps)) as All.
  split; [destruct result; exact All|]. split.
  - apply charges_app; [exact Free|now rewrite Paid].
  - destruct result; exact (conj Together End).
Qed.

Lemma finish_term : forall i u sigma own K M a cq gq ret origin initial before (post : list (nat * Z) -> Prop)
    full t keys g rs pre prefix h f n z (r : ending bool),
  let L := update a (table_cell g rs) M in
  let F := Automatic n :: K in let s := State (product_heap n z L) f in
  let cont := fun _ : rv => sum_return ret (match r with Normal b => b | _ => false end) in
  let prior := match r with Normal _ => Normal (RVal VUnit) | Thrown e => Thrown e end in
  let point := response_point (actual i) sigma own h cont F prior 0 in
  let now := (sigma,ends cont F s prior) in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  StronglySorted (fun x y => fst x < fst y) rs ->
  (r = Normal true -> post rs) -> NativeUnrTableStack.charged (actual i) r (requests pre) ->
  terms_run a cq before initial prefix full point -> requests prefix = requests pre ->
  through_call i origin (table_reply i u) pre now -> client_at i point now ->
  term_ready i u sigma own K M a cq gq ret origin initial before post.
Proof. exact (finish_term_on terms_run terms_join terms_client). Qed.

(* An entire iteration in the inner loop of Checker::contradiction,
   starting at the structured binding and ending outside the lifetime of
   scaled. Only the table cell can differ in the caller's heap. *)
Theorem checked_term : forall i u sigma own h K M n pos ix c ty a sum this ct m d v x y ret
    full cq gq t keys g rs prefix start acc,
  let env := sum_env pos ix c ty a sum this in
  let body := sum_term env ct m d ret in
  let initial := at_host i sigma own h body K in
  let origin := (sigma,Running body K (State M n)) in
  let post := fun rows => exists out, checked_terms y (prefix ++ [(v,x)]) start = Some out /\
                                      tabulates rows out in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  lookup a M = Some (table_cell g rs) -> tabulates rs acc -> checked_terms y prefix start = Some acc ->
  fetch M d = Some (VPair (V_index v) (V_wide x)) -> fetch M m = Some (V_wide y) ->
  fits_index v -> NativeKernelObjects.fits_wide x -> NativeKernelObjects.fits_wide y ->
  client_at i initial origin -> term_ready_on coefficient_course i u sigma own K M a cq gq ret origin initial full post.
Proof.
  intros i u sigma own h K M n pos ix c ty a sum this ct m d v x y ret [C D [B b] op part]
    cq gq t keys g rs prefix start acc env body initial origin post Table Rows Fit At Tab Prev Pair Mul V X Y Here.
  pose proof (running_below _ _ _ _ _ _ _ _ Here) as Low.
  assert (Apart : a <> n) by (apply Nat.lt_neq; exact (Low a _ At)).
  assert (Before : through_call i origin (table_reply i u) [] origin).
  { apply keep_course; [constructor|intros [Bad|Bad]; discriminate]. }
  set (z := NativeCxxInteger.convert (KI 128) (x*y)).
  set (cmd := if wide (x*y)%Z then add_scaled env ct m d n ret else scaled_failure ret).
  set (F := Automatic n :: K). set (N := product_heap n z M). set (f := product_clock n).
  destruct (client_progress i origin [] u sigma own h body K M n (fun _ => cmd) F (State N f)
    (Normal (RVal VUnit)) [] Before Here
    (scale_term (actual i) M n pos ix c ty a sum this ct m d v x y ret K Low Pair Mul X Y))
    as (pre & first & held & Free & FFree & Walk & Trace & Linked).
  set (start_heap := HStore C D (State B b) op part) in *.
  pose proof (coefficient_local a cq start_heap _ _ _ Walk) as Open.
  pose proof (eq_trans FFree (eq_sym Free)) as Paid.
  pose proof (NativeUnrTableSites.update_same _ _ _ At) as Same.
  unfold cmd in *. destruct (wide (x*y)%Z) eqn:Product.
  2: { eapply (finish_term_on coefficient_course coefficient_append coefficient_local
    i u sigma own K M a cq gq ret origin initial start_heap post
         _ t keys g rs pre first held f n z (Normal false) Table Rows Fit (proj1 Tab)).
       - discriminate.
       - intros e Bad. discriminate.
       - exact Open.
       - exact Paid.
       - rewrite Same. exact Trace.
       - rewrite Same. exact Linked. }
  assert (Scaled : z = (x*y)%Z) by exact (NativeCxxInteger.convert_in_kind _ _ Product).
  assert (Map : map_at T_terms (rows t) g (State N f) (at_cell a)).
  { rewrite Rows. exists (coefficient_table rs). split.
    - cbn [N product_memory memory root at_cell lookup]. rewrite (proj2 (Nat.eqb_neq _ _) Apart). exact At.
    - split; [left|]; reflexivity. }
  assert (Key : fetch N (variable_field d) = Some (V_index v)).
  { unfold N,product_memory. rewrite NativeCxxLogic.fetch_there by
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Pair Low)).
    exact (NativeCxxLogic.fetch_member _ _ F_first _ _ Pair eq_refl). }
  pose proof (natural_blocks _ _ (HStore (State [] f) (State N f) (State B b) op part) _ _ _ _
    eq_refl Table) as Ready.
  set (scope := term_scope env ct m d).
  assert (Bind : coefficient_bindings (with_scaled scope (at_cell n)) (at_cell a) (variable_field d))
    by (exists ty,RAny; now split).
  assert (Read : fetch N (at_cell n) = Some (V_wide z)) by apply NativeCxxLogic.fetch_here.
  assert (Zfit : NativeKernelObjects.fits_wide z).
  { rewrite Scaled. exact (proj1 (NativeKernelLinear.wide_in_kind _) Product). }
  pose proof (running_view _ _ _ _ _ _ _ Linked) as View.
  pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))) as Seen.
  change (read_table (memory (blocks start_heap)) cq = Some t) in Seen.
  assert (Current : coefficient_at a (rows t) (at_host i sigma own held (add_scaled env ct m d n ret) F)).
  { unfold coefficient_at;cbn [snd]. rewrite View.
    split;[exact (map_fetch _ _ _ _ _ Map)|].
    right. exists scope,(variable_field d),(at_cell n),sum_kind,None,(left_scaled ret),v,z.
    split;[exact (combine_invoke sum_kind None (with_scaled scope (at_cell n)) (fun _ => done CNext)
      (left_scaled ret) _ _ Bind)|].
    exact (conj Bind (conj eq_refl (conj (not_eq_sym Apart)
      (conj Key (conj V (conj Read Zfit)))))). }
  assert (Access : read_table (memory (blocks start_heap)) cq = Some Leaf ->
      coefficient_access a (at_host i sigma own held (add_scaled env ct m d n ret) F)).
  { intro Empty. rewrite Empty in Seen. injection Seen as Eq. rewrite <- Eq in Current. exact Current. }
  destruct (combine_turn i u D sigma own held F N f B b op part cq gq t keys g rs a scope
    (variable_field d) (at_cell n) sum_kind None (left_scaled ret) v z acc Ready Map Rows Tab Bind
    eq_refl (not_eq_sym Apart) Key V Read Zfit Linked)
    as (mem & physical & es & fs & saved & U & j & r & tree & names & gen &
      Loan & Segment & Safe & SameCost & Part & AtNext & Cost & Store & Change & Tbl & Next & Case).
  set (cont := after_coefficient sum_kind None (with_scaled scope (at_cell n))
      (fun _ => done CNext) (left_scaled ret)).
  assert (Called : add_scaled env ct m d n ret =
      Invoke 138 [RLoc (at_cell a);RLoc (variable_field d)] cont)
    by exact (combine_invoke _ _ _ _ _ _ _ Bind).
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 Table))))) as Index.
  assert (Turn : forall last target,
     (match r with
      | Normal _ => exists events l v0, host_walk
          (response_point (actual i) sigma own (at_clock saved j) cont F r 0) events target /\
          effects events = [ChangeCell false l v0] /\ settled_sum a cq last target
      | Thrown _ => target = response_point (actual i) sigma own (at_clock saved j) cont F r 0 /\
          read_table (memory (blocks last)) cq = Some t
      end) ->
      coefficient_flow a cq start_heap (at_host i sigma own held (add_scaled env ct m d n ret) F) last target).
  { intros last target After. rewrite Called in Current |- *.
    refine (FlowAdd a cq (actual i) sigma own held cont F (variable_field d) v t keys g saved U j
      r tree names gen physical (requests fs) start_heap last target Seen Current (ex_intro _ rs Rows) Index _ _ V _ _ After);
      rewrite View;assumption. }
  destruct r as [loc|err].
  2: { destruct Case as [Denied ->].
       assert (Unchanged : tree = t /\ names = keys) by (inversion Change; now split).
       destruct Unchanged as [-> ->].
       eapply (finish_term_on coefficient_course coefficient_append coefficient_local
    i u sigma own K M a cq gq ret origin initial start_heap post
         (taken_back D mem) t keys g rs (pre ++ es) (first ++ fs) (at_clock saved j) j n z (Thrown err)
         Tbl Rows Fit (proj1 Tab)).
       - discriminate.
       - apply paid_tail. rewrite <- SameCost. intros e Eq Storage. injection Eq as <-. exact (Cost err eq_refl Storage).
       - exact (coefficient_append _ _ _ _ _ _ _ _ (taken_back D mem) _ Open
           (conj (coefficient_here _ _ _ _ _ (taken_back D mem) _ Access (conj Segment Loan)) (Turn (taken_back D mem) _ (conj eq_refl (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Tbl)))))))).
       - apply charges_app; assumption.
       - rewrite Same. apply keep_course; [eapply course_app; [exact (proj1 Trace)|exact (proj1 Part)]
         |intros [Bad|Bad]; discriminate].
       - rewrite Same. exact AtNext. }
  destruct Case as (cell & updated & L & more & events & after &
    Entry & Eq & Slot & WriteBack & Both & Bill & Together & End & PaidSteps & Single & Put & Write & New & Mp & Data & Live & ReadBack & Valid).
  destruct (coefficient_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Index Rows Tab) as [_ EntryRows].
  pose proof (coefficient_heap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Apart At Tab Store Next EntryRows Write)
    as Shape.
  rewrite Shape in Together,End.
  set (ok := wide (coeff_at v acc + z)%Z).
  eapply (finish_term_on coefficient_course coefficient_append coefficient_local
    i u sigma own K M a cq gq ret origin initial start_heap post (taken_back D updated) _ names gen _
    (pre ++ (es ++ more)) (first ++ (fs ++ events)) after _ n z (Normal ok)
    New Data (fitted_coefficient _ _ _ _ Tab Fit V) (row_set_sorted _ _ _ (proj1 Tab))).
  - intro Yes. injection Yes as Good. exists (add_coeff v z acc). split.
    + rewrite Scaled,Z.mul_comm. eapply checked_terms_snoc; [exact Prev|].
      apply checked_madd_kinds; [exact Product|]. unfold ok in Good. now rewrite Scaled in Good.
    + exact (Valid Good).
  - intros e Bad. discriminate.
  - refine (coefficient_append _ _ _ _ _ _ _ _ (taken_back D updated) _ Open
      (conj (coefficient_here _ _ _ _ _ (taken_back D updated) _ Access (conj Both WriteBack)) (Turn _ _ _))).
    eexists _,_,_. split;[exact PaidSteps|]. split;[exact Single|].
    unfold settled_sum. cbn [snd]. rewrite (running_view _ _ _ _ _ _ _ End).
    eexists. split;[exact (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 New))))|].
    rewrite <- Shape. exact (map_fetch _ _ _ _ _ Mp).
  - apply charges_app; assumption.
  - apply keep_course; [eapply course_app; [exact (proj1 Trace)|exact (proj1 Together)]
    |intros [Bad|Bad]; discriminate].
  - exact End.
Qed.
