(* Checker::contradiction. The rank selected by the native tree and
   the certificate's ordered accumulator refer to the same coefficient. *)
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
From CppL Require Import NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps NativeUnrTableSubtractResult.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
From CppL Require NativeUnrTablePathSingleton.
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
Local Abbreviation term_need := ([Row (i_key T_terms) (i_value T_terms)]).


Lemma coefficient_rank : forall rs keys v j hit,
  map fst (enc_terms rs) = map (fun u => V_index u) keys ->
  StronglySorted (fun x y => fst x < fst y) rs -> stands keys v j hit ->
  rows_before v rs = j /\ row_found v rs = hit.
Proof.
  induction rs as [|[u w] rs IH]; intros [|k keys] v j hit Index Sorted Rank;
    cbn [enc_terms map fst] in Index; try discriminate.
  - destruct Rank as (Size & _ & Found). cbn [List.length] in Size.
    destruct j; [destruct hit; [discriminate|now split]|lia].
  - injection Index as Eq Tail. apply Nat2Z.inj in Eq. subst k.
    rewrite rows_before_cons, row_found_cons.
    destruct Rank as (Size & Pre & Found). destruct j as [|j].
    + pose proof (sorted_after _ _ _ Sorted) as Rest.
      destruct hit.
      * injection Found as ->. rewrite Nat.ltb_irrefl,Nat.eqb_refl,rows_before_after; [now split|].
        intros a b InRow. apply Nat.lt_le_incl. exact (Rest a b InRow).
      * assert (Bound : v < u) by exact (Forall_inv Found).
        rewrite (proj2 (Nat.ltb_ge _ _) (Nat.lt_le_incl _ _ Bound)).
        rewrite (proj2 (Nat.eqb_neq u v) ltac:(lia)).
        rewrite rows_before_after, row_found_after; [now split| |];
          intros a b InRow; specialize (Rest _ _ InRow); lia.
    + assert (Bound : u < v) by exact (Forall_inv Pre).
      rewrite (proj2 (Nat.ltb_lt _ _) Bound), (proj2 (Nat.eqb_neq u v) ltac:(lia)).
      destruct (IH keys v j hit Tail (proj1 (StronglySorted_inv Sorted))
        (conj (le_S_n _ _ Size) (conj (Forall_inv_tail Pre) Found))) as [Before Hit].
      rewrite Before,Hit. now split.
Qed.

Lemma coefficient_entry : forall E c p g t keys v f t' keys' g' physical a reqs rs acc,
  term_change E c p g t keys v false f t' keys' g' physical (Normal a) reqs ->
  indexed t keys -> rows t = enc_terms rs -> tabulates rs acc ->
  a = RLoc (referenced_term p g' (rows_before v rs)) /\
  rows t' = enc_terms (NativeKernelCertificate.row_set v (coeff_at v acc) rs).
Proof.
  intros * Change Index Rows Tab.
  pose proof (proj1 Tab) as Sorted. unfold indexed in Index. rewrite Rows in Index.
  destruct (tabulates_found _ _ v Tab) as (x & Place & Value). rewrite Value.
  inversion Change as [j b Rank At |j b t1 Rank Serve Put Cells At| | |]; subst.
  - destruct (coefficient_rank _ _ _ _ _ Index Sorted Rank) as [Before Hit].
    rewrite Before. split; [reflexivity|]. destruct Place as [[_ Present]|[Miss _]]; [|congruence].
    now rewrite (row_set_same _ _ _ Sorted Present).
  - destruct (coefficient_rank _ _ _ _ _ Index Sorted Rank) as [Before Miss].
    rewrite Before. split; [reflexivity|]. destruct Place as [[Hit _]|[_ Zero]]; [congruence|].
    rewrite Zero,Put,Rows,<- Before. exact (insert_rows _ _ Miss Sorted).
Qed.

Lemma coefficient_written : forall v rs acc y j xs,
  tabulates rs acc -> rows_before v rs = j ->
  enc_terms xs = enc_terms (NativeKernelCertificate.row_set v (coeff_at v acc) rs) ->
  enc_terms (NativeCxxMaps.replace_at j (v,y) xs) = enc_terms (NativeKernelCertificate.row_set v y rs).
Proof.
  intros * Tab <- Rows. pose proof (proj1 Tab) as Sorted.
  pose proof (row_set_at v (coeff_at v acc) rs Sorted) as At.
  pose proof (list_set_rows _ _ _ _ y At) as Write.
  rewrite (set_row_set _ _ _ _ Sorted) in Write.
  rewrite NativeCxxMaps.list_set_replace in Write.
  - rewrite <- NativeKernelLinear.replace_terms,Rows. now injection Write.
  - unfold coefficient_rows. rewrite map_length. apply nth_error_Some. now rewrite At.
Qed.

Local Abbreviation index_of v rs := (rows_before v rs).
Local Abbreviation entry_at p g v rs := (referenced_term p g (index_of v rs)).
Local Abbreviation wide z := (NativeCxxInteger.in_kind (KI 128) z).

Theorem held_addition : forall E c p g t keys v f t' keys' g' physical a reqs rs full cq gq M acc,
  term_change E c p g t keys v false f t' keys' g' physical (Normal a) reqs ->
  indexed t keys -> rows t = enc_terms rs -> tabulates rs acc ->
  natural_table T_terms full cq gq t' keys' -> map_at T_terms (rows t') g' (State M f) p ->
  own_object p -> NativeCxxLogic.below f M ->
  exists b, let dest := entry_at p g' v rs in let x := coeff_at v acc in
    a = RLoc dest /\ physical = Normal (HLoc (mapped_spot b)) /\
    nth_error (cells t') (index_of v rs) = Some b /\
    spot_fetch full (mapped_spot b) = Some (V_wide x) /\ fetch M dest = Some (V_wide x) /\
    forall arg y, NativeCxxLogic.gives M arg (V_wide y) -> NativeKernelObjects.fits_wide y ->
    let z := NativeCxxInteger.convert (KI 128) (x+y) in
    let adjusted := remapped b (V_wide z) t' in
    exists saved N,
      table_path E 424 [a;arg] (State M f) [] (State N (S (S f)))
        (Normal (RVal (VBool (wide (x+y)%Z)))) /\
      spot_assign false full (mapped_spot b) (V_wide z) = Some saved /\
      assign false M dest (V_wide z) = Some N /\
      natural_table T_terms saved cq gq adjusted keys' /\
      map_at T_terms (rows adjusted) g' (State N (S (S f))) p /\
      rows adjusted = enc_terms (NativeKernelCertificate.row_set v z rs) /\
      spot_fetch saved (mapped_spot b) = Some (V_wide z) /\ fetch N dest = Some (V_wide z) /\
      (wide (x+y)%Z = true -> tabulates (NativeKernelCertificate.row_set v z rs) (add_coeff v y acc)).
Proof.
  intros * Change Index Rows Tab Table Mp Own Low.
  destruct (coefficient_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Index Rows Tab) as [Addr Entries].
  destruct (held_arithmetic false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Index Rows Table Mp Own Low)
    as (j & b & x & xs & Entry & Eq & Slot & Rank & Enc & Row & Phys & Read & Add).
  assert (J : j = rows_before v rs).
  { rewrite Addr in Entry. unfold referenced_term,NativeUnrSource.row_at,NativeCxxValue.member in Entry.
    cbn [NativeCxxValue.path] in Entry. injection Entry as Spot.
    apply app_inv_tail in Spot. apply app_inv_head in Spot. now injection Spot. }
  subst j.
  assert (X : x = coeff_at v acc).
  { rewrite Entries,(NativeKernelLinear.nth_terms _ _ _ (row_set_at v (coeff_at v acc) rs (proj1 Tab))) in Row.
    cbn [fst snd] in Row. now injection Row. }
  subst x. exists b. split; [exact Addr|]. split; [exact Eq|]. split; [exact Slot|].
  split; [exact Phys|]. split; [exact Read|]. intros arg y Arg Fit z adjusted.
  destruct (Add arg y Arg Fit) as (saved & N & Call & Write & Put & Tbl & Next & Data & _ & Actual & Logical).
  exists saved,N. split; [exact Call|]. split; [exact Write|]. split; [exact Put|].
  split; [exact Tbl|]. split; [exact Next|]. split.
  - change (rows adjusted = enc_terms (NativeCxxMaps.replace_at (index_of v rs) (v,z) xs)) in Data.
    rewrite Data. apply coefficient_written with (acc := acc); [exact Tab|reflexivity|now rewrite <- Enc].
  - split; [exact Actual|]. split; [exact Logical|]. intro Safe.
    unfold z. rewrite (NativeCxxInteger.convert_in_kind _ _ Safe). apply tabulates_add,Tab.
Qed.

Definition checker_scope := Scope ["Checker::";""] "Checker" "kernel/src/certificate.cpp" [].
Definition combine_tail := Eval vm_compute in
  match kernel_function 317 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq
        (SFor _ _ _ (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq
          (SForRange _ _ _ (SBlock (SSeq _ (SSeq _ tail)))) _)))))) _))))) => tail
    | _ => SSkip end
  | _ => SSkip end.
Definition combine_guard := Eval vm_compute in match combine_tail with SSeq _ s => s | _ => SSkip end.
Definition combine_run kind cur env :=
  NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables kernel_marks
    checker_scope kind cur env.
Definition coefficient_bindings env p q := exists ty tq,
  assoc "coefficients" env = Some (LObj ty p) /\ assoc "variable" env = Some (LRef tq q).
Definition after_coefficient kind cur env k ret r :=
  NativeUnrSource.declare kernel_names kernel_layout kernel_marks checker_scope
    (TyRef (TyName "Wide" [])) "value" r env
    (fun scope => combine_run kind cur scope combine_guard k) ret.

Lemma coefficient_site : exists f,
  kernel_function 317 = Some f /\ scope_of f = checker_scope /\
  combine_tail = SSeq
    (SDecl (TyRef (TyName "Wide" [])) "value"
      (IEq (EIndex (EId "coefficients" []) (EId "variable" [])))) combine_guard /\
  NativeUnrMarks.table_here kernel_marks checker_scope (EId "coefficients" []) = true.
Proof.
  let decl := eval vm_compute in (kernel_function 317) in
  let code := match decl with Some ?f => f end in
  exists code. vm_compute. repeat split.
Qed.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry.

Lemma combine_invoke : forall kind cur env k ret p q, coefficient_bindings env p q ->
  combine_run kind cur env combine_tail k ret =
  Invoke 138 [RLoc p;RLoc q] (after_coefficient kind cur env k ret).
Proof.
  intros * (ty & tq & P & Q).
  destruct coefficient_site as (_ & _ & _ & Tail & Mark).
  rewrite Tail. unfold combine_run. cbn [NativeUnrSource.exec_stmt NativeUnrSource.eval].
  unfold NativeUnrSource.variable_named,NativeUnrSource.object_class. rewrite P,Q.
  change ("coefficients" =? "std::is_same_v")%string with false.
  change ("variable" =? "std::is_same_v")%string with false.
  change (is_reference (TyRef (TyName "Wide" []))) with true.
  change (NativeUnrMarks.declared_class kernel_marks checker_scope "coefficients") with (@None string).
  cbn [sequel done]. rewrite Mark. unfold NativeUnrSource.table_call.
  change (NativeUnrSource.forms [RLoc q]) with [false].
  rewrite (proj1 subtract_entries). reflexivity.
Qed.

Definition with_scaled env s := ("scaled", LObj (RInt (KI 128)) s) :: env.
Definition overflow := "the combination overflows the core's integers".
Definition combine_next kind (k : control -> command) ok :=
  if ok : bool then k CNext
  else Acquire [Text (String.length overflow)]
    (then_ (then_ (NativeUnrSource.finish kernel_layout kind (RVal (VUnexpected (VStr overflow))))
                  (done CNext)) (done CNext) k).

Local Opaque NativeCxxInteger.convert.
Lemma addition_steps : forall {D : Type} (ask : nat -> nat -> list need -> list D)
    (write : bool -> place -> NativeCxxValue.value -> list D) E M n kind cur env ret K p s g j x y N,
  let d := referenced_term p g j in
  assoc "std::unexpected" env = None -> fetch M d = Some (V_wide x) -> fetch M s = Some (V_wide y) ->
  NativeKernelObjects.fits_wide y ->
  let writes := write false d (V_wide (NativeCxxInteger.convert (KI 128) (x+y))) in
  (forall k F, @following ClientOnly D ask write E writes
    (Running (Invoke 424 [RLoc d;RVal (V_wide y)] k) F (State M (S n)))
    (ends k F (State N (S (S (S n)))) (Normal (RVal (VBool (wide (x+y)%Z)))))) ->
  @following ClientOnly D ask write E writes (Running (after_coefficient kind cur (with_scaled env s) (fun _ => done CNext) ret (RLoc d)) K (State M n))
    (Running (combine_next kind ret (wide (x+y)%Z)) K (State N (S (S (S n))))).
Proof.
  intros * Std Dest Coeff Fit writes Add.
  expose_source. eapply (seen_pass_peek ask write); [exact Dest|reflexivity|].
  expose_source. apply (seen_pass_order ask write). intro digit. cbv beta. binary_arguments.
  expose_source. eapply (seen_pass_load ask write); [exact Coeff|reflexivity|reflexivity|].
  expose_source.
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Fit)).
  lazymatch goal with |- following _ _ _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 424%positive end.
  rewrite <- (app_nil_r writes).
  eapply (seen_passage_join ask write _ _ _ _ [] _ (Add _ _)).
  cbn [ends]. destruct (wide (x+y)%Z) eqn:Safe.
  - expose_source. apply (seen_resting ask write).
  - expose_source.
    change (assoc "std::unexpected" (("value", LRef (RInt (KI 128)) d) :: with_scaled env s))
      with (assoc "std::unexpected" env).
    rewrite Std. expose_source. apply (seen_resting ask write).
Qed.


Lemma after_addition : forall E M n kind cur env ret K p s g j x y N,
  let d := referenced_term p g j in
  assoc "std::unexpected" env = None -> fetch M d = Some (V_wide x) -> fetch M s = Some (V_wide y) ->
  NativeKernelObjects.fits_wide y ->
  table_path E 424 [RLoc d;RVal (V_wide y)] (State M (S n)) [] (State N (S (S (S n))))
    (Normal (RVal (VBool (wide (x+y)%Z)))) ->
  passage E [] (Running (after_coefficient kind cur (with_scaled env s) (fun _ => done CNext) ret (RLoc d)) K (State M n))
    (Running (combine_next kind ret (wide (x+y)%Z)) K (State N (S (S (S n))))).
Proof. exact (addition_steps (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

(* In the inner loop of contradiction, [] can itself fail before add
   starts. On success both writes address the same node, even when add
   reports overflow and the next statement constructs a diagnostic. *)
Theorem combine_turn : forall i u (A : state) sigma own h K M c B m op part cq gq t keys g rs
    a env q s kind cur ret v y acc,
  let stored := HStore (State [] c) (State M c) (State B m) op part in
  let p := at_cell a in let scope := with_scaled env s in
  let body := combine_run kind cur scope combine_tail (fun _ => done CNext) ret in
  let initial := at_host i sigma own h body K in
  let origin := (sigma,Running body K (State M c)) in
  natural_table T_terms stored cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  rows t = enc_terms rs -> tabulates rs acc ->
  coefficient_bindings scope p q -> assoc "std::unexpected" env = None -> root s <> a ->
  fetch M q = Some (V_index v) -> fits_index v ->
  fetch M s = Some (V_wide y) -> NativeKernelObjects.fits_wide y ->
  client_at i initial origin ->
  exists full physical es fs saved N f r t' keys' g',
    let cont := after_coefficient kind cur scope (fun _ => done CNext) ret in
    let ready := response_point (actual i) sigma own (at_clock saved f) cont K r 0 in
    let target := (sigma,ends cont K (State N f) r) in
    walk (bool * segment)%type event loan_step
      (false,AtClient (Site p cq A (State B m) op part) initial) fs
      (match r with Normal _ => true | Thrown _ => false end,AtClient (loan_site p cq A full) ready) /\
    physical_path initial fs ready /\ Forall defined fs /\ requests fs = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i ready target /\
    NativeUnrTableStack.charged (actual i) r (requests fs) /\
    term_saved own h saved M N p g g' t' /\
    term_change (actual i) c p g t keys v false f t' keys' g' physical r (requests fs) /\
    natural_table T_terms full cq gq t' keys' /\ map_at T_terms (rows t') g' (State N f) p /\
    match r with
    | Thrown e => serve (actual i) c 0 term_need = Some e /\ N = M
    | Normal loc =>
      exists b updated L more events after,
        let x := coeff_at v acc in let z := NativeCxxInteger.convert (KI 128) (x+y) in
        let dest := entry_at p g' v rs in let adjusted := remapped b (V_wide z) t' in
        let cmd := combine_next kind ret (wide (x+y)%Z) in
        let last := at_host i sigma own after cmd K in
        let final := (sigma,Running cmd K (State L (S (S (S f))))) in
        loc = RLoc dest /\ physical = Normal (HLoc (mapped_spot b)) /\
        nth_error (cells t') (index_of v rs) = Some b /\
        walk (bool * segment)%type event loan_step
          (false,AtClient (Site p cq A (State B m) op part) initial) (fs ++ events)
          (false,AtClient (loan_site p cq A updated) last) /\
        physical_path initial (fs ++ events) last /\ requests (fs ++ events) = requests (es ++ more) /\
        through_call i origin (table_reply i u) (es ++ more) final /\ client_at i last final /\
        walk NativeUnrBufferEndpoint.point event non_table_step ready events last /\
        effects events = [ChangeCell false dest (V_wide z)] /\
        spot_assign false full (mapped_spot b) (V_wide z) = Some updated /\
        assign false N dest (V_wide z) = Some L /\
        natural_table T_terms updated cq gq adjusted keys' /\
        map_at T_terms (rows adjusted) g' (State L (S (S (S f)))) p /\
        rows adjusted = enc_terms (NativeKernelCertificate.row_set v z rs) /\
        spot_fetch updated (mapped_spot b) = Some (V_wide z) /\ fetch L dest = Some (V_wide z) /\
        (wide (x+y)%Z = true -> tabulates (NativeKernelCertificate.row_set v z rs) (add_coeff v y acc))
    end.
Proof.
  intros i u A sigma own h K M c B m op part cq gq t keys g rs a env q s kind cur ret v y acc
    stored p scope body initial origin Table Map Rows Tab Bind Std Other Key Fit Scaled FitY At.
  unfold origin,initial,body in *. rewrite (combine_invoke _ _ _ _ _ _ _ Bind) in At |- *.
  set (cont := after_coefficient kind cur scope (fun _ => done CNext) ret) in *.
  assert (Own : own_object p) by (split; [reflexivity|constructor]).
  destruct (term_segment i u A sigma own h cont K M c B m op part cq gq t keys g p q v false
    Table Map Own Key Fit ltac:(discriminate) At)
    as (full & physical & es & fs & saved & N & f & r & t' & keys' & g' &
        Seg & Safe & Same & Alike & Autos & Later & Op & Part & Clock & Time & Cost & Through & Back &
        Tbl & Last & Store & Change).
  pose proof (physical_member _ _ _ _ _ Seg) as Walk.
  exists full,physical,es,fs,saved,N,f,r,t',keys',g'.
  pose proof (loan_member _ _ _ _ _ Seg) as Loan.
  split; [destruct r;exact Loan|]. split; [exact Walk|]. split; [exact Safe|]. split; [symmetry; exact Same|].
  split; [exact Through|]. split; [exact Back|]. split; [exact Cost|]. split; [exact Store|].
  split; [exact Change|]. split; [exact Tbl|]. split; [exact Last|].
  destruct r as [loc|e].
  2: { assert (Refused : serve (actual i) c 0 term_need = Some e /\ g' = g)
         by (inversion Change; split; [assumption|reflexivity]).
       destruct Refused as [Denied ->]. split; [exact Denied|].
       unfold term_saved,row_saved in Store. rewrite Nat.eqb_refl in Store. exact (proj2 Store). }
  assert (Index : indexed t keys) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Table))))).
  assert (Kept : fetch N s = Some (V_wide y)).
  { unfold term_saved,row_saved in Store. destruct (Nat.eqb g' g).
    - now rewrite (proj2 Store).
    - unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ (proj2 Store) Other).
      exact Scaled. }
  pose proof (running_below _ _ _ _ _ _ _ _ Back) as Low.
  destruct (held_addition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Index Rows Tab Tbl Last Own Low)
    as (b & Entry & Eq & Slot & Phys & Read & Add).
  destruct (Add (RVal (V_wide y)) y eq_refl FitY)
    as (updated & L & Call & Put & Write & New & Mp & Data & Live & ReadBack & Valid).
  destruct (term_container _ _ _ _ _ Last Own) as (base & Root & Plain).
  pose proof (arithmetic_write false (actual i) N (S f) (entry_at p g' v rs) base _ (RVal (V_wide y)) y _
    (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)) Root Plain Read eq_refl FitY Write)
    as Scheduled.
  pose proof (addition_steps ask_event write_event (actual i) N f kind cur env ret K p s g' (index_of v rs) (coeff_at v acc)
    y L Std Read Kept FitY Scheduled) as Pass.
  rewrite <- Entry in Pass.
  set (cmd := combine_next kind ret (wide (coeff_at v acc+y)%Z)).
  set (d := entry_at p g' v rs) in *.
  destruct (Pass u) as (more & Tail & Paid).
  destruct (Pass (turn (actual i))) as (events & Run & Bill).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Run
    by (generalize (actual i);intros [];reflexivity).
  destruct (NativeUnrTablePathSingleton.trace_client i sigma own (at_clock saved f) _ _ _ Run I Back)
    as (after & Steps & _ & End).
  assert (Together : through_call i (sigma,Running (Invoke (term_id false) [RLoc p;RLoc q] cont) K (State M c))
      (table_reply i u) (es ++ more) (sigma,Running cmd K (State L (S (S (S f)))))).
  { apply keep_course;[eapply course_app;[exact (proj1 Through)|exact (trace_course _ _ _ _ _ Tail sigma)]
    |intros [Bad|Bad];discriminate]. }
  assert (Equal : requests events = requests more).
  { rewrite <- (effect_requests events), <- (effect_requests more). unfold effects. now rewrite Paid,Bill. }
  assert (WriteBack : write_through (loan_site p cq A full) d
        (V_wide (NativeCxxInteger.convert (KI 128) (coeff_at v acc + y))) =
      Some (loan_site p cq A updated)).
  { exact (write_through_exact _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 Tbl))) Slot Put). }
  exists b,updated,L,more,events,after.
  split; [exact Entry|]. split; [exact Eq|]. split; [exact Slot|].
  split; [exact (loan_join _ _ _ _ _ Loan (loan_store _ _ _ _ _ _ _ Steps Bill WriteBack))|].
  split; [exact (physical_join _ _ _ _ _ Walk (physical_client _ _ _ Steps))|].
  split; [apply charges_app; [symmetry;exact Same|exact Equal]|].
  split; [exact Together|]. split; [exact End|]. split; [exact Steps|]. split; [exact Bill|].
  split; [exact Put|]. split; [exact Write|].
  split; [exact New|]. split; [exact Mp|]. split; [exact Data|]. split; [exact Live|].
  exact (conj ReadBack Valid).
Qed.
