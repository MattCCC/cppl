(* The vector of a standing constraint and the table of the sum
   remain separate throughout the inner loop of contradiction. *)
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
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableCombination.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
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

Definition term_source a M (d : place) (r : nat * Z) :=
  root d <> a /\ fetch M d = Some (enc_row (KI 128) r) /\
  fits_index (fst r) /\ NativeKernelObjects.fits_wide (snd r).
Definition accumulated y start terms rs := exists out,
  checked_terms y terms start = Some out /\ tabulates rs out.

Lemma sum_prefix_on : forall R, path_join R ->
  forall i u sigma own K M a cq gq ret origin initial p d es fs before mid post,
  R a cq before initial fs mid p -> requests fs = requests es ->
  through_call i origin (table_reply i u) es d ->
  term_ready_on R i u sigma own K M a cq gq ret d p mid post ->
  term_ready_on R i u sigma own K M a cq gq ret origin initial before post.
Proof.
  intros R Join. intros * Path Cost Trace (more & events & h & f & full & t & keys & g & rs & r &
    Table & Rows & Fit & Sorted & Result & Charge & Walk & Bill & Through & At).
  exists (es ++ more),(fs ++ events),h,f,full,t,keys,g,rs,r.
  split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|]. split; [exact Sorted|].
  split; [exact Result|]. split; [apply paid_tail; exact Charge|].
  split; [exact (Join _ _ _ _ _ _ _ _ _ _ Path Walk)|].
  split; [exact (charges_app _ _ _ _ Cost Bill)|]. split; [|exact At].
  apply keep_course; [eapply course_app; [exact (proj1 Trace)|exact (proj1 Through)]
    |intros [Bad|Bad]; destruct r; discriminate].
Qed.

Lemma sum_prefix : forall i u sigma own K M a cq gq ret origin initial p d es fs before mid post,
  terms_run a cq before initial fs mid p -> requests fs = requests es ->
  through_call i origin (table_reply i u) es d ->
  term_ready i u sigma own K M a cq gq ret d p mid post ->
  term_ready i u sigma own K M a cq gq ret origin initial before post.
Proof. exact (sum_prefix_on terms_run terms_join). Qed.

Lemma sum_each : forall i u sigma own K pos ix c ty a sum this ct m y ret cq gq start,
  let env := sum_env pos ix c ty a sum this in
  let body := sum_term env ct m in
  root m <> a -> NativeKernelObjects.fits_wide y ->
  forall rest ps prefix h M n full t keys g rs acc,
  let cmd := NativeUnrLibrary.for_each ps body ret in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State M n)) in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  lookup a M = Some (table_cell g rs) -> tabulates rs acc -> checked_terms y prefix start = Some acc ->
  fetch M m = Some (V_wide y) -> Forall2 (term_source a M) ps rest ->
  client_at i initial origin ->
  term_ready_on coefficient_course i u sigma own K M a cq gq ret origin initial full (accumulated y start (prefix ++ rest)).
Proof.
  intros i u sigma own K pos ix c ty a sum this ct m y ret cq gq start env body Other Y.
  induction rest as [|[v x] rest IH]; intros ps prefix h M n full t keys g rs acc cmd initial origin
    Table Rows Fit At Tab Prev Mul Donors Here.
  - inversion Donors; subst ps. rewrite app_nil_r.
    exists [],[],h,n,full,t,keys,g,rs,(Normal CNext).
    split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|]. split; [exact (proj1 Tab)|].
    split; [exists acc; exact (conj Prev Tab)|]. split; [intros e Bad; discriminate|].
    rewrite (NativeUnrTableSites.update_same _ _ _ At).
    split; [apply coefficient_local; constructor|]. split; [reflexivity|]. split; [|exact Here].
    apply keep_course; [constructor|intros [Bad|Bad]; discriminate].
  - inversion Donors as [|d r tail later First More]; subst ps r later.
    destruct First as (Apart & Read & V & X).
    set (cont := fun ctl => match ctl with
      | CBreak => done CNext
      | CReturn r => done (CReturn r)
      | CNext | CContinue => NativeUnrLibrary.for_each tail body
      end ret).
    destruct (checked_term i u sigma own h K M n pos ix c ty a sum this ct m d v x y cont
      full cq gq t keys g rs prefix start acc Table Rows Fit At Tab Prev Read Mul V X Y Here)
      as (es & fs & next & f & saved & t' & keys' & g' & ys & r &
        New & Enc & Valid & Sorted & Result & Cost & Walk & Bill & Through & Back).
    destruct r as [ctl|err].
    2: { exists es,fs,next,f,saved,t',keys',g',ys,(Thrown err).
         exact (conj New (conj Enc (conj Valid (conj Sorted (conj I
           (conj Cost (conj Walk (conj Bill (conj Through Back))))))))). }
    destruct ctl as [| | |answer]; try discriminate Result.
    2: { exists es,fs,next,f,saved,t',keys',g',ys,(Normal (CReturn answer)).
         exact (conj New (conj Enc (conj Valid (conj Sorted (conj Result
           (conj Cost (conj Walk (conj Bill (conj Through Back))))))))). }
    destruct Result as (nowacc & Step & Sum).
    set (N := update a (table_cell g' ys) M).
    assert (Kept : fetch N m = Some (V_wide y)).
    { unfold N,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. exact Mul. }
    assert (Live : Forall2 (term_source a N) tail rest).
    { clear -More. induction More as [|el row ls xs (Away & Get & Bound) _ IH]; [constructor|].
      constructor; [|exact IH]. split; [exact Away|]. split; [|exact Bound].
      unfold N,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Get. }
    pose proof (NativeCxxHeapLogic.lookup_update_same a (table_cell g' ys) M _ At) as Cell.
    eapply (sum_prefix_on coefficient_course coefficient_append); [exact Walk|exact Bill|exact Through|].
    specialize (IH tail (prefix ++ [(v,x)]) next N f saved t' keys' g' ys nowacc
      New Enc Valid Cell Sum Step Kept Live Back).
    rewrite <- app_assoc in IH. cbn [app] in IH.
    destruct IH as (more & events & last & j & final & out & names & gen & zs & r & Done).
    exists more,events,last,j,final,out,names,gen,zs,r.
    unfold N in Done. rewrite NativeCxxHeapLogic.update_update in Done. exact Done.
Qed.

Definition constraint_terms q := NativeCxxValue.member q F_terms.
Definition row_vector terms :=
  VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) terms).
Definition visits p g ix count :=
  map (fun j => extend g p (PIdx j)) (seq ix count).

Lemma term_visits : forall a M p cl terms,
  root p <> a -> lookup (root p) M = Some cl -> fetch M p = Some (row_vector terms) ->
  forall rest index, rows_fit rest ->
  (forall j r, nth_error rest j = Some r -> nth_error terms (index+j) = Some r) ->
  Forall2 (term_source a M) (visits p (generation cl) index (List.length rest)) rest.
Proof.
  intros a M p cl terms Other Live Vector rest. induction rest as [|r rest IH]; intros index Fit Each.
  - constructor.
  - unfold rows_fit in Fit. apply every_forall in Fit.
    destruct (proj1 (Forall_cons_iff _ _ _) Fit) as [X Bound].
    constructor.
    + split; [exact Other|]. split; [|exact X].
      apply (NativeCxxLogic.fetch_extend _ _ _ _ _ _ Live Vector).
      cbn [step_get row_vector]. rewrite nth_error_map.
      pose proof (Each 0 r eq_refl) as At. rewrite Nat.add_0_r in At. rewrite At. reflexivity.
    + apply IH; [unfold rows_fit; now apply every_forall|].
      intros j t Lookup. change (nth_error terms (S (index+j)) = Some t).
      rewrite <- Nat.add_succ_r. exact (Each (S j) _ Lookup).
Qed.

Definition inner_loop := Eval vm_compute in
  match kernel_function 317 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq
        (SFor _ _ _ (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq body _)))))) _))))) => body
    | _ => SSkip end
  | _ => SSkip end.
Definition follow_loop (k : links -> prog control) env (ret : control -> command) ctl :=
  match ctl with CNext => k env | _ => done ctl end ret.

Lemma terms_vector : NativeUnrMarks.table_here kernel_marks checker_scope
    (EMember (EId "constraint" []) "terms") = false.
Proof. vm_compute. reflexivity. Qed.

Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry.
Lemma fetch_terms : forall E M n env ty q m terms k ret K,
  let p := constraint_terms q in let ct := LRef ty q in
  let scope := sum_scope env ct m in
  let cmd := combine_run sum_kind None scope inner_loop k ret in
  let body := sum_term env ct m in
  fetch M p = Some (row_vector terms) ->
  exists cl,
    let ps := visits p (generation cl) 0 (List.length terms) in
    lookup (root p) M = Some cl /\
    passage E [] (Running cmd K (State M n))
      (Running (NativeUnrLibrary.for_each ps body (follow_loop k scope ret)) K (State M n)).
Proof.
  intros * Get. pose proof Get as Read. unfold fetch in Read.
  destruct (lookup (root p) M) as [cl|] eqn:Here; [|discriminate].
  destruct (current p cl) eqn:Valid; [|discriminate].
  exists cl. split; [reflexivity|].
  expose_source. rewrite terms_vector. expose_source. eapply pass_load; [exact Get|reflexivity|reflexivity|].
  expose_source. eapply pass_part; [exact Here|exact Valid|].
  cbn [row_vector]. rewrite length_map. apply resting.
Qed.

Theorem checked_constraint : forall i u sigma own h K M n pos ix c ty a sum this kind q m row y
    k ret full cq gq t keys g rs acc,
  let env := sum_env pos ix c ty a sum this in
  let ct := LRef kind q in let scope := sum_scope env ct m in
  let cmd := combine_run sum_kind None scope inner_loop k ret in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State M n)) in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  lookup a M = Some (table_cell g rs) -> tabulates rs acc ->
  root m <> a -> root q <> a -> fetch M m = Some (V_wide y) ->
  NativeKernelObjects.fits_wide y -> fetch M q = Some (enc_constraint row) ->
  constraint_fits row -> client_at i initial origin ->
  term_ready_on coefficient_course i u sigma own K M a cq gq (follow_loop k scope ret) origin initial full
    (accumulated y acc (terms row)).
Proof.
  intros * Table Rows Fit At Tab Away Other Mul Y Ct (_ & Inputs & _) Here.
  assert (Get : fetch M (constraint_terms q) = Some (row_vector (terms row)))
    by exact (NativeCxxLogic.fetch_member _ _ F_terms _ _ Ct eq_refl).
  destruct (fetch_terms (actual i) M n env kind q m (terms row) k ret K Get) as (cl & Live & Read).
  set (ps := visits (constraint_terms q) (generation cl) 0 (List.length (terms row))) in *.
  set (stage := NativeUnrLibrary.for_each ps (sum_term env ct m) (follow_loop k scope ret)).
  assert (Before : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  destruct (client_progress i origin [] u sigma own h cmd K M n (fun _ => stage) K (State M n)
    (Normal (RVal VUnit)) [] Before Here Read) as (es & fs & next & Free & FFree & Walk & Through & Back).
  eapply (sum_prefix_on coefficient_course coefficient_append); [exact (coefficient_local _ _ _ _ _ _ Walk)|exact (eq_trans FFree (eq_sym Free))|exact Through|].
  assert (Donors : Forall2 (term_source a M) ps (terms row)).
  { eapply (term_visits a M (constraint_terms q) cl (terms row) Other Live Get (terms row) 0 Inputs).
    intros; assumption. }
  exact (sum_each i u sigma own K pos ix c ty a sum this ct m y (follow_loop k scope ret)
    cq gq acc Away Y (terms row) ps [] next M n full t keys g rs acc
    Table Rows Fit At Tab eq_refl Mul Donors Back).
Qed.
