(* Recover the variable-table size and registration handoff from the
   native solver's representation before its new variable is appended. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationHost.
From CppL Require Linear LinearConsistency NativeKernelLinearValues NativeKernelProjectionApart
  Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees
  NativeUnrBufferAgreement NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferClient
  NativeUnrBufferEvidence NativeUnrBufferJoin NativeUnrOpaque NativeUnrTableStable
  NativeUnrTableTurns NativeUnrTableInsertCalls NativeUnrTableQuestions NativeUnrTableSites NativeUnrTableStack NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).

(* The variable map is injective into the registered variable vector.
   Its cardinality is bounded even when the vector also holds auxiliary
   variables and the physical tree has an arbitrary balanced shape. *)
Lemma variable_rows_bound : forall vt St,
  var_table vt St -> LinearConsistency.consistent St ->
  List.length vt <= List.length (Linear.svars St).
Proof.
  intros vt St [Sorted Table] Good.
  assert (Listed : forall w s t i, In (w,s,t,i) vt ->
      Linear.find_var (Linear.svarmap St) w s t = Some i)
    by (intros; apply Table; assumption).
  clear Table.
  assert (Unique : NoDup (map snd vt)).
  { induction Sorted as [|[[[w s] t] i] tail _ IH Later]; [constructor|].
    constructor.
    - intros Also. apply in_map_iff in Also.
      destruct Also as ([[[w' s'] t'] i'] & E & Found). cbn [snd] in E. subst i'.
      pose proof (LinearConsistency.variable_key _ _ _ _ _ _ _ _ Good
        (Listed w s t i (or_introl eq_refl)) (Listed w' s' t' i (or_intror Found))) as Same.
      injection Same as -> -> ->. apply Forall_forall with (x := (w',s',t',i)) in Later; [|exact Found].
      exact (NativeKernelLinearValues.key_lt_irrefl (w',s',t') Later).
    - apply IH. intros. apply Listed. right. assumption. }
  assert (Range : incl (map snd vt) (seq 0 (List.length (Linear.svars St)))).
  { intros i Member. apply in_map_iff in Member.
    destruct Member as ([[[w s] t] j] & <- & Found).
    apply in_seq. split; [apply Nat.le_0_l|].
    exact (LinearConsistency.variable_bound _ _ _ _ _ Good (Listed w s t j Found)). }
  pose proof (NoDup_incl_length Unique Range) as Bound.
  rewrite map_length,seq_length in Bound. exact Bound.
Qed.

Local Abbreviation builder_at := NativeKernelLinear.builder_at.
Local Abbreviation system_at a := (NativeCxxValue.member (at_cell a) F_system_).

Lemma builder_variables : forall M a ds L G fuel St t,
  builder_at M a ds L G fuel St ->
  fetch M (vars a) = Some (map_value T_variables (rows t)) ->
  exists xs vt fields,
    fetch M (at_cell a) = Some (VObj C_Builder fields) /\
    fetch M (system_at a) =
      Some (enc_system xs (map canonical (Linear.scons St)) (map canonical_pair (Linear.sdisj St))) /\
    rows t = map var_row vt /\ every Keys.key_fits (map key_of vt) /\
    List.length xs = List.length (Linear.svars St) /\
    List.length (rows t) <= List.length xs /\ (Z.of_nat (List.length xs) <= 2 ^ 32)%Z.
Proof.
  intros * (g & b & pc & pl & lv & rev & q & first & t0 & before & after & Old & Of & _) Vars.
  destruct Of as (hints & vt & xt & dt & rt & Len & -> & Table & _ & _ & _ & Fits & Tables & _).
  destruct Fits as (Small & _ & _ & _ & _ & _ & _ & Good & _).
  set (xs := map (fun p => enc_avar (fst p) (snd p)) (combine (Linear.svars St) hints)).
  assert (Size : List.length xs = List.length (Linear.svars St)).
  { unfold xs. rewrite map_length, combine_length, Len. apply Nat.min_id. }
  assert (Rows : rows t = map var_row vt).
  { unfold fetch in Vars. change (root (vars a)) with a in Vars. rewrite Old in Vars.
    change (Some (map_value T_variables (map var_row vt)) =
            Some (map_value T_variables (rows t))) in Vars.
    injection Vars as Eq. exact (eq_sym Eq). }
  exists xs,vt. eexists. split; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old)|].
  split; [unfold fetch; change (root (system_at a)) with a; rewrite Old; reflexivity|].
  split; [exact Rows|]. split; [exact (Keys.var_keys_fit _ _ _ _ Tables)|].
  split; [exact Size|]. rewrite Rows,map_length,Size.
  exact (conj (variable_rows_bound _ _ Table Good) Small).
Qed.

(* The write is to system_.variables. Its sibling variables_ is a
   different table and the key and index are different caller cells. *)
Lemma registered_variables : forall M N a v,
  assign true M (variables_at a) v = Some N ->
  fetch N (vars a) = fetch M (vars a) /\
  forall p, root p <> a -> fetch N p = fetch M p.
Proof.
  intros * Put. split.
  - unfold assign in Put. change (root (variables_at a)) with a in Put.
    destruct (lookup a M) as [cl|] eqn:Here; [|discriminate].
    destruct (path_set _ _ _) as [after|] eqn:SetAt; [|discriminate].
    injection Put as <-. unfold fetch. change (root (vars a)) with a.
    rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here), Here.
    exact (NativeKernelProjectionApart.path_write_frame _ _ _ _ SetAt [PField F_variables_] eq_refl).
  - intros p Other. unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Other).
    reflexivity.
Qed.

Lemma variable_credit : forall M N a t xs fields,
  List.length (rows t) <= List.length xs -> (Z.of_nat (List.length xs) <= 2 ^ 32)%Z ->
  assign true M (variables_at a) (appended xs fields) = Some N ->
  registered a t N 1.
Proof.
  intros * Len Bound Put.
  exists (xs ++ [VObj C_ArithmeticVariable fields]).
  split; [exact (variable_readback _ _ _ _ _ Put)|].
  rewrite length_app. cbn [List.length]. split; [lia|].
  change (Z.of_nat (List.length xs + 1) <= 2 ^ 63 - 1)%Z. lia.
Qed.

Lemma variable_successors : forall M N a t,
  registered a t M 1 -> variable_count a t M N ->
  forall t', fetch N (vars a) = Some (map_value T_variables (rows t')) ->
  registered a t' N 0.
Proof.
  intros * One (rs & Next & _ & Transfer) t' Read.
  apply Transfer; [|exact One]. rewrite Read in Next. injection Next as Rows. exact Rows.
Qed.

(* The actual traversal, response and selected continuation share a
   single policy. Charge both the division and variable maps to the
   same append, including a comparison exception or refused node. *)
Definition physical_copy i origin pre base sigma own held M b K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot_id root_id vars_tree resume stack :=
  let u := Syntax.Prim op w s [x;y] in
  let v := enc_of_term u in
  let index := at_cell idx in let key := at_cell addr in let kv := enc_typed w s u in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let live := term_live a index key frame t ty factors (variable_tail kind cur tail cont) ret in
  let first := at_host i sigma own held (Begin v live) K in
  let p := vars a in let c := S b in let L := (b,Cell 0 v) :: M in
  let F := Automatic b :: K in let picks n := sigma (S n) in
  let after := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let entry := NativeUnrBufferClient.declared v held in let call := vars_call a index key after in
  let start := (picks,Running call F (State L c)) in
  let before := [BeginCell v;Action Control] in let prefix := pre ++ before in
  let ks := Auto key in let vs := Auto index in
  let host := HStore (State C c) (State L c) (State D m) action part in
  let enter := TRunning (TCall false T_variables 137
    [HLoc (Slot (at_cell slot_id)); HMove ks; HLoc vs] resume) stack host in
  registered a vars_tree M 1 /\
  exists g h cs, lookup a M = Some (Cell g (around h cs)) /\
  exists vg marks stop earlier notes res d policy qs last extra N f r es tau saved,
    let search := search_trace (actual i) L (List.length (cells vars_tree)) p key vg c qs last d in
    let returned := (tau, ends (fun _ : rv => after) F (State N f) r) in
    let response := response_point (actual i) tau own (at_clock saved f) (fun _ => after) F r 0 in
    let trace := prefix ++ es in
    NativeUnrTableInsertCalls.insert_stop (actual i) T_variables L c D m action part ks (eq (Some kv))
      slot_id root_id vars_tree (HMove ks) (HLoc vs) TReturn (TCaller resume :: stack) marks stop /\
    picked_walk (actual i) ks vars_tree L p key vg c enter marks stop /\
    marks = earlier ++ noting notes /\ search_result ks (eq (Some kv)) vars_tree earlier res /\
    (notes = [] /\ NativeUnrTableQuestions.table_clock stop = Some d \/ exists ds denial, notes = [Acquired d ds denial]) /\
    script ks (cells vars_tree) earlier qs last /\ NativeUnrTableTurns.outside c f base policy /\
    host_walk first before (at_host i picks own entry call F) /\
    through_call i origin (table_reply i policy) prefix start /\
    client_at i (at_host i picks own entry call F) start /\
    request_suffix search extra (requests es) /\ NativeUnrTableStack.charged (actual i) r (requests es) /\
    variable_result (actual i) L a addr vars_tree kv ix vg res d extra N f r /\
    variable_writes own entry saved a addr vars_tree kv ix /\
    variable_count a vars_tree M N /\
    (forall t', fetch N p = Some (map_value T_variables (rows t')) -> registered a t' N 0) /\
    retained a tree pending b v N /\
    through_call i start (table_reply i policy) es returned /\
    through_call i origin (table_reply i policy) trace returned /\ client_at i response returned /\
    match r with
    | Thrown e => storage_failure e = true -> caused (actual i) es e
    | Normal _ => exists g' h', lookup a N = Some (Cell g' (around h' cs)) /\
        insertion_response i origin trace policy tau own (at_clock saved f) N f ix a b h' F
          index key frame t ty factors kind cur conversion result yes no rest cont ret
          op w s x y fuel cq A B method j gq tree dt pending
    end.

Definition registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot_id root_id vars_tree reply_cont stack xs :=
  let index := at_cell idx in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let next := variable_tail kind cur tail cont in
  let key := at_cell addr in
  let k := fun _ : rv => after_register a index key frame t ty factors kind cur next ret in
  let area := Site (divisions_field a) cq A B method j in
  let u := Syntax.Prim op w s [x;y] in
  let v := enc_of_term u in
  let live := term_live a index key frame t ty factors next ret in
  let initial := at_host i sigma own h (register_code a index key frame t ty factors k) K in
  let '(f,r,qs) := registration_result i n xs u in
  exists es N entry g,
    let start := (sigma,ends k K (State N f) r) in
    let at_copy := response_point (actual i) sigma own entry k K r 0 in
    requests es = qs /\ host_walk initial es at_copy /\
    through_call i origin (table_reply i base) (pre ++ es) start /\
    client_at i at_copy start /\ linked area entry gq tree dt g /\
    match r with
    | Thrown e => N = M /\ caused (actual i) es e /\ registered a tree N pending
    | Normal _ =>
        let cost := term_cost u in
        let r' := granted i f cost in
        let f' := S f in
        let resume := fun _ : rv => Begin v live in
        let dst := (sigma,ends resume K (State N f') r') in
        exists fs saved,
          let final := response_point (actual i) sigma own saved resume K r' 0 in
          let trace := (pre ++ es) ++ fs in
          requests fs = [(f,0,cost)] /\ host_walk at_copy fs final /\
          through_call i origin (table_reply i base) trace dst /\
          client_at i final dst /\ linked area saved gq tree dt g /\ registered a tree N (S pending) /\
          match r' with
          | Thrown e => caused (actual i) fs e
          | Normal _ =>
              assign true M (variables_at a) (appended xs (variable_fields w s u)) = Some N /\
              physical_copy i origin trace base sigma own saved N f' K a idx addr frame t ty factors
                kind cur conversion result yes no rest cont ret ix w s op x y fuel
                cq A B method j gq tree dt pending C D m action part slot_id root_id vars_tree reply_cont stack
          end
    end.

Local Abbreviation table_in := NativeUnrTableSites.table_in.

(* The exact host prefix up to variables_.emplace, or its earlier
   exceptional exit. Retain the chosen policy on the registration
   path so its comparator and its caller will use the same picks. *)
Definition variable_attempt i origin pre initial a C D m action part slot_id root_id vt
    resume stack addr idx w s u ix :=
  (exists trail plan sigma own h K state e,
    let target := (sigma,Unwound e K state) in
    let final := (actual i,(sigma,NativeUnrBufferHost.PUnwound e K own h)) in
    host_walk initial trail final /\
    through_call i origin (table_reply i plan) (pre ++ trail) target /\ client_at i final target) \/
  exists trail policy sigma own h k K L c fields g marks stop earlier notes res d qs last
      extra N f r es tau saved,
    let key := at_cell addr in let index := at_cell idx in let kv := enc_typed w s u in
    let p := vars a in let call := vars_call a index key k in
    let start := (sigma,Running call K (State L c)) in
    let target := (tau,ends (fun _ => k) K (State N f) r) in
    let ks := Auto key in let vs := Auto index in
    let enter := TRunning (TCall false T_variables 137
       [HLoc (Slot (at_cell slot_id));HMove ks;HLoc vs] resume) stack
       (HStore (State C c) (State L c) (State D m) action part) in
    host_walk initial trail (at_host i sigma own h call K) /\
    through_call i origin (table_reply i policy) (pre ++ trail) start /\
    client_at i (at_host i sigma own h call K) start /\
    table_in D slot_id root_id vt /\ map_at T_variables (rows vt) g (State L c) p /\
    fetch L (at_cell a) = Some (VObj C_Builder fields) /\
    fetch L key = Some kv /\ fetch L index = Some (V_index ix) /\ fits_index ix /\
    NativeUnrTableInsertCalls.insert_stop (actual i) T_variables L c D m action part ks (eq (Some kv))
      slot_id root_id vt (HMove ks) (HLoc vs) TReturn (TCaller resume :: stack) marks stop /\
    picked_walk (actual i) ks vt L p key g c enter marks stop /\
    picked_stop ks (eq (Some kv)) vt marks stop earlier notes res d /\
    script ks (cells vt) earlier qs last /\
    taken_script (actual i) policy L (List.length (cells vt)) p key g c qs last d /\
    variable_turns (actual i) policy L key vt kv res d f /\
    (exists body, es = Action Control :: body /\
      source i (table_reply i policy)
        (sigma,Running (NativeUnrRun.kernel_enter 137 [RLoc p;RMove key;RLoc index]) [] (State L c)) body
        (tau,Stopped (NativeUnrTableStack.returned (State N f) r))) /\
    variable_result (actual i) L a addr vt kv ix g res d extra N f r /\
    variable_writes own h saved a addr vt kv ix /\
    through_call i start (table_reply i policy) es target /\
    through_call i origin (table_reply i policy) ((pre ++ trail) ++ es) target /\
    client_at i (response_point (actual i) tau own (at_clock saved f) (fun _ => k) K r 0) target.

(* A successful read of the Builder rules out its retirement. The
   count failure that remains between two calls must already be
   visible in the represented solver state. *)
Lemma registration_interruption : forall i pi d pre sigma cmd K M n a tree pending xs con dis,
  let z := (sigma,Running cmd K (State M n)) in
  owed i -> source i pi d pre z ->
  (exists G, NativeUnrBufferJoin.led i G d) ->
  fetch M (system_at a) = Some (enc_system xs con dis) ->
  (Z.of_nat (List.length xs) <= 2 ^ 32)%Z ->
  disrupted i pi d pre z a tree pending M ->
  (fetch M (divisions_field a) <> Some (map_value T_divisions (rows tree)) /\
   NativeUnrTableStable.damaging i pi d pre z T_divisions (rows tree) (divisions_field a)) \/
  (List.length xs < List.length (rows tree) + pending /\ interrupts i pi d pre z a tree pending).
Proof.
  intros * Ow Path [G Lead] System Size [End|[Damage|[Lost Events]]].
  - destruct (NativeUnrTableStable.retired_along _ _ _ _ _ Path _ a Ow Lead (or_introl End)) as [_ Gone].
    unfold fetch in System. change (root (system_at a)) with a in System.
    destruct (lookup a M) eqn:Here; [|discriminate].
    exfalso. apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)).
  - now left.
  - right. split; [|exact Events]. apply Nat.nle_gt. intros Enough.
    apply Lost. exists xs. split.
    + exact (NativeCxxLogic.fetch_member _ _ F_variables _ (variables xs) System eq_refl).
    + split; [exact Enough|]. change (Z.of_nat (List.length xs) <= 2 ^ 63 - 1)%Z. lia.
Qed.

(* The starting point and the link are those of register_division.
   No post-copy client, choice of comparisons, depth, keys, layout or
   place in the new heap has to be provided. *)
Theorem registration_physical : forall i base rho owned old resume frames P b previous pre
    sigma own h M n K a idx addr frame t ty factors kind cur conversion result yes no rest cont ret
    ix w s op x y factor ds L G fuel St cq A B method j gq tree dt gen pending
    C D m action part slot_id root_id vars_tree reply_cont stack,
  let origin := (rho,ends resume frames (State P b) previous) in
  let before := response_point (actual i) rho owned old resume frames previous 0 in
  let area := Site (divisions_field a) cq A B method j in
  let index := at_cell idx in let key := at_cell addr in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let follow := variable_tail kind cur tail cont in
  let k := fun _ : rv => after_register a index key frame t ty factors kind cur follow ret in
  let c := register_code a index key frame t ty factors k in
  let start := (sigma,Running c K (State M n)) in
  let initial := at_host i sigma own h c K in
  let u := Syntax.Prim op w s [x;y] in
  owed i -> client_at i before origin -> linked area old gq tree dt gen ->
  registered a tree P pending ->
  source i (table_reply i base) origin pre start -> client_at i initial start ->
  builder_at M a ds L G fuel St ->
  fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a -> root factors <> addr ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  table_in D slot_id root_id vars_tree ->
  fetch M (vars a) = Some (map_value T_variables (rows vars_tree)) ->
  (fetch M (divisions_field a) <> Some (map_value T_divisions (rows tree)) /\
   NativeUnrTableStable.damaging i (table_reply i base) origin pre start
     T_divisions (rows tree) (divisions_field a)) \/
  (List.length (Linear.svars St) < List.length (rows tree) + pending /\
   interrupts i (table_reply i base) origin pre start a tree pending) \/
  exists xs, List.length xs = List.length (Linear.svars St) /\
    registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
      kind cur conversion result yes no rest cont ret ix w s op x y fuel
      cq A B method j gq tree dt pending C D m action part slot_id root_id vars_tree reply_cont stack xs /\
    variable_attempt i origin pre initial a C D m action part slot_id root_id vars_tree
      reply_cont stack addr idx w s u ix.
Proof.
  intros * Ow Prior Link Count Steps Client Builder Read Index Fit Ty Apart TKey Factors Other FKey
    OK X Y Ops Table Vars.
  destruct (builder_variables _ _ _ _ _ _ _ _ Builder Vars)
    as (xs & vt & fields & Old & System & Rows & Fitted & Size & Len & Limit).
  assert (Term : fetch M (NativeCxxValue.member key F_term) = Some (enc_of_term u)).
  { exact (NativeCxxLogic.fetch_member M key F_term _ (enc_of_term u) Read eq_refl). }
  destruct (register_division i base rho owned old resume frames P b previous pre
    sigma own h M n K a index key frame t ty factors k xs _ _ w s op x y
    cq A B method j gq tree dt gen pending Prior Link Count Steps Client System Ty Term OK X Y)
    as [Bad|Flow].
  { destruct Prior as (_ & (Gh & Lead & _) & _).
    destruct (registration_interruption _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Ow Steps (ex_intro _ Gh Lead) System Limit Bad) as [Damage|Short].
    - now left.
    - right. left. now rewrite <- Size. }
  right. right. exists xs. split; [exact Size|].
  pose proof (registration_input i origin pre base sigma own h M n K a index addr frame t ty factors
      kind cur follow ret xs w s op x y cq A B method j gq tree dt pending
      Ow Flow Term OK X Y Ops) as Input.
  unfold registration_response. cbv zeta. fold u in Input |- *.
  destruct (registration_result i n xs u) as [[f answer] qs] eqn:Cost.
  destruct Input as (es & N & entry & g & Requests & Run & Through & At & Here & Next).
  destruct answer as [value|err].
  2: { split.
       - exists es,N,entry,g. exact (conj Requests (conj Run (conj Through (conj At (conj Here Next))))).
       - left. exists es,base,sigma,own,entry,K,(State N f),err. exact (conj Run (conj Through At)). }
  destruct Next as (fs & saved & Cost' & Walk & Path & Ready & Same & Fresh & Tail).
  unfold granted in Walk, Path, Ready, Tail |- *.
  destruct (serve (actual i) f 0 (term_cost u)) as [err|] eqn:Serve.
  { split.
    - exists es,N,entry,g. split; [exact Requests|]. split; [exact Run|]. split; [exact Through|].
      split; [exact At|]. split; [exact Here|]. exists fs,saved.
      exact (conj Cost' (conj Walk (conj Path (conj Ready (conj Same (conj Fresh Tail)))))).
    - left. exists (es ++ fs),base,sigma,own,saved,K,(State N (S f)),err. rewrite app_assoc.
      split; [eapply walks_together; eassumption|exact (conj Path Ready)]. }
  pose proof (registration_copy_heap i origin pre base sigma own h M n K a index addr frame t ty factors
    kind cur follow ret xs w s op x y cq A B method j gq tree dt pending f value qs saved N
    ((pre ++ es) ++ fs) Flow Term (proj2 (quotient_fits _ _ _ _ OK X Y))
    Cost Serve Ready (proj1 Path)) as Put.
  destruct (registered_layout _ _ _ _ _ _ _ _ _ Builder Put)
    as ((g0 & layout & cs & New) & Fuel & Small).
  destruct (registered_variables _ _ _ _ Put) as [Spared Outside].
  assert (KeyOther : root key <> a).
  { change (addr <> a). intros ->. unfold key in Read. rewrite Old in Read. discriminate. }
  assert (IxOther : root index <> a).
  { change (idx <> a). intros ->. unfold index in Index. rewrite Old in Index. discriminate. }
  rewrite <- Spared in Vars.
  rewrite <- (Outside _ KeyOther) in Read. rewrite <- (Outside _ IxOther) in Index.
  rewrite <- (Outside _ Apart) in Ty. rewrite <- (Outside _ Other) in Factors.
  pose proof (variable_credit _ _ _ vars_tree _ _ Len Limit Put) as One.
  pose proof (registered_depth _ _ _ _ _ _ _ Table One) as Depth.
  pose proof (registration_from_copy i origin ((pre ++ es) ++ fs) base sigma own saved N (S f) K
    a idx addr frame t ty factors kind cur conversion result yes no rest cont ret ix layout g0 cs
    w s op x y factor fuel cq A B method j gq tree dt g pending C D m action part
    slot_id root_id vars_tree vt reply_cont stack
    (proj1 Path) Ready Same Fresh New Read Index Fit Ty Apart TKey Factors Other FKey
    Fuel Small OK X Y Ops Table Depth Rows Fitted Vars) as Executed.
  destruct Executed as (vg & marks & stop & earlier & notes & res & d & policy & requests0 & last &
    extra & H & clock & r & trace & tau & written & Stop & Pick & Split & Result & Done &
    Map & Key & Ix & Taken & Quiet & BodyRun & Script & Out & Before & Reach & Placed & Suffix & Paid &
    Reply & Change & Credit & Rest).
  split.
  { exists es,N,entry,g. split; [exact Requests|]. split; [exact Run|]. split; [exact Through|].
    split; [exact At|]. split; [exact Here|]. exists fs,saved.
    split; [exact Cost'|]. split; [exact Walk|]. split; [exact Path|].
    split; [exact Ready|]. split; [exact Same|]. split; [exact Fresh|]. split; [exact Put|].
    unfold physical_copy. cbv zeta.
    split; [exact One|]. exists g0,layout,cs. split; [exact New|].
    exists vg,marks,stop,earlier,notes,res,d,policy,requests0,last,extra,H,clock,r,trace,tau,written.
    split; [exact Stop|]. split; [exact Pick|]. split; [exact Split|]. split; [exact Result|].
    split; [exact Done|]. split; [exact Script|]. split; [exact Out|]. split; [exact Before|].
    split; [exact Reach|]. split; [exact Placed|]. split; [exact Suffix|]. split; [exact Paid|].
    split; [exact Reply|]. split; [exact Change|]. split; [exact Credit|].
    split; [exact (variable_successors _ _ _ _ One Credit)|exact Rest]. }
  right. destruct Rest as (_ & Call & Returned & End & _).
  set (v := enc_of_term u). set (K' := Automatic (S f) :: K).
  set (after := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell (S f))).
  set (L' := (S f,Cell 0 v) :: N).
  assert (Builder' : exists fields, fetch L' (at_cell a) = Some (VObj C_Builder fields)).
  { unfold L'. rewrite NativeCxxLogic.fetch_there.
    - eexists. exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ New).
    - exact (Nat.lt_neq _ _ (running_below _ _ _ _ _ _ _ _ Ready _ _ New)). }
  destruct Builder' as (fields' & Have).
  exists (es ++ fs ++ [BeginCell v;Action Control]),policy,(fun z => sigma (S z)),own,
    (NativeUnrBufferClient.declared v saved),after,K',L',(S (S f)),fields',vg,marks,stop,earlier,
    notes,res,d,requests0,last,extra,H,clock,r,trace,tau,written.
  rewrite !app_assoc. split.
  - eapply walks_together; [eapply walks_together; [exact Run|exact Walk]|exact Before].
  - split; [exact Reach|]. split; [exact Placed|]. split; [exact Table|]. split; [exact Map|].
    split; [exact Have|]. split; [exact Key|]. split; [exact Ix|]. split; [exact Fit|].
    split; [exact Stop|]. split; [exact Pick|]. split; [exact (conj Split (conj Result Done))|].
    split; [exact Script|]. split; [exact Taken|]. split; [exact Quiet|]. split; [exact BodyRun|].
    split; [exact Reply|].
    exact (conj Change (conj Call (conj Returned End))).
Qed.

(* The constructor has no allocated nodes. A changed input therefore
   exposes a concrete write as well as a nonempty solver map. *)
Lemma initial_variables : forall i pi d pre sigma cmd K M n a ds L G fuel St s g,
  let z := (sigma,Running cmd K (State M n)) in
  owed i -> source i pi d pre z -> (exists H, NativeUnrBufferJoin.led i H d) ->
  NativeUnrOpaque.store_of (snd d) = Some s -> map_at T_variables [] g s (vars a) -> a < count d ->
  builder_at M a ds L G fuel St ->
  fetch M (vars a) = Some (map_value T_variables []) \/
  ((exists w sign u index, Linear.find_var (Linear.svarmap St) w sign u = Some index) /\
   NativeUnrTableStable.damaging i pi d pre z T_variables [] (vars a)).
Proof.
  intros * Ow Run [H Lead] Store Initial Low Builder.
  destruct (NativeUnrTableStable.current_map T_variables [] (State M n) (vars a) eq_refl)
    as [[stamp Now]|Changed]; [left; exact (map_fetch _ _ _ _ _ Now)|right].
  destruct (Keys.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g0 & pc & pl & lv & hints & vt & xt & dt & rt & Read & (_ & (_ & Table) & _) & _).
  split.
  - destruct vt as [|[[[w sign] u] index] vt].
    + exfalso. apply Changed. cbn [memory]. unfold fetch. change (root (vars a)) with a.
      rewrite Read. reflexivity.
    + exists w,sign,u,index. apply Table. left. reflexivity.
  - refine (NativeUnrTableStable.damage_course _ _ _ _ _ Run T_variables [] g (vars a)
      s (State M n) Store eq_refl Initial eq_refl Low _ Changed).
    intro End.
    destruct (NativeUnrTableStable.retired_along _ _ _ _ _ Run _ a Ow Lead (or_introl End)) as [_ Gone].
    apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read)).
Qed.

(* The division header occupies slot 0. Put the empty variable
   header in the next slot. Neither map is requested from the caller
   at the first registration. If a map is nonempty we exhibit a write in
   the actual source prefix and an entry in the solver map. *)
Theorem first_physical : forall i rho owned old resume finish stack P b pc pl ps goal facts
    mode current q first count fc fl,
  let run := declaring_builder pc pl ps goal facts mode current resume finish in
  let start := (rho,Running run stack (State P b)) in
  let initial := at_host i rho owned old run stack in
  owed i -> client_at i initial start ->
  fetch P pc = Some (VObj C_Context fc) ->
  fetch P ps = Some (VSpan q first count) ->
  fetch P pl = Some (VObj C_CoreLimits fl) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S b))) in
  let after := born v (State P a) in
  let call := builder_live pc pl ps goal facts resume finish (at_cell a) in
  let frames := Automatic a :: stack in
  let begin := (rho,Running call frames after) in
  let area := first_site a in
  let nodes := blocks (placed (table_object Leaf)
    (placed (table_object Leaf) (header_storage (S a)))) in
  exists es entry,
    let final := at_host i rho owned entry call frames in
    host_walk initial es final /\
    (forall pi, through_call i start pi es begin) /\ client_at i final begin /\
    forall base pre sigma own h M n K addr idx frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
        C action part reply_cont calls,
    let index := at_cell idx in let key := at_cell addr in
    let tail := SSeq (division_selection conversion result yes no) rest in
    let follow := variable_tail kind cur tail cont in
    let k := fun _ : rv => after_register a index key frame t ty factors kind cur follow ret in
    let c := register_code a index key frame t ty factors k in
    let reached := (sigma,Running c K (State M n)) in
    let at_site := at_host i sigma own h c K in
    let u := Syntax.Prim op w s [x;y] in
    source i (table_reply i base) begin pre reached -> client_at i at_site reached ->
    builder_at M a ds L G fuel St ->
    fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
    fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
    fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a -> root factors <> addr ->
    Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
    (op = Syntax.OQuot \/ op = Syntax.ORem) ->
    ((exists width sign term index, Linear.find_var (Linear.svarmap St) width sign term = Some index) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached T_variables [] (vars a)) \/
    ((exists width sign term, Linear.mem_div (Linear.sdivs St) width sign term = true) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached T_divisions [] (divisions_field a)) \/
    exists xs, List.length xs = List.length (Linear.svars St) /\
      registration_response i begin pre base sigma own h M n K a idx addr frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y fuel
        (slot area) (local_store area) (node_store area) (call_number area) (claim_number area)
        0 Leaf [] 0 C (memory nodes) (next nodes) action part 1 0 Leaf reply_cont calls xs /\
      variable_attempt i begin pre at_site a C (memory nodes) (next nodes) action part 1 0 Leaf
        reply_cont calls addr idx w s u ix.
Proof.
  intros * Ow Client Ctx Span Lim v a after call frames begin area nodes.
  destruct (counted_birth i rho owned old resume finish stack P b pc pl ps goal facts mode current
    q first count fc fl Client Ctx Span Lim) as (es & entry & Walk & Through & At & Link & Count).
  exists es,entry. split; [exact Walk|]. split; [exact Through|]. split; [exact At|].
  intros * Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey OK X Y Ops.
  assert (Empty : map_at T_variables [] 0 after (vars a)).
  { exists v. split.
    - cbn [after born memory next vars root at_cell lookup]. rewrite Nat.eqb_refl. reflexivity.
    - split; [left|]; reflexivity. }
  assert (Led : exists H, NativeUnrBufferJoin.led i H begin).
  { destruct At as (_ & (H & Lead & _) & _). now exists H. }
  destruct (initial_variables i (table_reply i base) begin pre sigma c K M n a ds L G fuel St
      after 0 Ow Steps Led eq_refl Empty (Nat.lt_succ_diag_r a) Builder)
    as [Vars|Changed]; [right|now left].
  destruct (divisions_header (header_storage (S a)) (NativeCxxLogic.below_nil 0)) as [_ Low].
  destruct (divisions_header _ Low) as [Table _].
  destruct (registration_physical i base rho owned entry (fun _ => call) frames
    (memory after) (next after) (Normal (RVal VUnit)) pre sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
    (slot area) (local_store area) (node_store area) (call_number area) (claim_number area)
    0 Leaf [] 0 0 C (memory nodes) (next nodes) action part 1 0 Leaf reply_cont calls
    Ow At Link Count Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey
    OK X Y Ops Table Vars) as [[Diff Damage]|[[Short _]|Run]].
  - left. split; [|exact Damage].
    destruct (builder_divisions _ _ _ _ _ _ _ n Builder)
      as (g & dt & [_ Know] & _ & Present).
    destruct dt as [|[[w' s'] t'] dt].
    + exfalso. apply Diff. exact (map_fetch _ _ _ _ _ Present).
    + exists w',s',t'. apply Know. left. reflexivity.
  - exact (False_rect _ (Nat.nlt_0_r _ Short)).
  - now right.
Qed.
