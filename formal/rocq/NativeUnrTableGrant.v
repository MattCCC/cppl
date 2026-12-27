(* After an OrderedTable search has obtained storage, place the
   comparisons after the row without disturbing any turns used by the
   row itself. Continue the granted insert of divisions_ from the exact
   point reached by try_value_called. The caller still has to supply the
   comparison runs and match the client clock at acquisition. *)
From Stdlib Require Import List ZArith Bool Arith Lia String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableInsert
  NativeUnrTableSites NativeUnrTableStored NativeUnrMachine NativeUnrLibrary NativeUnrChoices
  NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableDispatch NativeUnrTableInsertCalls.
From CppL Require NativeUnrRun NativeCxxOrderBridge NativeCxxLogic NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope prog_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.
Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).

(* Leave the temporary on either exit before returning to the caller.
   Preserve the client's cell storage, block storage and exact trace. *)
Lemma leave_insert_temporary : forall E T x n A k K (P : list mark -> state -> state -> ending hrv -> Prop),
  opens E kernel_table T x
    (fun ms y => exists h r c,
       y = lands (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K) h r /\
       memory (autos h) = (n,c) :: A /\ P ms (client h) (blocks h) r) ->
  opens E kernel_special T x
    (fun ms y => exists h r, y = lands k K h r /\ memory (autos h) = A /\ P ms (client h) (blocks h) r).
Proof.
  intros E T x n A k K P Run.
  destruct (open_table_transport _ _ _ _ Run) as [_ Moved].
  { intros ms y (h & r & c & -> & _). destruct r; [intro D; inversion D |exact I]. }
  eapply opens_then; [exact Moved|]. intros ms y ([C [A0 m] B op q] & r & c & -> & Mem & End).
  cbn [autos memory] in Mem. subst A0. pose proof (NativeUnrBufferLogic.popped_top C A B op q n c m) as Pop.
  destruct r as [v|e]; cbn [lands].
  - eapply opens_quiet; [intros R0 H0; eapply reach_leave_auto; [exact Pop | apply reach_return; exact H0]|].
    apply OHere. rewrite app_nil_r. exists (HStore C (State A m) B op q), (Normal v). exact (conj eq_refl (conj eq_refl End)).
  - eapply opens_quiet; [intros R0 H0; eapply reach_unwind_auto; [exact Pop | apply reach_unwind_caller; exact H0]|].
    apply OHere. rewrite app_nil_r. exists (HStore C (State A m) B op q), (Thrown e). exact (conj eq_refl (conj eq_refl End)).
Qed.

(* Choose the extra comparison digits only after the row is built.
   The intermediate clocks, including allocation and copies of the key
   or mapped value, retain the original turn policy. *)
Lemma grant_replay : forall E T o ks t ms i, replays_insert E T o ks t ms i None ->
  exists qs, script ks (cells t) ms qs None /\
  forall method id p a b kv rsL g s key q M c rs M' d,
    insert_method method id -> map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
    key_given T kv a s key q (State M c) ->
    comparisons E run_entry run_open (List.length (cells t)) (ask_row (key_order o) p (RLoc q)) M qs None c rs M' d ->
    serve E d 0 (row_need T) = None ->
    forall base M2 c2, d <= c2 -> exists turns,
      outside c (c2 + digits (List.length (cells t))) base turns /\ inside d c2 base turns /\
      alike E (turning E turns) /\ i <= List.length (cells t) /\
      settles (turning E turns) (List.length (cells t)) (State M2 c2) (State M2 (c2 + digits (List.length (cells t)))) /\
      forall rs' s2 s3 r,
        arrives (turning E turns) run_entry run_open
          (v <- library_row T key (obtain b) ; library_rest T (key_order o) p rsL i v)
          (State M' (S d)) rs' s2 r -> closes a s s2 s3 ->
        arrives (turning E turns) run_entry run_open (Invoke id [RLoc p; a; b]) s
          (rs ++ (d, 0, row_need T) :: rs') s3 r.
Proof.
  intros E T o ks t ms i (qs & Script & Go). exists qs. split; [exact Script|].
  intros method id p a b kv rsL g s key q M c rs M' d Choice Mp Len K Run Sv base M2 c2 Le.
  pose proof (proj1 (comparison_segment E run_entry run_open _ _ _ _ _ _ _ _ _
    (script_rows _ _ _ _ _ Script) Run)) as Time.
  destruct (quiet_digits E (List.length (cells t)) M2 c2 base) as (quiet & Oq & Quiet).
  destruct (Go method id p a b kv rsL g s key q M c rs M' d Choice Mp Len K Run quiet) as (turns & Out & Replay).
  destruct (Replay turns (fun _ _ => eq_refl)) as (Al & Rank & Grant). rewrite Sv in Grant.
  exists turns. split; [intros j L; rewrite Out, Oq by lia; reflexivity|].
  split; [intros j L; rewrite Out, Oq by lia; reflexivity|]. split; [exact Al|]. split; [exact Rank|].
  split; [apply Quiet; intros j L; apply Out; lia|exact Grant].
Qed.

(* Continue the grant case of try_value_called for divisions_. The key
   lives at automatic n in the member, at the entry clock c in the
   library. Both temporaries are removed, the iterator is at the new
   generation and the only request after comparison is the row. *)
Theorem divisions_granted : forall E C A n B m op q cq gq t i ms k K J1 n2 k1 K1 w s u,
  table_in B cq gq t -> NativeCxxLogic.below m B ->
  serve E (next C) 0 (row_need T_divisions) = None ->
  Forall (fun a : nat * cell => S n <= fst a) J1 ->
  replays_insert E T_divisions C_TypedTermOrder (Auto (at_cell n)) t ms i None ->
  ascends E T_divisions made_answer B cq gq s_table [] [] s_root None t [] (S n) i
    (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K) J1 n2 k1 K1 ->
  let kv := enc_typed w s u in
  let row := division_row (w,s,u) in
  let c1 := S (next C) in
  let c2 := c1 + digits (List.length (cells t)) in
  exists qs, script (Auto (at_cell n)) (cells t) ms qs None /\
  forall L g p c rs ML gl,
    map_at T_divisions (rows t) g (State L c) p -> own_object p -> root p <> c ->
    map_at T_divisions (rows t) g (State ML c1) p ->
    comparisons E run_entry run_open (List.length (cells t))
      (ask_row (key_order C_TypedTermOrder) p (RLoc (at_cell c))) ((c, Cell 0 kv) :: L) qs None
      (S c) rs ((c, Cell gl kv) :: ML) (next C) ->
    forall base, exists turns M, outside (S c) c2 base turns /\ inside (next C) c1 base turns /\
      alike E (turning E turns) /\
      assign true ML p (map_value T_divisions (insert_at i row (rows t))) = Some M /\
      map_at T_divisions (insert_at i row (rows t)) (S g) (State M c2) p /\
      arrives (turning E turns) run_entry run_open (Invoke 136 [RLoc p; RVal kv; RVal (VBool true)]) (State L c)
        (rs ++ [(next C, 0, row_need T_divisions)]) (State M c2) (Normal (put_answer (stamped (S g) p) i true)) /\
      opens E kernel_special T_divisions
        (TRunning (row_of false T_divisions (HMove (Auto (at_cell n))) [HVal (VBool true)] k1) K1
          (HStore (tick C) (State (J1 ++ (n, Cell 0 kv) :: A) n2) (State B m) op q))
        (fun ns y => exists h r, y = lands k K h r /\ memory (autos h) = A /\ ns = [] /\ client h = tick C /\
           exists t' b, table_in (memory (blocks h)) cq gq t' /\ cells t' = insert_at i b (cells t) /\
             rows t' = insert_at i row (rows t) /\
             ends_alike t' (stamped (S g) p) r (Normal (put_answer (stamped (S g) p) i true))).
Proof.
  intros E C A n B m op q cq gq t i ms k K J1 n2 k1 K1 w s u Tb Bl Sv HJ Replay Asc kv row c1 c2.
  destruct (grant_replay _ _ _ _ _ _ _ Replay) as (qs & Script & Go).
  exists qs. split; [exact Script|]. intros L g p c rs ML gl At Own Apart Mp Run base.
  assert (Given : key_given T_divisions kv (RVal kv) (State L c) (RMove (at_cell c)) (at_cell c)
                   (State ((c, Cell 0 kv) :: L) (S c))) by (repeat split; reflexivity).
  set (left := (c, Cell gl (moved_from kv))).
  destruct (Go "try_emplace" 136%positive p (RVal kv) (RVal (VBool true)) kv (rows t) g (State L c)
              (RMove (at_cell c)) (at_cell c) _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) At (rows_cells t) Given
              Run Sv base (left :: ML) c1 (Nat.le_succ_diag_r _))
    as (turns & Out & During & Al & Rank & St & Body).
  destruct (divisions_put_agrees E (turning E turns) run_entry run_open B m cq gq t [] (S n) i
               (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K) J1 n n2 k1 K1 (tick C) A op q 0
               w s u (key_order C_TypedTermOrder) g c gl ML c1 p (State (left :: ML) c2)
               Asc Tb Bl Rank HJ Mp Own Apart St) as (M & As & Lib & Txt).
  exists turns,M. split; [exact Out|]. split; [exact During|]. split; [exact Al|]. split; [exact As|].
  split.
  - destruct (map_written _ _ _ _ _ Mp Own (insert_at i row (rows t))) as (M' & As' & New).
    assert (Same : Some M = Some M').
    { transitivity (assign true ML p (map_value T_divisions (insert_at i row (rows t)))); [symmetry; exact As | exact As']. }
    injection Same as <-. apply New.
  - split.
    + eapply Body; [exact Lib|]. exists (snd left), M, c2. split; reflexivity.
    + apply (leave_insert_temporary E T_divisions _ n A k K
             (fun ns C' Bs r => ns = [] /\ C' = tick C /\
               exists t' b, table_in (memory Bs) cq gq t' /\ cells t' = insert_at i b (cells t) /\
                 rows t' = insert_at i row (rows t) /\
                 ends_alike t' (stamped (S g) p) r (Normal (put_answer (stamped (S g) p) i true)))).
      eapply opens_mono; [exact Txt|].
      intros ns y (h & r & -> & -> & Client & Mem & End). destruct r as [v|e]; [|contradiction].
      destruct End as (t' & b & Table & Cells & Sh & _ & _ & _ & Iter).
      exists h, (Normal v), (Cell 0 (moved_from kv)). split; [reflexivity|]. split; [exact Mem|].
      split; [reflexivity|]. split; [exact Client|]. exists t',b. split; [exact Table|]. split; [exact Cells|].
      split; [symmetry; exact (proj1 (shown_plain _ _ _) Sh) |exact Iter].
Qed.
