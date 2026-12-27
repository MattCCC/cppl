(* Custom-order insertions at the two machine entries, up to the start
   of row construction. Each physical stop contains its source replay
   rule. To use it, the caller relates the two keys and the rows, supplies
   the actual comparison runs, and matches the clock after the search to
   the clock of the table's client. No choice or client state is fixed by
   this theorem. The key classes at these sites differ from RSpan, which
   would fault on construction from a location. *)
From Stdlib Require Import List ZArith Bool Arith Lia String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelOrderedTable NativeUnrTarget NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableRead NativeUnrTableInsert NativeUnrTableMembers
  NativeUnrTableSites NativeUnrMachine NativeUnrLibrary NativeUnrChoices
  NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableDispatch.
From CppL Require NativeUnrRun NativeUnrTableLibrary NativeCxxOrderBridge NativeCxxLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.
Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).

Local Definition present (a : nat) := HVal (emplaced (Some (at_cell a)) 0).

Local Open Scope prog_scope.
(* On the source side use the actual marked call. The duplicate does not
   obtain the mapped value, and a refusal performs precisely one request.
   On a grant the continuation starts one tick later with the original
   row operands. No decision after the search is fixed by its policy. *)
Definition replays_insert (E : platform) (T : instance) (o : sym) (ks : spot) (t : tree)
    (ms : list mark) (i : nat) (f : option nat) : Prop :=
  exists qs, script ks (cells t) ms qs None /\
  forall method id p a b kv rsL g s key q M c rs M' d,
    insert_method method id -> map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
    key_given T kv a s key q (State M c) ->
    comparisons E run_entry run_open (List.length (cells t)) (ask_row (key_order o) p (RLoc q)) M qs None c rs M' d ->
    forall base, exists turns, outside c d base turns /\ forall u, inside c d turns u ->
      alike E (turning E u) /\
      let call := arrives (turning E u) run_entry run_open (Invoke id [RLoc p; a; b]) s in
      match f with
      | Some node =>
          handed t (stamped g p) (present node) (put_answer (stamped g p) i false) /\
          (map_at T rsL g (State M' d) p -> forall s2, closes a s (State M' d) s2 ->
            call rs s2 (Normal (put_answer (stamped g p) i false)))
      | None =>
          i <= List.length (cells t) /\
          match serve E d 0 (row_need T) with
          | Some e => forall s2, closes a s (State M' (S d)) s2 ->
                        call (rs ++ [(d, 0, row_need T)]) s2 (Thrown e)
          | None => forall rs' s2 s3 r,
              arrives (turning E u) run_entry run_open
                (v <- library_row T key (obtain b) ; library_rest T (key_order o) p rsL i v)
                (State M' (S d)) rs' s2 r ->
              closes a s s2 s3 -> call (rs ++ (d, 0, row_need T) :: rs') s3 r
          end
      end.

Theorem insert_follows : forall E T o ks X t ms i f, i_order T = Some o -> descent ks X t ms i f ->
  replays_insert E T o ks t ms i f.
Proof.
  intros E T o ks X t ms i f Order D.
  destruct (compared_put_turns E run_entry run_open T ks X t ms i f D) as (qs & Script & Go).
  exists qs. split; [exact Script|]. intros method id p a b kv rsL g s key q M c rs M' d Choice Mp Len K Run base.
  destruct (Go (key_order o) p a kv rsL g s key q M c rs M' d Mp Len K Run base) as (turns & Eq & Replay).
  exists turns. split; [exact Eq|]. intros u Same. destruct (Replay u Same) as [Al Put]. split; [exact Al|].
  intros call. pose proof (fun rs0 s0 r => invoke_insert (turning E u) T o rsL g s p method id a b rs0 s0 r Choice Order Mp) as Enter.
  destruct f as [node|].
  - split; [exact (proj1 (put_handed _ _ _ _ (descent_here _ _ _ _ _ _ D)))|].
    intros At s2 Cl. unfold call. rewrite <- (app_nil_r rs).
    apply Enter. eapply Put; [eapply library_put_there; exact At | exact Cl].
  - split; [exact (descent_rank _ _ _ _ _ _ D eq_refl)|].
    destruct (serve E d 0 (row_need T)) as [e|] eqn:Serve.
    + intros s2 Cl. apply Enter. eapply Put; [eapply library_put_refused; exact Serve | exact Cl].
    + intros rs' s2 s3 r Rest Cl. apply Enter. eapply Put; [eapply library_put_granted; [exact Serve | exact Rest] | exact Cl].
Qed.

Definition replays_raise (E : platform) (T : instance) (o : sym) (ks : spot) (t : tree)
    (ms : list mark) (e : exception_kind) : Prop :=
  exists qs q1, script ks (cells t) ms qs (Some (q1,e)) /\
  forall method id p a b kv rsL g s key q M c rs M' d s2,
    insert_method method id -> map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
    key_given T kv a s key q (State M c) -> closes a s (State M' d) s2 ->
    comparisons E run_entry run_open (List.length (cells t)) (ask_row (key_order o) p (RLoc q)) M qs (Some (q1,e)) c rs M' d ->
    forall base, exists turns, outside c d base turns /\ forall u, inside c d turns u ->
      alike E (turning E u) /\ arrives (turning E u) run_entry run_open (Invoke id [RLoc p; a; b]) s rs s2 (Thrown e).

Theorem insert_throws : forall E T o ks X t ms e, i_order T = Some o -> refused ks X t ms e ->
  replays_raise E T o ks t ms e.
Proof.
  intros E T o ks X t ms e Order D.
  destruct (compared_put_raises E run_entry run_open T ks X t ms e D) as (qs & q1 & Script & Go).
  exists qs,q1. split; [exact Script|]. intros method id p a b kv rsL g s key q M c rs M' d s2 Choice Mp Len K Cl Run base.
  destruct (Go (key_order o) p a kv rsL g s key q M c rs M' d s2 Mp Len K Cl Run base) as (turns & Eq & Replay).
  exists turns. split; [exact Eq|]. intros u Same. destruct (Replay u Same) as [Al Put]. split; [exact Al|].
  eapply invoke_insert; [exact Choice | exact Order | exact Mp | exact (Put (obtain b))].
Qed.

(* A call of either insertion member has four possible search outcomes.
   Report finishes at the callee's return or propagation of an exception,
   and stop at row construction exactly where the three parked-row proofs
   of NativeUnrTableCompared take over. *)
Section Insertion.
Variables (E : platform) (T : instance).
Variables (A : list (nat * cell)) (n : nat) (B : list (nat * cell)) (m op q0 : nat).
Variables (ks : spot) (X : option value -> Prop) (cq gq : nat) (t : tree).
Variables (key v : hrv) (ret : hrv -> tcommand) (K : list tframe).

Local Definition resumed (C : state) (n2 : nat) := HStore C (State A n2) (State B m) op q0.
Local Definition row_request (C : state) (failure : option exception_kind) :=
  Note (Acquired (next C) (row_need T) failure).

Inductive insert_stop : list mark -> tconfig -> Prop :=
| InsertHit : forall ms i a C n2, descent ks X t ms i (Some a) -> n <= n2 ->
    (forall o, i_order T = Some o -> replays_insert E T o ks t ms i (Some a)) ->
    insert_stop ms (TRunning (ret (present a)) K (resumed C n2))
| InsertRaise : forall ms e C n2, refused ks X t ms e -> n <= n2 ->
    (forall o, i_order T = Some o -> replays_raise E T o ks t ms e) ->
    insert_stop ms (TUnwound e K (resumed C n2))
| InsertDeny : forall ms i C n2 e, descent ks X t ms i None -> n <= n2 ->
    serve E (next C) 0 (row_need T) = Some e ->
    (forall o, i_order T = Some o -> replays_insert E T o ks t ms i None) ->
    insert_stop (ms ++ [row_request C (Some e)]) (TUnwound e K (resumed (tick C) n2))
| InsertGrant : forall ms i C J1 n2 k1 K1, descent ks X t ms i None ->
    serve E (next C) 0 (row_need T) = None -> Forall (fun x : nat * cell => n <= fst x) J1 -> n <= n2 ->
    (forall o, i_order T = Some o -> replays_insert E T o ks t ms i None) ->
    ascends E T made_answer B cq gq s_table [] [] s_root None t [] n i ret K J1 n2 k1 K1 ->
    insert_stop (ms ++ [row_request C None])
      (TRunning (row_of false T key [v] k1) K1
        (HStore (tick C) (State (J1 ++ A) n2) (State B m) op q0)).

Lemma insertion_stops : forall C prog,
  puts E T C A n B m op q0 ks X cq gq s_table [] [] s_root None t present made_answer
    (row_of false T key [v]) prog ->
  opens E kernel_table T (TRunning (prog ret) K (resumed C n)) insert_stop.
Proof.
  intros C prog Put. apply (Put C [] n ret K insert_stop (fun _ => eq_refl) (Forall_nil _) (le_n _)).
  - intros ms i a C2 n2 D _ Le. apply OHere. rewrite app_nil_r. apply (InsertHit _ _ _ _ _ D Le).
    intros o Order. exact (insert_follows E T o ks X t ms i _ Order D).
  - intros ms e C2 n2 Rf _ Le. apply OHere. rewrite app_nil_r. apply (InsertRaise _ _ _ _ Rf Le).
    intros o Order. exact (insert_throws E T o ks X t ms e Order Rf).
  - intros ms i C2 n2 e D _ Le Sv. apply OHere. rewrite app_nil_r. apply (InsertDeny _ _ _ _ _ D Le Sv).
    intros o Order. exact (insert_follows E T o ks X t ms i _ Order D).
  - intros ms i C2 J1 n2 k1 K1 D _ Sv HJ Le Asc. apply (InsertGrant _ _ _ _ _ _ _ D Sv HJ Le); [|exact Asc].
    intros o Order. exact (insert_follows E T o ks X t ms i _ Order D).
Qed.

Lemma insert_stop_defined : (forall r, ~ doomed (ret r)) -> i_key T <> RSpan -> (key = HLoc ks \/ key = HMove ks) ->
  forall ms y, insert_stop ms y -> not_doomed y.
Proof.
  intros End Ty Key ms y Stop. destruct Stop; [apply End |exact I|exact I|].
  destruct Key as [Kloc|Kloc]; rewrite Kloc; unfold row_of, NativeUnrTableLibrary.into;
    destruct (i_key T); try contradiction; intro D; inversion D.
Qed.
End Insertion.

(* For both custom-order signatures in the kernel the key has an address
   when the search starts. In particular, try_emplace takes its prvalue
   through a temporary object of the member. *)
Theorem insert_called : forall E T C A n B m op q0 ks (X : option value -> Prop) cq gq t key v method i k K,
  insert_method method i -> (method = "emplace" -> exists vs, v = HLoc vs \/ v = HMove vs) ->
  i_order T <> None -> i_key T <> RSpan ->
  table_in B cq gq t -> (depth t < 2 ^ 28)%Z -> (key = HLoc ks \/ key = HMove ks) ->
  outer n ks -> (forall C', X (spot_fetch (HStore C' (State A n) (State B m) op q0) ks)) ->
  opens E kernel_special T
    (TRunning (TCall false T i [HLoc (Slot (at_cell cq)); key; v] k) K (HStore C (State A n) (State B m) op q0))
    (insert_stop E T A n B m op q0 ks X cq gq t key v TReturn (TCaller k :: K)).
Proof.
  intros E T C A n B m op q0 ks X cq gq t key v method i k K Method Mapped Diff Ty
    (At & Nodes & Nd & Heights & Avl) Depth Key Out Acc.
  eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|].
  assert (Sp : is_special i = false) by (destruct Method as [[_ ->]|[_ ->]]; reflexivity).
  rewrite (table_entered _ _ _ _ Sp).
  assert (Safe : forall r, ~ doomed (TReturn r)) by (intros r D; inversion D).
  eapply (fun Run => proj2 (open_table_transport _ _ _ _ Run
    (insert_stop_defined E T A n B m op q0 ks X cq gq t key v TReturn (TCaller k :: K) Safe Ty Key))).
  destruct Method as [[-> ->]|[-> ->]].
  - destruct (Mapped eq_refl) as (vs & V). rewrite enters_137. apply insertion_stops.
    exact (emplace_puts E T C A n B m op q0 ks key vs v X KBool 0 Key V Out (fun C' _ => Acc C')
      (fun H => False_rect _ (Diff H)) t cq gq At Nodes Nd Heights Avl Depth (fun H => False_rect _ (Diff H))).
  - rewrite enters_136. apply insertion_stops.
    exact (try_emplace_puts E T C A n B m op q0 ks key [v] X KBool 0 Key Out (fun C' _ => Acc C')
      (fun H => False_rect _ (Diff H)) t cq gq At Nodes Nd Heights Avl Depth (fun H => False_rect _ (Diff H))).
Qed.

(* A prvalue key of try_emplace is materialized by code_136_value. The
   return continuation and unwind stack remember the same automatic cell.
   Neither a comparison nor an allocation can substitute a new key. *)
Theorem try_value_called : forall E T C A n B m op q0 cq gq t kv v k K,
  i_order T <> None -> i_key T <> RSpan -> table_in B cq gq t -> (depth t < 2 ^ 28)%Z ->
  opens E kernel_special T
    (TRunning (TCall false T 136 [HLoc (Slot (at_cell cq)); HVal kv; v] k) K (HStore C (State A n) (State B m) op q0))
    (insert_stop E T ((n, Cell 0 kv) :: A) (S n) B m op q0 (Auto (at_cell n)) (eq (Some kv)) cq gq t
      (HMove (Auto (at_cell n))) v (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K)).
Proof.
  intros E T C A n B m op q0 cq gq t kv v k K Diff Ty (At & Nodes & Nd & Heights & Avl) Depth.
  eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|].
  rewrite (table_entered _ _ _ _ (eq_refl : is_special 136 = false)), enters_136, code_136_value.
  eapply opens_quiet; [intros R0 H0; apply reach_begin; exact H0|].
  assert (Safe : forall r, ~ doomed (TLeave (TReturn r))) by (intros r D; inversion D).
  eapply (fun Run => proj2 (open_table_transport _ _ _ _ Run
    (insert_stop_defined E T ((n, Cell 0 kv) :: A) (S n) B m op q0 (Auto (at_cell n)) (eq (Some kv)) cq gq t
       (HMove (Auto (at_cell n))) v (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K)
       Safe Ty (or_intror eq_refl)))).
  apply insertion_stops.
  refine (try_emplace_puts E T C ((n, Cell 0 kv) :: A) (S n) B m op q0 (Auto (at_cell n)) (HMove (Auto (at_cell n)))
    [v] (eq (Some kv)) KBool 0 (or_intror eq_refl) (Nat.lt_succ_diag_r n) _ (fun H => False_rect _ (Diff H))
    t cq gq At Nodes Nd Heights Avl Depth (fun H => False_rect _ (Diff H))).
  intros C' _. cbn [spot_fetch autos memory]. symmetry. apply NativeCxxLogic.fetch_here.
Qed.
