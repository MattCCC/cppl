(* From a physical TAsk to the registered TypedTermOrder call. The
   library and the table see the same two keys at their own addresses.
   The machine runs the actual comparator on any pending caller stack,
   keeps its requests and resumes the table on either exit. The caller
   has to relate the current heaps and identify the row of this question.
   A single list for the older comparison judgment additionally needs
   agreement of requests across picks. The full event relation below
   keeps all pick-dependent traces without assuming that agreement. *)
From Stdlib Require Import List ZArith Arith Lia String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableSource
  NativeUnrTableLogic NativeUnrTableTree NativeUnrTableMembers
  NativeUnrMachine NativeUnrLibrary NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared
  NativeUnrTableTurns NativeUnrSpecialSource NativeUnrTableDispatch NativeUnrTableStack.
From CppL Require NativeUnrRun NativeCxxOrderBridge NativeCxxLogic NativeCxxSemantics NativeUnrSource
  NativeKernelLinearValues NativeKernelComparison NativeKernelDescriptions NativeUnrRealize.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.
Module Keys := NativeKernelLinearValues.

Definition comparator : positive := Eval vm_compute in Keys.here "TypedTermOrder::operator()" 0.
Lemma comparator_of : NativeCxxSemantics.for_class C_TypedTermOrder (NativeCxxSemantics.functors kernel_tables)
    = Some comparator.
Proof. vm_compute. reflexivity. Qed.

(* Relate spots to places, including a key kept in automatic storage.
   The mapped value can contain a tree of its own. Only the key of a
   row is compared, so the existing shown relation suffices. *)
Definition key_at_both (h : hstore) (a : spot) (M : NativeCxxLogic.heap) (q : place) : Prop :=
  exists x, Keys.key_fits x /\ spot_fetch h a = Some (Keys.enc_key x) /\ fetch M q = Some (Keys.enc_key x).

Record table_keys (T : instance) (h : hstore) (ks : spot) (t : tree)
    (M : NativeCxxLogic.heap) (p q : place) (g : nat) : Prop := {
  key_held : key_at_both h ks M q;
  keys_bound : NativeCxxLogic.below (next (client h)) M;
  keys_fitted : Forall (fun kv => exists x, Keys.key_fits x /\ fst kv = Keys.enc_key x) (rows t);
  keys_stored : nodes_in (memory (blocks h)) None t;
  keys_shown : exists same rs, shown same (memory (blocks h)) t rs /\ map_at T rs g (State M (next (client h))) p
}.

Definition at_clock (h : hstore) (d : nat) := with_client (State (memory (client h)) d) h.
Lemma keep_keys : forall T h ks t M p q g d, table_keys T h ks t M p q g -> next (client h) <= d ->
  table_keys T (at_clock h d) ks t M p q g.
Proof.
  intros T [C A B op j] ks t M p q g d [(x & Fit & V & F) Low All Nodes (same & rs & Sh & Mp)] Le.
  constructor.
  - exists x. split; [exact Fit|]. split; [unfold at_clock, with_client; rewrite fetch_clock; exact V |exact F].
  - exact (NativeCxxLogic.below_later _ _ _ Low Le).
  - exact All.
  - exact Nodes.
  - exists same,rs. split; [exact Sh|exact (map_clock _ _ _ _ _ d Mp)].
Qed.

Lemma key_at_rank : forall T h ks t M p q g i a, table_keys T h ks t M p q g ->
  nth_error (cells t) i = Some a ->
  key_at_both h (key_spot a) M (member (row_at (stamped g p) i) s_first).
Proof.
  intros T h ks t M p q g i a [_ _ All Nodes (same & rs & Sh & Mp)] At.
  destruct (nodes_row _ _ _ _ _ Nodes At) as (key & v & Row & F).
  destruct (shown_reads _ _ _ _ _ _ _ _ _ _ Nodes Sh Mp At) as (key' & v' & w & _ & F' & L).
  rewrite F in F'. injection F' as <- <-.
  destruct (proj1 (Forall_forall _ _) All _ (nth_error_In _ _ Row)) as (x & Fx & Hx).
  cbn [fst] in Hx. subst key. exists x. split; [exact Fx|]. split.
  - exact (NativeCxxLogic.fetch_member _ _ s_first _ (Keys.enc_key x) F eq_refl).
  - exact (NativeCxxLogic.fetch_member _ _ s_first _ (Keys.enc_key x) L eq_refl).
Qed.

Definition row_places (g : nat) (p q : place) (z : row_question) :=
  let v := member (row_at (stamped g p) (NativeCxxMachine.row_of z)) s_first in
  match z with KeyFirst _ => (q,v) | RowFirst _ => (v,q) end.

Lemma both_operands : forall T h ks t M p q g a b z,
  table_keys T h ks t M p q g -> poses ks (cells t) a b z ->
  key_at_both h a M (fst (row_places g p q z)) /\ key_at_both h b M (snd (row_places g p q z)).
Proof.
  intros T h ks t M p q g a b [i|i] Data [-> [node [Rank ->]]].
  - exact (conj (key_at_rank _ _ _ _ _ _ _ _ _ _ Data Rank) (key_held _ _ _ _ _ _ _ _ Data)).
  - exact (conj (key_held _ _ _ _ _ _ _ _ Data) (key_at_rank _ _ _ _ _ _ _ _ _ _ Data Rank)).
Qed.

Definition operands_at (x y : place) := [RVal (VObj C_TypedTermOrder []); RLoc x; RLoc y].
Definition callback (x y : place) (s : state) := Running (run_entry comparator (operands_at x y)) [] s.
Definition as_result (r : ending bool) : ending rv :=
  match r with Normal b => Normal (RVal (VBool b)) | Thrown e => Thrown e end.
Definition answer (r : ending bool) (t : state) := Stopped (NativeUnrTableStack.returned t (as_result r)).

(* typed_order_at covers the actual call operator, including the calls
   below compare. Each complete run keeps the caller's heap. A raised
   result must be the refusal of an actual request on that very path. *)
Theorem comparator_runs : forall E M c x y u v,
  NativeCxxLogic.below c M -> fetch M x = Some (Keys.enc_key u) -> fetch M y = Some (Keys.enc_key v) ->
  Keys.key_fits u -> Keys.key_fits v ->
  exists d r, c <= d /\
    (match r with Normal b => b = Keys.key_ltb u v | Thrown e => storage_failure e = true end) /\
    leads E run_entry run_open (fun es => charged E r (requests es))
      (callback x y (State M c)) (answer r (State M d)).
Proof.
  intros E M c x y u v Low X Y U V.
  destruct (Keys.typed_order_at (NativeKernelComparison.compare_refines_proof NativeKernelDescriptions.describe_type_spec)
      (NativeUnrRun.choosing_as E) (RLoc x) (RLoc y) u v M c Low X Y U V)
    as ([[L d] a|[L d] e| |] & (fuel & Eval) & End); try contradiction.
  - destruct End as [Mem [Le Eq]]. cbn [memory] in Mem. unfold NativeKernelLogic.yields in Eq. subst L a.
    exists d,(Normal (Keys.key_ltb u v)). split; [exact Le|]. split; [reflexivity|].
    eapply leads_weaken.
    + exact (kernel_body_runs E comparator (operands_at x y) fuel (State M c) (State M d)
        (as_result (Normal (Keys.key_ltb u v))) (Eval fuel (le_n _))).
    + intros es _ e H. discriminate.
  - destruct End as [Mem [Le Fail]]. cbn [memory] in Mem. subst L.
    exists d,(Thrown e). split; [exact Le|]. split; [exact Fail|].
    eapply leads_weaken.
    + exact (kernel_body_runs E comparator (operands_at x y) fuel (State M c) (State M d)
        (as_result (Thrown e)) (Eval fuel (le_n _))).
    + intros es Paid e' H. injection H as <-. exact (Paid e eq_refl).
Qed.

(* The table asks with locations, even for an xvalue or a materialized
   key. Follow the actual Part and Invoke steps of ask_row. *)
Local Open Scope prog_scope.
Definition on_reply (k : bool -> command) (a : rv) := (v <- read a ; truthy v) k.
Definition row_call (p q : place) := ask_row (key_order C_TypedTermOrder) p (RLoc q).

Lemma preparing_call : forall E T rs g s p q z k K pick, map_at T rs g s p ->
  let xy := row_places g p q z in
  step E run_entry run_open pick (Running (row_call p q z k) K s) =
    Some (Action Access, Running (Invoke comparator (operands_at (fst xy) (snd xy)) (on_reply k)) K s).
Proof.
  intros E T rs g s p q z k K pick Mp xy.
  destruct (map_current _ _ _ _ _ Mp) as (c & L & Cur & Gen).
  unfold row_call, ask_row, key_order, NativeUnrSource.map_compare. rewrite comparator_of.
  cbn [part sequel step perform]. rewrite L, Cur, Gen, (row_extended _ _ _ _ _ _ Mp).
  destruct z; reflexivity.
Qed.

Lemma deliver_reply : forall k K r t, suspend (on_reply k) K (answer r t) = ends k K t r.
Proof. intros k K [b|e] t; [destruct b|]; reflexivity. Qed.

Theorem drawn_comparison : forall E T rs g s p q z t r sigma j es, map_at T rs g s p ->
  let xy := row_places g p q z in
  drawn E run_entry run_open sigma (S (S j)) (callback (fst xy) (snd xy) s) es (answer r t) ->
  forall k K, drawn E run_entry run_open sigma j (Running (row_call p q z k) K s)
    (Action Access :: Action Control :: es) (ends k K t r).
Proof.
  intros E T rs g s p q z t r sigma j es Mp xy Run k K.
  rewrite <- deliver_reply. eapply Draw; [exact (preparing_call E T rs g s p q z k K _ Mp)|].
  eapply Draw; [reflexivity|]. exact (suspend_drawn _ _ _ (on_reply k) K _ _ _ _ _ Run).
Qed.

Theorem all_comparisons : forall E T rs g s p q z t r P, map_at T rs g s p ->
  let xy := row_places g p q z in
  leads E run_entry run_open P (callback (fst xy) (snd xy) s) (answer r t) ->
  forall k K, leads E run_entry run_open (fun es => exists fs, es = Action Access :: Action Control :: fs /\ P fs)
    (Running (row_call p q z k) K s) (ends k K t r).
Proof.
  intros E T rs g s p q z t r P Mp xy Run k K. rewrite <- deliver_reply.
  eapply leads_next; [intros pick; exact (preparing_call E T rs g s p q z k K pick Mp)|].
  eapply leads_next; [intros pick; reflexivity|].
  eapply leads_weaken; [exact (suspend_leads _ _ _ (on_reply k) K _ _ _ Run)|].
  intros es H. exists es. split; [reflexivity|exact H].
Qed.

Theorem replay_comparison : forall E T rs g M c n p q z t r P,
  map_at T rs g (State M c) p ->
  let xy := row_places g p q z in
  let body := callback (fst xy) (snd xy) (State M (c + code_width n)) in
  leads E run_entry run_open P body (answer r t) ->
  forall wanted, (forall es, runs E run_entry run_open body es (answer r t) -> requests es = wanted) ->
  comparison E run_entry run_open n (row_call p q) M z c wanted (memory t) (next t) r.
Proof.
  intros E T rs g M c n p q z [M' d] r P Mp xy body Run wanted Exact.
  exists (turn E). replace (turning E (turn E)) with E by (destruct E; reflexivity). intros k K.
  eapply leads_weaken.
  - exact (all_comparisons E T rs g _ p q z _ _ _ (map_clock _ _ _ _ _ _ Mp) (recorded _ _ _ _ _ _ Run) k K).
  - intros es (fs & -> & Whole & _). exact (Exact fs Whole).
Qed.

Definition resumed_at (h : hstore) (k : bool -> tcommand) (K : list tframe) (d : nat) (r : ending bool) : tconfig :=
  lands k K (at_clock h d) r.
Definition reply_mark (h : hstore) (a b : spot) (r : ending bool) : mark :=
  match r with
  | Normal bit => Asked a b (spot_fetch h a) (spot_fetch h b) bit
  | Thrown e => Refused a b e
  end.
Definition typed_reply (h : hstore) (a b : spot) (r : ending bool) : Prop :=
  exists x y, spot_fetch h a = Some (Keys.enc_key x) /\ spot_fetch h b = Some (Keys.enc_key y) /\
    Keys.key_fits x /\ Keys.key_fits y /\
    match r with Normal bit => bit = Keys.key_ltb x y | Thrown e => storage_failure e = true end.

Definition comparison_reply E T h a b k K ks t M p q g z (R : list mark -> tconfig -> Prop) : Prop :=
  let c := next (client h) in
  let n := List.length (cells t) in
  let s := State M (c + code_width n) in
  let xy := row_places g p q z in
  let body := callback (fst xy) (snd xy) s in
  exists d r, c + code_width n <= d /\ typed_reply h a b r /\
    table_keys T (at_clock h d) ks t M p q g /\
    leads E run_entry run_open (fun es => charged E r (requests es)) body (answer r (State M d)) /\
    (forall f F, leads E run_entry run_open
       (fun es => exists fs, es = Action Access :: Action Control :: fs /\
          runs E run_entry run_open body fs (answer r (State M d)) /\ charged E r (requests fs))
       (Running (row_call p q z f) F s) (ends f F (State M d) r)) /\
    (forall rs, (forall es, runs E run_entry run_open body es (answer r (State M d)) -> requests es = rs) ->
       comparison E run_entry run_open n (row_call p q) M z c rs M d r) /\
    opens E kernel_special T (resumed_at h k K d r) (fun ms => R (reply_mark h a b r :: ms)).

Lemma compare_here : forall E T h a b k K ks t M p q g z (R : list mark -> tconfig -> Prop),
  table_keys T h ks t M p q g -> poses ks (cells t) a b z ->
  (forall C bit, opens E kernel_special T (TRunning (k bit) K (with_client C h))
     (fun ms => R (Asked a b (spot_fetch h a) (spot_fetch h b) bit :: ms))) ->
  (forall C e, opens E kernel_special T (TUnwound e K (with_client C h)) (fun ms => R (Refused a b e :: ms))) ->
  comparison_reply E T h a b k K ks t M p q g z R.
Proof.
  intros E T h a b k K ks t M p q g z R Data At Yes No.
  destruct (both_operands _ _ _ _ _ _ _ _ _ _ _ Data At) as [[x [X [A L]]] [y [Y [B F]]]].
  set (c := next (client h)). set (n := List.length (cells t)).
  pose proof (NativeCxxLogic.below_later c (c + code_width n) M (keys_bound _ _ _ _ _ _ _ _ Data) (Nat.le_add_r _ _)) as Low.
  destruct (comparator_runs E _ _ _ _ x y Low L F X Y) as (d & r & Le & Result & Run).
  unfold comparison_reply. exists d,r. split; [exact Le|]. split.
  - exists x,y. exact (conj A (conj B (conj X (conj Y Result)))).
  - split; [exact (keep_keys _ _ _ _ _ _ _ _ d Data (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Le))|].
    destruct (keys_shown _ _ _ _ _ _ _ _ Data) as (same & rs & _ & Mp).
    split; [exact Run|]. split.
    + exact (all_comparisons E T rs g _ p q z _ _ _ (map_clock _ _ _ _ _ _ Mp) (recorded _ _ _ _ _ _ Run)).
    + split.
      * exact (replay_comparison E T rs g M c n p q z (State M d) r _ Mp Run).
      * destruct r as [bit|e]; [apply Yes|apply No].
Qed.

(* Take the defined table steps to the first actual callback. Its two
   continuations come from opens_next, hence still denote the original
   member contract, including all earlier notes and possible exceptions. *)
Theorem opens_compare : forall E T x R, i_order T = Some C_TypedTermOrder -> opens E kernel_special T x R ->
  exists es ns y, truns E kernel_special x es ns y /\ Forall defined es /\
    (R (noting ns) y \/
     exists a b k K h, y = TRunning (TAsk C_TypedTermOrder (HLoc a) (HLoc b) k) K h /\
       forall ks t M p q g z, table_keys T h ks t M p q g -> poses ks (cells t) a b z ->
         comparison_reply E T h a b k K ks t M p q g z (fun ms => R (noting ns ++ ms))).
Proof.
  intros E T x R Order Run.
  destruct (opens_next _ _ _ _ _ Run ltac:(rewrite Order; discriminate)) as (es & ns & y & Steps & Def & Exit).
  exists es,ns,y. split; [exact Steps|]. split; [exact Def|].
  destruct Exit as [Done|(o & a & b & k & K & h & Is & -> & Yes & No)]; [left; exact Done|].
  right. rewrite Order in Is. injection Is as <-. exists a,b,k,K,h. split; [reflexivity|].
  intros ks t M p q g z Data At. apply compare_here; [exact Data |exact At |exact Yes |exact No].
Qed.
