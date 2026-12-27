(* Search with a real, picked comparator. Each invocation has its own
   finite list of requests. The same list occurs on the source stack
   for the same picks, with no equality across different picks.
   The search retains the caller's heap relation and recovers both
   arguments from the member's trace at each suspension. Only a client
   reference whose value X leaves open still needs a current read. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableSource
  NativeUnrTableLogic NativeUnrTableTree NativeUnrTableMembers NativeUnrMachine NativeUnrLibrary
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrSpecialSource NativeUnrTableStack
  NativeUnrTableCallbacks NativeUnrTableQuestions.
From CppL Require NativeUnrRun NativeCxxOrderBridge NativeCxxLogic.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

(* A single drawn run, including nested calls and the actual picks.
   Replacing unused turns preserves its entire event list. *)
Lemma drawn_turns : forall E enter open sigma j x es y,
  drawn E enter open sigma j x es y -> ~ ended y ->
  ~ ended x /\ clock x <= clock y /\
  forall u, inside (clock x) (clock y) (turn E) u ->
    drawn (turning E u) enter open sigma j x es y.
Proof.
  intros E enter open sigma j x es y Run Live.
  induction Run as [j x|j x e z es y Step _ IH].
  - split; [exact Live|]. split; [apply le_n|intros; constructor].
  - destruct (IH Live) as (Active & Le & Later).
    split; [destruct x; [exact (fun F => F)|exact (fun F => F)|discriminate Step]|].
    destruct (clock_moves E enter open (turn E) (refuses E) (sigma j) x e z Step)
      as [[[End|Same] Any]|(Next & _ & Act)].
    + contradiction.
    + split; [lia|]. intros u Inside.
      eapply Draw; [exact (Any u (refuses E)) | apply Later; rewrite Same; exact Inside].
    + split; [lia|]. intros u Inside. eapply Draw.
      * exact (Act u (refuses E) (Inside (clock x) ltac:(lia)) eq_refl).
      * apply Later. intros i L. apply Inside; lia.
Qed.

(* Pick indices belong to the concrete caller. The two steps leading
   to the comparator are Part and Invoke. All later requests, including
   refusals, are those of this very execution, in the same order. *)
Definition picked_comparison E M c n p q g z d r : Prop :=
  let xy := row_places g p q z in
  let s := State M (c + code_width n) in
  let t := State M d in
  exists plan, outside c (c + code_width n) (turn E) plan /\
    (forall u, inside c d plan u -> named (turning E u) n (State M c) = Some z) /\
    forall sigma j, exists es,
      drawn E run_entry run_open sigma (S (S j)) (callback (fst xy) (snd xy) s) es (answer r t) /\
      charged E r (requests es) /\
      forall u, inside c d plan u -> forall k K,
        drawn (turning E u) run_entry run_open sigma j (Running (row_call p q z k) K s)
          (Action Access :: Action Control :: es) (ends k K t r).

Theorem picked_replay : forall E T rs g M c n p q z d r, map_at T rs g (State M c) p ->
  NativeCxxMachine.row_of z < n -> c + code_width n <= d ->
  let xy := row_places g p q z in
  leads E run_entry run_open (fun es => charged E r (requests es))
    (callback (fst xy) (snd xy) (State M (c + code_width n))) (answer r (State M d)) ->
  picked_comparison E M c n p q g z d r.
Proof.
  intros E T rs g M c n p q z d r Mp Row Le xy Body.
  set (w := code_width n) in *. unfold picked_comparison.
  exists (turn (spelling E c w (code_of z))).
  split; [intros i L; exact (spelling_outside E c w (code_of z) i L)|].
  split.
  - intros u Inside. apply named_spelled; [exact Row|]. intros i Lt. fold w in Lt |- *.
    cbn [next]. change (turn (turning E u)) with u. rewrite Inside by lia.
    rewrite (spelling_there E c w _ _ Lt). apply digit_spelled.
  - intros sigma j. destruct (leads_drawn _ _ _ _ _ _ Body sigma (S (S j))) as (es & Drawn & Cost).
    exists es. split; [exact Drawn|]. split; [exact Cost|]. intros u Inside k K.
    pose proof (drawn_comparison E T rs g _ p q z _ _ sigma j es (map_clock _ _ _ _ _ (c+w) Mp) Drawn k K) as Real.
    assert (Live : ~ ended (ends k K (State M d) r)) by (destruct r; exact (fun F => F)).
    destruct (drawn_turns _ _ _ _ _ _ _ _ Real Live) as (_ & _ & Replay).
    apply Replay. intros i L. destruct r; cbn [clock ends next] in L;
      rewrite Inside, spelling_outside by lia; reflexivity.
Qed.

(* A descent records the contents of both arguments. At a node they
   are the key stored in the tree. At the caller's spot they satisfy
   the member's predicate X, even after an earlier callback. *)
Definition observed (h : hstore) (ks : spot) (X : option value -> Prop) (a : spot) (x : option value) :=
  spot_fetch h a = x \/ (a = ks /\ X x).

Definition inspected (h : hstore) (ks : spot) (X : option value -> Prop) (m : mark) :=
  match m with
  | Asked a b x y _ => observed h ks X a x /\ observed h ks X b y
  | _ => True
  end.

Lemma branch_key : forall h parent l a k v level r,
  nodes_in (memory (blocks h)) parent (Branch l a k v level r) ->
  spot_fetch h (key_spot a) = Some k.
Proof.
  intros h parent l a k v level r [[g L] _]. cbn [key_spot spot_fetch].
  unfold fetch. cbn [root at_cell member]. rewrite L. reflexivity.
Qed.

Lemma descent_inspected : forall h ks X t ms i f,
  descent ks X t ms i f -> forall parent, nodes_in (memory (blocks h)) parent t ->
  Forall (inspected h ks X) ms.
Proof.
  intros h ks X t ms i f D. induction D as
    [|l a k v u r x ms i f H _ IH|l a k v u r x y ms i f H G _ IH|l a k v u r x y H G];
    intros parent N; [constructor| | |].
  all: pose proof (branch_key _ _ _ _ _ _ _ _ N) as Key; destruct N as [_ [L R]];
       constructor; [exact (conj (or_intror (conj eq_refl H)) (or_introl Key))|].
  - exact (IH _ L).
  - constructor; [exact (conj (or_introl Key) (or_intror (conj eq_refl G))) |exact (IH _ R)].
  - constructor; [exact (conj (or_introl Key) (or_intror (conj eq_refl G))) |constructor].
Qed.

Lemma refused_inspected : forall h ks X t ms e,
  refused ks X t ms e -> forall parent, nodes_in (memory (blocks h)) parent t ->
  Forall (inspected h ks X) ms.
Proof.
  intros h ks X t ms e F. induction F as
    [|l a k v u r x e H|l a k v u r x ms e H _ IH|l a k v u r x y ms e H G _ IH];
    intros parent N; [constructor; [exact I|constructor]| | |].
  all: pose proof (branch_key _ _ _ _ _ _ _ _ N) as Key; destruct N as [_ [L R]];
       constructor; [exact (conj (or_intror (conj eq_refl H)) (or_introl Key))|].
  - constructor; [exact I|constructor].
  - exact (IH _ L).
  - constructor; [exact (conj (or_introl Key) (or_intror (conj eq_refl G))) |exact (IH _ R)].
Qed.

(* The heap shown to the library is that of the caller. The physical
   machine may extend its automatic stack while moving to a question.
   Keep the entry heap as a reference and compare the two locations
   actually read at that question. *)
Record searching E T x R h0 ks X t M p q g : Prop := {
  search_order : i_order T = Some C_TypedTermOrder;
  entry_keys : NativeUnrTableCallbacks.table_keys T h0 ks t M p q g;
  entry_clock : table_clock x = Some (next (client h0));
  search_open : opens E kernel_special T x R;
  search_ranks : covers_rows ks t R;
  search_reads : forall ms y, R ms y -> Forall (inspected h0 ks X) ms
}.

Lemma after_reply : forall E T x R h0 ks X t M p q g h a b k K d r,
  searching E T x R h0 ks X t M p q g -> next (client h0) <= d ->
  opens E kernel_special T (resumed_at h k K d r) (fun ms => R (reply_mark h a b r :: ms)) ->
  searching E T (resumed_at h k K d r) (fun ms => R (reply_mark h a b r :: ms)) (at_clock h0 d) ks X t M p q g.
Proof.
  intros E T x R h0 ks X t M p q g h a b k K d r [Ord Data Start Run All Obs] Le Continue.
  constructor; [exact Ord|exact (keep_keys _ _ _ _ _ _ _ _ _ Data Le)|destruct r; reflexivity
                |exact Continue|apply covers_later; exact All|].
  intros ms y Result. pose proof (Forall_inv_tail (Obs _ _ Result)) as Tail.
  eapply Forall_impl; [|exact Tail]. intros [v|a' b' u v bit|a' b' e] H; [exact I| |exact I].
  destruct h0 as [C A B op j]. cbn [inspected] in *. unfold observed, at_clock, with_client.
  rewrite !fetch_clock. exact H.
Qed.

(* X is fixed for an addressed key in member storage. When it describes
   a client reference, only its current read needs to agree. *)
Definition key_matches (h0 h : hstore) ks (X : option value -> Prop) :=
  X (spot_fetch h ks) -> spot_fetch h0 ks = spot_fetch h ks.

Lemma observed_now : forall h0 h ks X a,
  observed h0 ks X a (spot_fetch h a) -> key_matches h0 h ks X -> spot_fetch h0 a = spot_fetch h a.
Proof. intros h0 h ks X a [Same|[-> Read]] Match; [exact Same|exact (Match Read)]. Qed.

Lemma observed_pair : forall T h0 h ks X t M p q g a b z bit,
  NativeUnrTableCallbacks.table_keys T h0 ks t M p q g ->
  poses ks (cells t) a b z -> inspected h0 ks X (Asked a b (spot_fetch h a) (spot_fetch h b) bit) ->
  key_matches h0 h ks X ->
  let xy := row_places g p q z in
  key_at_both h a M (fst xy) /\ key_at_both h b M (snd xy).
Proof.
  intros T h0 h ks X t M p q g a b z bit Data Rank [A B] Match xy.
  destruct (both_operands _ _ _ _ _ _ _ _ _ _ _ Data Rank) as [[u [Fu [U L]]] [v [Fv [V R]]]].
  rewrite (observed_now _ _ _ _ _ A Match) in U. rewrite (observed_now _ _ _ _ _ B Match) in V.
  exact (conj (ex_intro _ u (conj Fu (conj U L))) (ex_intro _ v (conj Fv (conj V R)))).
Qed.

Definition continues E T R h0 ks X t M p q g h a b k K z : Prop :=
  let c := next (client h0) in
  let n := List.length (cells t) in
  let xy := row_places g p q z in
  key_at_both h a M (fst xy) /\ key_at_both h b M (snd xy) /\
  exists d r, c + code_width n <= d /\ typed_reply h a b r /\
    picked_comparison E M c n p q g z d r /\
    searching E T (resumed_at h k K d r) (fun ms => R (reply_mark h a b r :: ms)) (at_clock h0 d) ks X t M p q g.

Theorem continue_search : forall E T x R h0 ks X t M p q g h a b k K z bit,
  searching E T x R h0 ks X t M p q g ->
  poses ks (cells t) a b z -> inspected h0 ks X (Asked a b (spot_fetch h a) (spot_fetch h b) bit) ->
  (forall C bit', opens E kernel_special T (TRunning (k bit') K (with_client C h))
     (fun ms => R (Asked a b (spot_fetch h a) (spot_fetch h b) bit' :: ms))) ->
  (forall C e, opens E kernel_special T (TUnwound e K (with_client C h)) (fun ms => R (Refused a b e :: ms))) ->
  key_matches h0 h ks X -> continues E T R h0 ks X t M p q g h a b k K z.
Proof.
  intros E T x R h0 ks X t M p q g h a b k K z bit Find Rank Seen Yes No Match.
  pose proof Find as [_ Data _ _ _ _].
  destruct (observed_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Data Rank Seen Match) as [Left Right].
  unfold continues. split; [exact Left|]. split; [exact Right|].
  destruct Left as (u & U & L & A). destruct Right as (v & V & G & B).
  set (c := next (client h0)). set (n := List.length (cells t)).
  pose proof (NativeCxxLogic.below_later c (c + code_width n) M (keys_bound _ _ _ _ _ _ _ _ Data) (Nat.le_add_r _ _)) as Low.
  destruct (comparator_runs E _ _ _ _ u v Low A B U V) as (d & r & Le & Result & Body).
  exists d,r. split; [exact Le|]. split.
  - exists u,v. exact (conj L (conj G (conj U (conj V Result)))).
  - split.
    + destruct (keys_shown _ _ _ _ _ _ _ _ Data) as (same & rs & _ & Mp).
      exact (picked_replay E T rs g M c n p q z d r Mp (poses_row _ _ _ _ _ Rank) Le Body).
    + eapply after_reply; [exact Find |exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Le)|].
      destruct r as [bit'|e]; [apply Yes|apply No].
Qed.

Definition next_search E T x R h0 ks X t M p q g : Prop :=
  exists es ns y, truns E kernel_special x es ns y /\ Forall defined es /\
    (R (noting ns) y \/
     exists a b k K h z, y = TRunning (TAsk C_TypedTermOrder (HLoc a) (HLoc b) k) K h /\
       ns = [] /\ next (client h0) = next (client h) /\ poses ks (cells t) a b z /\
       (key_matches h0 h ks X -> continues E T R h0 ks X t M p q g h a b k K z)).

Theorem search_step : forall E T x R h0 ks X t M p q g,
  searching E T x R h0 ks X t M p q g -> next_search E T x R h0 ks X t M p q g.
Proof.
  intros E T x R h0 ks X t M p q g Find. pose proof Find as [Order Data Start Run Covered Reads].
  destruct (opens_next _ _ _ _ _ Run ltac:(rewrite Order; discriminate)) as (es & ns & y & Steps & Def & Exit).
  exists es,ns,y. split; [exact Steps|]. split; [exact Def|].
  destruct Exit as [Done|(o & a & b & k & K & h & Is & -> & Yes & No)]; [left; exact Done|].
  rewrite Order in Is. injection Is as <-.
  destruct (opens_has_result _ _ _ _ _ (Yes (client h) true)) as (ms & y & Finish).
  destruct (Covered _ _ Finish (noting ns) _ _ _ _ true ms eq_refl) as (Quiet & z & Rank).
  rewrite notes_of_noting in Quiet. subst ns. right. exists a,b,k,K,h,z.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - pose proof (run_clock _ _ _ _ _ _ _ Steps eq_refl eq_refl) as Time.
    rewrite Start in Time. injection Time as Time. exact Time.
  - split; [exact Rank|]. exact (continue_search _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true
       Find Rank (Forall_inv (Reads _ _ Finish)) Yes No).
Qed.
