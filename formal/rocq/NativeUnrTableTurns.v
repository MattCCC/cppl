(* Turning the comparison trace of OrderedTable into one library policy.

   NativeUnrTableSearch.clocked asks each comparator to finish alike for
   every platform giving the same allocation answers. In this file each
   comparator need only finish for one choice of turns. Its choices on
   the clocks it consumes are enough to replay that call, for every pick.
   Calls may consume different numbers of clocks, change client storage
   or throw. Reserve the digits for the walk between the calls. On a
   script this condition is necessary and sufficient (script_exact).

   compared_find_turns connects the result to the translated find member.
   compared_put_turns and compared_put_raises provide the search part of
   emplace and try_emplace up to the existing library_put continuation.
   None of these facts builds a host or relates table keys to caller
   objects. That relation is needed at each TAsk. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelOrderedTable NativeUnrTarget NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableRead NativeUnrTableSites NativeUnrMachine NativeUnrLibrary
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared.
From CppL Require NativeCxxDirected NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.

Section Timing.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.

(* A completed segment ending in a live state uses turns only from the
   half-open interval of clocks it traverses. Preserve every pick, including
   the picks of nested calls. Keep the allocator and the whole trace predicate. *)
Lemma segment_turns : forall t P x y, leads (turning E t) enter open P x y -> ~ ended y ->
  ~ ended x /\ clock x <= clock y /\
  forall t', (forall i, clock x <= i < clock y -> t' i = t i) ->
    leads (turning E t') enter open P x y.
Proof.
  intros t P x y Run. induction Run as [P x Nil|P x y (p & e & z & First) _ IH]; intro Live.
  - split; [exact Live|]. split; [lia | intros; constructor; exact Nil].
  - assert (Head : forall pick a u, step (turning E t) enter open pick x = Some (a, u) ->
        clock x <= clock u /\ clock u <= clock y /\
        forall t', (forall i, clock x <= i < clock y -> t' i = t i) ->
          step (turning E t') enter open pick x = Some (a, u)).
    { intros pick a u S. destruct (IH pick a u S Live) as (Active & Le & _).
      destruct (clock_moves E enter open t (refuses E) pick x a u S) as [[[End|Same] Any]|(Next & _ & Act)].
      - contradiction.
      - split; [lia|]. split; [exact Le | intros t' _; exact (Any t' (refuses E))].
      - split; [lia|]. split; [exact Le|]. intros t' Eq. exact (Act t' (refuses E) (Eq (clock x) ltac:(lia)) eq_refl). }
    assert (Active : ~ ended x) by (destruct x; [exact (fun F => F) | exact (fun F => F) | discriminate First]).
    destruct (Head p e z First) as (Lo & Hi & Shift).
    split; [exact Active|]. split; [lia|]. intros t' Eq. apply Onward.
    + exists p, e, z. exact (Shift t' Eq).
    + intros pick a u S. destruct (progress (turning E t) enter open pick x) as [[o ->]|(a0 & u0 & Step)].
      * contradiction (Active I).
      * destruct (Head pick a0 u0 Step) as (Start & _ & Same). rewrite (Same t' Eq) in S.
        injection S as <- <-. apply (proj2 (proj2 (IH _ _ _ Step Live))). intros i L. apply Eq. lia.
Qed.

Lemma arrival_turns : forall t A (m : prog A) s rs s' r,
  arrives (turning E t) enter open m s rs s' r ->
  next s <= next s' /\ forall t', (forall i, next s <= i < next s' -> t' i = t i) ->
    arrives (turning E t') enter open m s rs s' r.
Proof.
  intros t A m s rs s' r Run.
  assert (Go : forall k K, next s <= next s' /\
      forall t', (forall i, next s <= i < next s' -> t' i = t i) ->
       goes (turning E t') enter open rs (Running (m k) K s) (ends k K s' r)).
  { intros k K. specialize (Run k K). destruct r; exact (proj2 (segment_turns t _ _ _ Run (fun F => F))). }
  split; [exact (proj1 (Go (fun _ => Return (RVal VUnit)) []))|].
  intros t' Eq k K. exact (proj2 (Go k K) t' Eq).
Qed.

(* No digits are consulted when there is no row. *)
Definition digits (n : nat) := if Nat.eqb n 0 then 0 else code_width n.
Definition outside (c d : nat) (base t : nat -> nat) :=
  forall i, i < c \/ d <= i -> t i = base i.
Definition inside (c d : nat) (base t : nat -> nat) :=
  forall i, c <= i < d -> t i = base i.

Lemma quiet_digits : forall n M c base, exists t,
  outside c (c + digits n) base t /\ forall u, inside c (c + digits n) t u ->
  settles (turning E u) n (State M c) (State M (c + digits n)).
Proof.
  intros n M c base. unfold digits, settles. destruct (Nat.eqb n 0).
  - exists base. split; [intros i _; reflexivity | intros; rewrite Nat.add_0_r; reflexivity].
  - exists (turn (spelling (turning E base) c (code_width n) 0)).
    split; [intros i L; exact (spelling_outside (turning E base) c _ 0 i L)|].
    intros u Yes. split; [|symmetry; exact (turned_is n (State M c))].
    apply named_silent. intros i Hi. cbn [next]. change (turn (turning E u)) with u.
    rewrite Yes by lia. rewrite (spelling_there _ _ _ _ _ Hi), NativeCxxDirected.in_binary_zero. reflexivity.
Qed.

(* Each comparison need only have run for one choice of turns. Its own
   choice may differ from every other comparison's. *)
Definition comparison n (ask : row_question -> prog bool) M q c rs M' d r :=
  exists t, arrives (turning E t) enter open (ask q)
    (State M (c + code_width n)) rs (State M' d) r.

Lemma comparison_digits : forall n ask M q c rs M' d r,
  NativeCxxMachine.row_of q < n -> comparison n ask M q c rs M' d r ->
  c + code_width n <= d /\ forall base, exists t, outside c d base t /\
  forall u, inside c d t u ->
    named (turning E u) n (State M c) = Some q /\
    arrives (turning E u) enter open (ask q) (turned n (State M c)) rs (State M' d) r.
Proof.
  intros n ask M q c rs M' d r Row (v & Run). destruct (arrival_turns _ _ _ _ _ _ _ Run) as [Le Again].
  cbn [next] in Le, Again. split; [exact Le|]. intro base.
  set (w := code_width n) in *. set (f := fun i => if (c + w <=? i) && (i <? d) then v i else base i).
  exists (turn (spelling (turning E f) c w (code_of q))).
  split.
  - intros i L. rewrite spelling_outside by lia. change (f i = base i). unfold f.
    destruct (Nat.leb_spec0 (c + w) i), (Nat.ltb_spec0 i d); try reflexivity; lia.
  - intros u Eq. split.
    + apply named_spelled; [exact Row|]. intros i Hi. fold w in Hi |- *. cbn [next].
      change (turn (turning E u)) with u. rewrite Eq by lia. rewrite (spelling_there _ _ _ _ _ Hi). apply digit_spelled.
    + rewrite turned_is. apply Again. intros i L. rewrite Eq by lia. rewrite spelling_outside by lia.
      change (f i = v i). unfold f. destruct (Nat.leb_spec0 (c + w) i), (Nat.ltb_spec0 i d); try reflexivity; lia.
Qed.

(* The successful comparisons, with a possible final throw. The requests
   include exactly those of the comparisons, in their original order. *)
Fixpoint comparisons n (ask : row_question -> prog bool) M (qs : list (row_question * bool))
    (last : option (row_question * exception_kind)) c rs M' d : Prop :=
  match qs with
  | [] => match last with
          | None => rs = [] /\ M' = M /\ d = c + digits n
          | Some (q,e) => comparison n ask M q c rs M' d (Thrown e)
          end
  | (q,a) :: tail => exists M1 mid first rest, rs = first ++ rest /\
      comparison n ask M q c first M1 mid (Normal a) /\ comparisons n ask M1 tail last mid rest M' d
  end.

Definition within_rows n (qs : list (row_question * bool)) (last : option (row_question * exception_kind)) :=
  Forall (fun qa => NativeCxxMachine.row_of (fst qa) < n) qs /\
  match last with Some (q,_) => NativeCxxMachine.row_of q < n | None => True end.

Lemma script_rows : forall key cs ms qs last, script key cs ms qs last ->
  within_rows (List.length cs) qs last.
Proof.
  intros key cs ms qs last.
  assert (Range : forall xs, Forall2 (answered key cs) xs qs ->
     Forall (fun qa => NativeCxxMachine.row_of (fst qa) < List.length cs) qs).
  { intros xs R. induction R as [|m qa xs ys (a & b & x & y & _ & P) _ IH]; constructor;
      [exact (poses_row _ _ _ _ _ P) | exact IH]. }
  destruct last as [[q e]|]; cbn [script within_rows].
  - intros (xs & a & b & _ & R & P). exact (conj (Range xs R) (poses_row _ _ _ _ _ P)).
  - intro R. exact (conj (Range ms R) I).
Qed.

Lemma comparison_segment : forall n ask M qs last c rs M' d,
  within_rows n qs last -> comparisons n ask M qs last c rs M' d ->
  c <= d /\ forall base, exists t, outside c d base t /\ forall u, inside c d t u ->
    heard (turning E u) enter open n ask qs last (State M c) rs (State M' d).
Proof.
  intros n ask M qs last. revert M. induction qs as [|[q a] qs IH]; intros M c rs M' d [Rows Last] Run.
  - destruct last as [[q e]|].
    + destruct (comparison_digits _ _ _ _ _ _ _ _ _ Last Run) as [Le Build]. split; [lia|]. intro base.
      destruct (Build base) as (t & Out & Named). exists t. split; [exact Out|].
      intros u Eq. destruct (Named u Eq) as [Name Body]. apply FailsNow; assumption.
    + destruct Run as (-> & -> & ->). split; [lia|]. intro base.
      destruct (quiet_digits n M c base) as (t & Out & End). exists t. split; [exact Out|].
      intros u Eq. specialize (End u Eq). cbn [heard]. unfold searches, settles in *. destruct (Nat.eqb n 0).
      * exact (conj eq_refl (conj eq_refl End)).
      * destruct End as [Name ->]. apply HearsOut, Name.
  - inversion Rows as [|? ? Row Rest]; subst. cbn [fst] in Row.
    destruct Run as (M1 & mid & first & rest & -> & One & More).
    destruct (comparison_digits _ _ _ _ _ _ _ _ _ Row One) as [Le Start].
    destruct (IH M1 mid rest M' d (conj Rest Last) More) as [Le' Continue].
    split; [lia|]. intro base. destruct (Start base) as (t & Out & Named).
    destruct (Continue t) as (v & Out' & Listen). exists v. split.
    + intros i L. rewrite Out', Out by lia. reflexivity.
    + intros u Same. destruct (Named u) as [Name Body].
      { intros i L. rewrite Same, Out' by lia. reflexivity. }
      assert (Eq : inside mid d v u) by (intros i L; apply Same; lia).
      specialize (Listen u Eq). destruct last as [[p e]|].
      * eapply FailsLater; eassumption.
      * cbn [heard] in Listen |- *. unfold searches in Listen |- *.
        rewrite (proj2 (Nat.eqb_neq n 0) ltac:(lia)) in Listen |- *. eapply HearsOne; eassumption.
Qed.

(* The former all-platform condition implies the per-call obligations. *)
Lemma clocked_comparisons : forall n ask M qs last c rs d, n <> 0 ->
  clocked E enter open n ask M qs last c rs d -> comparisons n ask M qs last c rs M d.
Proof.
  intros n ask M qs last c rs d Nonempty Run.
  induction Run as [c|q e c rs d _ _ Body|q a qs last c first mid rest d _ _ Body _ IH].
  - cbn [comparisons]. unfold digits. rewrite (proj2 (Nat.eqb_neq n 0) Nonempty). repeat split.
  - exists (turn E). apply Body. intros op i ds; reflexivity.
  - exists M, mid, first, rest. split; [reflexivity|]. split; [|exact IH]. exists (turn E). apply Body. intros op i ds; reflexivity.
Qed.

(* Use the original allocation policy, change no turn of the caller,
   and reserve the second consultation after the row is made. *)
Definition unchanged_outside n c d c2 (base t : nat -> nat) :=
  forall i, i < c \/ d <= i < c2 \/ c2 + digits n <= i -> t i = base i.

Theorem script_policy : forall key cs ms qs last ask M c rs M' d, script key cs ms qs last ->
  comparisons (List.length cs) ask M qs last c rs M' d ->
  forall M2 c2 base, d <= c2 -> exists t,
    alike E (turning E t) /\ unchanged_outside (List.length cs) c d c2 base t /\
    heard (turning E t) enter open (List.length cs) ask qs last (State M c) rs (State M' d) /\
    settles (turning E t) (List.length cs) (State M2 c2) (State M2 (c2 + digits (List.length cs))).
Proof.
  intros key cs ms qs last ask M c rs M' d Script Run M2 c2 base Le.
  destruct (comparison_segment _ _ _ _ _ _ _ _ _ (script_rows _ _ _ _ _ Script) Run) as [Move Build].
  destruct (quiet_digits (List.length cs) M2 c2 base) as (b & Out & Quiet).
  destruct (Build b) as (t & Same & Listen). exists t. split; [intros op i ds; reflexivity|]. split.
  - intros i L. rewrite Same, Out by lia. reflexivity.
  - split; [apply Listen; intros i _; reflexivity|]. apply Quiet. intros i L. apply Same. lia.
Qed.

(* Necessity holds without any assumption on the walk. Thus the local
   comparator obligations characterize existence of a single policy. *)
Lemma heard_comparisons : forall turns n ask qs last s rs s',
  heard (turning E turns) enter open n ask qs last s rs s' ->
  comparisons n ask (memory s) qs last (next s) rs (memory s') (next s').
Proof.
  intros turns n ask qs last s rs s' H. destruct last as [[last e]|].
  - cbn [heard] in H. induction H as [q s rs s' _ Body|q a qs p s first mid rest s' _ Body _ IH].
    + exists turns. rewrite turned_is in Body. destruct s'. exact Body.
    + exists (memory mid), (next mid), first, rest. split; [reflexivity|]. split; [|exact IH].
      exists turns. rewrite turned_is in Body. destruct mid. exact Body.
  - cbn [heard] in H. unfold searches in H. destruct (Nat.eqb n 0) eqn:N.
    + destruct H as (-> & -> & ->). cbn [comparisons]. unfold digits. rewrite N, Nat.add_0_r. repeat split.
    + induction H as [s _|q a qs s first mid rest s' _ Body _ IH].
      * rewrite turned_is. cbn [comparisons next memory]. unfold digits. rewrite N. repeat split.
      * exists (memory mid), (next mid), first, rest. split; [reflexivity|]. split; [|exact IH].
        exists turns. rewrite turned_is in Body. destruct mid. exact Body.
Qed.

Theorem script_exact : forall key cs ms qs last ask M c rs M' d, script key cs ms qs last ->
  (comparisons (List.length cs) ask M qs last c rs M' d <->
   exists turns, heard (turning E turns) enter open (List.length cs) ask qs last (State M c) rs (State M' d)).
Proof.
  intros key cs ms qs last ask M c rs M' d Script. split.
  - intro Run. destruct (proj2 (comparison_segment _ _ _ _ _ _ _ _ _ (script_rows _ _ _ _ _ Script) Run) (turn E))
      as (turns & _ & Done). exists turns. exact (Done turns (fun _ _ => eq_refl)).
  - intros (turns & H). exact (heard_comparisons _ _ _ _ _ _ _ _ H).
Qed.

(* A search is finished before the row is made. Later choices can be
   made independently, including a second consultation after insertion. *)
Lemma walk_search : forall key X t ms i f, descent key X t ms i f ->
  exists qs, script key (cells t) ms qs None /\
  forall less p k M c rs M' d, comparisons (List.length (cells t)) (ask_row less p k) M qs None c rs M' d ->
  forall base, exists turns, outside c d base turns /\ forall u, inside c d turns u ->
    arrives (turning E u) enter open (find_row less p k (List.length (cells t))) (State M c) rs (State M' d)
      (Normal (i, match f with Some _ => true | None => false end)).
Proof.
  intros key X t ms i f D. destruct (descent_walks _ _ _ _ _ _ D) as (qs & b & S & W & P & Con & Result).
  exists qs. split; [exact S|]. intros less p k M c rs M' d Run base.
  destruct (proj2 (comparison_segment _ _ _ _ _ _ _ _ _ (script_rows key (cells t) ms qs None S) Run) base)
    as (turns & Out & H).
  exists turns. split; [exact Out|]. intros u Eq. unfold find_row. rewrite <- Result, <- (app_nil_r rs).
  eapply arrives_then; [exact (sought_hears _ _ _ _ _ _ _ _ _ b (H u Eq) W P Con) | apply arrives_done].
Qed.

Lemma throwing_search : forall key X t ms e, refused key X t ms e ->
  exists qs q, script key (cells t) ms qs (Some (q,e)) /\
  forall less p k M c rs M' d, comparisons (List.length (cells t)) (ask_row less p k) M qs (Some (q,e)) c rs M' d ->
  forall base, exists turns, outside c d base turns /\ forall u, inside c d turns u ->
    arrives (turning E u) enter open (find_row less p k (List.length (cells t))) (State M c) rs (State M' d) (Thrown e).
Proof.
  intros key X t ms e D.
  destruct (refused_walks _ _ _ _ _ D) as (ms0 & a & b & qs & q & bs & End & S & At & W & Con & O).
  assert (Script : script key (cells t) ms qs (Some (q,e))) by (exists ms0,a,b; auto).
  exists qs,q. split; [exact Script|]. intros less p k M c rs M' d Run base.
  destruct (proj2 (comparison_segment _ _ _ _ _ _ _ _ _ (script_rows _ _ _ _ _ Script) Run) base)
    as (turns & Out & H).
  exists turns. split; [exact Out|]. intros u Eq. unfold find_row.
  assert (N : List.length (cells t) <> 0) by (pose proof (poses_row _ _ _ _ _ At); lia).
  eapply arrives_out. exact (sought_fails _ _ _ _ _ _ _ _ _ _ _ bs N (H u Eq) W O Con).
Qed.

(* Choose the platform after the comparison results of the text are
   available. All map and argument conditions are those of compared_find_agrees.
   The comparator may change the client heap on the way. *)
Theorem compared_find_turns : forall T C A n B m op q0 cq gq t ks (X : option value -> Prop), i_order T <> None ->
  table_in B cq gq t -> outer n ks -> (forall C', X (spot_fetch (HStore C' (State A n) (State B m) op q0) ks)) ->
  otwp E kernel_table T (code_135 false T (kernel_ops false T) (Slot (at_cell cq)) ks) (HStore C (State A n) (State B m) op q0)
    (fun ms h' r => blocks h' = State B m /\ memory (autos h') = A /\ n <= next (autos h') /\ exists qs last,
       script ks (cells t) ms qs last /\
       forall less p a kv rsL g s key q M c rs M' d s2, map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
         key_given T kv a s key q (State M c) -> closes a s (State M' d) s2 -> map_at T rsL g (State M' d) p ->
         comparisons (List.length (cells t)) (ask_row less p (RLoc q)) M qs last c rs M' d ->
         forall base, exists turns r', outside c d base turns /\ ends_alike t (stamped g p) r r' /\
           forall u, inside c d turns u -> alike E (turning E u) /\
             arrives (turning E u) enter open (compared_find kernel_layout less p a) s rs s2 r').
Proof.
  intros T C A n B m op q0 cq gq t ks X Different (Lq & Nd & _) Out HX.
  eapply otwp_mono; [exact (find_does E false T C A n B m op q0 cq gq t None ks X Lq Nd Out
                              (fun C' _ => HX C') (fun H => False_rect _ (Different H)))|].
  intros ms h' r (Eb & Ea & Le & _ & _ & _ & Hr). split; [exact Eb|]. split; [exact Ea|]. split; [exact Le|].
  destruct r as [r|e].
  - destruct Hr as (i & f & D & ->). destruct (walk_search _ _ _ _ _ _ D) as (qs & Script & Go).
    exists qs,None. split; [exact Script|]. intros less p a kv rsL g s key q M c rs M' d s2 Mp El G Cl Mp1 Run base.
    destruct (Go less p (RLoc q) M c rs M' d Run base) as (turns & Eq & Body).
    exists turns, (Normal (RVal (VIter (stamped g p) (if match f with Some _ => true | None => false end then i else List.length rsL)))).
    split; [exact Eq|]. split.
    + cbn [ends_alike]. rewrite El. destruct f as [a0|].
      * pose proof (descent_here _ _ _ _ _ _ D) as At. rewrite <- At. apply HandedIterator, Nat.lt_le_incl, nth_error_Some.
        rewrite At. discriminate.
      * rewrite <- (proj2 (nth_error_None (cells t) (List.length (cells t))) (le_n _)). apply HandedIterator, le_n.
    + intros u Same. split; [intros op' j ds; reflexivity|].
      refine (compared_find_arrives _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i
                (match f with Some _ => true | None => false end) Mp G Cl Mp1 _).
      rewrite El. exact (Body u Same).
  - destruct (throwing_search _ _ _ _ _ Hr) as (qs & q1 & Script & Go).
    exists qs,(Some (q1,e)). split; [exact Script|]. intros less p a kv rsL g s key q M c rs M' d s2 Mp El G Cl _ Run base.
    destruct (Go less p (RLoc q) M c rs M' d Run base) as (turns & Eq & Body).
    exists turns,(Thrown e). split; [exact Eq|]. split; [reflexivity|]. intros u Same.
    split; [intros op' j ds; reflexivity|]. eapply compared_find_throws; try eassumption. rewrite El. exact (Body u Same).
Qed.

(* A completed search is a common prefix of emplace and try_emplace.
   The continuation is exactly library_put, including the duplicate-key
   path and the row's storage grant or refusal. *)
Theorem compared_put_turns : forall T ks X t ms i f, descent ks X t ms i f ->
  exists qs, script ks (cells t) ms qs None /\
  forall less p a kv rsL g s key q M c rs M' d,
    map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
    key_given T kv a s key q (State M c) ->
    comparisons (List.length (cells t)) (ask_row less p (RLoc q)) M qs None c rs M' d ->
    forall base, exists turns, outside c d base turns /\ forall u, inside c d turns u ->
      alike E (turning E u) /\ forall row rs' s2 s3 r,
        arrives (turning E u) enter open (library_put T less p key row rsL i (match f with Some _ => true | None => false end))
          (State M' d) rs' s2 r -> closes a s s2 s3 ->
        arrives (turning E u) enter open (compared_emplace kernel_layout less p a row) s (rs ++ rs') s3 r.
Proof.
  intros T ks X t ms i f D. destruct (walk_search _ _ _ _ _ _ D) as (qs & Script & Go).
  exists qs. split; [exact Script|]. intros less p a kv rsL g s key q M c rs M' d Mp El G Run base.
  destruct (Go less p (RLoc q) M c rs M' d Run base) as (turns & Eq & Body).
  exists turns. split; [exact Eq|]. intros u Same. split; [intros op j ds; reflexivity|].
  intros row rs' s2 s3 r Put Cl. eapply compared_put_arrives; [exact Mp | exact G | exact Cl | | exact Put].
  rewrite El. exact (Body u Same).
Qed.

Theorem compared_put_raises : forall T ks X t ms e, refused ks X t ms e ->
  exists qs q1, script ks (cells t) ms qs (Some (q1,e)) /\
  forall less p a kv rsL g s key q M c rs M' d s2,
    map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
    key_given T kv a s key q (State M c) -> closes a s (State M' d) s2 ->
    comparisons (List.length (cells t)) (ask_row less p (RLoc q)) M qs (Some (q1,e)) c rs M' d ->
    forall base, exists turns, outside c d base turns /\ forall u, inside c d turns u ->
      alike E (turning E u) /\ forall row,
        arrives (turning E u) enter open (compared_emplace kernel_layout less p a row) s rs s2 (Thrown e).
Proof.
  intros T ks X t ms e D. destruct (throwing_search _ _ _ _ _ D) as (qs & q1 & Script & Go).
  exists qs,q1. split; [exact Script|]. intros less p a kv rsL g s key q M c rs M' d s2 Mp El G Cl Run base.
  destruct (Go less p (RLoc q) M c rs M' d Run base) as (turns & Eq & Body).
  exists turns. split; [exact Eq|]. intros u Same. split; [intros op j ds; reflexivity|].
  intro row. eapply compared_put_throws; [exact Mp | exact G | exact Cl|]. rewrite El. exact (Body u Same).
Qed.
End Timing.
