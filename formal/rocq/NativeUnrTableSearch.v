(* The walk down a tree of ordered_table.hpp as a search of the library.

   Under an order of the program the library of source_host looks for a key as
   the platform directs it (NativeUnrLibrary.directed): before each comparison
   it reads the digits of a number, which names a row and which way round to
   compare, it keeps what the answers say of sorted rows as `bounds`, and it
   ends when they decide the row and the platform names nothing more. The text
   goes down the tree: `Less{}(key, node)`, then `Less{}(node, key)`.

   `descent_walks` says that the comparisons of a walk are such questions.
   Whatever the answers were, each is open when it is asked, no answer
   contradicts the ones before, and at the end the bounds are decided and say
   what the walk ended with: the rank, and whether the key is there.
   `refused_walks` says it of a walk whose last comparison threw. `poses` is
   the question of a comparison: a node stands for the row of its rank.

   `find_row_hears` and `find_row_fails` then give the run of the library's
   search: where the platform names the questions of the walk (`hears`) and
   the order function, run from there, answers each as it did in the walk, the
   library's search comes to the walk's end. There is such a platform
   (`search_named`): it answers the allocator as before (`alike`), and at the
   clocks where the search reads its digits they spell the questions, one
   after the other (`named_spelled`). At other clocks they stay free, so one
   platform can serve one search after another. The order function itself is a
   parameter: it is client code, which both hosts run.

   A run of a library program is said with what it asks the allocator for, at
   which clock and in which order (`arrives`). NativeUnrRealize.reaches
   follows from it (`arrives_reaches`).

   Place under the M7 theorem: NativeCxxDirected leaves open that every walk of
   the text is a search of source_host; it is proved here, and
   NativeUnrTableAgreement and NativeUnrTableCompared use it for find, emplace
   and try_emplace. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeKernelOrderedTable NativeUnrTarget NativeUnrBufferMachine
  NativeUnrTableLogic NativeUnrTableTree NativeUnrMachine NativeUnrLibrary.
From CppL Require NativeCxxDirected NativeCxxOrderBridge NativeUnrRealize.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Import ListNotations.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Runs of the machine of source_host. *)

(* What a run asks the allocator for: the clock, the number of the request in
   its operation, and what is needed; and the same of the record of a member. *)
Definition request : Type := (nat * nat * list need)%type.
Definition requests (es : list event) : list request := flat_map question es.
Definition wanted (ns : list note) : list request := flat_map NativeUnrBufferMachine.asking ns.

Section Arrivals.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.

(* Every run from x comes to y and asks for rs on the way. *)
Definition goes (rs : list request) : config -> config -> Prop := leads E enter open (fun es => requests es = rs).
Lemma goes_here : forall x, goes [] x x.
Proof. intros x. apply Arrived. reflexivity. Qed.
Lemma goes_step : forall x e y z rs, (forall pick, step E enter open pick x = Some (e, y)) -> goes rs y z ->
  goes (question e ++ rs) x z.
Proof.
  intros x e y z rs S G. apply (leads_next _ _ _ _ _ _ _ _ S). apply (leads_weaken _ _ _ _ _ _ G). intros es <-. reflexivity.
Qed.
Lemma goes_on : forall rs x y rs' z, goes rs x y -> goes rs' y z -> goes (rs ++ rs') x z.
Proof.
  intros rs x y rs' z G H. apply (leads_trans _ _ _ _ _ _ G _ _ _ H). intros es fs <- <-. apply flat_map_app.
Qed.

(* The single operations. *)
Lemma goes_load : forall p v k K s rs z, fetch (memory s) p = Some v -> proper v = true ->
  goes rs (Running (k v) K s) z -> goes rs (Running (Load p k) K s) z.
Proof.
  intros p v k K s rs z F P G. refine (goes_step _ (Action Access) _ _ _ _ G). intros pick. cbn [step perform]. rewrite F.
  destruct v; try reflexivity; discriminate P.
Qed.
Lemma goes_write : forall b p v M k K s rs z, assign b (memory s) p v = Some M ->
  goes rs (Running k K (State M (next s))) z -> goes rs (Running (Write b p v k) K s) z.
Proof.
  intros b p v M k K s rs z A G. refine (goes_step _ (ChangeCell b p v) _ _ _ _ G). intros pick. cbn [step perform]. rewrite A. reflexivity.
Qed.
Lemma goes_part : forall p st c k K s rs z, lookup (root p) (memory s) = Some c -> current p c = true ->
  goes rs (Running (k (extend (generation c) p st)) K s) z -> goes rs (Running (Part p st k) K s) z.
Proof.
  intros p st c k K s rs z L C G. refine (goes_step _ (Action Access) _ _ _ _ G). intros pick. cbn [step perform]. rewrite L, C. reflexivity.
Qed.
Lemma goes_anchor : forall p c k K s rs z, lookup (root p) (memory s) = Some c -> current p c = true ->
  goes rs (Running (k (Place (root p) (Some (generation c)) (NativeCxxValue.path p))) K s) z ->
  goes rs (Running (Anchor p k) K s) z.
Proof.
  intros p c k K s rs z L C G. refine (goes_step _ (Action Access) _ _ _ _ G). intros pick. cbn [step perform]. rewrite L, C.
  unfold current in C. destruct (version p) as [g|]; [|reflexivity]. apply Nat.eqb_eq in C. subst g. reflexivity.
Qed.
Lemma goes_acquire : forall ds k K s rs z, serve E (next s) 0 ds = None ->
  goes rs (Running k K (tick s)) z -> goes ((next s, 0, ds) :: rs) (Running (Acquire ds k) K s) z.
Proof.
  intros ds k K s rs z S G. refine (goes_step _ (RequestAt (next s) 0 ds) _ _ _ _ G). intros pick. cbn [step perform]. rewrite S. reflexivity.
Qed.
Lemma goes_refused : forall ds e k K s, serve E (next s) 0 ds = Some e ->
  goes [(next s, 0, ds)] (Running (Acquire ds k) K s) (Unwound e K (tick s)).
Proof.
  intros ds e k K s S. refine (goes_step _ (RequestAt (next s) 0 ds) _ _ _ _ (goes_here _)). intros pick. cbn [step perform]. rewrite S. reflexivity.
Qed.
Lemma goes_begin : forall v k K s rs z, goes rs (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s)) z ->
  goes rs (Running (Begin v k) K s) z.
Proof. intros v k K s rs z G. refine (goes_step _ (BeginCell v) _ _ _ _ G). intros pick. reflexivity. Qed.
Lemma goes_leave : forall a c M n k K rs z, goes rs (Running k K (State M n)) z ->
  goes rs (Running (Leave k) (Automatic a :: K) (State ((a, c) :: M) n)) z.
Proof.
  intros a c M n k K rs z G. refine (goes_step _ (EndCell a) _ _ _ _ G). intros pick. cbn [step perform]. unfold release.
  cbn [memory next]. rewrite Nat.eqb_refl. reflexivity.
Qed.
Lemma goes_unwind : forall a c M n e K rs z, goes rs (Unwound e K (State M n)) z ->
  goes rs (Unwound e (Automatic a :: K) (State ((a, c) :: M) n)) z.
Proof.
  intros a c M n e K rs z G. refine (goes_step _ (EndCell a) _ _ _ _ G). intros pick. cbn [step unwind]. unfold release.
  cbn [memory next]. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* A program comes, whatever follows it, to its result in the state t, or
   leaves by the exception there. *)
Definition ends {A} (k : A -> command) (K : list frame) (t : state) (r : ending A) : config :=
  match r with Normal a => Running (k a) K t | Thrown e => Unwound e K t end.
Definition arrives {A} (m : prog A) (s : state) (rs : list request) (t : state) (r : ending A) : Prop :=
  forall k K, goes rs (Running (m k) K s) (ends k K t r).
Lemma arrives_done : forall A (a : A) s, arrives (done a) s [] s (Normal a).
Proof. intros A a s k K. apply goes_here. Qed.
Lemma arrives_then : forall A B (m : prog A) (f : A -> prog B) s rs t a rs' u r,
  arrives m s rs t (Normal a) -> arrives (f a) t rs' u r -> arrives (sequel m f) s (rs ++ rs') u r.
Proof. intros A B m f s rs t a rs' u r W F k K. exact (goes_on _ _ _ _ _ (W (fun a => f a k) K) (F k K)). Qed.
Lemma arrives_out : forall A B (m : prog A) (f : A -> prog B) s rs t e,
  arrives m s rs t (Thrown e) -> arrives (sequel m f) s rs t (Thrown e).
Proof. intros A B m f s rs t e W k K. exact (W (fun a => f a k) K). Qed.

(* The storage failures among the requests. *)
Lemma asked_for : forall es c i ds, In (c, i, ds) (requests es) -> In (RequestAt c i ds) es.
Proof.
  intros es c i ds H. unfold requests in H. apply in_flat_map in H as (e & I & H). destruct e; cbn [question] in H; try contradiction.
  destruct H as [H|[]]. injection H as -> -> ->. exact I.
Qed.
Theorem arrives_reaches : forall A (m : prog A) s rs t r, arrives m s rs t r ->
  (forall e, r = Thrown e -> storage_failure e = true -> exists c i ds, In (c, i, ds) rs /\ serve E c i ds = Some e) ->
  NativeUnrRealize.reaches E enter open (Some match r with Normal a => Returned t a | Thrown e => Raised t e end) m s.
Proof.
  intros A m s rs t [a|e] W Paid k K.
  - exact (leads_comes _ _ _ _ _ _ (W k K)).
  - apply (leads_weaken _ _ _ _ _ _ (W k K)). intros es <- F. destruct (Paid e eq_refl F) as (c & i & ds & I & S).
    exists c, i, ds. split; [exact (asked_for es c i ds I) | exact S].
Qed.

(* ------------------------------------------------------------------------ *)
(* The platform's word: the digits at the clocks a search reads next. *)
Fixpoint number (t w said : nat) : nat :=
  match w with 0 => said | S w => number (S t) w (2 * said + Nat.modulo (turn E t) 2) end.
Fixpoint later (w : nat) (s : state) : state := match w with 0 => s | S w => later w (tick s) end.
Lemma later_is : forall w s, later w s = State (memory s) (next s + w).
Proof.
  induction w as [|w IH]; intros s; cbn [later]; [rewrite Nat.add_0_r; destruct s; reflexivity|].
  rewrite IH. cbn [tick memory next]. f_equal. lia.
Qed.
Lemma number_goes : forall w said k K s rs z, goes rs (Running (k (number (next s) w said)) K (later w s)) z ->
  goes rs (Running (turn_number w said k) K s) z.
Proof.
  induction w as [|w IH]; intros said k K s rs z G; [exact G|]. cbn [number later turn_number] in *.
  refine (goes_step _ Tick (Running (turn_number w (2 * said + Nat.modulo (turn E (next s)) 2) k) K (tick s)) _ _ _ _); [intros pick; reflexivity|].
  apply IH. exact G.
Qed.

(* The question named among n rows at the clock of s, and the state when it is read. *)
Definition named (n : nat) (s : state) : option row_question := question_of n (number (next s) (code_width n) 0).
Definition turned (n : nat) (s : state) : state := later (code_width n) s.
Lemma turned_is : forall n s, turned n s = State (memory s) (next s + code_width n).
Proof. intros n s. apply later_is. Qed.
Lemma number_evaluated : forall w said d s,
  NativeCxxMachine.turn_number E w said d s = Some (Returned (later w s) (number (next s) w said)).
Proof.
  induction w as [|w IH]; intros said d s; [reflexivity|]. cbn [NativeCxxMachine.turn_number number later].
  unfold NativeCxxMachine.chain, NativeCxxMachine.turn_digit. apply (IH _ d (tick s)).
Qed.
Lemma said : forall (s t : state) (a b : nat), Some (Returned s a) = Some (Returned t b) -> a = b.
Proof. intros s t a b H. injection H as _ H. exact H. Qed.
(* Any question can be the one named, and none can be: the digits at these
   clocks are the platform's to choose. *)
Theorem named_spelled : forall n q s, NativeCxxMachine.row_of q < n ->
  (forall i, i < code_width n ->
     Nat.modulo (turn E (next s + i)) 2 = nth i (NativeCxxDirected.in_binary (code_width n) (code_of q)) 0) ->
  named n s = Some q.
Proof.
  intros n q [M c] L H. destruct (NativeCxxDirected.consult_names E n q c 0 M L H) as (x & Ex & Q).
  unfold NativeCxxMachine.consult in Ex. rewrite number_evaluated in Ex. apply said in Ex. unfold named. rewrite Ex. exact Q.
Qed.
Theorem named_silent : forall n s,
  (forall i, i < code_width n -> Nat.modulo (turn E (next s + i)) 2 = 0) -> named n s = None.
Proof.
  intros n [M c] H. destruct (NativeCxxDirected.consult_names_none E n c 0 M H) as (x & Ex & Q).
  unfold NativeCxxMachine.consult in Ex. rewrite number_evaluated in Ex. apply said in Ex. unfold named. rewrite Ex. exact Q.
Qed.

(* ------------------------------------------------------------------------ *)
(* A search of the library that the platform directs. *)

(* The questions of a search with their answers: each is open when it is asked. *)
Fixpoint walks (b : bounds) (qs : list (row_question * bool)) (b' : bounds) : Prop :=
  match qs with
  | [] => b' = b
  | (q, a) :: qs => inconsistent b = false /\ unanswered q b = true /\ walks (learn q a b) qs b'
  end.
Lemma walks_length : forall qs b b', walks b qs b' -> List.length qs + bounds_gap b' <= bounds_gap b.
Proof.
  induction qs as [|[q a] qs IH]; intros b b' W; cbn [walks List.length] in *; [subst b'; lia|].
  destruct W as (_ & O & W). pose proof (IH _ _ W) as Le. pose proof (NativeCxxDirected.unanswered_narrows q a b O). lia.
Qed.

Section Heard.
Variable n : nat.
Variable ask : row_question -> prog bool.
(* The platform names the questions of the list and then none, and the
   comparison run for each answers as the list says. *)
Inductive hears : list (row_question * bool) -> state -> list request -> state -> Prop :=
| HearsOut : forall s, named n s = None -> hears [] s [] (turned n s)
| HearsOne : forall q a qs s rs s1 rs' s2, named n s = Some q -> arrives (ask q) (turned n s) rs s1 (Normal a) ->
    hears qs s1 rs' s2 -> hears ((q, a) :: qs) s (rs ++ rs') s2.
(* .. or the comparison for one more question throws. *)
Inductive fails (e : exception_kind) : list (row_question * bool) -> row_question -> state -> list request -> state -> Prop :=
| FailsNow : forall q s rs s1, named n s = Some q -> arrives (ask q) (turned n s) rs s1 (Thrown e) -> fails e [] q s rs s1
| FailsLater : forall q a qs p s rs s1 rs' s2, named n s = Some q -> arrives (ask q) (turned n s) rs s1 (Normal a) ->
    fails e qs p s1 rs' s2 -> fails e ((q, a) :: qs) p s (rs ++ rs') s2.

(* One question, and the end: what a host needs at each comparison. *)
Theorem directed_asks : forall fuel spare b q k K s rs z, inconsistent b = false -> unanswered q b = true -> named n s = Some q ->
  goes rs (Running (ask q (fun a => directed n ask fuel spare (learn q a b) k)) K (turned n s)) z ->
  goes rs (Running (directed n ask (S fuel) spare b k) K s) z.
Proof.
  intros fuel spare b q k K s rs z Con O Nm G. cbn [directed]. rewrite Con. unfold sequel at 1, consult. apply number_goes.
  fold (turned n s). unfold named in Nm. rewrite Nm. cbv zeta. rewrite O. exact G.
Qed.
Theorem directed_ends : forall fuel spare b k K s rs z, inconsistent b = false -> pinned b = true -> named n s = None ->
  goes rs (Running (k b) K (turned n s)) z -> goes rs (Running (directed n ask (S fuel) spare b k) K s) z.
Proof.
  intros fuel spare b k K s rs z Con P Nm G. cbn [directed]. rewrite Con. unfold sequel at 1, consult. apply number_goes.
  fold (turned n s). unfold named in Nm. rewrite Nm. cbv zeta. rewrite P. exact G.
Qed.

Theorem directed_hears : forall qs s rs s', hears qs s rs s' -> forall fuel spare b b', walks b qs b' ->
  pinned b' = true -> inconsistent b' = false -> List.length qs < fuel ->
  arrives (directed n ask fuel spare b) s rs s' (Normal b').
Proof.
  intros qs s rs s' H. induction H as [s Nm|q a qs s rs s1 rs' s2 Nm A _ IH]; intros fuel spare b b' W P Con Lt k K;
    cbn [walks List.length] in *; (destruct fuel as [|fuel]; [lia|]).
  - subst b'. exact (directed_ends fuel spare b k K s [] _ Con P Nm (goes_here _)).
  - destruct W as (Con0 & O & W). apply (directed_asks fuel spare b q k K s _ _ Con0 O Nm).
    apply (goes_on _ _ _ _ _ (A _ K)). exact (IH fuel spare _ b' W P Con ltac:(lia) k K).
Qed.
Theorem directed_fails : forall e qs q s rs s', fails e qs q s rs s' -> forall fuel spare b b', walks b qs b' ->
  unanswered q b' = true -> inconsistent b' = false -> List.length qs < fuel ->
  arrives (directed n ask fuel spare b) s rs s' (Thrown e).
Proof.
  intros e qs q s rs s' H. induction H as [q s rs s1 Nm A|q a qs p s rs s1 rs' s2 Nm A _ IH]; intros fuel spare b b' W O Con Lt k K;
    cbn [walks List.length] in *; (destruct fuel as [|fuel]; [lia|]).
  - subst b'. apply (directed_asks fuel spare b q k K s _ _ Con O Nm). exact (A _ K).
  - destruct W as (Con0 & O0 & W). apply (directed_asks fuel spare b q k K s _ _ Con0 O0 Nm).
    apply (goes_on _ _ _ _ _ (A _ K)). exact (IH fuel spare _ b' W O Con ltac:(lia) k K).
Qed.

(* Among no rows a search asks nothing and hears nothing. *)
Definition searches (qs : list (row_question * bool)) (s : state) (rs : list request) (s' : state) : Prop :=
  if Nat.eqb n 0 then qs = [] /\ rs = [] /\ s' = s else hears qs s rs s'.
Theorem sought_hears : forall qs s rs s' b', searches qs s rs s' -> walks (NativeCxxDirected.span 0 n) qs b' ->
  pinned b' = true -> inconsistent b' = false -> arrives (sought n ask) s rs s' (Normal b').
Proof.
  intros qs s rs s' b' H W P Con. unfold searches, sought in *. pose proof (walks_length _ _ _ W) as Le.
  destruct (Nat.eqb_spec n 0) as [E0|N].
  - destruct H as (-> & -> & ->). cbn [walks] in W. subst b'. rewrite E0. apply arrives_done.
  - apply (directed_hears qs s rs s' H _ _ _ b' W P Con). unfold NativeCxxDirected.span, bounds_gap in Le.
    cbn [before_min before_max upto_min upto_max] in Le. lia.
Qed.
Theorem sought_fails : forall e qs q s rs s' b', n <> 0 -> fails e qs q s rs s' -> walks (NativeCxxDirected.span 0 n) qs b' ->
  unanswered q b' = true -> inconsistent b' = false -> arrives (sought n ask) s rs s' (Thrown e).
Proof.
  intros e qs q s rs s' b' N H W O Con. unfold sought. rewrite (proj2 (Nat.eqb_neq n 0) N). pose proof (walks_length _ _ _ W) as Le.
  apply (directed_fails e qs q s rs s' H _ _ _ b' W O Con). unfold NativeCxxDirected.span, bounds_gap in Le.
  cbn [before_min before_max upto_min upto_max] in Le. lia.
Qed.
(* The comparisons a library may repeat after the row is made: here none is named. *)
Definition settles (s s' : state) : Prop := if Nat.eqb n 0 then s' = s else named n s = None /\ s' = turned n s.
Theorem again_settles : forall b s s', settles s s' -> pinned b = true -> inconsistent b = false ->
  arrives (again n ask b) s [] s' (Normal b).
Proof.
  intros b s s' H P Con. unfold settles, again in *. destruct (Nat.eqb n 0).
  - subst s'. apply arrives_done.
  - destruct H as [Nm ->]. exact (directed_hears [] s [] (turned n s) (HearsOut s Nm) _ _ b b eq_refl P Con (Nat.lt_0_succ _)).
Qed.
End Heard.
End Arrivals.

(* ------------------------------------------------------------------------ *)
(* A platform for a search. *)

(* The two platforms answer every request alike. *)
Definition alike (E E' : platform) : Prop := forall op i ds, serve E' op i ds = serve E op i ds.
(* The comparisons of a list of questions with their answers, and perhaps of
   one more that throws, each run at the clock where the search has read its
   number of w digits: they end so on every platform that answers the
   allocator as E does. *)
Inductive clocked (E : platform) (enter : positive -> list rv -> command) (open : lambda -> list rv -> command) (n : nat)
    (ask : row_question -> prog bool) (M : heap) :
    list (row_question * bool) -> option (row_question * exception_kind) -> nat -> list request -> nat -> Prop :=
| ClockedEnd : forall c, clocked E enter open n ask M [] None c [] (c + code_width n)
| ClockedThrow : forall q e c rs c', NativeCxxMachine.row_of q < n -> c + code_width n <= c' ->
    (forall E', alike E E' -> arrives E' enter open (ask q) (State M (c + code_width n)) rs (State M c') (Thrown e)) ->
    clocked E enter open n ask M [] (Some (q, e)) c rs c'
| ClockedNext : forall q a qs last c rs c1 rs' c', NativeCxxMachine.row_of q < n -> c + code_width n <= c1 ->
    (forall E', alike E E' -> arrives E' enter open (ask q) (State M (c + code_width n)) rs (State M c1) (Normal a)) ->
    clocked E enter open n ask M qs last c1 rs' c' -> clocked E enter open n ask M ((q, a) :: qs) last c (rs ++ rs') c'.
Lemma clocked_on : forall E enter open n ask M qs last c rs c', clocked E enter open n ask M qs last c rs c' -> c + code_width n <= c'.
Proof. intros E enter open n ask M qs last c rs c' T. induction T; lia. Qed.

Lemma digit_spelled : forall w c i, Nat.modulo (nth i (NativeCxxDirected.in_binary w c) 0) 2 = nth i (NativeCxxDirected.in_binary w c) 0.
Proof.
  induction w as [|w IH]; intros c [|i]; cbn [NativeCxxDirected.in_binary nth]; try reflexivity; [|apply IH].
  destruct (Nat.testbit c w); reflexivity.
Qed.
(* E0 with the number k in the w digits from the clock c on. *)
Definition spelling (E0 : platform) (c w k : nat) : platform :=
  turning E0 (fun t => if (c <=? t) && (t <? c + w) then nth (t - c) (NativeCxxDirected.in_binary w k) 0 else turn E0 t).
Lemma spelling_outside : forall E0 c w k t, t < c \/ c + w <= t -> turn (spelling E0 c w k) t = turn E0 t.
Proof.
  intros E0 c w k t L. cbn [spelling turning turn]. destruct L as [L|L].
  - rewrite (proj2 (Nat.leb_gt c t) L). reflexivity.
  - rewrite (proj2 (Nat.ltb_ge t (c + w)) L), andb_false_r. reflexivity.
Qed.
Lemma spelling_there : forall E0 c w k i, i < w -> turn (spelling E0 c w k) (c + i) = nth i (NativeCxxDirected.in_binary w k) 0.
Proof.
  intros E0 c w k i L. cbn [spelling turning turn]. rewrite (proj2 (Nat.leb_le c (c + i)) ltac:(lia)), (proj2 (Nat.ltb_lt (c + i) (c + w)) ltac:(lia)).
  cbn [andb]. replace (c + i - c) with i by lia. reflexivity.
Qed.
(* For any questions about rows that are there, whose comparisons answer as
   the list says, some platform names them all in their order, and at the end
   none, or one whose comparison throws. It answers the allocator as E does,
   and before and after the search it is any platform E0 that does so. *)
Theorem search_named : forall E enter open n ask M qs last c rs c', clocked E enter open n ask M qs last c rs c' ->
  forall E0, alike E E0 -> exists E', alike E E' /\ (forall t, t < c \/ c' <= t -> turn E' t = turn E0 t) /\
    match last with
    | None => hears E' enter open n ask qs (State M c) rs (State M c')
    | Some (q, e) => fails E' enter open n ask e qs q (State M c) rs (State M c')
    end.
Proof.
  intros E enter open n ask M qs last c rs c' T. set (w := code_width n).
  assert (Nm : forall E0 E' q c, NativeCxxMachine.row_of q < n -> (forall t, t < c + w -> turn E' t = turn (spelling E0 c w (code_of q)) t) ->
      named E' n (State M c) = Some q).
  { intros E0 E' q c0 L Eq. apply (named_spelled E' n q _ L). intros i Li. fold w in Li |- *. cbn [next].
    rewrite Eq by lia. rewrite (spelling_there E0 c0 w _ i Li). apply digit_spelled. }
  induction T as [c|q e c rs c' Lq Le An|q a qs last c rs1 c1 rs c' Lq Le An T IH]; intros E0 Al;
    [fold w | fold w in Le, An | pose proof (clocked_on _ _ _ _ _ _ _ _ _ _ _ T) as On; fold w in Le, An, On].
  - exists (spelling E0 c w 0). split; [exact Al|]. split; [intros t Lt; exact (spelling_outside E0 c w _ t Lt)|].
    assert (Et : turned n (State M c) = State M (c + w)) by exact (turned_is n (State M c)). rewrite <- Et.
    apply HearsOut, named_silent. intros i Li. fold w in Li. cbn [next].
    rewrite (spelling_there E0 c w 0 i Li), NativeCxxDirected.in_binary_zero. reflexivity.
  - exists (spelling E0 c w (code_of q)). split; [exact Al|]. split; [intros t Lt; apply spelling_outside; lia|].
    apply FailsNow; [exact (Nm E0 _ q c Lq (fun _ _ => eq_refl))|]. rewrite turned_is. exact (An (spelling E0 c w (code_of q)) Al).
  - destruct (IH (spelling E0 c w (code_of q)) Al) as (E' & Al' & Eq & H). exists E'.
    split; [exact Al'|]. split; [intros t Lt; rewrite Eq by lia; apply spelling_outside; lia|].
    assert (Nm' : named E' n (State M c) = Some q) by (apply (Nm E0 E' q c Lq); intros t Lt; apply Eq; lia).
    assert (W : arrives E' enter open (ask q) (turned n (State M c)) rs1 (State M c1) (Normal a)) by (rewrite turned_is; exact (An E' Al')).
    destruct last as [[p e]|]; [exact (FailsLater _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nm' W H) | exact (HearsOne _ _ _ _ _ _ _ _ _ _ _ _ _ Nm' W H)].
Qed.

(* ------------------------------------------------------------------------ *)
(* The walk of the text. *)

(* The question of the library that a comparison of the text is: the node of
   rank j among the nodes cs stands for the row j. *)
Definition poses (key : spot) (cs : list nat) (a b : spot) (q : row_question) : Prop :=
  match q with
  | KeyFirst j => a = key /\ exists c, nth_error cs j = Some c /\ b = key_spot c
  | RowFirst j => b = key /\ exists c, nth_error cs j = Some c /\ a = key_spot c
  end.
Definition answered (key : spot) (cs : list nat) (m : mark) (qa : row_question * bool) : Prop :=
  exists a b x y, m = Asked a b x y (snd qa) /\ poses key cs a b (fst qa).
Lemma poses_row : forall key cs a b q, poses key cs a b q -> NativeCxxMachine.row_of q < List.length cs.
Proof. intros key cs a b [j|j] (_ & c & N & _); apply nth_error_Some; cbn [NativeCxxMachine.row_of]; rewrite N; discriminate. Qed.

Lemma consistent_span : forall lo hi, lo <= hi -> inconsistent (NativeCxxDirected.span lo hi) = false.
Proof.
  intros lo hi Le. unfold inconsistent, NativeCxxDirected.span. cbn [before_min before_max upto_min upto_max].
  apply orb_false_iff. split; apply Nat.ltb_ge; exact Le.
Qed.
Lemma consistent_half : forall lo hi j, lo <= j < hi -> inconsistent (learn (KeyFirst j) false (NativeCxxDirected.span lo hi)) = false.
Proof.
  intros lo hi j [L H]. unfold inconsistent, learn, tighten, NativeCxxDirected.span.
  cbn [before_min before_max upto_min upto_max]. apply orb_false_iff. split; apply Nat.ltb_ge; lia.
Qed.
Lemma consistent_here : forall j, inconsistent (Bounds j j (S j) (S j)) = false.
Proof. intros j. unfold inconsistent. cbn [before_min before_max upto_min upto_max]. rewrite !Nat.ltb_irrefl. reflexivity. Qed.

(* The nodes of a subtree among those of the tree: from the rank lo on. *)
Lemma ranked_left : forall (cs : list nat) lo cl a cr, (forall j c, nth_error (cl ++ a :: cr) j = Some c -> nth_error cs (lo + j) = Some c) ->
  forall j c, nth_error cl j = Some c -> nth_error cs (lo + j) = Some c.
Proof.
  intros cs lo cl a cr R j c N. apply R. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. rewrite N. discriminate.
Qed.
Lemma ranked_top : forall (cs : list nat) lo cl a cr, (forall j c, nth_error (cl ++ a :: cr) j = Some c -> nth_error cs (lo + j) = Some c) ->
  nth_error cs (lo + List.length cl) = Some a.
Proof. intros cs lo cl a cr R. apply R. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Lemma ranked_right : forall (cs : list nat) lo cl a cr, (forall j c, nth_error (cl ++ a :: cr) j = Some c -> nth_error cs (lo + j) = Some c) ->
  forall j c, nth_error cr j = Some c -> nth_error cs (S (lo + List.length cl) + j) = Some c.
Proof.
  intros cs lo cl a cr R j c N. replace (S (lo + List.length cl) + j) with (lo + (List.length cl + S j)) by lia. apply R.
  rewrite nth_error_app2 by lia. replace (List.length cl + S j - List.length cl) with (S j) by lia. exact N.
Qed.

Lemma descent_walks_from : forall key X cs t ms i f, descent key X t ms i f -> forall lo,
  (forall j c, nth_error (cells t) j = Some c -> nth_error cs (lo + j) = Some c) ->
  exists qs b, Forall2 (answered key cs) ms qs /\ walks (NativeCxxDirected.span lo (lo + List.length (cells t))) qs b /\
    pinned b = true /\ inconsistent b = false /\ seated b = (lo + i, match f with Some _ => true | None => false end).
Proof.
  intros key X cs t ms i f D. induction D as [|l a k v h r x ms i f Xx D IH|l a k v h r x x' ms i f Xx Xx' D IH|l a k v h r x x' Xx Xx'];
    intros lo R; cbn [cells List.length] in *.
  - exists [], (NativeCxxDirected.span lo lo). rewrite Nat.add_0_r. split; [constructor|]. split; [reflexivity|].
    destruct (NativeCxxDirected.walk_ends lo lo) as (P & S0 & _). split; [exact P|]. split; [exact (consistent_span lo lo (le_n lo)) | exact S0].
  - rewrite length_app. cbn [List.length]. set (j := lo + List.length (cells l)).
    destruct (IH lo (ranked_left cs lo _ a _ R)) as (qs & b & Fo & W & P & Con & S0). fold j in W.
    assert (Rg : lo <= j < lo + (List.length (cells l) + S (List.length (cells r)))) by (unfold j; lia).
    destruct (NativeCxxDirected.walk_asks lo _ j Rg) as [O _].
    exists ((KeyFirst j, true) :: qs), b. split.
    { constructor; [|exact Fo]. exists key, (key_spot a), x, (Some k). split; [reflexivity|]. split; [reflexivity|].
      exists a. split; [exact (ranked_top cs lo _ a _ R) | reflexivity]. }
    split; [|repeat split; assumption]. cbn [walks]. split; [apply consistent_span; lia|]. split; [exact O|].
    rewrite (NativeCxxDirected.walk_left lo _ j Rg). exact W.
  - rewrite length_app. cbn [List.length]. set (j := lo + List.length (cells l)).
    destruct (IH (S j) (ranked_right cs lo _ a _ R)) as (qs & b & Fo & W & P & Con & S0).
    assert (Rg : lo <= j < lo + (List.length (cells l) + S (List.length (cells r)))) by (unfold j; lia).
    destruct (NativeCxxDirected.walk_asks lo _ j Rg) as [O1 O2].
    exists ((KeyFirst j, false) :: (RowFirst j, true) :: qs), b. split.
    { constructor; [|constructor; [|exact Fo]].
      - exists key, (key_spot a), x, (Some k). split; [reflexivity|]. split; [reflexivity|].
        exists a. split; [exact (ranked_top cs lo _ a _ R) | reflexivity].
      - exists (key_spot a), key, (Some k), x'. split; [reflexivity|]. split; [reflexivity|].
        exists a. split; [exact (ranked_top cs lo _ a _ R) | reflexivity]. }
    split; [|split; [exact P | split; [exact Con | rewrite S0; f_equal; unfold j; lia]]].
    cbn [walks]. split; [apply consistent_span; lia|]. split; [exact O1|]. split; [exact (consistent_half lo _ j Rg)|]. split; [exact O2|].
    rewrite (NativeCxxDirected.walk_right lo _ j Rg).
    replace (lo + (List.length (cells l) + S (List.length (cells r)))) with (S j + List.length (cells r)) by (unfold j; lia).
    exact W.
  - rewrite length_app. cbn [List.length]. set (j := lo + List.length (cells l)).
    assert (Rg : lo <= j < lo + (List.length (cells l) + S (List.length (cells r)))) by (unfold j; lia).
    destruct (NativeCxxDirected.walk_asks lo _ j Rg) as [O1 O2]. destruct (NativeCxxDirected.walk_ends lo j) as (_ & _ & P & S0).
    exists [(KeyFirst j, false); (RowFirst j, false)], (Bounds j j (S j) (S j)). split.
    { constructor; [|constructor; [|constructor]].
      - exists key, (key_spot a), x, (Some k). split; [reflexivity|]. split; [reflexivity|].
        exists a. split; [exact (ranked_top cs lo _ a _ R) | reflexivity].
      - exists (key_spot a), key, (Some k), x'. split; [reflexivity|]. split; [reflexivity|].
        exists a. split; [exact (ranked_top cs lo _ a _ R) | reflexivity]. }
    split; [|split; [exact P | split; [exact (consistent_here j) | exact S0]]].
    cbn [walks]. split; [apply consistent_span; lia|]. split; [exact O1|]. split; [exact (consistent_half lo _ j Rg)|]. split; [exact O2|].
    rewrite (NativeCxxDirected.walk_here lo _ j Rg). reflexivity.
Qed.
Theorem descent_walks : forall key X t ms i f, descent key X t ms i f ->
  exists qs b, Forall2 (answered key (cells t)) ms qs /\ walks (NativeCxxDirected.span 0 (List.length (cells t))) qs b /\
    pinned b = true /\ inconsistent b = false /\ seated b = (i, match f with Some _ => true | None => false end).
Proof. intros key X t ms i f D. exact (descent_walks_from key X (cells t) t ms i f D 0 (fun j c N => N)). Qed.

(* A walk whose last comparison threw. *)
Lemma refused_walks_from : forall key X cs t ms e, refused key X t ms e -> forall lo,
  (forall j c, nth_error (cells t) j = Some c -> nth_error cs (lo + j) = Some c) ->
  exists ms0 a b qs q bs, ms = ms0 ++ [Refused a b e] /\ Forall2 (answered key cs) ms0 qs /\ poses key cs a b q /\
    walks (NativeCxxDirected.span lo (lo + List.length (cells t))) qs bs /\ inconsistent bs = false /\ unanswered q bs = true.
Proof.
  intros key X cs t ms e D.
  induction D as [l a k v h r e|l a k v h r x e Xx|l a k v h r x ms e Xx D IH|l a k v h r x x' ms e Xx Xx' D IH];
    intros lo R; cbn [cells List.length] in *; rewrite length_app; cbn [List.length]; set (j := lo + List.length (cells l));
    assert (Rg : lo <= j < lo + (List.length (cells l) + S (List.length (cells r)))) by (unfold j; lia);
    destruct (NativeCxxDirected.walk_asks lo _ j Rg) as [O1 O2]; pose proof (ranked_top cs lo _ a _ R) as Top; fold j in Top.
  - exists [], key, (key_spot a), [], (KeyFirst j), (NativeCxxDirected.span lo (lo + (List.length (cells l) + S (List.length (cells r))))).
    split; [reflexivity|]. split; [constructor|]. split; [split; [reflexivity|]; exists a; split; [exact Top | reflexivity]|].
    split; [reflexivity|]. split; [apply consistent_span; lia | exact O1].
  - exists [Asked key (key_spot a) x (Some k) false], (key_spot a), key, [(KeyFirst j, false)], (RowFirst j),
      (learn (KeyFirst j) false (NativeCxxDirected.span lo (lo + (List.length (cells l) + S (List.length (cells r)))))).
    split; [reflexivity|]. split.
    { constructor; [|constructor]. exists key, (key_spot a), x, (Some k). split; [reflexivity|]. split; [reflexivity|]. exists a. split; [exact Top | reflexivity]. }
    split; [split; [reflexivity|]; exists a; split; [exact Top | reflexivity]|].
    split; [cbn [walks]; split; [apply consistent_span; lia|]; split; [exact O1 | reflexivity]|].
    split; [exact (consistent_half lo _ j Rg) | exact O2].
  - destruct (IH lo (ranked_left cs lo _ a _ R)) as (ms0 & a0 & b0 & qs & q & bs & -> & Fo & Po & W & Con & O). fold j in W.
    exists (Asked key (key_spot a) x (Some k) true :: ms0), a0, b0, ((KeyFirst j, true) :: qs), q, bs. split; [reflexivity|]. split.
    { constructor; [|exact Fo]. exists key, (key_spot a), x, (Some k). split; [reflexivity|]. split; [reflexivity|]. exists a. split; [exact Top | reflexivity]. }
    split; [exact Po|]. split; [|split; assumption]. cbn [walks]. split; [apply consistent_span; lia|]. split; [exact O1|].
    rewrite (NativeCxxDirected.walk_left lo _ j Rg). exact W.
  - destruct (IH (S j) (ranked_right cs lo _ a _ R)) as (ms0 & a0 & b0 & qs & q & bs & -> & Fo & Po & W & Con & O).
    exists (Asked key (key_spot a) x (Some k) false :: Asked (key_spot a) key (Some k) x' true :: ms0), a0, b0,
      ((KeyFirst j, false) :: (RowFirst j, true) :: qs), q, bs. split; [reflexivity|]. split.
    { constructor; [|constructor; [|exact Fo]].
      - exists key, (key_spot a), x, (Some k). split; [reflexivity|]. split; [reflexivity|]. exists a. split; [exact Top | reflexivity].
      - exists (key_spot a), key, (Some k), x'. split; [reflexivity|]. split; [reflexivity|]. exists a. split; [exact Top | reflexivity]. }
    split; [exact Po|]. split; [|split; assumption].
    cbn [walks]. split; [apply consistent_span; lia|]. split; [exact O1|]. split; [exact (consistent_half lo _ j Rg)|]. split; [exact O2|].
    rewrite (NativeCxxDirected.walk_right lo _ j Rg).
    replace (lo + (List.length (cells l) + S (List.length (cells r)))) with (S j + List.length (cells r)) by (unfold j; lia).
    exact W.
Qed.
Theorem refused_walks : forall key X t ms e, refused key X t ms e ->
  exists ms0 a b qs q bs, ms = ms0 ++ [Refused a b e] /\ Forall2 (answered key (cells t)) ms0 qs /\ poses key (cells t) a b q /\
    walks (NativeCxxDirected.span 0 (List.length (cells t))) qs bs /\ inconsistent bs = false /\ unanswered q bs = true.
Proof. intros key X t ms e D. exact (refused_walks_from key X (cells t) t ms e D 0 (fun j c N => N)). Qed.

(* ------------------------------------------------------------------------ *)
(* The two together: the library's search among as many rows as the tree has
   nodes, directed to the questions of the walk. *)
Section Together.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Theorem find_row_hears : forall key X t ms i f, descent key X t ms i f ->
  exists qs, Forall2 (answered key (cells t)) ms qs /\ forall less p k s rs s',
    searches E enter open (List.length (cells t)) (ask_row less p k) qs s rs s' ->
    arrives E enter open (find_row less p k (List.length (cells t))) s rs s'
      (Normal (i, match f with Some _ => true | None => false end)).
Proof.
  intros key X t ms i f D. destruct (descent_walks key X t ms i f D) as (qs & b & Fo & W & P & Con & S0).
  exists qs. split; [exact Fo|]. intros less p k s rs s' H. unfold find_row. rewrite <- S0, <- (app_nil_r rs).
  exact (arrives_then E enter open _ _ _ (fun b => done (seated b)) s rs s' b [] s' (Normal (seated b))
           (sought_hears E enter open _ _ qs s rs s' b H W P Con) (arrives_done E enter open _ (seated b) s')).
Qed.
Theorem find_row_fails : forall key X t ms e, refused key X t ms e ->
  exists ms0 a b qs q, ms = ms0 ++ [Refused a b e] /\ Forall2 (answered key (cells t)) ms0 qs /\ poses key (cells t) a b q /\
    forall less p k s rs s', fails E enter open (List.length (cells t)) (ask_row less p k) e qs q s rs s' ->
    arrives E enter open (find_row less p k (List.length (cells t))) s rs s' (Thrown e).
Proof.
  intros key X t ms e D. destruct (refused_walks key X t ms e D) as (ms0 & a & b & qs & q & bs & -> & Fo & Po & W & Con & O).
  exists ms0, a, b, qs, q. split; [reflexivity|]. split; [exact Fo|]. split; [exact Po|]. intros less p k s rs s' H. unfold find_row.
  assert (N : List.length (cells t) <> 0) by (pose proof (poses_row _ _ _ _ _ Po); lia).
  exact (arrives_out E enter open _ _ _ _ s rs s' e (sought_fails E enter open _ _ e qs q s rs s' bs N H W O Con)).
Qed.
End Together.
