(* The members of ordered_table.hpp against the map operations of the library,
   for the tables that an order of the program sorts.

   source_host runs find, emplace and try_emplace of such a table as a search
   that the platform directs (NativeUnrLibrary.compared_find,
   compared_emplace). NativeUnrTableSearch proves that the walk of the text is
   such a search; here the whole members are compared, from the same answers
   of the order function on.

   `compared_find_agrees`: the comparisons of the text's run are questions of
   the library (`script`), and where the library hears them with the same
   answers (`heard`) it comes to the iterator of the same rank, or leaves by
   the exception of the comparison that threw. Some platform makes it hear
   them, and name nothing after the row is made (`heard_somewhere`).

   emplace and try_emplace are one operation in the library. Up to the row,
   `compared_put_follows`: the search comes first; where the key is there
   nothing is taken from the arguments; where it is not, the storage of the
   row is asked for, as in the text. From there on the three calls of the
   kernel differ in their arguments, and each has a theorem, from the parked
   configuration of the text (NativeUnrTableParked) and the same point of the
   library's program to the ends of both: `variables_put_agrees`,
   `divisions_put_agrees` and `values_put_agrees`.

   A row of values_ holds an Expression in two ways: the library's has its
   terms as the rows of a map, the text's in a tree of nodes in the storage
   (`expression_shown`). `shown` relates the rows of the two sides, and
   `values_kept` says with it that no cell of the storage belongs to two of
   the trees, which the end of the table needs (NativeUnrTableEnds). A put
   keeps both. `expression_copy_agrees` is the copy of an Expression, as
   `return cached->second` makes one; what it adds to the storage changes
   nothing for values_ (`values_kept_over`). The library asks for the storage
   of a copy at once and the text for one need after the other (`one_by_one`),
   with the same answer.

   The library's clock moves with each digit of the numbers that direct its
   search. The contracts of the text leave the part of client code open after
   each answer, so a host may move its clock with the library's there, and the
   two are the same where the row is asked for. After the row is made the
   library reads one number more (`settles`): it ends that much later.

   Place under the M7 theorem: the row `library-primitives` for variables_,
   values_ and divisions_. With NativeUnrTableAgreement every use of an
   OrderedTable in the kernel is compared with the library's operation. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeOrderedTable
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableHeights NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode
  NativeUnrTableLogic NativeUnrTableTree NativeUnrTableRead NativeUnrTableInsert NativeUnrTableMembers
  NativeUnrTableValues NativeUnrTableStored NativeUnrTableEnds NativeUnrTableSites NativeUnrTableParked NativeUnrMachine NativeUnrLibrary
  NativeUnrTableSearch NativeUnrTableAgreement.
From CppL Require Syntax.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope prog_scope.

Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).

(* ------------------------------------------------------------------------ *)
(* The library's programs, taken apart. *)

(* What compared_emplace does with the storage of the row granted: the key is
   taken into the row, the mapped value obtained, the comparisons repeated
   that the platform names, and the map stored with the row at the rank i. *)
Definition library_row (T : instance) (key : rv) (row : prog value) : prog (value * value) :=
  x <- obtain key ; x <- given Construct (coerce kernel_layout conversion_depth (i_key T) x) ;
  v <- row ; v <- given Construct (coerce kernel_layout conversion_depth (i_value T) v) ; done (x, v).
Definition library_rest (T : instance) (less : precedes_at) (p : place) (rs : list (value * value)) (i : nat)
    (r : value * value) : prog rv :=
  _ <- again (List.length rs) (ask_row less p (RVal (fst r))) (Bounds i i i i) ;
  store true p (map_value T (insert_at i r rs)) ;;
  it <- NativeUnrLibrary.iterator p i ; done (RVal (VPair it (VBool true))).
(* What it does once the search has ended with the rank i, at a row that is there or not. *)
Definition library_put (T : instance) (less : precedes_at) (p : place) (key : rv) (row : prog value) (rs : list (value * value))
    (i : nat) (there : bool) : prog rv :=
  if there then it <- NativeUnrLibrary.iterator p i ; done (RVal (VPair it (VBool false)))
  else acquire (row_need T) ;; (r <- library_row T key row ; library_rest T less p rs i r).
(* The same in the words of compared_emplace. *)
Lemma library_put_is : forall T less p key row rs i there, library_put T less p key row rs i there =
  if there then it <- NativeUnrLibrary.iterator p i ; done (RVal (VPair it (VBool false)))
  else acquire (row_need T) ;;
    x <- obtain key ; x <- given Construct (coerce kernel_layout conversion_depth (i_key T) x) ;
    v <- row ; v <- given Construct (coerce kernel_layout conversion_depth (i_value T) v) ;
    _ <- again (List.length rs) (ask_row less p (RVal x)) (Bounds i i i i) ;
    store true p (VMap (i_order T) (i_key T) (i_value T) (insert_at i (x, v) rs)) ;;
    it <- NativeUnrLibrary.iterator p i ; done (RVal (VPair it (VBool true))).
Proof.
  intros T less p key row rs i there. unfold library_put, library_row, library_rest, map_value.
  generalize (coerce kernel_layout conversion_depth (i_key T)) (coerce kernel_layout conversion_depth (i_value T)).
  intros kx vx. destruct there; reflexivity.
Qed.

(* The key of a call: the argument a that the library is given is kv. An
   lvalue or an xvalue is compared in its place q; a prvalue is put into a
   cell for the time of the operation. The search begins in s0, and `closes`
   takes the last state of the operation to that after it. *)
Definition key_given (T : instance) (kv : value) (a : rv) (s : state) (key : rv) (q : place) (s0 : state) : Prop :=
  match a with
  | RVal v => coerce kernel_layout conversion_depth (i_key T) v = Some kv /\
              key = RMove (at_cell (next s)) /\ q = at_cell (next s) /\ s0 = born kv s
  | RLoc q' | RMove q' => (fetch (memory s) q' = Some kv /\ proper kv = true /\ has_type (i_key T) kv = true) /\
              key = a /\ q = q' /\ s0 = s
  end.
Definition closes (a : rv) (s s1 s2 : state) : Prop :=
  match a with RVal _ => exists c M n, s1 = State ((next s, c) :: M) n /\ s2 = State M n | _ => s2 = s1 end.

Section Library.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Local Abbreviation arrives := (NativeUnrTableSearch.arrives E enter open).
Local Abbreviation settles := (NativeUnrTableSearch.settles E).

Lemma with_cell_arrives : forall A v (body : place -> prog A) s rs c M n r,
  arrives (body (at_cell (next s))) (born v s) rs (State ((next s, c) :: M) n) r -> arrives (with_cell v body) s rs (State M n) r.
Proof.
  intros A v body s rs c M n r W k K. unfold with_cell. apply (goes_begin E enter open).
  specialize (W (fun a => Leave (k a)) (Automatic (next s) :: K)).
  rewrite <- (app_nil_r rs). eapply (goes_on E enter open); [exact W|].
  destruct r as [a|e]; cbn [ends]; [apply (goes_leave E enter open) | apply (goes_unwind E enter open)]; apply goes_here.
Qed.
Lemma keyed_arrives : forall A T kv a s key q s0 (body : rv -> place -> prog A) rs s1 s2 r,
  key_given T kv a s key q s0 -> closes a s s1 s2 -> arrives (body key q) s0 rs s1 r -> arrives (keyed kernel_layout (i_key T) a body) s rs s2 r.
Proof.
  intros A T kv a s key q s0 body rs s1 s2 r G C W.
  assert (At : forall q', fetch (memory s) q' = Some kv /\ proper kv = true /\ has_type (i_key T) kv = true ->
    arrives (body a q') s rs s2 r -> arrives (v <- load q' ; if has_type (i_key T) v then body a q' else fault Library) s rs s2 r).
  { intros q' (F & P & H) Go. eapply arrives_next; [exact (arrives_load E enter open s q' kv F P)|]. rewrite H. exact Go. }
  destruct a as [v|q'|q']; cbn [key_given closes keyed] in *.
  - destruct G as (Co & -> & -> & ->). destruct C as (c & M & n & -> & ->). rewrite Co.
    eapply arrives_next; [apply (arrives_done E enter open)|]. exact (with_cell_arrives _ kv _ s rs c M n r W).
  - destruct G as (K0 & -> & -> & ->). subst s2. exact (At q' K0 W).
  - destruct G as (K0 & -> & -> & ->). subst s2. exact (At q' K0 W).
Qed.

(* find, from the end of its search. *)
Theorem compared_find_arrives : forall T less p a kv rsL g s key q s0 rs s1 s2 i (there : bool),
  map_at T rsL g s p -> key_given T kv a s key q s0 -> closes a s s1 s2 -> map_at T rsL g s1 p ->
  arrives (find_row less p (RLoc q) (List.length rsL)) s0 rs s1 (Normal (i, there)) ->
  arrives (compared_find kernel_layout less p a) s rs s2 (Normal (RVal (VIter (stamped g p) (if there then i else List.length rsL)))).
Proof.
  intros T less p a kv rsL g s key q s0 rs s1 s2 i there Mp G C Mp1 W. unfold compared_find.
  eapply arrives_next; [exact (as_map_arrives E enter open _ _ _ _ _ Mp)|]. cbv beta iota.
  apply (keyed_arrives _ T kv a s key q s0 _ rs s1 s2 _ G C). rewrite <- (app_nil_r rs).
  eapply arrives_then; [exact W|]. cbn [fst snd].
  eapply arrives_next; [exact (iterator_arrives E enter open _ _ _ _ _ _ Mp1)|]. apply (arrives_done E enter open).
Qed.
Theorem compared_find_throws : forall T less p a kv rsL g s key q s0 rs s1 s2 e,
  map_at T rsL g s p -> key_given T kv a s key q s0 -> closes a s s1 s2 ->
  arrives (find_row less p (RLoc q) (List.length rsL)) s0 rs s1 (Thrown e) ->
  arrives (compared_find kernel_layout less p a) s rs s2 (Thrown e).
Proof.
  intros T less p a kv rsL g s key q s0 rs s1 s2 e Mp G C W. unfold compared_find.
  eapply arrives_next; [exact (as_map_arrives E enter open _ _ _ _ _ Mp)|]. cbv beta iota.
  apply (keyed_arrives _ T kv a s key q s0 _ rs s1 s2 _ G C). apply (arrives_out E enter open). exact W.
Qed.
(* emplace and try_emplace, from the end of the search. *)
Theorem compared_put_arrives : forall T less p a kv row rsL g s key q s0 rs s1 i there rs' s2 s3 r,
  map_at T rsL g s p -> key_given T kv a s key q s0 -> closes a s s2 s3 ->
  arrives (find_row less p (RLoc q) (List.length rsL)) s0 rs s1 (Normal (i, there)) ->
  arrives (library_put T less p key row rsL i there) s1 rs' s2 r ->
  arrives (compared_emplace kernel_layout less p a row) s (rs ++ rs') s3 r.
Proof.
  intros T less p a kv row rsL g s key q s0 rs s1 i there rs' s2 s3 r Mp G C W Go. unfold compared_emplace.
  eapply arrives_next; [exact (as_map_arrives E enter open _ _ _ _ _ Mp)|]. cbv beta iota.
  apply (keyed_arrives _ T kv a s key q s0 _ (rs ++ rs') s2 s3 _ G C). eapply arrives_then; [exact W|]. cbn [fst snd].
  rewrite library_put_is in Go. exact Go.
Qed.
Theorem compared_put_throws : forall T less p a kv row rsL g s key q s0 rs s1 s2 e,
  map_at T rsL g s p -> key_given T kv a s key q s0 -> closes a s s1 s2 ->
  arrives (find_row less p (RLoc q) (List.length rsL)) s0 rs s1 (Thrown e) ->
  arrives (compared_emplace kernel_layout less p a row) s rs s2 (Thrown e).
Proof.
  intros T less p a kv row rsL g s key q s0 rs s1 s2 e Mp G C W. unfold compared_emplace.
  eapply arrives_next; [exact (as_map_arrives E enter open _ _ _ _ _ Mp)|]. cbv beta iota.
  apply (keyed_arrives _ T kv a s key q s0 _ rs s1 s2 _ G C). apply (arrives_out E enter open). exact W.
Qed.
(* The storage of the row, and what follows where it is granted. *)
Lemma library_put_refused : forall T less p key row rsL i s e, serve E (next s) 0 (row_need T) = Some e ->
  arrives (library_put T less p key row rsL i false) s [(next s, 0, row_need T)] (tick s) (Thrown e).
Proof.
  intros T less p key row rsL i s e Sv. unfold library_put. apply (arrives_out E enter open).
  pose proof (acquire_arrives E enter open s (row_need T)) as Aq. rewrite Sv in Aq. exact Aq.
Qed.
Lemma library_put_granted : forall T less p key row rsL i s rs s' r, serve E (next s) 0 (row_need T) = None ->
  arrives (r <- library_row T key row ; library_rest T less p rsL i r) (tick s) rs s' r ->
  arrives (library_put T less p key row rsL i false) s ((next s, 0, row_need T) :: rs) s' r.
Proof.
  intros T less p key row rsL i s rs s' r Sv Go. unfold library_put.
  pose proof (acquire_arrives E enter open s (row_need T)) as Aq. rewrite Sv in Aq.
  exact (arrives_then E enter open _ _ _ _ s [(next s, 0, row_need T)] (tick s) tt rs s' r Aq Go).
Qed.
Lemma library_put_there : forall T less p key row rsL i g s, map_at T rsL g s p ->
  arrives (library_put T less p key row rsL i true) s [] s (Normal (put_answer (stamped g p) i false)).
Proof.
  intros T less p key row rsL i g s Mp. unfold library_put.
  eapply arrives_next; [exact (iterator_arrives E enter open _ _ _ _ _ _ Mp)|]. apply (arrives_done E enter open).
Qed.
(* The end, with the row made. *)
Theorem library_rest_arrives : forall T less p rsL g s i r s1, map_at T rsL g s p -> own_object p ->
  settles (List.length rsL) s s1 -> exists M,
    assign true (memory s) p (map_value T (insert_at i r rsL)) = Some M /\ (forall c, map_at T (insert_at i r rsL) (S g) (State M c) p) /\
    arrives (library_rest T less p rsL i r) s [] (State M (next s1)) (Normal (put_answer (stamped (S g) p) i true)).
Proof.
  intros T less p rsL g s i r s1 Mp Own St. destruct (map_written T rsL g s p Mp Own (insert_at i r rsL)) as (M & As & Mp').
  exists M. split; [exact As|]. split; [exact Mp'|]. unfold library_rest.
  assert (Em : memory s1 = memory s).
  { unfold NativeUnrTableSearch.settles in St. destruct (Nat.eqb (List.length rsL) 0); [subst s1; reflexivity|].
    destruct St as [_ ->]. rewrite turned_is. reflexivity. }
  eapply arrives_next; [exact (again_settles E enter open _ _ (Bounds i i i i) s s1 St (proj1 (NativeCxxDirected.walk_ends i i))
                                 (consistent_span i i (le_n i)))|].
  rewrite <- Em in As. eapply arrives_next; [exact (store_arrives E enter open true s1 p _ M As)|].
  eapply arrives_next; [exact (iterator_arrives E enter open _ _ _ _ _ _ (Mp' (next s1)))|]. apply (arrives_done E enter open).
Qed.
End Library.

(* ------------------------------------------------------------------------ *)
(* The comparisons of the text as the search of the library. *)

(* The questions of the library that the comparisons of the text are, with
   their answers, and the last one where its comparison threw. *)
Definition script (key : spot) (cs : list nat) (ms : list mark) (qs : list (row_question * bool))
    (last : option (row_question * exception_kind)) : Prop :=
  match last with
  | None => Forall2 (answered key cs) ms qs
  | Some (q, e) => exists ms0 a b, ms = ms0 ++ [Refused a b e] /\ Forall2 (answered key cs) ms0 qs /\ poses key cs a b q
  end.
(* The platform of the library names the questions of the script in their
   turn, and the order function, run by the library, answers each as in the
   text. *)
Definition heard (E : platform) (enter : positive -> list rv -> command) (open : lambda -> list rv -> command) (n : nat)
    (ask : row_question -> prog bool) (qs : list (row_question * bool)) (last : option (row_question * exception_kind))
    : state -> list request -> state -> Prop :=
  match last with
  | None => searches E enter open n ask qs
  | Some (q, e) => fails E enter open n ask e qs q
  end.
(* Some platform does the first, where the second holds of the comparisons at
   the clocks at which the search runs them, and names nothing at a later
   clock c2, when the row is made (`settles`). Among no rows there is nothing
   to name. *)
Theorem heard_somewhere : forall E enter open n ask M qs last c rs c', n <> 0 -> clocked E enter open n ask M qs last c rs c' ->
  forall M2 c2, c' <= c2 -> exists E', alike E E' /\ heard E' enter open n ask qs last (State M c) rs (State M c') /\
    settles E' n (State M2 c2) (State M2 (c2 + code_width n)).
Proof.
  intros E enter open n ask M qs last c rs c' N T M2 c2 L.
  destruct (search_named E enter open n ask M qs last c rs c' T (spelling E c2 (code_width n) 0) (fun _ _ _ => eq_refl))
    as (E' & Al & Eq & H).
  exists E'. split; [exact Al|]. split.
  - destruct last as [[q e]|]; [exact H|]. cbn [heard]. unfold searches. rewrite (proj2 (Nat.eqb_neq n 0) N). exact H.
  - unfold settles. rewrite (proj2 (Nat.eqb_neq n 0) N). split; [|symmetry; exact (turned_is n (State M2 c2))].
    apply named_silent. intros i Li. cbn [next]. rewrite Eq by lia.
    rewrite (spelling_there E c2 _ 0 i Li), NativeCxxDirected.in_binary_zero. reflexivity.
Qed.
(* What client code is handed at the end of a member, or the exception. *)
Definition ends_alike (t : tree) (q : place) (r : ending hrv) (r' : ending rv) : Prop :=
  match r, r' with Normal a, Normal b => handed t q a b | Thrown e, Thrown e' => e = e' | _, _ => False end.
Lemma descent_here : forall key X t ms i a, descent key X t ms i (Some a) -> nth_error (cells t) i = Some a.
Proof.
  intros key X t ms i a D. remember (Some a) as f eqn:Ef.
  induction D as [|l b k v h r x ms i f Xx D IH|l b k v h r x x' ms i f Xx Xx' D IH|l b k v h r x x' Xx Xx']; cbn [cells]; try discriminate Ef.
  - rewrite nth_error_app1; [exact (IH Ef)|]. apply nth_error_Some. rewrite (IH Ef), Ef. discriminate.
  - rewrite nth_error_app2 by lia. replace (S (List.length (cells l)) + i - List.length (cells l)) with (S i) by lia. exact (IH Ef).
  - rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.

Section Agreement.
Variables E E' : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Local Abbreviation arrives := (NativeUnrTableSearch.arrives E' enter open).

(* t.find(key). *)
Theorem compared_find_agrees : forall T C A n B m op q0 cq gq t ks (X : option value -> Prop), i_order T <> None ->
  table_in B cq gq t -> outer n ks -> (forall C', X (spot_fetch (HStore C' (State A n) (State B m) op q0) ks)) ->
  otwp E kernel_table T (code_135 false T (kernel_ops false T) (Slot (at_cell cq)) ks) (HStore C (State A n) (State B m) op q0)
    (fun ms h' r => blocks h' = State B m /\ memory (autos h') = A /\ n <= next (autos h') /\ exists qs last,
       script ks (cells t) ms qs last /\
       forall less p a kv rsL g s key q s0 rs s1 s2, map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
         key_given T kv a s key q s0 -> closes a s s1 s2 -> map_at T rsL g s1 p ->
         heard E' enter open (List.length (cells t)) (ask_row less p (RLoc q)) qs last s0 rs s1 ->
         exists r', arrives (compared_find kernel_layout less p a) s rs s2 r' /\ ends_alike t (stamped g p) r r').
Proof.
  intros T C A n B m op q0 cq gq t ks X Or (Lq & Nd & _) Out HX.
  assert (No : forall P : Prop, i_order T = None -> P) by (intros P Eo; contradiction (Or Eo)).
  eapply otwp_mono; [exact (find_does E false T C A n B m op q0 cq gq t None ks X Lq Nd Out (fun C' _ => HX C') (fun Eo => No _ Eo))|].
  intros ms h' r (Eb & Ea & Le & _ & _ & _ & Hr). split; [exact Eb|]. split; [exact Ea|]. split; [exact Le|].
  destruct r as [r|e].
  - destruct Hr as (i & f & D & ->). destruct (find_row_hears E' enter open ks X t ms i f D) as (qs & Fo & Go). exists qs, None.
    split; [exact Fo|]. intros less p a kv rsL g s key q s0 rs s1 s2 Mp El G Cl Mp1 H. eexists.
    split; [eapply compared_find_arrives; try eassumption; rewrite El; exact (Go less p (RLoc q) s0 rs s1 H)|].
    cbn [ends_alike]. rewrite El. destruct f as [a0|].
    + pose proof (descent_here _ _ _ _ _ _ D) as At. rewrite <- At. apply HandedIterator, Nat.lt_le_incl, nth_error_Some. rewrite At. discriminate.
    + rewrite <- (proj2 (nth_error_None (cells t) (List.length (cells t))) (le_n _)). apply HandedIterator, le_n.
  - destruct (find_row_fails E' enter open ks X t ms e Hr) as (ms0 & a0 & b0 & qs & q1 & -> & Fo & Po & Go). exists qs, (Some (q1, e)).
    split; [exists ms0, a0, b0; auto|]. intros less p a kv rsL g s key q s0 rs s1 s2 Mp El G Cl Mp1 H. exists (Thrown e).
    split; [|reflexivity]. eapply compared_find_throws; try eassumption. rewrite El. exact (Go less p (RLoc q) s0 rs s1 H).
Qed.

(* emplace and try_emplace up to the row: the cases of NativeUnrTableMembers.puts. *)
Theorem compared_put_follows : forall T ks X t ms i f, descent ks X t ms i f -> exists qs, script ks (cells t) ms qs None /\
  forall less p a kv row rsL g s key q s0 rs s1, map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
    key_given T kv a s key q s0 -> heard E' enter open (List.length (cells t)) (ask_row less p (RLoc q)) qs None s0 rs s1 ->
    let m := compared_emplace kernel_layout less p a row in
    match f with
    | Some _ => map_at T rsL g s1 p -> forall s2, closes a s s1 s2 -> arrives m s rs s2 (Normal (put_answer (stamped g p) i false))
    | None =>
        match serve E' (next s1) 0 (row_need T) with
        | Some e => forall s2, closes a s (tick s1) s2 -> arrives m s (rs ++ [(next s1, 0, row_need T)]) s2 (Thrown e)
        | None => forall rs' s2 s3 r, arrives (r <- library_row T key row ; library_rest T less p rsL i r) (tick s1) rs' s2 r ->
            closes a s s2 s3 -> arrives m s (rs ++ (next s1, 0, row_need T) :: rs') s3 r
        end
    end.
Proof.
  intros T ks X t ms i f D. destruct (find_row_hears E' enter open ks X t ms i f D) as (qs & Fo & Go). exists qs. split; [exact Fo|].
  intros less p a kv row rsL g s key q s0 rs s1 Mp El G H m. pose proof (Go less p (RLoc q) s0 rs s1 H) as W. rewrite <- El in W.
  destruct f as [a0|].
  - intros Mp1 s2 Cl. rewrite <- (app_nil_r rs).
    exact (compared_put_arrives E' enter open T less p a kv row rsL g s key q s0 rs s1 i true [] s1 s2 _ Mp G Cl W
             (library_put_there E' enter open T less p key row rsL i g s1 Mp1)).
  - destruct (serve E' (next s1) 0 (row_need T)) as [e|] eqn:Sv.
    + intros s2 Cl. exact (compared_put_arrives E' enter open T less p a kv row rsL g s key q s0 rs s1 i false _ (tick s1) s2 _ Mp G Cl W
                             (library_put_refused E' enter open T less p key row rsL i s1 e Sv)).
    + intros rs' s2 s3 r Rest Cl. exact (compared_put_arrives E' enter open T less p a kv row rsL g s key q s0 rs s1 i false _ s2 s3 r Mp G Cl W
                                          (library_put_granted E' enter open T less p key row rsL i s1 rs' s2 r Sv Rest)).
Qed.
Theorem compared_put_fails : forall T ks X t ms e, refused ks X t ms e -> exists qs q1, script ks (cells t) ms qs (Some (q1, e)) /\
  forall less p a kv row rsL g s key q s0 rs s1 s2, map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
    key_given T kv a s key q s0 -> closes a s s1 s2 ->
    heard E' enter open (List.length (cells t)) (ask_row less p (RLoc q)) qs (Some (q1, e)) s0 rs s1 ->
    arrives (compared_emplace kernel_layout less p a row) s rs s2 (Thrown e).
Proof.
  intros T ks X t ms e D. destruct (find_row_fails E' enter open ks X t ms e D) as (ms0 & a0 & b0 & qs & q1 & -> & Fo & Po & Go). exists qs, q1.
  split; [exists ms0, a0, b0; auto|]. intros less p a kv row rsL g s key q s0 rs s1 s2 Mp El G Cl H.
  eapply compared_put_throws; try eassumption. rewrite El. exact (Go less p (RLoc q) s0 rs s1 H).
Qed.
End Agreement.

(* ------------------------------------------------------------------------ *)
(* The rows of the two sides. *)

(* A mapped value: the text's, with the storage M it may own, and the library's. *)
Definition plain_shown (M : heap) (x y : value) : Prop := x = y.
Definition expression_shown (M : heap) (x y : value) : Prop :=
  exists te rs k, x = expression_at te k /\ y = enc_expression rs k /\ holds_terms M te rs.
Definition shown (same : heap -> value -> value -> Prop) (M : heap) (t : tree) (rs : list (value * value)) : Prop :=
  Forall2 (fun a b => fst a = fst b /\ same M (snd a) (snd b)) (rows t) rs.
Lemma shown_plain : forall M t rs, shown plain_shown M t rs <-> rs = rows t.
Proof.
  intros M t rs. unfold shown. split.
  - intros H. induction H as [|[a x] [b y] l l' [Ea Ex] _ IH]; [reflexivity|]. cbn [fst snd] in *. unfold plain_shown in Ex. subst. reflexivity.
  - intros ->. induction (rows t) as [|r l IH]; constructor; [split; reflexivity | exact IH].
Qed.
Lemma shown_length : forall same M t rs, shown same M t rs -> List.length rs = List.length (cells t).
Proof. intros same M t rs H. rewrite <- rows_cells. symmetry. exact (Forall2_length H). Qed.
Lemma shown_ranked : forall same T M t rs g s p, shown same M t rs -> map_at T rs g s p -> ranked T t g s p.
Proof. intros same T M t rs g s p H Mp. exists rs. split; [exact Mp | exact (shown_length _ _ _ _ H)]. Qed.
(* The element of rank i reads alike through what the two sides hand out. *)
Theorem shown_reads : forall same T M t rs g s p i a, nodes_in M None t -> shown same M t rs -> map_at T rs g s p ->
  nth_error (cells t) i = Some a -> exists k x y, same M x y /\
    fetch M (member (at_cell a) s_row) = Some (VPair k x) /\ fetch (memory s) (row_at (stamped g p) i) = Some (VPair k y).
Proof.
  intros same T M t rs g s p i a N Sh Mp At. destruct (nodes_row M None t i a N At) as (k & x & Nr & F).
  assert (Nl : exists y, nth_error rs i = Some (k, y) /\ same M x y).
  { clear - Sh Nr. unfold shown in Sh. revert i Nr. induction Sh as [|[a u] [b w] l l' [Ea Eu] _ IH]; intros [|i] Nr; try discriminate Nr.
    - cbn [fst snd nth_error] in *. injection Nr as -> ->. subst b. exists w. split; [reflexivity | exact Eu].
    - exact (IH i Nr). }
  destruct Nl as (y & Nl & Sa). exists k, x, y. split; [exact Sa|]. split; [exact F | exact (map_row T rs g s p i k y Mp Nl)].
Qed.
Lemma shown_put : forall (same : heap -> value -> value -> Prop) M M' t t' rs i row row', shown same M t rs ->
  rows t' = insert_at i row (rows t) -> (forall a y, In a (rows t) -> same M (snd a) y -> same M' (snd a) y) ->
  fst row = fst row' -> same M' (snd row) (snd row') -> shown same M' t' (insert_at i row' rs).
Proof.
  intros same M M' t t' rs i row row' H Rw Keep Ek Es. unfold shown. rewrite Rw.
  apply (forall2_inserted _ _ _ _ _ _ i row row' H); [|split; assumption].
  intros a b I0 [Ea Eb]. split; [exact Ea | exact (Keep a (snd b) I0 Eb)].
Qed.
(* The nodes of the table in an Expression that a row holds are no nodes of
   the table around it: a key is an index there, and a TypedTerm here. *)
Lemma nested_apart : forall M cq gq t te rs c, table_in M cq gq t -> owned M t -> holds_terms M te rs ->
  In c (cells te) -> ~ In c (cq :: cells t).
Proof.
  intros M cq gq t te rs c (Lq & Nd & _) (ts & Ne0 & _) (Ne & _ & _ & Er & _) Ic I0.
  apply In_nth_error in Ic as (i & At). destruct (nodes_row M None te i c Ne At) as (k & v & Nr & F).
  assert (Ek : exists j, k = V_index j).
  { rewrite Er in Nr. unfold enc_terms in Nr. rewrite nth_error_map in Nr. destruct (nth_error rs i) as [[j z]|]; [|discriminate Nr].
    injection Nr as <- _. exists j. reflexivity. }
  destruct Ek as (j & ->). destruct I0 as [<-|I0].
  - unfold fetch in F. cbn [root member at_cell] in F. rewrite Lq in F. discriminate F.
  - apply In_nth_error in I0 as (i' & At'). destruct (nodes_row M None t i' c Nd At') as (k' & v' & Nr' & F'). rewrite F' in F. injection F as -> _.
    clear - Ne0 Nr'. revert i' Nr'. induction Ne0 as [|row u l ts [(w & s & v & Ek) _] _ IH]; intros [|i'] Nr'; try discriminate Nr'; [|exact (IH _ Nr')].
    injection Nr' as ->. discriminate Ek.
Qed.
Lemma holds_frame : forall M M' te rs, (forall c, In c (cells te) -> lookup c M' = lookup c M) -> holds_terms M te rs -> holds_terms M' te rs.
Proof. intros M M' te rs Fr (Ne & Rest). split; [exact (nodes_in_frame te M M' None Fr Ne) | exact Rest]. Qed.
(* What a host knows of the two sides of values_: the rows, and that each cell
   has one owner. A copy out of the table adds cells, and it still holds. *)
Definition values_kept (M : heap) (t : tree) (rs : list (value * value)) : Prop := shown expression_shown M t rs /\ owned M t.
Lemma values_kept_empty : forall M, values_kept M Leaf [].
Proof. intros M. split; [constructor | apply owned_empty]. Qed.
Lemma shown_again : forall M M' t rs, (forall te es, holds_terms M te es -> holds_terms M' te es) ->
  shown expression_shown M t rs -> shown expression_shown M' t rs.
Proof.
  intros M M' t rs Same Sh. eapply Forall2_impl; [|exact Sh]. intros a b [Eab (te & es & k & X1 & X2 & H0)]. split; [exact Eab|].
  exists te, es, k. split; [exact X1|]. split; [exact X2 | exact (Same te es H0)].
Qed.
Lemma values_kept_over : forall m L M t rs, below m M -> (forall c, In c (map fst L) -> m <= c) ->
  values_kept M t rs -> values_kept (L ++ M) t rs.
Proof.
  intros m L M t rs Bl New [Sh Ow].
  assert (Fr : forall c y, lookup c M = Some y -> lookup c (L ++ M) = Some y).
  { intros c y Ly. rewrite NativeUnrTableClone.lookup_over; [exact Ly|]. intros Ic. pose proof (New c Ic). pose proof (Bl c y Ly). lia. }
  split; [|exact (owned_over M _ t Fr Ow)]. apply (shown_again M); [|exact Sh]. intros te es Ht. apply (holds_frame M); [|exact Ht].
  intros c Ic. destruct (nodes_in_cells _ _ _ _ (proj1 Ht) Ic) as [y Ly]. rewrite Ly. exact (Fr c y Ly).
Qed.

(* ------------------------------------------------------------------------ *)
(* A put from the storage of the row on. *)

(* A request of the library as the requests of the text: the needs of a copy
   one after the other, up to the first that is refused. *)
Definition one_by_one (E : platform) (r : request) : list request :=
  let '(c, _, ds) := r in (c, 0, []) :: wanted (each_asked E c 0 ds).
(* The answer of emplace and try_emplace for the new node b. *)
Definition made_answer (b : nat) : hrv := HVal (emplaced (Some (at_cell b)) 1).
(* How a put of `row` at the rank i ends on the two sides: the text in the
   store h' with the answer r, the library in the state s' with r'. The table
   was t and the map had the rows rs, related by `kept`; M is the library's
   memory before it stores the map, c its clock after the comparisons that it
   repeats. *)
Definition put_ends (kept : heap -> tree -> list (value * value) -> Prop) (T : instance) (cq gq : nat) (t : tree) (rs : list (value * value))
    (g i : nat) (row : value * value) (p : place) (M : heap) (c : nat) (h' : hstore) (r : ending hrv) (s' : state) (r' : ending rv)
    : Prop :=
  match r, r' with
  | Normal a, Normal a' => exists t' b, table_in (memory (blocks h')) cq gq t' /\ cells t' = insert_at i b (cells t) /\
      kept (memory (blocks h')) t' (insert_at i row rs) /\ map_at T (insert_at i row rs) (S g) s' p /\
      assign true M p (map_value T (insert_at i row rs)) = Some (memory s') /\ next s' = c /\ handed t' (stamped (S g) p) a a'
  | Thrown e, Thrown e' => e = e' /\ table_in (memory (blocks h')) cq gq t /\ kept (memory (blocks h')) t rs /\
      memory s' = M /\ next s' = next (client h')
  | _, _ => False
  end.
Lemma put_ends_made : forall (kept : heap -> tree -> list (value * value) -> Prop) T cq gq t J A2 n1 i h2 row rowL h' r rs g p M c s',
  put_end made_answer cq gq t J A2 n1 i h2 (Normal row) h' r -> i <= List.length (cells t) ->
  (forall t', rows t' = insert_at i row (rows t) -> cells t' = insert_at i (next (blocks h2)) (cells t) ->
     kept (memory (blocks h')) t' (insert_at i rowL rs)) ->
  assign true M p (map_value T (insert_at i rowL rs)) = Some (memory s') -> map_at T (insert_at i rowL rs) (S g) s' p -> next s' = c ->
  put_ends kept T cq gq t rs g i rowL p M c h' r s' (Normal (put_answer (stamped (S g) p) i true)).
Proof.
  intros kept T cq gq t J A2 n1 i h2 row rowL h' r rs g p M c s' (_ & _ & _ & _ & Pe) Le Keep As Mp Nx.
  cbv beta iota zeta in Pe. destruct Pe as (-> & _ & _ & _ & t' & Tb & Rw & Cl). exists t', (next (blocks h2)).
  split; [exact Tb|]. split; [exact Cl|]. split; [exact (Keep t' Rw Cl)|].
  split; [exact Mp|]. split; [exact As|]. split; [exact Nx|].
  assert (At : nth_error (cells t') i = Some (next (blocks h2))).
  { rewrite Cl. unfold insert_at. rewrite nth_error_app2; rewrite length_firstn, Nat.min_l by exact Le; [|apply le_n]. rewrite Nat.sub_diag. reflexivity. }
  exact (proj2 (put_handed (stamped (S g) p) i _ t' At)).
Qed.

Section Rows.
Variables E E' : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Local Abbreviation arrives := (NativeUnrTableSearch.arrives E' enter open).
Local Abbreviation settles := (NativeUnrTableSearch.settles E').

(* A row whose key is moved out of its place kq: variables_ and divisions_. *)
Lemma library_row_moved : forall T kq w s u row x sL M1, i_key T = RClass C_TypedTerm ->
  fetch (memory sL) kq = Some (enc_typed w s u) -> assign false (memory sL) kq (moved_from (enc_typed w s u)) = Some M1 ->
  arrives row (State M1 (next sL)) [] (State M1 (next sL)) (Normal x) ->
  coerce kernel_layout conversion_depth (i_value T) x = Some x ->
  arrives (library_row T (RMove kq) row) sL [] (State M1 (next sL)) (Normal (enc_typed w s u, x)).
Proof.
  intros T kq w s u row x sL M1 Ek Fe As Row Co. unfold library_row.
  assert (Ob : arrives (obtain (RMove kq)) sL [] (State M1 (next sL)) (Normal (enc_typed w s u))).
  { unfold obtain. eapply arrives_next; [exact (arrives_load E' enter open sL kq _ Fe eq_refl)|].
    change (is_scalar (enc_typed w s u)) with false. cbv iota.
    eapply arrives_next; [exact (store_arrives E' enter open false sL kq _ M1 As)|]. apply (arrives_done E' enter open). }
  assert (Ck : coerce kernel_layout conversion_depth (i_key T) (enc_typed w s u) = Some (enc_typed w s u)) by (rewrite Ek; reflexivity).
  eapply arrives_next; [exact Ob|]. rewrite Ck. eapply arrives_next; [apply (arrives_done E' enter open)|].
  eapply arrives_next; [exact Row|]. rewrite Co. eapply arrives_next; [apply (arrives_done E' enter open)|]. apply (arrives_done E' enter open).
Qed.
(* The two ends of such a put, from the end of the text's member for each of its rows. *)
Lemma moved_put : forall T cq gq t J A2 n1 i k K row h2 x ns less key rowp g p M1 sL s1, i <= List.length (cells t) ->
  arrives (library_row T key rowp) sL [] (State M1 (next sL)) (Normal row) ->
  map_at T (rows t) g (State M1 (next sL)) p -> own_object p -> settles (List.length (cells t)) (State M1 (next sL)) s1 -> wanted ns = [] ->
  (forall R : list mark -> tconfig -> Prop,
     (forall h' r, put_end made_answer cq gq t J A2 n1 i h2 (Normal row) h' r ->
        opens E kernel_table T (lands k K h' r) (fun ms' => R (noting ns ++ ms'))) -> opens E kernel_table T x R) ->
  let s' := fun M => State M (next s1) in let r' := Normal (put_answer (stamped (S g) p) i true) in
  exists M, assign true M1 p (map_value T (insert_at i row (rows t))) = Some M /\
    arrives (r <- library_row T key rowp ; library_rest T less p (rows t) i r) sL [] (s' M) r' /\
    opens E kernel_table T x (fun ms y => exists h' r, ms = noting ns /\ y = lands k K h' r /\ client h' = client h2 /\
      memory (autos h') = J ++ A2 /\ wanted ns = [] /\ put_ends (shown plain_shown) T cq gq t (rows t) g i row p M1 (next s1) h' r (s' M) r').
Proof.
  intros T cq gq t J A2 n1 i k K row h2 x ns less key rowp g p M1 sL s1 Le Lib Mp Own St Wn Text s' r'.
  rewrite <- rows_cells in St.
  destruct (library_rest_arrives E' enter open T less p (rows t) g _ i row s1 Mp Own St) as (M & As & Mp' & Go).
  exists M. split; [exact As|]. split; [exact (arrives_next E' enter open _ _ _ _ _ _ _ _ _ _ Lib Go)|].
  apply Text. intros h' r Pe. apply OHere. rewrite app_nil_r. exists h', r. split; [reflexivity|]. split; [reflexivity|].
  pose proof Pe as (Ec & Ea & _). split; [exact Ec|]. split; [exact Ea|]. split; [exact Wn|].
  apply (put_ends_made (shown plain_shown) T cq gq t J A2 n1 i h2 row row h' r (rows t) g p M1 (next s1) _ Pe Le).
  - intros t' Rw _. apply shown_plain. symmetry. exact Rw.
  - exact As.
  - exact (Mp' (next s1)).
  - reflexivity.
Qed.

(* variables_.emplace(std::move(key), index). *)
Theorem variables_put_agrees : forall B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ks vs w s u x h2 less g sL p kq vq M1 s1,
  ascends E T_variables made_answer B cq gq s_table [] [] s_root None t J n1 i k K J1 n2 k1 K1 ->
  table_in B cq gq t -> below m B -> i <= List.length (cells t) ->
  Forall (fun a : nat * cell => n <= fst a) J1 -> outer n ks -> off_storage ks ->
  let h := HStore C (State (J1 ++ A) n2) (State B m) op q in
  spot_fetch h ks = Some (enc_typed w s u) -> spot_assign false h ks (moved_from (enc_typed w s u)) = Some h2 ->
  spot_fetch h2 vs = Some (V_index x) -> fits_index x ->
  fetch (memory sL) kq = Some (enc_typed w s u) -> assign false (memory sL) kq (moved_from (enc_typed w s u)) = Some M1 ->
  fetch M1 vq = Some (V_index x) -> map_at T_variables (rows t) g (State M1 (next sL)) p -> own_object p ->
  settles (List.length (cells t)) (State M1 (next sL)) s1 ->
  let ns := key_taken ks (enc_typed w s u) ++ looked vs (V_index x) in
  let row := var_row (w, s, u, x) in let r' := Normal (put_answer (stamped (S g) p) i true) in
  exists M, assign true M1 p (map_value T_variables (insert_at i row (rows t))) = Some M /\
    arrives (r <- library_row T_variables (RMove kq) (obtain (RLoc vq)) ; library_rest T_variables less p (rows t) i r) sL [] (State M (next s1)) r' /\
    opens E kernel_table T_variables (TRunning (row_of false T_variables (HMove ks) [HLoc vs] k1) K1 h) (fun ms y => exists h' r,
      ms = noting ns /\ y = lands k K h' r /\ client h' = client h2 /\ wanted ns = [] /\
      put_ends (shown plain_shown) T_variables cq gq t (rows t) g i row p M1 (next s1) h' r (State M (next s1)) r').
Proof.
  intros B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ks vs w s u x h2 less g sL p kq vq M1 s1 G Tb Bl Le HJ Out Off h Fe As Fv Fx FeL AsL FvL Mp Own St ns row r'.
  destruct (assigned_off C A J1 n2 (State B m) op q n ks _ h2 Off Out HJ As) as (C2 & A2 & E2 & _ & _).
  assert (Wn : wanted ns = []) by (unfold ns, key_taken, looked, wrote; destruct (is_seen ks), (is_seen vs); reflexivity).
  destruct (moved_put T_variables cq gq t J A2 n1 i k K row h2
              (TRunning (row_of false T_variables (HMove ks) [HLoc vs] k1) K1 h) ns less (RMove kq) (obtain (RLoc vq)) g p M1 sL s1 Le) as (M & AsM & Lib & Txt);
    try assumption.
  - apply (library_row_moved T_variables kq w s u _ (V_index x) sL M1 eq_refl FeL AsL); [|exact (coerce_int (KU 32) _ (index_kind x Fx))].
    exact (obtain_plain E' enter open (State M1 (next sL)) vq (V_index x) FvL eq_refl eq_refl).
  - intros R Next. apply (variables_parked E made_answer B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ks vs w s u x h2 R G Tb Bl HJ Out Off Fe As Fv Fx).
    intros A3 h' r0 Ea Pe. apply Next. rewrite E2 in Ea. cbn [autos memory] in Ea. apply app_inv_head in Ea. subst A3. exact Pe.
  - exists M. split; [exact AsM|]. split; [exact Lib|]. eapply opens_mono; [exact Txt|]. intros ms y (h' & r & P1 & P2 & P3 & _ & P5 & P6). exists h', r. auto.
Qed.

(* divisions_.try_emplace(TypedTerm{type, quotient_term}, true). The key is a
   temporary on both sides: the automatic cell n of the caller in the text,
   and in the library the cell a of its own (`closes`), which is the newest
   again at the end. *)
Lemma assign_beside : forall b a c M p v, root p <> a -> assign b ((a, c) :: M) p v = option_map (cons (a, c)) (assign b M p v).
Proof.
  intros b a c M p v N. unfold assign. rewrite lookup_cons_ne by exact N. destruct (lookup (root p) M) as [d|]; [|reflexivity].
  destruct (current p d); [|reflexivity]. destruct (path_set (NativeCxxValue.path p) v (contents d)) as [w|]; [|reflexivity].
  cbn [option_map]. rewrite update_cons_ne by exact N. reflexivity.
Qed.
Theorem divisions_put_agrees : forall B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ga w s u less g a gl ML c0 p s1,
  ascends E T_divisions made_answer B cq gq s_table [] [] s_root None t J n1 i k K J1 n2 k1 K1 ->
  table_in B cq gq t -> below m B -> i <= List.length (cells t) -> Forall (fun x : nat * cell => S n <= fst x) J1 ->
  let kv := enc_typed w s u in
  let h := HStore C (State (J1 ++ (n, Cell ga kv) :: A) n2) (State B m) op q in
  let left := (a, Cell gl (moved_from kv)) in
  map_at T_divisions (rows t) g (State ML c0) p -> own_object p -> root p <> a -> settles (List.length (cells t)) (State (left :: ML) c0) s1 ->
  let row := division_row (w, s, u) in let r' := Normal (put_answer (stamped (S g) p) i true) in
  exists M, assign true ML p (map_value T_divisions (insert_at i row (rows t))) = Some M /\
    arrives (r <- library_row T_divisions (RMove (at_cell a)) (obtain (RVal (VBool true))) ; library_rest T_divisions less p (rows t) i r)
      (State ((a, Cell gl kv) :: ML) c0) [] (State (left :: M) (next s1)) r' /\
    opens E kernel_table T_divisions (TRunning (row_of false T_divisions (HMove (Auto (at_cell n))) [HVal (VBool true)] k1) K1 h)
      (fun ms y => exists h' r, ms = [] /\ y = lands k K h' r /\ client h' = C /\ memory (autos h') = J ++ (n, Cell ga (moved_from kv)) :: A /\
         put_ends (shown plain_shown) T_divisions cq gq t (rows t) g i row p (left :: ML) (next s1) h' r (State (left :: M) (next s1)) r').
Proof.
  intros B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ga w s u less g a gl ML c0 p s1 G Tb Bl Le HJ kv h left Mp Own Na St row r'.
  set (h2 := HStore C (State (J1 ++ (n, Cell ga (moved_from kv)) :: A) n2) (State B m) op q).
  assert (Mp1 : map_at T_divisions (rows t) g (State (left :: ML) c0) p).
  { destruct Mp as (v & L & Rest). exists v. split; [|exact Rest]. cbn [memory] in *. unfold left. rewrite lookup_cons_ne by exact Na. exact L. }
  assert (AsK : assign false ((a, Cell gl kv) :: ML) (at_cell a) (moved_from kv) = Some (left :: ML)).
  { unfold left. generalize (moved_from kv). intros gone. rewrite (assign_cell _ a gl kv gone (lookup_cons_eq _ _ _)). rewrite update_cons_eq. reflexivity. }
  destruct (moved_put T_divisions cq gq t J ((n, Cell ga (moved_from kv)) :: A) n1 i k K row h2
              (TRunning (row_of false T_divisions (HMove (Auto (at_cell n))) [HVal (VBool true)] k1) K1 h) [] less (RMove (at_cell a))
              (obtain (RVal (VBool true))) g p (left :: ML) (State ((a, Cell gl kv) :: ML) c0) s1 Le) as (M & AsM & Lib & Txt); try assumption.
  - apply (library_row_moved T_divisions (at_cell a) w s u _ (VBool true) (State ((a, Cell gl kv) :: ML) c0) (left :: ML) eq_refl); [|exact AsK| |reflexivity].
    + cbn [memory]. exact (fetch_cell _ a gl kv (lookup_cons_eq _ _ _)).
    + apply (arrives_done E' enter open).
  - reflexivity.
  - intros R Next. apply (divisions_parked E made_answer B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ga w s u R G Tb Bl HJ). exact Next.
  - unfold left in AsM. rewrite (assign_beside true a _ ML p _ Na) in AsM.
    destruct (assign true ML p (map_value T_divisions (insert_at i row (rows t)))) as [M'|]; [|discriminate AsM].
    pose proof (f_equal (fun o => match o with Some x => x | None => M end) AsM) as EM. cbn [option_map] in EM. fold left in EM. subst M.
    exists M'. split; [reflexivity|]. split; [exact Lib|]. eapply opens_mono; [exact Txt|].
    intros ms y (h' & r & P1 & P2 & P3 & P4 & _ & P6). exists h', r. auto 6.
Qed.

(* ------------------------------------------------------------------------ *)
(* Copies: the row of values_, and the Expression that value() returns. *)

(* The copy of v at the clock c: the clock after it, what the library asks
   for, and the exception where that is refused. *)
Definition after (v : value) (c : nat) : nat := if owns_storage v then S c else c.
Definition copy_request (v : value) (c : nat) : list request := if owns_storage v then [(c, 0, copy_needs v)] else [].
Definition refusal (P : platform) (v : value) (c : nat) : option exception_kind :=
  if owns_storage v then serve P c 0 (copy_needs v) else None.
Lemma refusal_alike : forall v c, alike E E' -> refusal E' v c = refusal E v c.
Proof. intros v c Al. unfold refusal. rewrite Al. reflexivity. Qed.
Lemma copy_arrives : forall s q v, fetch (memory s) q = Some v -> proper v = true -> copying v = CopyOk ->
  arrives (obtain (RLoc q)) s (copy_request v (next s)) (State (memory s) (after v (next s)))
    (match refusal E' v (next s) with Some e => Thrown e | None => Normal v end).
Proof.
  intros [M c] q v F P Co. cbn [memory next] in *. unfold obtain. eapply arrives_next; [exact (arrives_load E' enter open (State M c) q v F P)|].
  unfold copy. rewrite Co. unfold copy_request, after, refusal. destruct (owns_storage v); [|apply (arrives_done E' enter open)].
  pose proof (acquire_arrives E' enter open (State M c) (copy_needs v)) as Aq. cbn [next] in Aq.
  destruct (serve E' c 0 (copy_needs v)) as [e|]; [exact (arrives_out E' enter open _ _ _ _ _ _ _ _ Aq)|].
  exact (arrives_then E' enter open _ _ _ _ _ _ _ _ _ _ _ Aq (arrives_done E' enter open _ v _)).
Qed.
Lemma wanted_app : forall a b, wanted (a ++ b) = wanted a ++ wanted b.
Proof. intros. apply flat_map_app. Qed.
Lemma wanted_looked : forall l v, wanted (looked l v) = [].
Proof. intros l v. unfold looked. destruct (is_seen l); reflexivity. Qed.

(* The Expression that `return cached->second` copies out of values_, and
   any other copy of one. *)
Theorem expression_copy_agrees : forall h vs t rs k s vq, alike E E' -> spot_fetch h vs = Some (expression_at t k) ->
  holds_terms (memory (blocks h)) t rs -> below (next (blocks h)) (memory (blocks h)) ->
  fetch (memory s) vq = Some (enc_expression rs k) -> next s = next (client h) ->
  exists rq s' r', arrives (obtain (RLoc vq)) s rq s' r' /\ memory s' = memory s /\
    twp E kernel_table (NativeUnrTableLibrary.into kernel_shape kernel_layout false (RClass C_Expression) (HLoc vs)) h (fun ns h' r =>
      wanted ns = flat_map (one_by_one E) rq /\ next (client h') = next s' /\ memory (client h') = memory (client h) /\
      memory (autos h') = memory (autos h) /\
      match r, r' with
      | Normal a, Normal b => b = enc_expression rs k /\ expression_shown (memory (blocks h')) a b /\
          exists L, memory (blocks h') = L ++ memory (blocks h) /\ forall c, In c (map fst L) -> next (blocks h) <= c
      | Thrown e, Thrown e' => e = e' /\ memory (blocks h') = memory (blocks h)
      | _, _ => False
      end).
Proof.
  intros h vs t rs k s vq Al Fe Ht Bl FeL Ck. pose proof (copy_arrives s vq _ FeL eq_refl (expression_copies rs k)) as Lib.
  rewrite (refusal_alike _ _ Al), Ck in Lib. eexists _, _, _. split; [exact Lib|]. split; [reflexivity|].
  eapply twp_mono; [exact (expression_object E h vs t rs k Fe Ht Bl)|]. intros ns h' r (ns' & -> & (En & Ec & Ea & _ & Lf)).
  cbv zeta in En, Lf. rewrite Ec. cbn [memory next]. split; [|split; [reflexivity|]; split; [reflexivity|]; split; [exact Ea|]].
  - rewrite wanted_app, wanted_looked, En. cbn [app]. unfold copy_request.
    destruct (owns_storage (enc_expression rs k)); [cbn [flat_map one_by_one]; rewrite app_nil_r|]; reflexivity.
  - assert (Er : serve E (next (client h)) 0 (copy_needs (enc_expression rs k)) = refusal E (enc_expression rs k) (next (client h))).
    { unfold refusal. rewrite expression_owns. destruct rs; [rewrite expression_needs|]; reflexivity. }
    unfold expression_left in Lf. rewrite Er in Lf. destruct (refusal E (enc_expression rs k) (next (client h))) as [e|].
    + destruct Lf as (-> & Eb & _). split; [reflexivity | exact Eb].
    + destruct Lf as (t' & L & -> & _ & Ht' & Eb & Nm & Pre & _). split; [reflexivity|]. split; [exists t', rs, k; auto|].
      exists L. split; [exact Eb|]. intros c Ic. rewrite Pre in Nm. exact (proj1 (NativeUnrTableClone.named L _ _ c Nm Ic)).
Qed.

(* The row of values_: a copy of the key, then one of the Expression. *)
Lemma library_row_copied : forall sL kq vq w s u rs x, let kv := enc_typed w s u in let ex := enc_expression rs x in
  fetch (memory sL) kq = Some kv -> fetch (memory sL) vq = Some ex ->
  let c1 := after kv (next sL) in let m := library_row T_values (RLoc kq) (obtain (RLoc vq)) in
  match refusal E' kv (next sL) with
  | Some e => arrives m sL (copy_request kv (next sL)) (State (memory sL) c1) (Thrown e)
  | None => arrives m sL (copy_request kv (next sL) ++ copy_request ex c1) (State (memory sL) (after ex c1))
              (match refusal E' ex c1 with Some e => Thrown e | None => Normal (kv, ex) end)
  end.
Proof.
  intros sL kq vq w s u rs x kv ex Fk Fv c1 m.
  pose proof (copy_arrives sL kq kv Fk eq_refl (proj1 (whole_copies kv (whole_typed w s u)))) as K1. fold c1 in K1.
  pose proof (copy_arrives (State (memory sL) c1) vq ex Fv eq_refl (expression_copies rs x)) as K2. cbn [memory next] in K2.
  assert (Ck : coerce kernel_layout conversion_depth (i_key T_values) kv = Some kv) by reflexivity.
  assert (Cx : coerce kernel_layout conversion_depth (i_value T_values) ex = Some ex) by reflexivity.
  unfold m, library_row. destruct (refusal E' kv (next sL)) as [e|]; [exact (arrives_out E' enter open _ _ _ _ _ _ _ _ K1)|].
  eapply arrives_then; [exact K1|]. rewrite Ck. eapply arrives_next; [apply (arrives_done E' enter open)|].
  destruct (refusal E' ex c1) as [e|]; [exact (arrives_out E' enter open _ _ _ _ _ _ _ _ K2)|].
  rewrite <- (app_nil_r (copy_request ex c1)). eapply arrives_then; [exact K2|]. rewrite Cx.
  eapply arrives_next; [apply (arrives_done E' enter open)|]. apply (arrives_done E' enter open).
Qed.
Lemma copied_asks : forall v h ns h' r, copied E v h ns h' r -> wanted ns = flat_map (one_by_one E) (copy_request v (next (client h))).
Proof.
  intros v h ns h' r H. unfold copied, copy_request in *. destruct (owns_storage v).
  - destruct H as (ns' & -> & (-> & _)). cbn [flat_map one_by_one]. rewrite app_nil_r. reflexivity.
  - destruct H as (-> & _). reflexivity.
Qed.
Lemma values_made_alike : forall ks vs w s u te rs x h ns h2 r, values_made E ks vs w s u te rs x h ns h2 r ->
  let kv := enc_typed w s u in let ex := enc_expression rs x in let c := next (client h) in let c1 := after kv c in
  memory (client h2) = memory (client h) /\
  match refusal E kv c with
  | Some e => r = Thrown e /\ next (client h2) = c1 /\ wanted ns = flat_map (one_by_one E) (copy_request kv c) /\
      memory (blocks h2) = memory (blocks h)
  | None => next (client h2) = after ex c1 /\ wanted ns = flat_map (one_by_one E) (copy_request kv c ++ copy_request ex c1) /\
      match refusal E ex c1 with
      | Some e => r = Thrown e /\ memory (blocks h2) = memory (blocks h)
      | None => exists t' L, r = Normal (VPair kv (expression_at t' x)) /\ holds_terms (memory (blocks h2)) t' rs /\
          memory (blocks h2) = L ++ memory (blocks h) /\ next (blocks h) <= next (blocks h2) /\
          (forall a, In a (map fst L) -> next (blocks h) <= a < next (blocks h2)) /\
          (forall a, In a (cells t') -> next (blocks h) <= a < next (blocks h2)) /\ NoDup (cells t')
      end
  end.
Proof.
  intros ks vs w s u te rs x h ns h2 r (ns1 & h1 & r1 & C1 & Hr) kv ex c c1. fold kv in C1, Hr.
  destruct (copied_keeps E _ _ _ _ _ C1) as (Ea & Eb & Em & Nx & Er). pose proof (copied_asks _ _ _ _ _ C1) as W1.
  change (r1 = match refusal E kv c with None => Normal kv | Some e => Thrown e end) in Er. change (next (client h1) = c1) in Nx. fold c in W1.
  destruct (refusal E kv c) as [e|].
  - subst r1. destruct Hr as (-> & -> & ->). split; [exact Em|]. split; [reflexivity|]. split; [exact Nx|].
    split; [rewrite wanted_app, wanted_looked; exact W1 | rewrite Eb; reflexivity].
  - subst r1. destruct Hr as (ns2 & r2 & -> & (En & Ec & _ & _ & Lf) & ->). cbv zeta in En, Lf. rewrite Ec, Nx in *. fold ex in En, Lf |- *.
    cbn [memory next]. split; [exact Em|]. split; [reflexivity|]. split.
    { rewrite !wanted_app, !wanted_looked, flat_map_app, W1. cbn [app]. f_equal. rewrite En. unfold copy_request.
      destruct (owns_storage ex); [cbn [flat_map one_by_one]; rewrite app_nil_r|]; reflexivity. }
    assert (Es : serve E c1 0 (copy_needs ex) = refusal E ex c1).
    { unfold refusal, ex. rewrite expression_owns. destruct rs; [rewrite expression_needs|]; reflexivity. }
    unfold expression_left in Lf. fold ex in Lf. rewrite Es, Eb in Lf. destruct (refusal E ex c1) as [e|].
    + destruct Lf as (-> & E2 & _). split; [reflexivity | exact E2].
    + destruct Lf as (t' & L & -> & _ & Ht' & E2 & Nm & Pre & Nx2). exists t', L. split; [reflexivity|]. split; [exact Ht'|]. split; [exact E2|].
      rewrite Nx2. split; [lia|]. rewrite Pre in Nm. split.
      * intros a Ia. exact (NativeUnrTableClone.named L _ _ a Nm Ia).
      * split; [intros a Ia; exact (NativeUnrTableClone.named_cells t' _ _ a Pre Ia)|].
        apply (Permutation_NoDup (preorder_cells t')). rewrite Pre. apply seq_NoDup.
Qed.

(* values_.emplace(key, expression). *)
Theorem values_put_timed : forall B m cq gq t J n1 i k K J1 n2 k1 K1 C A op q ks vs w s u te rs x rsL less g sL p kq vq s1, alike E E' ->
  ascends E T_values made_answer B cq gq s_table [] [] s_root None t J n1 i k K J1 n2 k1 K1 ->
  table_in B cq gq t -> below m B -> i <= List.length (cells t) -> values_kept B t rsL ->
  let h := HStore C (State (J1 ++ A) n2) (State B m) op q in
  let kv := enc_typed w s u in let ex := enc_expression rs x in
  spot_fetch h ks = Some kv -> spot_fetch h vs = Some (expression_at te x) -> holds_terms B te rs ->
  next sL = next C -> fetch (memory sL) kq = Some kv -> fetch (memory sL) vq = Some ex -> map_at T_values rsL g sL p -> own_object p ->
  settles (List.length (cells t)) (State (memory sL) (after ex (after kv (next sL)))) s1 ->
  exists rq s' r', arrives (r <- library_row T_values (RLoc kq) (obtain (RLoc vq)) ; library_rest T_values less p rsL i r) sL rq s' r' /\
    opens E kernel_table T_values (TRunning (row_of false T_values (HLoc ks) [HLoc vs] k1) K1 h) (fun ms y => exists ns h' r,
      ms = noting ns /\ y = lands k K h' r /\ memory (client h') = memory C /\ memory (autos h') = J ++ A /\
      wanted ns = flat_map (one_by_one E) rq /\
      n1 <= next (autos h') /\ below (next (blocks h')) (memory (blocks h')) /\
      (match r with Normal _ => next (client h') = after ex (after kv (next C)) | Thrown _ => True end) /\
      (forall donor rows, holds_terms B donor rows -> holds_terms (memory (blocks h')) donor rows) /\
      put_ends values_kept T_values cq gq t rsL g i (kv, ex) p (memory sL) (next s1) h' r s' r').
Proof.
  intros B m cq gq t J n1 i k K J1 n2 k1 K1 C A op q ks vs w s u te rs x rsL less g sL p kq vq s1 Al G Tb Bl Le Kept h kv ex
    Fk Fv Ht Ck FkL FvL Mp Own St.
  pose proof (library_row_copied sL kq vq w s u rs x FkL FvL) as Lib. cbv zeta in Lib. fold kv ex in Lib.
  rewrite !(refusal_alike _ _ Al), Ck in Lib. rewrite Ck in St. set (c1 := after kv (next C)) in *.
  pose proof (fun R => values_parked E made_answer B m cq gq t J n1 i k K J1 n2 k1 K1 C A op q ks vs w s u te rs x R G Tb Bl Fk Fv Ht) as Text.
  (* A refusal: neither side has changed anything. *)
  assert (Fails : forall c2 e ns h2 h' r e0,
    match e0 with Normal a => Normal (VPair (fst a) (snd a)) | Thrown d => Thrown d end = Thrown e ->
    next (client h2) = c2 -> memory (blocks h2) = B -> put_end made_answer cq gq t J A n1 i h2 e0 h' r ->
    memory (client h2) = memory C -> forall rq, wanted ns = flat_map (one_by_one E) rq ->
    opens E kernel_table T_values (lands k K h' r) (fun ms' y => exists ns0 h'0 r0,
      noting ns ++ ms' = noting ns0 /\ y = lands k K h'0 r0 /\ memory (client h'0) = memory C /\ memory (autos h'0) = J ++ A /\
      wanted ns0 = flat_map (one_by_one E) rq /\
      n1 <= next (autos h'0) /\ below (next (blocks h'0)) (memory (blocks h'0)) /\
      (match r0 with Normal _ => next (client h'0) = after ex (after kv (next C)) | Thrown _ => True end) /\
      (forall donor rows, holds_terms B donor rows -> holds_terms (memory (blocks h'0)) donor rows) /\
      put_ends values_kept T_values cq gq t rsL g i (kv, ex) p (memory sL) (next s1) h'0 r0 (State (memory sL) c2) (Thrown e))).
  { intros c2 e ns h2 h' r [a|d] Er Nx Eb Pe Em rq Wn; [discriminate Er|]. injection Er as ->. destruct Pe as (Ec & Ea & Later & Bound & -> & Eb').
    apply OHere. rewrite app_nil_r. exists ns, h', (Thrown e). rewrite Ec. split; [reflexivity|]. split; [reflexivity|]. split; [exact Em|].
    split; [exact Ea|]. split; [exact Wn|]. split; [exact Later|]. split; [exact Bound|]. split; [exact I|].
    split; [rewrite Eb', Eb; intros; assumption|].
    cbn [put_ends]. rewrite Eb', Eb, Ec. split; [reflexivity|]. split; [exact Tb|]. split; [exact Kept|].
    split; [reflexivity | symmetry; exact Nx]. }
  destruct (refusal E kv (next C)) as [e|] eqn:R1; [|destruct (refusal E ex c1) as [e|] eqn:R2].
  - exists (copy_request kv (next C)), (State (memory sL) c1), (Thrown e). split; [exact (arrives_out E' enter open _ _ _ _ _ _ _ _ Lib)|].
    apply Text. intros ns h2 h' r e0 Hm Pe. destruct (values_made_alike _ _ _ _ _ _ _ _ _ _ _ _ Hm) as (Em & Alt).
    cbv zeta in Alt. fold kv ex in Alt. cbn [h client next] in Alt. rewrite R1 in Alt. destruct Alt as (Er & Nx & Wn & Eb).
    exact (Fails c1 e ns h2 h' r e0 Er Nx Eb Pe Em _ Wn).
  - exists (copy_request kv (next C) ++ copy_request ex c1), (State (memory sL) (after ex c1)), (Thrown e).
    split; [exact (arrives_out E' enter open _ _ _ _ _ _ _ _ Lib)|].
    apply Text. intros ns h2 h' r e0 Hm Pe. destruct (values_made_alike _ _ _ _ _ _ _ _ _ _ _ _ Hm) as (Em & Alt).
    cbv zeta in Alt. fold kv ex in Alt. cbn [h client next] in Alt. rewrite R1 in Alt. fold c1 in Alt. rewrite R2 in Alt.
    destruct Alt as (Nx & Wn & Er & Eb). exact (Fails (after ex c1) e ns h2 h' r e0 Er Nx Eb Pe Em _ Wn).
  - destruct Kept as [Sh Owned]. rewrite <- (shown_length _ _ _ _ Sh) in St.
    destruct (library_rest_arrives E' enter open T_values less p rsL g (State (memory sL) (after ex c1)) i (kv, ex) s1 (map_clock _ _ _ _ _ _ Mp) Own St)
      as (M & As & Mp' & Go).
    exists (copy_request kv (next C) ++ copy_request ex c1), (State M (next s1)), (Normal (put_answer (stamped (S g) p) i true)).
    split; [rewrite <- (app_nil_r (_ ++ _)); exact (arrives_then E' enter open _ _ _ _ _ _ _ _ _ _ _ Lib Go)|].
    apply Text. intros ns h2 h' r e0 Hm Pe. destruct (values_made_alike _ _ _ _ _ _ _ _ _ _ _ _ Hm) as (Em & Alt).
    cbv zeta in Alt. fold kv ex in Alt. cbn [h client next blocks memory] in Alt. rewrite R1 in Alt. fold c1 in Alt. rewrite R2 in Alt.
    destruct Alt as (Nx & Wn & te' & L & Er & Ht' & Eb & Le2 & UpL & Up & Ue).
    assert (E0 : e0 = Normal (kv, expression_at te' x)).
    { destruct e0 as [[a b]|d]; [|discriminate Er]. cbn [fst snd] in Er. unfold VPair in Er. injection Er as -> ->. reflexivity. }
    subst e0. pose proof Pe as (Ec & Ea & Later & Bound & Ans & _ & _ & To & _).
    apply OHere. rewrite app_nil_r. exists ns, h', r. split; [reflexivity|]. split; [reflexivity|]. rewrite Ec.
    split; [exact Em|]. split; [exact Ea|]. split; [exact Wn|].
    split; [exact Later|]. split; [exact Bound|]. split; [rewrite Ans; exact Nx|].
    (* Where the cells of the tables lie: those of the store before the copy are older than the ones of the copy. *)
    assert (Old : forall c y, lookup c B = Some y -> c < m) by exact Bl.
    assert (Fr : forall c, c < m -> lookup c (memory (blocks h2)) = lookup c B).
    { intros c Lc. rewrite Eb. apply NativeUnrTableClone.lookup_over. intros Ic. pose proof (UpL c Ic). lia. }
    assert (OldT : forall c, In c (cq :: cells t) -> c < m).
    { intros c Ic. destruct Tb as (Lq & Nd & _). destruct Ic as [<-|Ic]; [exact (Old _ _ Lq)|]. destruct (nodes_in_cells _ _ _ _ Nd Ic) as [y Ly]. exact (Old _ _ Ly). }
    assert (Same : forall te0 es, holds_terms B te0 es -> holds_terms (memory (blocks h')) te0 es).
    { intros te0 es H0. apply (holds_frame B); [|exact H0]. intros c Ic. destruct (nodes_in_cells _ _ _ _ (proj1 H0) Ic) as [y Ly].
      pose proof (Old _ _ Ly) as Lc. rewrite <- (Fr c Lc). apply To. intros [E0|I0]; [lia|].
      exact (nested_apart B cq gq t te0 es c Tb Owned H0 Ic I0). }
    assert (Ht2 : holds_terms (memory (blocks h')) te' rs).
    { apply (holds_frame (memory (blocks h2))); [|exact Ht']. intros c Ic. apply To. pose proof (Up c Ic). intros [E0|I0]; [lia|].
      pose proof (OldT c I0). lia. }
    split; [exact Same|].
    apply (put_ends_made values_kept T_values cq gq t J A n1 i h2 (kv, expression_at te' x) (kv, ex) h' r rsL g p (memory sL) (next s1) _ Pe Le);
      [|exact As | exact (Mp' (next s1)) | reflexivity].
    intros t' Rw Cl. split.
    + apply (shown_put expression_shown B _ t t' rsL i (kv, expression_at te' x) (kv, ex) Sh Rw).
      * intros a y _ (te0 & es & k0 & X1 & X2 & H0). exists te0, es, k0. split; [exact X1|]. split; [exact X2 | exact (Same te0 es H0)].
      * reflexivity.
      * exists te', rs, x. split; [reflexivity|]. split; [reflexivity | exact Ht2].
    + apply (owned_put B _ t t' i (next (blocks h2)) (kv, expression_at te' x) te' (proj1 (proj2 Tb)) Owned); [| exact Rw | exact Cl | | |].
      * split; [exists w, s, u; reflexivity|]. exists rs, x. split; [reflexivity | exact Ht2].
      * constructor; [|exact Ue]. intros I0. pose proof (Up _ I0). lia.
      * intros c Ic. destruct (lookup c B) as [y|] eqn:Ly; [|reflexivity]. exfalso. pose proof (Old _ _ Ly).
        destruct Ic as [<-|Ic]; [lia|]. pose proof (Up c Ic). lia.
      * intros a te0 _ [Ka (es & k0 & X1 & H0)]. split; [exact Ka|]. exists es, k0. split; [exact X1 | exact (Same te0 es H0)].
Qed.

Theorem values_put_agrees : forall B m cq gq t J n1 i k K J1 n2 k1 K1 C A op q ks vs w s u te rs x rsL less g sL p kq vq s1, alike E E' ->
  ascends E T_values made_answer B cq gq s_table [] [] s_root None t J n1 i k K J1 n2 k1 K1 ->
  table_in B cq gq t -> below m B -> i <= List.length (cells t) -> values_kept B t rsL ->
  let h := HStore C (State (J1 ++ A) n2) (State B m) op q in
  let kv := enc_typed w s u in let ex := enc_expression rs x in
  spot_fetch h ks = Some kv -> spot_fetch h vs = Some (expression_at te x) -> holds_terms B te rs ->
  next sL = next C -> fetch (memory sL) kq = Some kv -> fetch (memory sL) vq = Some ex -> map_at T_values rsL g sL p -> own_object p ->
  settles (List.length (cells t)) (State (memory sL) (after ex (after kv (next sL)))) s1 ->
  exists rq s' r', arrives (r <- library_row T_values (RLoc kq) (obtain (RLoc vq)) ; library_rest T_values less p rsL i r) sL rq s' r' /\
    opens E kernel_table T_values (TRunning (row_of false T_values (HLoc ks) [HLoc vs] k1) K1 h) (fun ms y => exists ns h' r,
      ms = noting ns /\ y = lands k K h' r /\ memory (client h') = memory C /\ memory (autos h') = J ++ A /\
      wanted ns = flat_map (one_by_one E) rq /\
      put_ends values_kept T_values cq gq t rsL g i (kv, ex) p (memory sL) (next s1) h' r s' r').
Proof.
  intros B m cq gq t J n1 i k K J1 n2 k1 K1 C A op q ks vs w s u te rs x rsL less g sL p kq vq s1 Al G Tb Bl Le Kept h kv ex
    Fk Fv Ht Ck FkL FvL Mp Own St.
  destruct (values_put_timed B m cq gq t J n1 i k K J1 n2 k1 K1 C A op q ks vs w s u te rs x rsL less g sL p kq vq s1
    Al G Tb Bl Le Kept Fk Fv Ht Ck FkL FvL Mp Own St) as (rq & t' & r' & Call & Run).
  exists rq, t', r'. split; [exact Call|]. eapply opens_mono; [exact Run|].
  intros ms y (ns & h' & r & -> & -> & Cl & Au & Cost & _ & _ & _ & _ & Done).
  exists ns, h', r. exact (conj eq_refl (conj eq_refl (conj Cl (conj Au (conj Cost Done))))).
Qed.
End Rows.
