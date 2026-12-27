(* OrderedTable with client callbacks. Transport a complete open proof across
   special-member dispatch and connect the marked library entry to the
   source machine, retaining the exact comparison requests on both exits. *)
From Stdlib Require Import List ZArith Bool Arith Lia String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelOrderedTable NativeUnrTarget NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableRead NativeUnrTableSites NativeUnrMachine NativeUnrLibrary
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared
  NativeUnrTableTurns NativeUnrSpecialSource NativeUnrSpecialCode.
From CppL Require NativeUnrTableLibrary.
From CppL Require NativeCxxDirected NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.

From CppL Require NativeUnrRun NativeUnrMarks NativeUnrSource.
Module Marks := NativeUnrMarks.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Module Text := NativeUnrSource.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.


(* A TCall of a table member can be executed in the machine that runs
   special members too. Preserve the full tree of questions: client
   answers, client states and exceptions are all universally quantified. *)
Definition not_doomed (x : tconfig) : Prop :=
  match x with TRunning c _ _ => ~ doomed c | _ => True end.

Lemma defined_table_step : forall E x e y,
  tstep E kernel_table x = Some (e,y) -> defined e -> not_doomed y ->
  not_doomed x /\ tstep E kernel_special x = Some (e,y).
Proof.
  intros E [c K h|u K h|o] e y S Def End; [|exact (conj I S) | discriminate S].
  split.
  - intro D. destruct D as [op|f c D|v k D]; cbn [tstep tperform] in S; injection S as <- <-.
    + exact Def.
    + exact (End D).
    + exact (End (D _)).
  - destruct c as [| | | | | | | | | | | | | |b T i args k| | | | | |]; try exact S.
    cbn [tstep tperform] in S |- *. injection S as <- <-. destruct (is_special i) eqn:Sp.
    + contradiction (End (special_doomed _ _ _ _ Sp)).
    + rewrite (table_entered _ _ _ _ Sp). reflexivity.
Qed.

Lemma open_table_transport : forall E T x R, opens E kernel_table T x R ->
  (forall ms y, R ms y -> not_doomed y) ->
  not_doomed x /\ opens E kernel_special T x R.
Proof.
  intros E T x R Op. induction Op as
    [x R Done|x e y R S Def _ IH|c a b k K h R O _ IHn _ IHe|a b k K h c x y R O A B Sa Sb _ IH]; intro End.
  - split; [exact (End [] x Done) | apply OHere, Done].
  - destruct (IH (fun ms z Hit => End _ _ Hit)) as [Live Run].
    destruct (defined_table_step _ _ _ _ S Def Live) as [Here Step]. split; [exact Here|].
    exact (OStep _ _ _ _ _ _ _ Step Def Run).
  - split; [intro D; inversion D|]. apply OAsk; [exact O| |]; intros C r.
    + exact (proj2 (IHn C r (fun ms z Hit => End _ _ Hit))).
    + exact (proj2 (IHe C r (fun ms z Hit => End _ _ Hit))).
  - split.
    + unfold NativeUnrTableLibrary.order. rewrite O. intro D. inversion D.
    + eapply ONatural; [exact O | exact A | exact B | exact Sa | exact Sb|].
      exact (proj2 (IH (fun ms z Hit => End _ _ Hit))).
Qed.

Theorem compared_table_called : forall E T b T' i args (m : NativeUnrTableLibrary.tprog hrv)
    k K h Q (R : list mark -> tconfig -> Prop),
  is_special i = false -> kernel_table b T' i args = m TReturn -> otwp E kernel_table T m h Q ->
  (forall ms h' r, Q ms h' r -> opens E kernel_special T (lands k K h' r) (fun ms' => R (ms ++ ms'))) ->
  opens E kernel_special T (TRunning (TCall b T' i args k) K h) R.
Proof.
  intros E T b T' i args m k K h Q R Sp Is W Next.
  eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|]. rewrite (table_entered _ _ _ _ Sp), Is.
  specialize (W TReturn (TCaller k :: K)). destruct (open_table_transport _ _ _ _ W) as [_ Run].
  { intros ms y (h' & r & -> & _). destruct r; [intro D; inversion D | exact I]. }
  apply (opens_then _ _ _ _ _ _ Run). intros ms y (h' & r & -> & HQ). destruct r as [v|e]; cbn [lands].
  - eapply opens_quiet; [intros R0 H0; apply reach_return; exact H0|]. exact (Next ms h' (Normal v) HQ).
  - eapply opens_quiet; [intros R0 H0; apply reach_unwind_caller; exact H0|]. exact (Next ms h' (Thrown e) HQ).
Qed.

Theorem table_call_contract : forall E T b T' i args (m : NativeUnrTableLibrary.tprog hrv) h Q,
  is_special i = false -> kernel_table b T' i args = m TReturn -> otwp E kernel_table T m h Q ->
  otwp E kernel_special T (fun k => TCall b T' i args k) h Q.
Proof.
  intros E T b T' i args m h Q Sp Is W k K.
  eapply compared_table_called; [exact Sp | exact Is | exact W|]. intros ms h' r Done.
  apply OHere. exists h',r. rewrite app_nil_r. split; [reflexivity | exact Done].
Qed.

(* Enter the actual marked call on the source side. The two control steps
   change neither its requests nor its clock, including on unwinding. *)
Lemma invoke_table : forall E i u args s rs s' r, Marks.table_at kernel_marks i = Some u ->
  arrives E run_entry run_open (Text.table_program kernel_layout kernel_tables kernel_marks i u args) s rs s' r ->
  arrives E run_entry run_open (Invoke i args) s rs s' r.
Proof.
  intros E i u args s rs s' r Entry Body k K.
  refine (goes_step E run_entry run_open _ (Action Control) (Running (run_entry i args) (Caller k :: K) s) _ rs _ _).
  - intros; reflexivity.
  - rewrite (NativeUnrRun.kernel_tabled _ _ _ Entry), <- (app_nil_r rs).
    eapply goes_on; [exact (Body Return (Caller k :: K))|]. destruct r as [v|e]; cbn [ends].
    + refine (goes_step _ _ _ _ (Action Control) _ _ [] _ (goes_here _ _ _ _)). intros; reflexivity.
    + refine (goes_step _ _ _ _ (Action Unwind) _ _ [] _ (goes_here _ _ _ _)). intros; reflexivity.
Qed.

Lemma find_entry : forall a, Marks.table_entry kernel_marks (Marks.Calls "find") (Text.forms [a]) = Some 135%positive.
Proof.
  assert (Both : Marks.table_entry kernel_marks (Marks.Calls "find") [true] = Some 135%positive /\
                 Marks.table_entry kernel_marks (Marks.Calls "find") [false] = Some 135%positive)
    by (vm_compute; split; reflexivity).
  intros []; [exact (proj1 Both) | exact (proj2 Both) | exact (proj1 Both)].
Qed.

Lemma table_method_find : forall p a,
  Text.table_method kernel_layout kernel_tables kernel_marks true "find" (RLoc p) [a] = Invoke 135 [RLoc p; a].
Proof. intros p a. unfold Text.table_method, Text.table_call. rewrite find_entry. reflexivity. Qed.

Definition key_order (o : sym) := Text.map_compare (NativeCxxSemantics.functors kernel_tables) o.

Lemma invoke_ordered : forall E T o rows g s p i m args rs s' r,
  Marks.table_entry kernel_marks (Marks.Calls m) (Text.forms args) = Some i ->
  (m = "find" \/ m = "emplace" \/ m = "try_emplace") ->
  i_order T = Some o -> map_at T rows g s p ->
  arrives E run_entry run_open (Text.compared_method kernel_layout (key_order o) m p args) s rs s' r ->
  arrives E run_entry run_open (Invoke i (RLoc p :: args)) s rs s' r.
Proof.
  intros E T o rows g s p i m args rs s' r Entry Which Order Map Body.
  eapply invoke_table; [exact (Marks.table_entry_found _ _ _ _ Entry)|].
  unfold Text.table_program. rewrite Entry, Pos.eqb_refl.
  assert (Choose : Text.library_method kernel_layout (NativeCxxSemantics.functors kernel_tables) m (RLoc p) args =
                   Text.map_method kernel_layout (NativeCxxSemantics.functors kernel_tables) m (RLoc p) args)
    by (destruct Which as [->|[->| ->]]; reflexivity).
  rewrite Choose. unfold Text.map_method. cbn [located]. unfold Text.by_order.
  eapply arrives_next; [exact (as_map_arrives _ _ _ _ _ _ _ _ Map)|].
  cbn [fst]. rewrite Order. exact Body.
Qed.

Lemma invoke_find : forall E T o rows g s p a rs s' r,
  i_order T = Some o -> map_at T rows g s p ->
  arrives E run_entry run_open (compared_find kernel_layout (key_order o) p a) s rs s' r ->
  arrives E run_entry run_open (Invoke 135 [RLoc p; a]) s rs s' r.
Proof.
  intros E T o rows g s p a rs s' r Order Map Body.
  eapply invoke_ordered; [apply find_entry | now left | exact Order | exact Map | exact Body].
Qed.

Definition insert_method (m : string) (i : positive) : Prop :=
  (m = "emplace" /\ i = 137%positive) \/ (m = "try_emplace" /\ i = 136%positive).

Lemma insert_entry : forall m i a b, insert_method m i ->
  Marks.table_entry kernel_marks (Marks.Calls m) (Text.forms [a; b]) = Some i.
Proof.
  assert (Both : forall x y : bool,
    Marks.table_entry kernel_marks (Marks.Calls "emplace") [x; y] = Some 137%positive /\
    Marks.table_entry kernel_marks (Marks.Calls "try_emplace") [x; y] = Some 136%positive)
    by (intros [] []; vm_compute; split; reflexivity).
  intros m i a b [[-> ->]|[-> ->]].
  - apply (proj1 (Both _ _)).
  - apply (proj2 (Both _ _)).
Qed.

Lemma table_method_insert : forall m i p a b, insert_method m i ->
  Text.table_method kernel_layout kernel_tables kernel_marks true m (RLoc p) [a; b] = Invoke i [RLoc p; a; b].
Proof. intros m i p a b Choice. unfold Text.table_method, Text.table_call. rewrite (insert_entry _ _ _ _ Choice). reflexivity. Qed.

Lemma invoke_insert : forall E T o rows g s p m i a b rs s' r, insert_method m i ->
  i_order T = Some o -> map_at T rows g s p ->
  arrives E run_entry run_open (compared_emplace kernel_layout (key_order o) p a (obtain b)) s rs s' r ->
  arrives E run_entry run_open (Invoke i [RLoc p; a; b]) s rs s' r.
Proof.
  intros E T o rows g s p m i a b rs s' r Choice Order Map Body.
  eapply invoke_ordered; [exact (insert_entry m i a b Choice)| |exact Order|exact Map|exact Body].
  destruct Choice as [[-> _]|[-> _]]; now auto.
Qed.
(* Both entry points of find, including a comparison that allocates or
   raises. The source invokes the member chosen by the kernel marks, and
   the table machine enters that same number with the key still addressed. *)
Theorem find_called : forall E T o C A n B m op q0 cq gq t ks (X : option value -> Prop), i_order T = Some o ->
  table_in B cq gq t -> outer n ks -> (forall C', X (spot_fetch (HStore C' (State A n) (State B m) op q0) ks)) ->
  otwp E kernel_special T (TCall false T 135 [HLoc (Slot (at_cell cq)); HLoc ks])
    (HStore C (State A n) (State B m) op q0)
    (fun ms h' r => blocks h' = State B m /\ memory (autos h') = A /\ n <= next (autos h') /\ exists qs last,
       script ks (cells t) ms qs last /\
       forall p a kv rsL g s key q M c rs M' d s2, map_at T rsL g s p -> List.length rsL = List.length (cells t) ->
         key_given T kv a s key q (State M c) -> closes a s (State M' d) s2 -> map_at T rsL g (State M' d) p ->
         comparisons E run_entry run_open (List.length (cells t)) (ask_row (key_order o) p (RLoc q)) M qs last c rs M' d ->
         forall base, exists turns r', outside c d base turns /\ ends_alike t (stamped g p) r r' /\
           forall u, inside c d turns u -> alike E (turning E u) /\
             arrives (turning E u) run_entry run_open (Invoke 135 [RLoc p; a]) s rs s2 r').
Proof.
  intros E T o C A n B m op q0 cq gq t ks X Order Map Out Accept.
  eapply table_call_contract; [reflexivity | apply enters_135|].
  assert (Different : i_order T <> None) by (rewrite Order; discriminate).
  eapply otwp_mono; [exact (compared_find_turns E run_entry run_open T C A n B m op q0 cq gq t ks X Different Map Out Accept)|].
  intros ms h' r (Blocks & Autos & Later & qs & last & Script & Go).
  split; [exact Blocks|]. split; [exact Autos|]. split; [exact Later|]. exists qs,last. split; [exact Script|].
  intros p a kv rsL g s key q M c rs M' d s2 At Len Given Close At' Run base.
  destruct (Go (key_order o) p a kv rsL g s key q M c rs M' d s2 At Len Given Close At' Run base)
    as (turns & r' & Eq & Ends & Replay).
  exists turns,r'. split; [exact Eq|]. split; [exact Ends|]. intros u Same.
  destruct (Replay u Same) as [Al Body]. split; [exact Al|]. eapply invoke_find; eassumption.
Qed.
