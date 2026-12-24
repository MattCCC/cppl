(* The special members as sequences of operations, and the contracts of the
   table's other members on this machine.

   As in NativeUnrTableCode, what the text alone decides is computed once: each
   `code_*` is the program that NativeUnrSpecialSource.run_function makes of
   the function of that number, with the operations of the library
   (NativeUnrSpecialLibrary) left closed, and `code_*_eq` says that it is what
   a call runs. No program here is written by hand.

   `table_called` carries a contract of a member of the table, proved for the
   machine that enters `kernel_table`, over to the one that enters
   `kernel_special`. The two differ only at a call of a special member, which
   `kernel_table` has no program for: such a call ends in a Fault there, so no
   run that a contract speaks of makes one (`table_run`). *)
From Stdlib Require Import ZArith List String Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary NativeUnrTableSource NativeUnrTableLogic.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource.
Import ListNotations.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* The programs. *)
Ltac read_text x := let y := eval lazy -[obtain clone take give compare make_unique assign_to coerce declared member_spot
  root_spot same_spot same_class kernel_written kernel_layout kernel_table_assignment conversion_depth i_key i_value of_any
  scoped member_at] in x in exact y.
Local Ltac same := intros; lazy -[obtain clone take give compare make_unique assign_to coerce declared member_spot
  root_spot same_spot same_class kernel_written kernel_layout kernel_table_assignment conversion_depth i_key i_value of_any
  scoped member_at]; reflexivity.

(* Box: from a T, from a const Box&, the two assignments' written one, *, ->, get_if, get, ==. *)
Definition code_10 := ltac:(read_text (fun batch T v => special_body batch T 10 [HVal v])).
Definition code_11 := ltac:(read_text (fun batch T v => special_body batch T 11 [HVal v])).
Definition code_12 := ltac:(read_text (fun batch T l m => special_body batch T 12 [HLoc l; HLoc m])).
Definition code_15 := ltac:(read_text (fun batch T l => special_body batch T 15 [HLoc l])).
Definition code_16 := ltac:(read_text (fun batch T l => special_body batch T 16 [HLoc l])).
Definition code_17 := ltac:(read_text (fun batch T l => special_body batch T 17 [HLoc l])).
Definition code_18 := ltac:(read_text (fun batch T l => special_body batch T 18 [HLoc l])).
Definition code_19 := ltac:(read_text (fun batch T v w => special_body batch T 19 [HVal v; HVal w])).
(* Acceptance: the copy assignment, the move constructor, the move assignment, invalidate. *)
Definition code_32 := ltac:(read_text (fun batch T l m => special_body batch T 32 [HLoc l; HLoc m])).
Definition code_33 := ltac:(read_text (fun batch T m => special_body batch T 33 [HMove m])).
Definition code_34 := ltac:(read_text (fun batch T l m => special_body batch T 34 [HLoc l; HMove m])).
Definition code_40 := ltac:(read_text (fun batch T l => special_body batch T 40 [HLoc l])).
(* Context: the defaulted copy constructor, the copy assignment, the move constructor, the move assignment. *)
Definition code_43 := ltac:(read_text (fun batch T m => special_body batch T 43 [HLoc m])).
Definition code_44 := ltac:(read_text (fun batch T l m => special_body batch T 44 [HLoc l; HLoc m])).
Definition code_45 := ltac:(read_text (fun batch T m => special_body batch T 45 [HMove m])).
Definition code_46 := ltac:(read_text (fun batch T l m => special_body batch T 46 [HLoc l; HMove m])).
(* The move assignment of OrderedTable. *)
Definition code_131 := ltac:(read_text (fun batch T l m => special_body batch T 131 [HLoc l; HMove m])).

Section Equal.
Variable batch : bool.
Variable T : instance.
Local Abbreviation run := (special_body batch T).
Lemma code_10_eq : forall v, run 10 [HVal v] = code_10 batch T v. Proof. same. Qed.
Lemma code_11_eq : forall v, run 11 [HVal v] = code_11 batch T v. Proof. same. Qed.
Lemma code_12_eq : forall l m, run 12 [HLoc l; HLoc m] = code_12 batch T l m. Proof. same. Qed.
Lemma code_15_eq : forall l, run 15 [HLoc l] = code_15 batch T l. Proof. same. Qed.
Lemma code_16_eq : forall l, run 16 [HLoc l] = code_16 batch T l. Proof. same. Qed.
Lemma code_17_eq : forall l, run 17 [HLoc l] = code_17 batch T l. Proof. same. Qed.
Lemma code_18_eq : forall l, run 18 [HLoc l] = code_18 batch T l. Proof. same. Qed.
Lemma code_19_eq : forall v w, run 19 [HVal v; HVal w] = code_19 batch T v w. Proof. same. Qed.
Lemma code_32_eq : forall l m, run 32 [HLoc l; HLoc m] = code_32 batch T l m. Proof. same. Qed.
Lemma code_33_eq : forall m, run 33 [HMove m] = code_33 batch T m. Proof. same. Qed.
Lemma code_34_eq : forall l m, run 34 [HLoc l; HMove m] = code_34 batch T l m. Proof. same. Qed.
Lemma code_40_eq : forall l, run 40 [HLoc l] = code_40 batch T l. Proof. same. Qed.
Lemma code_43_eq : forall m, run 43 [HLoc m] = code_43 batch T m. Proof. same. Qed.
Lemma code_44_eq : forall l m, run 44 [HLoc l; HLoc m] = code_44 batch T l m. Proof. same. Qed.
Lemma code_45_eq : forall m, run 45 [HMove m] = code_45 batch T m. Proof. same. Qed.
Lemma code_46_eq : forall l m, run 46 [HLoc l; HMove m] = code_46 batch T l m. Proof. same. Qed.
Lemma code_131_eq : forall l m, run 131 [HLoc l; HMove m] = code_131 batch T l m. Proof. same. Qed.
End Equal.

(* What the classes write, by number; the abstract run and the statements name them by these. *)
Lemma kernel_written_box : (kernel_written 7 = Written (Some 11) None (Some 12) None (Some 19))%positive.
Proof. reflexivity. Qed.
Lemma kernel_written_acceptance : (kernel_written 12 = Written None (Some 33) (Some 32) (Some 34) None)%positive.
Proof. reflexivity. Qed.
Lemma kernel_written_context : (kernel_written 15 = Written None (Some 45) (Some 44) (Some 46) None)%positive.
Proof. reflexivity. Qed.
Lemma kernel_written_other : forall c, c <> 7%positive -> c <> 12%positive -> c <> 15%positive -> kernel_written c = writes_nothing.
Proof.
  intros c A B C. unfold kernel_written, kernel_written_table. cbn [table_lookup].
  rewrite (proj2 (Pos.eqb_neq _ _) A), (proj2 (Pos.eqb_neq _ _) B), (proj2 (Pos.eqb_neq _ _) C). reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* What a call enters. *)
Definition special_numbers : list positive := Eval vm_compute in
  map fst (filter (fun f => special_function (snd f)) kernel_functions).
Lemma special_numbers_are : special_numbers = map fst (filter (fun f => special_function (snd f)) kernel_functions).
Proof. vm_compute. reflexivity. Qed.
Lemma table_lookup_in : forall A (i : positive) (L : list (positive * A)) a, table_lookup i L = Some a -> In (i, a) L.
Proof.
  intros A i L a. induction L as [|[j b] L IH]; [discriminate|]. cbn [table_lookup].
  destruct (Pos.eqb_spec i j) as [->|_]; [intros E; injection E as ->; left; reflexivity | intros H; right; exact (IH H)].
Qed.
Lemma special_numbered : forall i, is_special i = true -> In i special_numbers.
Proof.
  intros i H. unfold is_special in H. destruct (table_lookup i kernel_functions) as [f|] eqn:L; [|discriminate].
  rewrite special_numbers_are. apply in_map_iff. exists (i, f). split; [reflexivity|]. apply filter_In.
  split; [exact (table_lookup_in _ _ _ _ L) | exact H].
Qed.
Lemma special_entered : forall b T i args, is_special i = true -> kernel_special b T i args = special_body b T i args TReturn.
Proof. intros b T i args H. unfold kernel_special. rewrite H. reflexivity. Qed.
Lemma table_entered : forall b T i args, is_special i = false -> kernel_special b T i args = kernel_table b T i args.
Proof. intros b T i args H. unfold kernel_special. rewrite H. reflexivity. Qed.

(* A command that comes to a Fault without a call, a return or an exception. *)
Inductive doomed : tcommand -> Prop :=
| DStuck op : doomed (TStuck op)
| DEnter f c : doomed c -> doomed (TEnter f c)
| DBegin v k : (forall p, doomed (k p)) -> doomed (TBegin v k).
(* Where a function that was called has ended. *)
Definition ended_call (y : tconfig) : Prop := match y with TRunning (TReturn _) _ _ | TUnwound _ _ _ => True | _ => False end.
Lemma doomed_run : forall E enter c, doomed c -> forall K h es ns y, truns E enter (TRunning c K h) es ns y ->
  Forall defined es -> ~ ended_call y.
Proof.
  intros E enter c D. induction D as [op|f c D IH|v k D IH]; intros K h es ns y R Def; inversion R as [x|x e z fs ms w S R']; subst;
    try (intros []; fail); cbn [tstep tperform] in S.
  - injection S as <- <-. inversion Def as [|a b Da _]; subst. contradiction Da.
  - injection S as <- <-. inversion Def as [|a b _ Db]; subst. exact (IH _ _ _ _ _ R' Db).
  - injection S as <- <-. inversion Def as [|a b _ Db]; subst. exact (IH _ _ _ _ _ _ R' Db).
Qed.
Lemma special_doomed : forall b T i args, is_special i = true -> doomed (kernel_table b T i args).
Proof.
  intros b T i args H. apply special_numbered in H.
  assert (F : Forall (fun i => member_function kernel_functions i = None \/ i = 131%positive) special_numbers).
  { unfold special_numbers. repeat (constructor; [first [left; vm_compute; reflexivity | right; reflexivity]|]). constructor. }
  destruct (proj1 (Forall_forall _ _) F i H) as [N|E].
  - unfold kernel_table, entered, member_body. rewrite N. constructor.
  - rewrite E. destruct args as [|[v|l|l] [|[w|m|m] [|r rs]]]; lazy; repeat (constructor; intros).
Qed.
Theorem table_run : forall E x es ns y, truns E kernel_table x es ns y -> Forall defined es -> ended_call y ->
  truns E kernel_special x es ns y.
Proof.
  intros E x es ns y R. induction R as [x|x e y es ns z S R IH]; intros Def En; [constructor|].
  inversion Def as [|a b De Des]; subst. eapply TNext; [|exact (IH Des En)].
  destruct x as [c K h|a K h|o]; [|exact S | exact S].
  destruct c as [| | | | | | | | | | | | | |b T i args k| | | | | |]; try exact S.
  cbn [tstep tperform] in S |- *. injection S as <- <-. destruct (is_special i) eqn:Sp.
  - destruct (doomed_run E kernel_table _ (special_doomed b T i args Sp) _ _ _ _ _ R Des En).
  - rewrite (table_entered _ _ _ _ Sp). reflexivity.
Qed.
(* A member of the table whose contract is known, called on this machine. *)
Theorem table_called : forall E b T i args (m : tprog hrv) h Q k K (R : list note -> tconfig -> Prop),
  is_special i = false -> kernel_table b T i args = m TReturn -> twp E kernel_table m h Q ->
  (forall ns h' r, Q ns h' r -> reach E kernel_special (lands k K h' r) (fun ms => R (ns ++ ms))) ->
  reach E kernel_special (TRunning (TCall b T i args k) K h) R.
Proof.
  intros E b T i args m h Q k K R Sp Is W Next. apply reach_call. rewrite (table_entered _ _ _ _ Sp), Is.
  destruct (W TReturn (TCaller k :: K)) as (es & ns & y & Run & Def & h' & r & -> & HQ).
  apply (reach_then _ _ _ (fun ms y => ms = ns /\ y = lands TReturn (TCaller k :: K) h' r)).
  - exists es, ns, (lands TReturn (TCaller k :: K) h' r). split; [|split; [exact Def | split; reflexivity]].
    apply (table_run E _ _ _ _ Run Def). destruct r; exact I.
  - intros ms y [-> ->]. destruct r as [a|e]; cbn [lands].
    + apply reach_return. exact (Next ns h' (Normal a) HQ).
    + apply reach_unwind_caller. exact (Next ns h' (Thrown e) HQ).
Qed.
(* A special member whose contract is known. *)
Theorem special_called : forall E b T i args h Q k K (R : list note -> tconfig -> Prop),
  is_special i = true -> twp E kernel_special (special_body b T i args) h Q ->
  (forall ns h' r, Q ns h' r -> reach E kernel_special (lands k K h' r) (fun ms => R (ns ++ ms))) ->
  reach E kernel_special (TRunning (TCall b T i args k) K h) R.
Proof.
  intros E b T i args h Q k K R Sp W Next. exact (reach_called E kernel_special b T i args _ k K h Q R (special_entered _ _ _ _ Sp) W Next).
Qed.
