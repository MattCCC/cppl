(* Where the text of the kernel enters a member of its ordered table.

   NativeUnrSource decides by names alone where the text uses a table
   (NativeUnrMarks.table_marks): it has no types. The theorems here compare
   what it finds with the typed text of the kernel (NativeUnrTableUses), every
   expression of it, and in both directions:

   - `tables_marked`: an expression is found to be a table exactly where its
     type is detail::OrderedTable. A loop over a table is among them;
   - `iterators_marked`: x of x->f is found to be an iterator of a table exactly
     where its type is that; and no member function is called through one;
   - `returns_marked`: a name that is given back is found to leave by the move
     of a table exactly where its type has a table in it;
   - `calls_enter`, `subscripts_enter`: every call of a member of a table and
     every subscript of one enters one member of detail::OrderedTable, that
     with the name in the text, whatever is an rvalue among its arguments. So
     no use of a table is left without its mark;
   - `loops_enter`, `iterators_enter`, `returns_enter`: the members that a
     loop, a -> and such a return enter;
   - `table_sites_are`: the 43 places, written out: 30 calls, 6 loops, 4 times
     -> and 3 returns, each with its function and the table it is about. *)
From Stdlib Require Import String List ZArith Bool Arith PeanoNat.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxSemantics NativeCxxElaboration
  NativeCxxTyping NativeKernelProgram NativeUnrTableMachine NativeUnrTableStored NativeUnrTableUses.
From CppL Require NativeUnrMarks NativeUnrRun.
Module Marks := NativeUnrMarks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Definition scope_at (i : positive) : scope :=
  match table_lookup i kernel_functions with Some f => scope_of f | None => Scope [] "" "" [] end.
Definition of_type (test : cty -> bool) (a : argument) : bool := match a with Typed t _ _ => test t | Braced _ => false end.
Lemma item_tested : forall test : positive * item -> bool, forallb test function_items = true -> forall i x, In (i, x) function_items -> test (i, x) = true.
Proof. intros test H i x In0. exact (proj1 (forallb_forall _ _) H _ In0). Qed.

(* ------------------------------------------------------------------------ *)
(* What is found by names is what the types say.                             *)

Lemma tables_tested : forallb (fun y => match snd y with
  | Value _ e _ g => Bool.eqb (Marks.table_here kernel_marks (scope_at (fst y)) e) (of_type a_table g) | _ => true end) function_items = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem tables_marked : forall i r e ts g, In (i, Value r e ts g) function_items ->
  Marks.table_here kernel_marks (scope_at i) e = of_type a_table g.
Proof. intros i r e ts g H. exact (Bool.eqb_prop _ _ (item_tested _ tables_tested _ _ H)). Qed.

Lemma iterators_marks_tested : forallb (fun y => match snd y with
  | Value _ (EArrow a _) ts _ =>
      Bool.eqb (Marks.iterator_here kernel_marks (scope_at (fst y)) a) (match ts with t :: _ => of_type row_iterator t | [] => false end)
  | Value _ (ECall (EArrow _ _) _) ts _ => negb (match ts with t :: _ => of_type row_iterator t | [] => false end)
  | _ => true end) function_items = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem iterators_marked : forall i r a f t ts g, In (i, Value r (EArrow a f) (t :: ts) g) function_items ->
  Marks.iterator_here kernel_marks (scope_at i) a = of_type row_iterator t.
Proof. intros i r a f t ts g H. exact (Bool.eqb_prop _ _ (item_tested _ iterators_marks_tested _ _ H)). Qed.
Theorem iterators_called : forall i r a m es t ts g, In (i, Value r (ECall (EArrow a m) es) (t :: ts) g) function_items ->
  of_type row_iterator t = false.
Proof. intros i r a m es t ts g H. apply negb_true_iff. exact (item_tested _ iterators_marks_tested _ _ H). Qed.

Lemma returns_tested : forallb (fun y => match snd y with
  | Value (Returned _) (EId x _) _ g => Bool.eqb (Marks.given_here kernel_marks (scope_at (fst y)) x) (of_type holds_table g)
  | _ => true end) function_items = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem returns_marked : forall i t x targs ts g, In (i, Value (Returned t) (EId x targs) ts g) function_items ->
  Marks.given_here kernel_marks (scope_at i) x = of_type holds_table g.
Proof. intros i t x targs ts g H. exact (Bool.eqb_prop _ _ (item_tested _ returns_tested _ _ H)). Qed.

(* ------------------------------------------------------------------------ *)
(* The member that is entered.                                               *)

(* The number of the member with this name of a class. *)
Definition member_at (c m : string) (i : positive) : bool :=
  match table_lookup i kernel_functions with
  | Some f => String.eqb (fn_class f) c && String.eqb (fn_name f) (c ++ "::" ++ m) && negb (fn_static f) | None => false end.
Lemma member_at_true : forall c m i, member_at c m i = true ->
  exists f, table_lookup i kernel_functions = Some f /\ fn_class f = c /\ fn_name f = (c ++ "::" ++ m)%string.
Proof.
  intros c m i H. unfold member_at in H. destruct (table_lookup i kernel_functions) as [f|]; [|discriminate H].
  apply andb_prop in H as [H _]. apply andb_prop in H as [C F]. exists f.
  split; [reflexivity | split; [exact (proj1 (String.eqb_eq _ _) C) | exact (proj1 (String.eqb_eq _ _) F)]].
Qed.
(* Every choice of which arguments are rvalues. *)
Fixpoint all_forms (n : nat) : list (list bool) :=
  match n with O => [[]] | S n => flat_map (fun l => [true :: l; false :: l]) (all_forms n) end.
Lemma all_forms_in : forall l, In l (all_forms (List.length l)).
Proof.
  induction l as [|b l IH]; [left; reflexivity|]. cbn [List.length all_forms]. apply in_flat_map. exists l. split; [exact IH|].
  destruct b; [left; reflexivity | right; left; reflexivity].
Qed.
(* All of them enter one member, the one with this name. *)
Definition enters (u : Marks.table_use) (c m : string) (n : nat) : bool :=
  match Marks.table_entry kernel_marks u (repeat false n) with
  | Some i => member_at c m i
      && forallb (fun l => match Marks.table_entry kernel_marks u l with Some j => Pos.eqb i j | None => false end) (all_forms n)
  | None => false
  end.
Definition entered_by (u : Marks.table_use) (c m : string) (n : nat) : Prop :=
  exists i f, table_lookup i kernel_functions = Some f /\ fn_class f = c /\ fn_name f = (c ++ "::" ++ m)%string /\
    forall forms, List.length forms = n -> Marks.table_entry kernel_marks u forms = Some i.
Lemma enters_true : forall u c m n, enters u c m n = true -> entered_by u c m n.
Proof.
  intros u c m n H. unfold enters in H. destruct (Marks.table_entry kernel_marks u (repeat false n)) as [i|]; [|discriminate H].
  apply andb_prop in H as [A F]. destruct (member_at_true c m i A) as (f & T & C & Nm). exists i, f.
  split; [exact T | split; [exact C | split; [exact Nm|]]]. intros forms <-.
  pose proof (proj1 (forallb_forall _ _) F _ (all_forms_in forms)) as E. cbv beta in E.
  destruct (Marks.table_entry kernel_marks u forms) as [j|]; [|discriminate E]. apply Pos.eqb_eq in E. now subst.
Qed.

Lemma calls_tested : forallb (fun y => match snd y with
  | Value _ (ECall (EMember _ m) _) (t :: args) _ =>
      if of_type a_table t then enters (Marks.Calls m) Marks.table_class m (List.length args) else true
  | Value _ (EIndex _ _) (t :: args) _ =>
      if of_type a_table t then enters Marks.Subscripts Marks.table_class "operator[]" (List.length args) else true
  | _ => true end) function_items = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem calls_enter : forall i r a m es t args g, In (i, Value r (ECall (EMember a m) es) (t :: args) g) function_items ->
  of_type a_table t = true -> entered_by (Marks.Calls m) Marks.table_class m (List.length args).
Proof.
  intros i r a m es t args g H T. apply enters_true. pose proof (item_tested _ calls_tested _ _ H) as E.
  cbn [snd] in E. rewrite T in E. exact E.
Qed.
Theorem subscripts_enter : forall i r a k t args g, In (i, Value r (EIndex a k) (t :: args) g) function_items ->
  of_type a_table t = true -> entered_by Marks.Subscripts Marks.table_class "operator[]" (List.length args).
Proof.
  intros i r a k t args g H T. apply enters_true. pose proof (item_tested _ calls_tested _ _ H) as E.
  cbn [snd] in E. rewrite T in E. exact E.
Qed.
Theorem loops_enter :
  entered_by (Marks.Calls "begin") Marks.table_class "begin" 0 /\ entered_by (Marks.Calls "end") Marks.table_class "end" 0 /\
  entered_by Marks.Reads Marks.iterator_class "operator*" 0 /\ entered_by Marks.Advances Marks.iterator_class "operator++" 0.
Proof. repeat split; apply enters_true; vm_cast_no_check (eq_refl true). Qed.
Theorem iterators_enter : entered_by Marks.Follows Marks.iterator_class "operator->" 0.
Proof. apply enters_true. vm_cast_no_check (eq_refl true). Qed.
(* The move constructor, which takes a table that is given up. *)
Theorem returns_enter : exists i f p x, Marks.table_entry kernel_marks Marks.Gives [true] = Some i /\ table_lookup i kernel_functions = Some f /\
  fn_class f = Marks.table_class /\ fn_name f = (Marks.table_class ++ "::defaulted constructor")%string /\
  fn_params f = [Param (TyRRef (TyName "OrderedTable" p)) x].
Proof.
  destruct (Marks.table_entry kernel_marks Marks.Gives [true]) as [i|] eqn:E; [|vm_compute in E; discriminate E].
  destruct (table_lookup i kernel_functions) as [f|] eqn:F; vm_compute in E; injection E as <-; vm_compute in F; [|discriminate F].
  injection F as <-. do 4 eexists. repeat split; reflexivity.
Qed.

(* A function of the kernel below the heap level calls no member of the table
   by a number of its own text, and no operator or destructor that the machine
   calls where the text names none is one: a member is entered by its mark and
   in no other way (the premise of NativeUnrMarksSurvey.number_text). *)
Definition called_number (e : expr) : option positive :=
  match e with ECall (EFunction j) _ | ECall (EMethod _ _ _ j) _ => Some j | _ => None end.
Definition untabled (j : positive) : bool := match Marks.table_at kernel_marks j with None => true | Some _ => false end.
Lemma untabled_true : forall j, untabled j = true -> Marks.table_at kernel_marks j = None.
Proof. intros j H. unfold untabled in H. destruct (Marks.table_at kernel_marks j); [discriminate H | reflexivity]. Qed.
Lemma numbers_tested : forallb (fun x => at_heap_level (snd x) || forallb (fun e => match called_number e with Some j => untabled j | None => true end)
  (function_expressions (snd x))) kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem numbers_untabled : forall i f e j, kernel_function i = Some f -> In e (function_expressions f) -> called_number e = Some j ->
  Marks.table_at kernel_marks j = None.
Proof.
  intros i f e j F I0 C. unfold kernel_function in F. destruct (table_lookup i kernel_functions) as [g|] eqn:T; [|discriminate F].
  destruct (at_heap_level g) eqn:A; [discriminate F|]. injection F as ->.
  pose proof (proj1 (forallb_forall _ _) numbers_tested _ (Marks.lookup_in _ _ _ _ T)) as K. cbn [snd] in K. rewrite A in K. cbn [orb] in K.
  pose proof (proj1 (forallb_forall _ _) K _ I0) as L. cbv beta in L. rewrite C in L. exact (untabled_true _ L).
Qed.
Lemma operators_tested : forallb (fun x => untabled (snd x))
  (functors kernel_tables ++ stars kernel_tables ++ arrows kernel_tables ++ casts kernel_tables ++ destructors kernel_tables) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem operators_untabled : forall c j,
  In (c, j) (functors kernel_tables ++ stars kernel_tables ++ arrows kernel_tables ++ casts kernel_tables ++ destructors kernel_tables) ->
  Marks.table_at kernel_marks j = None.
Proof. intros c j H. exact (untabled_true _ (proj1 (forallb_forall _ _) operators_tested _ H)). Qed.

(* ------------------------------------------------------------------------ *)
(* The places.                                                               *)

Inductive table_site : Type :=
| Entered (on : instance) (m : string)    (* a call of the member m, "[]" a subscript *)
| Looped (on : instance)
| Followed (x f : string)                 (* x->f *)
| Given (x : string).                     (* return x; *)
Definition site_in (y : positive * item) : list table_site :=
  match snd y with
  | Value _ (ECall (EMember _ m) _) (Typed t _ _ :: _) _ => if a_table t then [Entered (instance_of t) m] else []
  | Value _ (EIndex _ _) (Typed t _ _ :: _) _ => if a_table t then [Entered (instance_of t) "[]"] else []
  | Value Ranged _ _ (Typed t _ _) => if a_table t then [Looped (instance_of t)] else []
  | Value _ (EArrow (EId x _) f) (Typed t _ _ :: _) _ => if row_iterator t then [Followed x f] else []
  | Value (Returned _) (EId x _) _ (Typed t _ _) => if holds_table t then [Given x] else []
  | _ => []
  end.
(* The sites of each function that has one, in the order of the text. *)
Definition sites_of_functions : list (string * list table_site) :=
  flat_map (fun x => match flat_map site_in (filter (fun y => Pos.eqb (fst y) (fst x)) function_items) with
    | [] => [] | sites => [(fn_name (snd x), sites)] end) kernel_functions.
Theorem table_sites_are : sites_of_functions =
  [("Checker::contradiction", [Entered T_terms "[]"; Looped T_terms]);
   ("Builder::value", [Entered T_values "find"; Entered T_values "end"; Followed "cached" "second";
      Entered T_terms "emplace"; Entered T_terms "emplace"; Entered T_terms "emplace"; Entered T_terms "emplace";
      Entered T_values "emplace"; Given "expression"]);
   ("Builder::wrap_range", [Looped T_terms]);
   ("Builder::variable", [Entered T_variables "find"; Entered T_variables "end"; Followed "found" "second";
      Entered T_variables "emplace"; Entered T_terms "emplace"]);
   ("Builder::unbounded", [Entered T_terms "empty"; Entered T_terms "empty"; Entered T_terms "empty"]);
   ("Builder::static_range", [Looped T_terms; Entered T_ranges "find"; Entered T_ranges "end"; Entered T_ranges "end";
      Followed "narrowed" "second"; Followed "narrowed" "second"]);
   ("Builder::define_conversion", [Entered T_terms "emplace"; Entered T_ranges "try_emplace"; Entered T_terms "try_emplace";
      Entered T_ranges "emplace"; Entered T_terms "emplace"]);
   ("Builder::define_division", [Entered T_divisions "try_emplace"; Entered T_terms "emplace"; Entered T_terms "emplace";
      Entered T_terms "emplace"]);
   ("Builder::scaled", [Looped T_terms; Entered T_terms "emplace"; Given "result"]);
   ("Builder::subtract", [Looped T_terms; Entered T_terms "[]"; Entered T_terms "erase"; Given "result"]);
   ("Builder::finish", [Looped T_terms])].
Proof. vm_cast_no_check (eq_refl sites_of_functions). Qed.
Definition counted (test : table_site -> bool) : nat := List.length (filter test (flat_map snd sites_of_functions)).
Theorem table_sites_counted :
  counted (fun s => match s with Entered _ _ => true | _ => false end) = 30 /\
  counted (fun s => match s with Looped _ => true | _ => false end) = 6 /\
  counted (fun s => match s with Followed _ _ => true | _ => false end) = 4 /\
  counted (fun s => match s with Given _ => true | _ => false end) = 3.
Proof. unfold counted. rewrite table_sites_are. repeat split. Qed.
