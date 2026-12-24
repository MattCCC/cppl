(* What the kernel does with its tables, computed over its text.

   The theorems on OrderedTable are about members called in certain ways on
   tables of certain types. That the kernel calls them in no other way is a
   fact about the elaborated text of kernel/src, and each such fact is a
   theorem here: NativeCxxTyping lists every expression with its type and its
   place, and the list is evaluated. A change of the kernel that adds another
   use stops the build at the theorem that says there is none.

   - `text_complete`: the list has every expression outside the containers, of
     each function and of the initializers of members and variables.
   - `tables_typed`, `maps_apart`: the declared tables are instances of the
     five types of NativeUnrTableStored. The kernel has one std::map besides
     (the terms of arithmetic.cpp), and what tells a map of the library from a
     table in a value, the order, the key type and the mapped type, tells it
     from each of them.
   - `tables_used`: a table is the object of one of the eight members ([] is
     one) or the range of a for, and nothing else: it is never copied, moved,
     swapped, assigned, passed on or returned by itself.
   - `calls_agree`: each of these uses, with the table, the member and the
     forms of its arguments, is one that a theorem of NativeUnrTableAgreement
     or NativeUnrTableCompared is about; `contract` gives that theorem.
     `erase_unread` and `changed_objects` are what two of them ask of the
     text.
   - `holders_closed`, `holders_taken`, `elements_plain`: of the classes of
     the kernel, Expression and Builder have a table in them, and a Builder is
     a local object (`builder_local`). Of all objects with one in them, and a
     std::expected of an Expression is one, only an Expression is ever taken
     as a whole, to be copied, moved from or bound to a reference. So `terms`
     is the one table that is copied, by the copy that
     NativeUnrTableStored.expression_copied is about, and none is assigned.
   - `owners_plain`: no std::unique_ptr and no Box owns a pointer. The machine
     of the tables reads an owned pointer as the nodes of a table
     (NativeUnrTableMachine.tstep at TDelete).
   - `classes_hidden`, `iterators_used`: the text names neither Node nor
     const_iterator, and an iterator of a table initializes a name, is
     compared or is followed to a member of its row.
   - `order_closed`, `order_called`, `order_writes`, `order_plain`: the
     functions that run for a call of TypedTermOrder::operator() take their
     arguments as numbers or by reference to const, write only to objects they
     declare themselves, and have no table among their values. So a comparison
     leaves the objects of its caller, a key and a mapped value among them, as
     they are, and reaches no member of a table.

   Place under the M7 theorem: with these a host discharges the premises that
   the theorems on OrderedTable have about the text, at every use in the
   kernel. *)
From Stdlib Require Import String List ZArith Bool Arith PeanoNat.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxElaboration NativeCxxTyping NativeKernelProgram NativeKernelObjects
  NativeKernelLinearState NativeKernelObjectMatch NativeUnrTableMachine NativeUnrTableStored NativeUnrMachine
  NativeUnrTableAgreement NativeUnrTableCompared.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* The text. *)

Definition listed {A} (m : checked (list A)) : list A := match m with Fine l => l | Refused _ => [] end.
Definition is_fine {A} (m : checked A) : bool := match m with Fine _ => true | Refused _ => false end.
(* Everything in the functions, each item with the number of its function. *)
Definition function_items : list (positive * item) :=
  flat_map (fun d => map (pair (fst d)) (snd d)) (listed (typed_functions kernel_program kernel_names)).
(* Everything in the initializers of members and variables. *)
Definition declared_items : list item := listed (typed_declarations kernel_program kernel_names).
Definition text_items : list item := map snd function_items ++ declared_items.
Definition expression_of (x : item) : list expr := match x with Value _ e _ _ => [e] | _ => [] end.

Theorem text_complete :
  flat_map (fun x => map (pair (fst x)) (expression_of (snd x))) function_items =
    flat_map (fun d => map (pair (fst d)) (function_expressions (snd d))) (client_functions kernel_functions) /\
  flat_map expression_of declared_items = declared_expressions kernel_program /\
  is_fine (typed_declarations kernel_program kernel_names) = true.
Proof.
  split; [|split; [|vm_cast_no_check (eq_refl true)]].
  - vm_cast_no_check (eq_refl (flat_map (fun d => map (pair (fst d)) (function_expressions (snd d))) (client_functions kernel_functions))).
  - vm_cast_no_check (eq_refl (declared_expressions kernel_program)).
Qed.

(* The types of the text: of every expression, every name and every member, with the types they are made of. *)
Fixpoint type_parts (t : cty) : list cty :=
  t :: match t with
       | TyConst u | TyRef u | TyRRef u | TyPtr u | TyPack u => type_parts u
       | TyName _ ts => flat_map type_parts ts
       | _ => []
       end.
Definition item_types (x : item) : list cty :=
  match x with
  | Value _ _ _ (Typed t _ _) | Name _ t | Element _ t => type_parts t
  | Value _ _ _ (Braced _) => []
  end.

(* A fact is a test that is evaluated on the whole list. Only the evaluation
   unfolds the list; `implied` takes out what the test says of one item. *)
Ltac evaluated := vm_cast_no_check (eq_refl true).
Lemma tested : forall A (test : A -> bool) l, forallb test l = true -> forall x, In x l -> test x = true.
Proof. intros A test l H. exact (proj1 (forallb_forall test l) H). Qed.
Definition every_type (test : cty -> bool) (l : list item) : bool := forallb (fun x => forallb test (item_types x)) l.
Lemma tested_type : forall test l, every_type test l = true -> forall x t, In x l -> In t (item_types x) -> test t = true.
Proof. intros test l H x t Ix It. exact (tested _ test _ (tested _ _ l H x Ix) t It). Qed.
Lemma implied : forall a b : bool, (if a then b else true) = true -> a = true -> b = true.
Proof. intros a b H ->. exact H. Qed.
Lemma member_in : forall x l, member_of x l = true -> In x l.
Proof.
  intros x l. induction l as [|y l IH]; intros H; [discriminate H|]. cbn [member_of] in H. apply orb_true_iff in H as [H|H].
  - left. symmetry. exact (proj1 (String.eqb_eq x y) H).
  - right. exact (IH H).
Qed.

(* ------------------------------------------------------------------------ *)
(* Tables and maps. *)

Definition a_table (t : cty) : bool := named "detail::OrderedTable" t.
(* The type of the values of a declared type. *)
Definition value_type (t : cty) : rty :=
  match resolve kernel_names 16 (Scope [""] "" "" []) t with Some u => u | None => RAny end.
Definition instances : list instance := [T_terms; T_ranges; T_variables; T_divisions; T_values].
Definition typed_as (t : cty) (T : instance) : bool := if type_dec (value_type t) (table_type T) then true else false.
Lemma typed_as_true : forall t T, typed_as t T = true <-> value_type t = table_type T.
Proof. intros t T. unfold typed_as. destruct (type_dec (value_type t) (table_type T)); split; intros H; congruence. Qed.

Lemma typed_tested : every_type (fun t => if a_table t then existsb (typed_as t) instances else true) text_items = true.
Proof. evaluated. Qed.
Theorem tables_typed : forall x t, In x text_items -> In t (item_types x) -> a_table t = true ->
  exists T, In T instances /\ value_type t = table_type T.
Proof.
  intros x t Ix It Ta. destruct (proj1 (existsb_exists _ _) (implied _ _ (tested_type _ _ typed_tested x t Ix It) Ta)) as (T & I0 & G).
  exists T. split; [exact I0 | exact (proj1 (typed_as_true t T) G)].
Qed.
Lemma apart_tested :
  every_type (fun t => if named "std::map" t then forallb (fun T => negb (typed_as t T)) instances else true) text_items = true.
Proof. evaluated. Qed.
Theorem maps_apart : forall x t T, In x text_items -> In t (item_types x) -> named "std::map" t = true -> In T instances ->
  value_type t <> table_type T.
Proof.
  intros x t T Ix It Tm I0 Eq. pose proof (tested _ _ _ (implied _ _ (tested_type _ _ apart_tested x t Ix It) Tm) T I0) as F.
  apply negb_true_iff in F. rewrite (proj2 (typed_as_true t T) Eq) in F. discriminate F.
Qed.

(* ------------------------------------------------------------------------ *)
(* The uses of a table. *)

Definition table_members : list string := ["find"; "end"; "begin"; "empty"; "emplace"; "try_emplace"; "erase"].
Definition table_place (r : role) : bool :=
  match r with
  | Operand (ECall (EMember _ m) _) 0 => member_of m table_members
  | Operand (EIndex _ _) 0 | Ranged => true
  | _ => false
  end.
Lemma used_tested : forallb (fun x => match x with
  | Value r _ _ (Typed t c _) => if a_table t then table_place r && category_eqb c Lvalue else true | _ => true end) text_items = true.
Proof. evaluated. Qed.
Theorem tables_used : forall r e ts t c z, In (Value r e ts (Typed t c z)) text_items -> a_table t = true ->
  table_place r = true /\ c = Lvalue.
Proof.
  intros r e ts t c z I0 Ta. destruct (proj1 (andb_true_iff _ _) (implied _ _ (tested _ _ _ used_tested _ I0) Ta)) as [G C].
  split; [exact G|]. destruct c; first [reflexivity | discriminate C].
Qed.

(* One use: the table, the member, the types and the value categories of the arguments. *)
Record call := Call { called_on : instance; member : string; given : list (rty * category) }.
Definition instance_of (t : cty) : instance :=
  match value_type t with RMap o k v => Instance k v o | _ => Instance RAny RAny None end.
Definition form (a : argument) : rty * category := match a with Typed t c _ => (value_type t, c) | Braced _ => (RAny, Prvalue) end.
Definition calls_in (x : item) : list call :=
  match x with
  | Value _ (ECall (EMember _ m) _) (Typed t _ _ :: args) _ => if a_table t then [Call (instance_of t) m (map form args)] else []
  | Value _ (EIndex _ _) (Typed t _ _ :: args) _ => if a_table t then [Call (instance_of t) "[]" (map form args)] else []
  | _ => []
  end ++
  match x with
  | Value Ranged _ _ (Typed t _ _) => if a_table t then [Call (instance_of t) "for" []] else []
  | _ => []
  end.
Definition table_calls : list call := Eval vm_compute in flat_map calls_in text_items.
Lemma table_calls_all : flat_map calls_in text_items = table_calls.
Proof. vm_cast_no_check (eq_refl table_calls). Qed.
(* As many as there are expressions of a table: none is left out. *)
Theorem uses_counted :
  Nat.eqb (List.length (filter (fun x => match x with Value _ _ _ (Typed t _ _) => a_table t | _ => false end) text_items))
          (List.length (flat_map calls_in text_items)) = true.
Proof. evaluated. Qed.

Section Contracts.
Variables E E' : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.

(* The search of emplace and try_emplace under an order of the program, which is the same for both. *)
Definition put_search (T : instance) : Prop :=
  ltac:(let t := type of (conj (compared_put_follows E' enter open T) (compared_put_fails E' enter open T)) in exact t).
Lemma put_searched : forall T, put_search T.
Proof. intros T. exact (conj (compared_put_follows E' enter open T) (compared_put_fails E' enter open T)). Qed.
(* The theorem that a use is about. *)
Definition contract (c : call) : Prop :=
  let (T, m, args) := c in
  match i_order T, m, args with
  | _, "empty", [] => ltac:(let t := type of (empty_agrees E E' enter open T) in exact t)
  | _, "end", [] => ltac:(let t := type of (end_agrees E E' enter open T) in exact t)
  | _, "for", [] =>
      ltac:(let t := type of (conj (begin_agrees E E' enter open T) (conj (end_agrees E E' enter open T) (conj (equal_agrees E E' enter open T)
              (conj (deref_agrees E E' enter open T) (conj (next_agrees E T) (range_agrees E' enter open T)))))) in exact t)
  | None, "find", [(RInt (KU 32%Z), Lvalue)] => ltac:(let t := type of (find_agrees E E' enter open T) in exact t)
  | None, "emplace", [(RInt (KU 32%Z), Lvalue); (_, Prvalue)] => ltac:(let t := type of (emplace_value_agrees E E' enter open T) in exact t)
  | None, "emplace", [(RInt (KU 32%Z), Lvalue); (_, Lvalue)] => ltac:(let t := type of (emplace_object_agrees E E' enter open T) in exact t)
  | None, "try_emplace", [(RInt (KU 32%Z), Lvalue); (_, Prvalue)] =>
      ltac:(let t := type of (try_emplace_value_agrees E E' enter open T) in exact t)
  | None, "try_emplace", [(RInt (KU 32%Z), Lvalue); (_, Prvalue); (_, Prvalue)] =>
      ltac:(let t := type of (try_emplace_pair_agrees E E' enter open T) in exact t)
  | None, "[]", [(RInt (KU 32%Z), Lvalue)] =>
      ltac:(let t := type of (conj (subscript_agrees E E' enter open T) (mapped_write_agrees T)) in exact t)
  | None, "erase", [(RInt (KU 32%Z), Lvalue)] => ltac:(let t := type of (erase_agrees E E' enter open T) in exact t)
  | Some _, "find", [(RClass _, Lvalue)] => ltac:(let t := type of (compared_find_agrees E E' enter open T) in exact t)
  | Some _, "emplace", [(RClass _, Xvalue); (RInt (KU 32%Z), Lvalue)] =>
      T = T_variables /\ put_search T /\ ltac:(let t := type of (variables_put_agrees E E' enter open) in exact t)
  | Some _, "try_emplace", [(RClass _, Prvalue); (RInt KBool, Prvalue)] =>
      T = T_divisions /\ put_search T /\ ltac:(let t := type of (divisions_put_agrees E E' enter open) in exact t)
  | Some _, "emplace", [(RClass _, Lvalue); (RClass _, Lvalue)] =>
      T = T_values /\ put_search T /\ ltac:(let t := type of (values_put_agrees E E' enter open) in exact t)
  | _, _, _ => False
  end.
Theorem calls_agree : forall x c, In x text_items -> In c (calls_in x) -> contract c.
Proof.
  intros x c Ix Ic. assert (H : In c table_calls) by (rewrite <- table_calls_all; exact (proj2 (in_flat_map _ _ _) (ex_intro _ x (conj Ix Ic)))).
  clear x Ix Ic. unfold table_calls in H.
  repeat (destruct H as [<-|H]; [first
    [ exact (empty_agrees E E' enter open _) | exact (end_agrees E E' enter open _)
    | exact (conj (begin_agrees E E' enter open _) (conj (end_agrees E E' enter open _) (conj (equal_agrees E E' enter open _)
        (conj (deref_agrees E E' enter open _) (conj (next_agrees E _) (range_agrees E' enter open _))))))
    | exact (find_agrees E E' enter open _)
    | exact (emplace_value_agrees E E' enter open _) | exact (emplace_object_agrees E E' enter open _)
    | exact (try_emplace_value_agrees E E' enter open _) | exact (try_emplace_pair_agrees E E' enter open _)
    | exact (conj (subscript_agrees E E' enter open _) (mapped_write_agrees _)) | exact (erase_agrees E E' enter open _)
    | exact (compared_find_agrees E E' enter open _)
    | exact (conj eq_refl (conj (put_searched _) (variables_put_agrees E E' enter open)))
    | exact (conj eq_refl (conj (put_searched _) (divisions_put_agrees E E' enter open)))
    | exact (conj eq_refl (conj (put_searched _) (values_put_agrees E E' enter open))) ] |]).
  destruct H.
Qed.
End Contracts.

Lemma erase_tested : forallb (fun x => match x with
  | Value r (ECall (EMember _ m) _) (Typed t _ _ :: _) _ =>
      if a_table t && String.eqb m "erase" then match r with Dropped => true | _ => false end else true
  | _ => true end) text_items = true.
Proof. evaluated. Qed.
Theorem erase_unread : forall r a es t c z ts g, In (Value r (ECall (EMember a "erase") es) (Typed t c z :: ts) g) text_items ->
  a_table t = true -> r = Dropped.
Proof.
  intros r a es t c z ts g I0 Ta. pose proof (implied _ _ (tested _ _ _ erase_tested _ I0)) as G. rewrite Ta in G.
  specialize (G eq_refl). destruct r; first [reflexivity | discriminate G].
Qed.

(* The name an expression starts from, where it goes on by members only. *)
Fixpoint start_of (e : expr) : option string :=
  match e with EId x [] => Some x | EMember a _ => start_of a | _ => None end.
(* No declaration of x in the function i is one of a reference. *)
Definition own_name (l : list (positive * item)) (i : positive) (x : string) : bool :=
  forallb (fun y => match snd y with
                    | Name z t => if Pos.eqb (fst y) i && String.eqb z x then negb (is_reference t) else true | _ => true end) l.
Lemma own_name_true : forall l i x, own_name l i x = true -> forall t, In (i, Name x t) l -> is_reference t = false.
Proof.
  intros l i x H t I0. pose proof (implied _ _ (tested _ _ _ H _ I0)) as G. cbn [fst snd] in G.
  rewrite Pos.eqb_refl, String.eqb_refl in G. exact (proj1 (negb_true_iff _) (G eq_refl)).
Qed.
Definition starts_own (l : list (positive * item)) (i : positive) (e : expr) : bool :=
  match start_of e with Some x => own_name l i x | None => false end.
Lemma starts_own_true : forall l i e, starts_own l i e = true ->
  exists x, start_of e = Some x /\ forall t, In (i, Name x t) l -> is_reference t = false.
Proof.
  intros l i e H. unfold starts_own in H. destruct (start_of e) as [x|]; [|discriminate H].
  exists x. split; [reflexivity | exact (own_name_true l i x H)].
Qed.

(* The table that a use changes. *)
Definition changed_table (x : item) : option expr :=
  match x with
  | Value _ (ECall (EMember a m) _) (Typed t _ _ :: _) _ =>
      if a_table t && member_of m ["emplace"; "try_emplace"; "erase"] then Some a else None
  | Value _ (EIndex a _) (Typed t _ _ :: _) _ => if a_table t then Some a else None
  | _ => None
  end.
Lemma changed_tested : forallb (fun y => match changed_table (snd y) with
  | Some a => starts_own function_items (fst y) a | None => true end) function_items = true.
Proof. evaluated. Qed.
(* It is a name of the function that is no reference, or of a member of the
   object the function is called on, or a member of one: no iterator and no
   pointer is on the way to it. *)
Theorem changed_objects : forall i x a, In (i, x) function_items -> changed_table x = Some a ->
  exists n, start_of a = Some n /\ forall t, In (i, Name n t) function_items -> is_reference t = false.
Proof.
  intros i x a I0 Ch. pose proof (tested _ _ _ changed_tested _ I0) as G. cbn [fst snd] in G. rewrite Ch in G.
  exact (starts_own_true _ _ _ G).
Qed.

(* ------------------------------------------------------------------------ *)
(* Objects with a table in them. *)

(* The classes that a type names, of the objects that an object of it holds. *)
Fixpoint held (t : cty) : list string :=
  match t with
  | TyConst u => held u
  | TyName n ts => if String.eqb n "iterator" then [] else n :: flat_map held ts
  | _ => []
  end.
Definition holders : list string := ["detail::OrderedTable"; "Expression"; "Builder"].
Definition holds_table (t : cty) : bool := existsb (fun n => member_of n holders) (held t).

Lemma holders_tested : forallb (fun k => forallb (fun f => match typed_name kernel_names (class_scope k) [] (fld_type f) with
  | Some t => if holds_table t then member_of (cls_name k) holders else true | None => false end) (cls_fields k)) (prg_classes kernel_program) = true.
Proof. evaluated. Qed.
(* No other class has a member that holds a table. *)
Theorem holders_closed : forall k f, In k (prg_classes kernel_program) -> In f (cls_fields k) ->
  exists t, typed_name kernel_names (class_scope k) [] (fld_type f) = Some t /\ (holds_table t = true -> In (cls_name k) holders).
Proof.
  intros k f Ik If. pose proof (tested _ _ _ (tested _ _ _ holders_tested k Ik) f If) as G. cbv beta in G.
  destruct (typed_name kernel_names (class_scope k) [] (fld_type f)) as [t|]; [|discriminate G].
  exists t. split; [reflexivity|]. intros Ht. exact (member_in _ _ (implied _ _ G Ht)).
Qed.

(* An operator, a member or a member function of the object stands here, and not the object as a whole. *)
Definition in_part (r : role) : bool :=
  match r with
  | Operand (EMember _ _ | EArrow _ _ | EUn _ _ | EIndex _ _ | ECall (EMember _ _ | EArrow _ _ | EMethod _ _ _ _) _) 0
  | Dropped | Ranged | Tested => true
  | _ => false
  end.
(* Where the kernel takes an Expression as a whole. *)
Definition expression_place (c : category) (r : role) : bool :=
  match c, r with
  | Lvalue, (Initial _ | Returned _ | Operand (ECall (EFunction _ | EMethod _ _ _ _) _) _) => true
  | Lvalue, Operand (ECall (EMember _ m) _) 2 => String.eqb m "emplace"
  | Lvalue, Operand (ECall (EId f _) _) 0 => String.eqb f "std::move"
  | Xvalue, Operand (EBraced _ _) _ => true
  | _, _ => false
  end.
Lemma taken_tested : forallb (fun x => match x with
  | Value r _ _ (Typed t c _) =>
      if holds_table t && negb (in_part r) && negb (category_eqb c Prvalue) then named "Expression" t && expression_place c r else true
  | _ => true end) text_items = true.
Proof. evaluated. Qed.
Theorem holders_taken : forall r e ts t c z, In (Value r e ts (Typed t c z)) text_items ->
  holds_table t = true -> in_part r = false -> c <> Prvalue -> named "Expression" t = true /\ expression_place c r = true.
Proof.
  intros r e ts t c z I0 Ht Pr Nc. pose proof (implied _ _ (tested _ _ _ taken_tested _ I0)) as G. rewrite Ht, Pr in G.
  apply andb_true_iff, G. destruct c; first [reflexivity | exact (False_ind _ (Nc eq_refl))].
Qed.
Lemma elements_tested : forallb (fun x => match x with Element _ u => negb (holds_table u) | _ => true end) text_items = true.
Proof. evaluated. Qed.
(* No range-for copies one: no element of a range has a table in it. *)
Theorem elements_plain : forall d u, In (Element d u) text_items -> holds_table u = false.
Proof. intros d u I0. exact (proj1 (negb_true_iff _) (tested _ _ _ elements_tested _ I0)). Qed.
Lemma builder_tested : forallb (fun y => match snd y with
  | Value _ e _ (Typed t c _) =>
      if named "Builder" t && negb (category_eqb c Prvalue)
      then match e with EId _ [] => starts_own function_items (fst y) e | _ => false end else true
  | _ => true end) function_items = true.
Proof. evaluated. Qed.
Theorem builder_local : forall i r e ts t c z, In (i, Value r e ts (Typed t c z)) function_items -> named "Builder" t = true -> c <> Prvalue ->
  exists x, e = EId x [] /\ forall u, In (i, Name x u) function_items -> is_reference u = false.
Proof.
  intros i r e ts t c z I0 Tb Nc. pose proof (implied _ _ (tested _ _ _ builder_tested _ I0)) as G. cbn [fst snd] in G. rewrite Tb in G.
  assert (G1 : match e with EId _ [] => starts_own function_items i e | _ => false end = true)
    by (apply G; destruct c; first [reflexivity | exact (False_ind _ (Nc eq_refl))]).
  destruct e as [ | | | | | |x us| | | | | | | | | | | | | | | | ]; try discriminate G1. destruct us; [|discriminate G1].
  destruct (starts_own_true _ _ _ G1) as (y & Ey & H). injection Ey as <-. exists x. split; [reflexivity | exact H].
Qed.

(* ------------------------------------------------------------------------ *)
(* Owners, nodes and iterators. *)

Definition owners : list string := ["std::unique_ptr"; "Box"].
Lemma owners_tested : every_type (fun t => if member_of (class_name t) owners
  then forallb (fun u => match pointee_type u with Some _ => false | None => true end) (arguments_of t) else true) text_items = true.
Proof. evaluated. Qed.
Theorem owners_plain : forall x t u, In x text_items -> In t (item_types x) -> member_of (class_name t) owners = true ->
  In u (arguments_of t) -> pointee_type u = None.
Proof.
  intros x t u Ix It Ow Iu. pose proof (tested _ _ _ (implied _ _ (tested_type _ _ owners_tested x t Ix It) Ow) u Iu) as G.
  cbv beta in G. destruct (pointee_type u); [discriminate G | reflexivity].
Qed.
Definition table_classes : list string := ["detail::OrderedTable::Node"; "detail::OrderedTable::const_iterator"].
Lemma classes_tested : every_type (fun t => negb (member_of (class_name t) table_classes)) text_items = true.
Proof. evaluated. Qed.
Theorem classes_hidden : forall x t, In x text_items -> In t (item_types x) -> member_of (class_name t) table_classes = false.
Proof. intros x t Ix It. exact (proj1 (negb_true_iff _) (tested_type _ _ classes_tested x t Ix It)). Qed.

(* An iterator over rows that are const: the elaboration writes an iterator of a table so. *)
Definition row_iterator (t : cty) : bool :=
  named "iterator" t && match arguments_of t with [u] => is_const u && named "std::pair" u | _ => false end.
Definition iterator_place (r : role) : bool :=
  match r with
  | Initial _ | Operand (EBin (BEq | BNe) _ _) _ => true
  | Operand (EArrow _ f) _ => member_of f ["first"; "second"]
  | _ => false
  end.
Lemma iterators_tested : forallb (fun x => match x with
  | Value r _ _ (Typed t _ _) => if row_iterator t then iterator_place r else true | _ => true end) text_items = true.
Proof. evaluated. Qed.
Theorem iterators_used : forall r e ts t c z, In (Value r e ts (Typed t c z)) text_items -> row_iterator t = true ->
  iterator_place r = true.
Proof. intros r e ts t c z I0 Ti. exact (implied _ _ (tested _ _ _ iterators_tested _ I0) Ti). Qed.

(* ------------------------------------------------------------------------ *)
(* The order of the keys. *)

(* The functions that an expression calls. *)
Definition called (x : item) : list positive :=
  match x with Value _ (ECall (EFunction i | EMethod _ _ _ i) _) _ _ => [i] | _ => [] end.
Definition among (i : positive) (l : list positive) : bool := existsb (Pos.eqb i) l.
Lemma among_in : forall i l, among i l = true <-> In i l.
Proof.
  intros i l. unfold among. rewrite existsb_exists. split.
  - intros (j & I0 & H). apply Pos.eqb_eq in H as ->. exact I0.
  - intros I0. exists i. split; [exact I0 | apply Pos.eqb_refl].
Qed.
Fixpoint added (l seen : list positive) : list positive :=
  match l with [] => seen | i :: l => added l (if among i seen then seen else seen ++ [i]) end.
Definition reached (l : list positive) : list positive :=
  added (flat_map (fun x => if among (fst x) l then called (snd x) else []) function_items) l.
(* The function of the order and what it reaches by calls. *)
Definition order_functions : list positive := Eval vm_compute in
  Nat.iter 16 reached (map fst (filter (fun d => String.eqb (fn_class (snd d)) "TypedTermOrder") kernel_functions)).

Lemma order_starts : forallb (fun d => if String.eqb (fn_class (snd d)) "TypedTermOrder" then among (fst d) order_functions else true)
  kernel_functions = true.
Proof. evaluated. Qed.
Lemma order_steps : forallb (fun x => if among (fst x) order_functions
  then forallb (fun j => among j order_functions) (called (snd x)) else true) function_items = true.
Proof. evaluated. Qed.
Theorem order_closed :
  (forall d, In d kernel_functions -> fn_class (snd d) = "TypedTermOrder" -> In (fst d) order_functions) /\
  (forall i x j, In i order_functions -> In (i, x) function_items -> In j (called x) -> In j order_functions).
Proof.
  split.
  - intros d Id Ec. apply among_in, (implied _ _ (tested _ _ _ order_starts d Id)), String.eqb_eq. exact Ec.
  - intros i x j Ii Ix Ij. apply among_in.
    exact (tested _ _ _ (implied _ _ (tested _ _ _ order_steps (i, x) Ix) (proj2 (among_in _ _) Ii)) j Ij).
Qed.

(* A parameter through which a function has an object of its caller only to
   read it: a reference to const, or an object with nothing in it but a number. *)
Definition reading (t : cty) : bool :=
  match t with
  | TyRef u => is_const u
  | TyName n [] => is_fundamental t || is_own_enum kernel_names n
  | _ => false
  end.
Definition order_test (i : positive) : bool :=
  match table_lookup i kernel_functions with
  | Some f => match fn_body f with Some _ => true | None => false end && negb (of_container f)
              && (String.eqb (fn_class f) "" || fn_static f || fn_const f) && forallb reading (en_parameters (entity_of kernel_names (i, f)))
  | None => false
  end.
Lemma called_tested : forallb order_test order_functions = true.
Proof. evaluated. Qed.
(* Each has a body, which `function_items` lists, changes no object it is called on, and has only such parameters. *)
Theorem order_called : forall i, In i order_functions -> exists f, table_lookup i kernel_functions = Some f /\
  fn_body f <> None /\ of_container f = false /\ (fn_class f = "" \/ fn_static f = true \/ fn_const f = true) /\
  forall t, In t (en_parameters (entity_of kernel_names (i, f))) -> reading t = true.
Proof.
  intros i Ii. pose proof (tested _ _ _ called_tested i Ii) as G. unfold order_test in G.
  destruct (table_lookup i kernel_functions) as [f|]; [|discriminate G]. exists f. split; [reflexivity|].
  apply andb_true_iff in G as [G Rd]. apply andb_true_iff in G as [G Cs]. apply andb_true_iff in G as [Bd Nc].
  split; [intros N; rewrite N in Bd; discriminate Bd|]. split; [exact (proj1 (negb_true_iff _) Nc)|].
  split; [|exact (proj1 (forallb_forall _ _) Rd)]. apply orb_true_iff in Cs as [Cs|Cs]; [|right; right; exact Cs].
  apply orb_true_iff in Cs as [Cs|Cs]; [left; exact (proj1 (String.eqb_eq _ _) Cs) | right; left; exact Cs].
Qed.

(* What an expression may write to besides an object it makes: the left
   operand of an assignment, the operand of ++, -- and &, the object of a
   member function of the library and the arguments of any other function than
   those of the program, except where the function only reads. *)
Definition reading_members : list string :=
  ["size"; "empty"; "index"; "begin"; "end"; "rbegin"; "rend"; "front"; "has_value"; "error"; "get"; "find"].
Definition reading_calls : list string :=
  ["std::get"; "std::get_if"; "std::holds_alternative"; "std::visit"; "std::min"; "std::max"; "std::to_string";
   "std::is_eq"; "std::is_neq"; "std::is_lt"; "std::is_gt"; "std::is_lteq"].
Definition written (x : item) : list expr :=
  match x with
  | Value _ (EAssign a _ | EOpAssign _ a _ | EUn (UPreInc | UPreDec | UAddr) a) _ _ => [a]
  | Value _ (ECall (EMember a m) _) _ _ => if member_of m reading_members then [] else [a]
  | Value _ (ECall (EArrow a m) _) _ _ => if member_of m reading_members then [] else [EUn UDeref a]
  | Value _ (ECall (EId f _) es) _ _ => if member_of f reading_calls then [] else es
  | _ => []
  end.
Definition declares (l : list (positive * item)) (i : positive) (e : expr) : bool :=
  match start_of e with
  | Some x => existsb (fun y => match snd y with Name z _ => Pos.eqb (fst y) i && String.eqb z x | _ => false end) l
  | None => false
  end.
Lemma writes_tested : forallb (fun y => if among (fst y) order_functions
  then forallb (fun a => starts_own function_items (fst y) a && declares function_items (fst y) a) (written (snd y)) else true)
  function_items = true.
Proof. evaluated. Qed.
Theorem order_writes : forall i x a, In i order_functions -> In (i, x) function_items -> In a (written x) ->
  exists n, start_of a = Some n /\ (exists t, In (i, Name n t) function_items) /\
    forall t, In (i, Name n t) function_items -> is_reference t = false.
Proof.
  intros i x a Ii Ix Ia. pose proof (tested _ _ _ (implied _ _ (tested _ _ _ writes_tested _ Ix) (proj2 (among_in _ _) Ii)) a Ia) as G.
  cbn [fst] in G. apply andb_true_iff in G as [Ow De]. destruct (starts_own_true _ _ _ Ow) as (n & En & H). exists n.
  split; [exact En|]. split; [|exact H]. unfold declares in De. rewrite En in De. apply existsb_exists in De as ([j y] & I0 & Eq).
  cbn [fst snd] in Eq. destruct y as [ |z t| ]; try discriminate Eq. apply andb_true_iff in Eq as [Ej Ez].
  apply Pos.eqb_eq in Ej as ->. apply String.eqb_eq in Ez as ->. exists t. exact I0.
Qed.

(* The classes with a function that runs where the text writes no call of it: a constructor, a destructor or an operator with a body. *)
Definition silent_classes : list string :=
  flat_map (fun d => let n := last_component (fn_name (snd d)) "" in
    match fn_body (snd d) with
    | Some _ => if String.eqb n "constructor" || prefix "~" n || prefix "operator" n then [without_colons (owner (fn_name (snd d)))] else []
    | None => []
    end) kernel_functions.
Lemma plain_tested : forallb (fun y => if among (fst y) order_functions
  then forallb (fun t => negb (holds_table t) && negb (member_of (class_name t) silent_classes)) (item_types (snd y)) else true)
  function_items = true.
Proof. evaluated. Qed.
Theorem order_plain : forall i x t, In i order_functions -> In (i, x) function_items -> In t (item_types x) ->
  holds_table t = false /\ member_of (class_name t) silent_classes = false.
Proof.
  intros i x t Ii Ix It. pose proof (tested _ _ _ (implied _ _ (tested _ _ _ plain_tested _ Ix) (proj2 (among_in _ _) Ii)) t It) as G.
  cbv beta in G. apply andb_true_iff in G as [G1 G2]. split; [exact (proj1 (negb_true_iff _) G1) | exact (proj1 (negb_true_iff _) G2)].
Qed.
