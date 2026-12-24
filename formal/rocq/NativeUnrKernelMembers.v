(* The members of the kernel's classes, and what the host of FrameBuffer asks
   of a platform.

   Place under the M7 theorem. A host that runs frame_buffer.hpp from its text
   is compared with the machine that keeps a buffer as a sequence of the
   library. The two agree on platforms that meet `fit`, and `fit` is one fact
   about an implementation of C++: a class is no smaller than a member of it
   (NativeCxxMembers.nested). It does not follow from the laws of the record
   `platform` (NativeCxxMembers.nested_reserve_not_a_law).

   It is stated for a table, `kernel_parts`, read here off the declarations of
   the kernel's classes. A member stands in it where the standard gives the
   premise ([intro.object]) and the types have one size:
   - it is no reference: a reference is no subobject. NativeCxxSemantics.
     resolve gives a member of type `T&` the type T, so a table taken from
     `kernel_layout` would say that a class is no smaller than what it only
     refers to;
   - neither the class nor the type of the member is a template or names a
     template parameter: such a type stands for many, of many sizes.
   A static member is no field of the class (cls_fields).

   What it is for: the kernel has one `reserve` of a FrameBuffer. A buffer of
   Proposition is asked for as many elements as a sequence of ArithmeticFact
   holds (check.cpp), and an ArithmeticFact has a Proposition
   (`fact_has_proposition`). `roomy` says of an element type and a count that
   a sequence of a class with such a member may hold that many, and then the
   count is within the limit of the platform (`roomy_within`).

   The limit of a block is no premise. The two also part where a block of
   max_size elements is granted (NativeUnrBufferAnswers.full_differs), and the
   host asks an allocator that grants none: `allocator E` is E but for that it
   refuses every block of 2^62 bytes or more, more than the address space of
   any target has. It is one definition and the only place that names the
   limit: a host that counts all its live blocks together changes it here. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxOperands
  NativeCxxSemantics NativeCxxElaboration NativeCxxAddressSpace NativeCxxMembers NativeKernelProgram.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* The table.                                                                *)
Fixpoint refers (t : cty) : bool :=
  match t with TyRef _ | TyRRef _ => true | TyConst t => refers t | _ => false end.
Definition template (k : class) : bool := match cls_template k with [] => false | _ :: _ => true end.
(* The classes that are templates, by their numbers. *)
Definition kernel_templates : list sym := Eval vm_compute in
  flat_map (fun k => if template k then match intern kernel_names (cls_name k) with Some c => [c] | None => [] end else [])
    (prg_classes kernel_program).
Fixpoint one_size (t : rty) : bool :=
  match t with
  | RAny => false
  | RClass c => negb (existsb (Pos.eqb c) kernel_templates)
  | RPair a b | RExp a b | RMap _ a b => one_size a && one_size b
  | RVec a | ROpt a | RUniq a => one_size a
  | RVariant ts => forallb one_size ts
  | _ => true
  end.
Definition member_types (k : class) : list rty :=
  if template k then [] else
  flat_map (fun f =>
    if refers (fld_type f) then [] else
    match resolved kernel_names (file_scope "" (cls_name k ++ "::") (cls_name k) (cls_template k)) (fld_type f) with
    | Some t => if one_size t then [t] else []
    | None => []
    end) (cls_fields k).
Definition kernel_member_table : list (sym * list rty) := Eval vm_compute in
  flat_map (fun k => match intern kernel_names (cls_name k), member_types k with
                     | Some c, (_ :: _) as ts => [(c, ts)] | _, _ => [] end) (prg_classes kernel_program).
Definition kernel_parts (c : sym) : list rty :=
  match table_lookup c kernel_member_table with Some ts => ts | None => [] end.

(* The table is one of the layout the machine runs the kernel with: each type
   in it is the type of a member there. *)
Lemma table_of_layout : forallb (fun x => match kernel_layout (fst x) with
    | Some fs => forallb (fun t => existsb (type_same t) (map (fun f => snd (fst f)) fs)) (snd x)
    | None => false end) kernel_member_table = true.
Proof. vm_compute. reflexivity. Qed.

(* An ArithmeticFact has a member of type Proposition. *)
Theorem fact_has_proposition : exists fact proposition,
  intern kernel_names "ArithmeticFact" = Some fact /\ intern kernel_names "Proposition" = Some proposition /\
  In (RClass proposition) (kernel_parts fact).
Proof. do 2 eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. left. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* The platforms the host is defined on, and the allocator it asks there.    *)
Definition fit (E : platform) : Prop := nested E kernel_parts.
Definition allocator (E : platform) : platform := bounded E.

Lemma allocator_space : forall E, addressable (allocator E).
Proof. exact bounded_addressable. Qed.
(* It is E in everything but the blocks it refuses. *)
Lemma allocator_size : forall E, object_size (allocator E) = object_size E.
Proof. reflexivity. Qed.
Lemma allocator_max : forall E, max_size (allocator E) = max_size E.
Proof. reflexivity. Qed.
(* The platform the laws are witnessed on is fit. *)
Lemma plain_fit : fit plain_platform.
Proof. exact (plain_nested kernel_parts). Qed.

(* A sequence of some class of the kernel that has a member of type t may
   hold n elements. *)
Definition roomy (E : platform) (t : rty) (n : Z) : bool :=
  existsb (fun c => existsb (type_same t) (kernel_parts c) && (n * object_size E (RClass c) <=? difference_max)%Z)
    (map fst kernel_member_table).
Lemma listed : forall c t, In t (kernel_parts c) -> In c (map fst kernel_member_table).
Proof.
  intros c t. unfold kernel_parts. generalize kernel_member_table. intros l. induction l as [|[d ts] l IH]; cbn [table_lookup map fst]; [intros []|].
  destruct (Pos.eqb_spec c d) as [->|]; intros H; [left; reflexivity | right; exact (IH H)].
Qed.
Theorem roomy_by : forall E t n c, In t (kernel_parts c) ->
  (n * object_size E (RClass c) <= difference_max)%Z -> roomy E t n = true.
Proof.
  intros E t n c I Fits. apply existsb_exists. exists c. split; [exact (listed c t I)|]. apply andb_true_intro.
  split; [|exact (proj2 (Z.leb_le _ _) Fits)]. apply existsb_exists. exists t. split; [exact I | apply type_same_iff; reflexivity].
Qed.
(* Then a platform that is fit does not refuse the count for its length. *)
Theorem roomy_within : forall E t n, fit E -> (0 <= n)%Z -> roomy E t n = true -> (n <= max_size E t)%Z.
Proof.
  intros E t n N Pos R. apply existsb_exists in R as (c & _ & R). apply andb_prop in R as [I Fits].
  apply existsb_exists in I as (u & I & Same). apply type_same_iff in Same as <-. apply Z.leb_le in Fits.
  exact (nested_count E kernel_parts c t n n N I Fits (conj Pos (Z.le_refl n))).
Qed.
