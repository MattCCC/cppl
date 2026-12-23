(* The member functions of FrameBuffer as sequences of operations.

   NativeUnrBufferSource.member_body turns the parsed tree of a member function
   into a program of the buffer machine each time the function is entered: it
   looks the function up, resolves names and types and decides value
   categories. All of that is decided by the text alone. Here it is computed
   once for each member function of the kernel's class, leaving the program the
   function runs with only the operations of `ops` unopened, and the result is
   proved equal to what `member_body` gives (`code_*_eq`, by computation from
   NativeKernelProgram.kernel_functions, that is from the captured bytes of
   frame_buffer.hpp). No program here is written by hand.

   Place under the M7 theorem: NativeUnrBufferContracts proves what each
   member function does by stepping these programs, so that its statements are
   about the text the kernel is built from.

   `kernel_members_covered` and `kernel_uses_covered` state the inventory by
   computation: the class has sixteen member functions with a body or
   defaulted, each has a program below, and client code (every function of
   the kernel that is not a member of the class) names a buffer only to
   declare it, to call push_back, pop_back, reserve, size or clear on it, to
   subscript it, or to pass it to a parameter that is a reference to a buffer
   or a std::span (which runs the conversion function). *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource.
Import ListNotations.
Local Open Scope string_scope.

(* Everything is computed but the operations of a running function, the
   platform's sizes and the choice of a rule that depends on a value. `local`
   stays closed so that its test of the value is not copied into every
   continuation. *)
Ltac norm x := let y := eval lazy -[o_into o_truth o_combine o_compound o_assign o_cast o_limit o_less o_arm o_element
  o_construct o_destroy o_allocate o_deallocate o_span o_fresh o_blank member_spot object_size declared
  allocator_value arm_rule_of arm_copy_of local] in x in exact y.

(* Both sides of an equation computed the same way. (Computing everything is
   not possible: the rule for the arm of a conditional expression depends on
   the type of a value, and every continuation would be copied into each of
   its cases.) *)
Ltac same := intros; lazy -[o_into o_truth o_combine o_compound o_assign o_cast o_limit o_less o_arm o_element
  o_construct o_destroy o_allocate o_deallocate o_span o_fresh o_blank member_spot object_size declared
  allocator_value arm_rule_of arm_copy_of local]; reflexivity.

Local Abbreviation body := (member_body kernel_names).

(* FrameBuffer() = default; ~FrameBuffer(); size(); operator std::span<const T>();
   operator[](std::size_t); max_size(); reserve(std::size_t); push_back(const T&);
   push_back(T&&); pop_back(); clear(); allocate(std::size_t);
   relocate(T*, std::size_t); append(U&&). capacity() and data() are members
   too and are never called (code_90, code_91). *)
Definition code_83 := ltac:(norm (fun E t o => body E kernel_functions o t 83 [])).
Definition code_88 := ltac:(norm (fun E t o l => body E kernel_functions o t 88 [HLoc l])).
Definition code_89 := ltac:(norm (fun E t o l => body E kernel_functions o t 89 [HLoc l])).
Definition code_90 := ltac:(norm (fun E t o l => body E kernel_functions o t 90 [HLoc l])).
Definition code_91 := ltac:(norm (fun E t o l => body E kernel_functions o t 91 [HLoc l])).
Definition code_92 := ltac:(norm (fun E t o l => body E kernel_functions o t 92 [HLoc l])).
Definition code_93 := ltac:(norm (fun E t o l i => body E kernel_functions o t 93 [HLoc l; i])).
Definition code_94 := ltac:(norm (fun E t o => body E kernel_functions o t 94 [])).   (* static *)
Definition code_95 := ltac:(norm (fun E t o l r => body E kernel_functions o t 95 [HLoc l; r])).
Definition code_96 := ltac:(norm (fun E t o l r => body E kernel_functions o t 96 [HLoc l; HLoc r])).
Definition code_97 := ltac:(norm (fun E t o l v => body E kernel_functions o t 97 [HLoc l; HVal v])).
Definition code_98 := ltac:(norm (fun E t o l => body E kernel_functions o t 98 [HLoc l])).
Definition code_99 := ltac:(norm (fun E t o l => body E kernel_functions o t 99 [HLoc l])).
Definition code_100 := ltac:(norm (fun E t o l r => body E kernel_functions o t 100 [HLoc l; r])).
Definition code_101 := ltac:(norm (fun E t o l r s => body E kernel_functions o t 101 [HLoc l; r; s])).
(* append(U&& value) forwards its argument, an lvalue (from push_back(const
   T&)) or an xvalue (from push_back(T&&)), to std::construct_at and does
   nothing else with it: one program for both, of what is forwarded. *)
Definition code_102 (E : platform) (t : rty) (o : ops) (l : spot) (w : hrv) : bprog hrv :=
  ltac:(let a := eval lazy in (HLoc (Raw (at_cell 0))) in
        let b := eval lazy -[o_into o_truth o_combine o_compound o_assign o_cast o_limit o_less o_arm o_element
          o_construct o_destroy o_allocate o_deallocate o_span o_fresh o_blank member_spot object_size declared
          allocator_value arm_rule_of arm_copy_of local]
          in (body E kernel_functions o t 102 [HLoc l; HLoc (Raw (at_cell 0))]) in
        let p := eval pattern a in b in
        lazymatch p with ?f _ => let g := eval cbv beta in (f w) in exact g end).

Lemma code_83_eq : forall E t o, body E kernel_functions o t 83 [] = code_83 E t o.
Proof. same. Qed.
Lemma code_88_eq : forall E t o l, body E kernel_functions o t 88 [HLoc l] = code_88 E t o l.
Proof. same. Qed.
Lemma code_89_eq : forall E t o l, body E kernel_functions o t 89 [HLoc l] = code_89 E t o l.
Proof. same. Qed.
Lemma code_92_eq : forall E t o l, body E kernel_functions o t 92 [HLoc l] = code_92 E t o l.
Proof. same. Qed.
Lemma code_93_eq : forall E t o l i, body E kernel_functions o t 93 [HLoc l; i] = code_93 E t o l i.
Proof. same. Qed.
Lemma code_94_eq : forall E t o, body E kernel_functions o t 94 [] = code_94 E t o.
Proof. same. Qed.
Lemma code_95_eq : forall E t o l r, body E kernel_functions o t 95 [HLoc l; r] = code_95 E t o l r.
Proof. same. Qed.
Lemma code_96_eq : forall E t o l r, body E kernel_functions o t 96 [HLoc l; HLoc r] = code_96 E t o l r.
Proof. same. Qed.
Lemma code_97_eq : forall E t o l v, body E kernel_functions o t 97 [HLoc l; HVal v] = code_97 E t o l v.
Proof. same. Qed.
Lemma code_98_eq : forall E t o l, body E kernel_functions o t 98 [HLoc l] = code_98 E t o l.
Proof. same. Qed.
Lemma code_99_eq : forall E t o l, body E kernel_functions o t 99 [HLoc l] = code_99 E t o l.
Proof. same. Qed.
Lemma code_100_eq : forall E t o l r, body E kernel_functions o t 100 [HLoc l; r] = code_100 E t o l r.
Proof. same. Qed.
Lemma code_101_eq : forall E t o l r s, body E kernel_functions o t 101 [HLoc l; r; s] = code_101 E t o l r s.
Proof. same. Qed.
Lemma code_102_copy : forall E t o l r, body E kernel_functions o t 102 [HLoc l; HLoc r] = code_102 E t o l (HLoc r).
Proof. same. Qed.
Lemma code_102_move : forall E t o l r, body E kernel_functions o t 102 [HLoc l; HMove r] = code_102 E t o l (HMove r).
Proof. same. Qed.

(* The inventory. *)
Definition covered : list positive := [83; 88; 89; 90; 91; 92; 93; 94; 95; 96; 97; 98; 99; 100; 101; 102]%positive.
Lemma kernel_members_covered : map fst kernel_members = covered.
Proof. vm_compute. reflexivity. Qed.
(* What client code does with a buffer, each kind once. *)
Definition use_kind (u : use) : string :=
  match u with
  | UDeclared => "declared" | UMethod m => m | UIndex => "operator[]" | UArgument _ _ => "argument" | UOther => "other"
  end.
Definition kinds : list string := Eval vm_compute in
  fold_right (fun k seen => if member_of k seen then seen else k :: seen) [] (map (fun x => use_kind (snd x)) kernel_uses).
Lemma kernel_uses_covered :
  forall k, In k kinds -> In k ["declared"; "push_back"; "pop_back"; "reserve"; "size"; "clear"; "operator[]"; "argument"].
Proof. intros k H. vm_compute in H. vm_compute. tauto. Qed.
(* Where a buffer is an argument: the type of the callee's parameter is a
   reference to a buffer or a std::span of its elements, at every site. *)
Definition parameter_kind (u : cty) : string :=
  match u with
  | TyRef (TyName n _) => if String.eqb n buffer_class then "reference" else "other"
  | TyName n [TyConst _] => if String.eqb n "std::span" then "span" else "other"
  | _ => "other"
  end.
Definition argument_kinds : list string := Eval vm_compute in
  fold_right (fun k seen => if member_of k seen then seen else k :: seen) []
    (flat_map (fun x => match snd x with
       | UArgument i j => [match table_lookup i kernel_functions with
                           | Some f => match nth_error (fn_params f) j with
                                       | Some p => parameter_kind (par_type p) | None => "other" end
                           | None => "other" end]
       | _ => [] end) kernel_uses).
Lemma kernel_arguments_covered : forall k, In k argument_kinds -> In k ["reference"; "span"].
Proof. intros k H. vm_compute in H. vm_compute. tauto. Qed.
