(* The only named library primitive with explicit template arguments
   and competing operands is the typed maximum in round_cell. Move
   each conversion into the unit that evaluates its argument. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder
  NativeCxxTyping NativeKernelProgram NativeKernelSourceDispatch NativeSourceOctets
  KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrRun
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferJoin
  NativeUnrBufferEndpoint NativeUnrIntegrated NativeUnrCallCoverage.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrOrder NativeUnrPrimitiveReads
  NativeUnrRunWithin NativeUnrMarks NativeUnrCalls NativeUnrEveryPlatform.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module Marks := NativeUnrMarks.
Local Abbreviation eval := (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks).
Local Abbreviation enter n code := (Marks.variant (Marks.mk_limit kernel_marks) n code).
Local Abbreviation zero := (EInt 0 SufNone).
Local Abbreviation width := (TyName "std::int64_t" []).
Local Abbreviation signed := (RInt (KI 64)).

Definition sc := Scope ["floating::Evaluator::"; "floating::"; ""]
  "floating::Evaluator" "kernel/src/floating.cpp" [].
Definition params := [Param (TyName "U" []) "n"; Param width "e"; Param (TyName "bool" []) "s"].
Definition rhs := EBin BAdd
  (EBin BSub (ECall (EFunction 375) [EId "n" []; EId "e" []])
    (EMember (EId "format_" []) "prec")) (EInt 1 SufNone).
Definition maximum := ECall (EId "std::max" [width]) [zero;rhs].
Definition first := SDecl (TyConst width) "G" (IEq maximum).

Local Definition typed (n : positive) e :=
  match e with
  | ECall (EId name (_::_)) (_::_::_) => if is_library name then [(n,e)] else []
  | _ => []
  end.
Local Lemma sites :
  flat_map (fun row => flat_map (typed (fst row)) (NativeUnrCallCoverage.text (snd row)))
    kernel_functions = [(376%positive,maximum)].
Proof. vm_compute. reflexivity. Qed.

Lemma typed_site : forall n f name ts es,
  In (n,f) kernel_functions ->
  In (ECall (EId name ts) es) (NativeUnrCallCoverage.text f) ->
  is_library name = true -> ts <> [] -> 2 <= List.length es ->
  n = 376%positive /\ ECall (EId name ts) es = maximum.
Proof.
  intros n f name [|ty ts] [|a [|b es]] Fn Call Lib Typed Many;
    try contradiction; try solve [cbn [List.length] in Many; lia].
  assert (Found : In (n,ECall (EId name (ty::ts)) (a::b::es))
    (flat_map (fun row => flat_map (typed (fst row)) (NativeUnrCallCoverage.text (snd row)))
      kernel_functions)).
  { apply in_flat_map. exists (n,f). split; [exact Fn|].
    apply in_flat_map. eexists. split; [exact Call|]. cbn [typed]. rewrite Lib. now left. }
  rewrite sites in Found. destruct Found as [Same|[]].
  exact (conj (f_equal fst (eq_sym Same)) (f_equal snd (eq_sym Same))).
Qed.

Local Lemma round_function : exists f kind tail, kernel_function 376 = Some f /\
  scope_of f = sc /\ fn_body f = Some (SBlock (SSeq first tail)) /\
  kind_of kernel_names sc (fn_return f) = Some kind /\
  fn_noexcept f = false /\ fn_static f = false /\ fn_class f = "floating::Evaluator" /\
  fn_defaults f = [None;None;None] /\ fn_params f = params /\
  fn_name f = "floating::Evaluator::round_cell".
Proof.
  let found := eval vm_compute in (kernel_function 376) in
  lazymatch found with Some ?f => exists f end.
  vm_compute. do 2 eexists. repeat split.
Qed.

Local Abbreviation body kind tail :=
  (T.body_in kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc kind
    (SBlock (SSeq first tail))).

(* Factor at the expression, retaining the actual declaration of G,
   return processing and scope unwinding as a single continuation. *)
Local Lemma begins : forall kind tail, exists k : links -> rv -> L.prog rv,
  body kind tail = (fun ls => L.sequel (eval sc ls maximum) (k ls)).
Proof.
  intros kind tail.
  unfold T.body_in,first. cbn [T.exec_stmt].
  unfold local_type.
  assert (Ty : resolved kernel_names sc (TyConst width) = Some signed)
    by (vm_compute; reflexivity).
  rewrite Ty. cbn [T.init_value L.then_ L.sequel].
  eexists. reflexivity.
Qed.

Definition start_with code args (m : links -> L.prog rv) :=
  match args with
  | [] => Stuck Control
  | this::values => L.located this (fun p =>
      match values with
      | [a;b;c] => T.bind_entry kernel_names kernel_layout kernel_marks sc code 0
          params [a;b;c] [("this",LRef RAny p)] m
      | _ => L.fault Control
      end) Return
  end.

Lemma round_entry : exists k : links -> rv -> L.prog rv,
  forall code args, kernel_enter (enter 376 code) args =
    start_with code args (fun ls => L.sequel (eval sc ls maximum) (k ls)).
Proof.
  destruct round_function as (f & kind & tail & Fn & Scope & Body & Kind & Quiet &
    Static & Class & Defaults & Params & Method).
  destruct (begins kind tail) as [k Act]. exists k. intros code args.
  rewrite (NativeUnrRunWithin.entered_function _ _ _ _ Fn).
  unfold T.run_function. rewrite Scope,Body,Kind,Quiet,Static,Class,Method.
  cbn [String.eqb Ascii.eqb Bool.eqb String.append orb].
  unfold T.complete. rewrite Defaults,Params,Act.
  destruct args as [|this [|a [|b [|c [|d rest]]]]]; reflexivity.
Qed.

Definition converted_operand ls e :=
  T.operand_of e (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls e)
    (L.sequel (eval sc ls e) (fun r => L.sequel (L.read r)
      (NativeUnrPrimitiveReads.hand (coerce kernel_layout conversion_depth signed)))).
Definition arranged order ls :=
  let a := converted_operand ls zero in let b := converted_operand ls rhs in
  let chosen := map (fun i => (i,nth i [a;b] a)) order in
  NativeUnrOrder.arrangement [a;b] chosen (T.library_function kernel_layout "std::max" []).

Local Lemma direct : forall sc opt t x r u,
  resolved kernel_names sc t = Some u -> u <> RSpan ->
  T.declare_handed kernel_names kernel_layout kernel_marks (A:=rv) sc opt t x r =
  T.declare kernel_names kernel_layout kernel_marks (A:=rv) sc t x r.
Proof.
  intros sc0 [n|] t x [v|p|p] u Known Number; try reflexivity.
  unfold T.declare_handed. rewrite Known. destruct u; first [reflexivity|contradiction].
Qed.

Local Lemma either : forall code args order (k : links -> rv -> L.prog rv),
  Permutation order [0;1] ->
  start_with code args (fun ls => L.sequel (eval sc ls maximum) (k ls)) =
  start_with code args (fun ls => L.sequel (arranged order ls) (k ls)).
Proof.
  intros code [|this [|a [|b [|c [|d rest]]]]] order k Perm;
    [reflexivity|reflexivity|reflexivity|reflexivity| |reflexivity].
  unfold start_with,params. cbn [T.bind_entry].
  assert (W : resolved kernel_names sc width = Some signed) by (vm_compute; reflexivity).
  assert (U : resolved kernel_names sc (TyName "U" []) = Some (RInt (KU 128))) by (vm_compute; reflexivity).
  assert (B : resolved kernel_names sc (TyName "bool" []) = Some (RInt KBool)) by (vm_compute; reflexivity).
  rewrite (direct _ _ _ _ _ _ U ltac:(discriminate)),
    (direct _ _ _ _ _ _ W ltac:(discriminate)), (direct _ _ _ _ _ _ B ltac:(discriminate)).
  destruct (Permutation_length_2_inv (Permutation_sym Perm)) as [->| ->]; reflexivity.
Qed.

(* Both argument orders run from the exact entry state, before
   log2_cell can be called or throw. Each operand is converted
   once, with no cast left at the maximum. *)
Definition converted prior i sigma pi trace u :=
  forall n f name ts es, In (n,f) kernel_functions ->
    In (ECall (EId name ts) es) (NativeUnrCallCoverage.text f) ->
    is_library name = true -> ts <> [] -> 2 <= List.length es ->
    n = 376%positive /\ ECall (EId name ts) es = maximum /\
    exists k : links -> rv -> L.prog rv,
      (forall code args, kernel_enter (enter n code) args =
        start_with code args (fun ls => L.sequel (eval sc ls maximum) (k ls))) /\
      (forall code args order, Permutation order [0;1] ->
        let cmd := start_with code args (fun ls => L.sequel (arranged order ls) (k ls)) in
        kernel_enter (enter n code) args = cmd /\
        forall E rho ret K own h,
          u = Within point (E,(rho,PRunning (Invoke (enter n code) args ret) K own h)) ->
          NativeUnrTarget.path (integrated prior) (Calling point i sigma pi)
            (trace ++ [NativeUnrTarget.Action Control])
            (Within point (E,(rho,PRunning cmd (Caller ret::K) own h)))).

Theorem both : forall prior f i sigma pi trace u, let H := integrated prior in
  let s := Calling point i sigma pi in
  start H source_octets f s -> NativeUnrTarget.path H s trace u ->
  converted prior i sigma pi trace u.
Proof.
  intros prior f i sigma pi trace u H s Start Path n g name ts es Fn Call Lib Typed Many.
  destruct (typed_site n g name ts es Fn Call Lib Typed Many) as [-> Expr].
  split; [reflexivity|]. split; [exact Expr|].
  destruct round_entry as [k Act]. exists k. split; [exact Act|].
  intros code args order Perm cmd.
  assert (Same : kernel_enter (enter 376 code) args = cmd)
    by (rewrite Act; exact (either code args order k Perm)).
  split; [exact Same|]. intros E rho ret K own h ->.
  rewrite <- Same, <- NativeUnrCalls.same_entered.
  destruct (NativeUnrIntegrated.original prior _ _ Start) as (j & Read & Sym & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite NativeUnrAnswering.symbol_answered in Sym. subst f.
  refine (proj2 (client_step prior _ _ _ _ _ _ _ Start Path _)).
  destruct round_function as (g0 & _ & _ & Decl & _).
  unfold stepP, advance, ppace. cbn [fst snd pstep pperform parranges].
  unfold join. rewrite (proj1 (kernel_function_entry _ _ code Decl)).
  reflexivity.
Qed.
