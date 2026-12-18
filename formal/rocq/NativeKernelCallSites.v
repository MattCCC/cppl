(* Enumerate resolved direct calls with at least two explicit arguments.
   Count syntactic occurrences in function bodies, including local
   initializers and lambda bodies. Member dispatch, omitted arguments,
   constructor initializer lists and calls in default arguments are
   outside this enumeration. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition site := (positive * list expr)%type.

Fixpoint expression_sites (e : expr) : list site :=
  match e with
  | ECall f es =>
    let nested := expression_sites f ++ flat_map expression_sites es in
    match f, es with
    | EFunction i, _ :: _ :: _ => (i, es) :: nested
    | _, _ => nested
    end
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ =>
      expression_sites a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b =>
      expression_sites a ++ expression_sites b
  | EBraced _ es | EList es => flat_map expression_sites es
  | ECond c a b => expression_sites c ++ expression_sites a ++ expression_sites b
  | ELambda _ _ _ body => statement_sites body
  | _ => []
  end
with statement_sites (s : stmt) : list site :=
  match s with
  | SSeq a b => statement_sites a ++ statement_sites b
  | SBlock a => statement_sites a
  | SExpr e | SBind _ _ e | SReturn (Some e) | SThrow (Some e) => expression_sites e
  | SDecl _ _ i => initializer_sites i
  | SReturnList es => flat_map expression_sites es
  | SIf _ head c a b =>
      statement_sites head ++ condition_sites c ++ statement_sites a ++ statement_sites b
  | SWhile c a => condition_sites c ++ statement_sites a
  | SFor head c e a => statement_sites head ++ expression_sites c ++ expression_sites e ++ statement_sites a
  | SForRange _ _ e a => expression_sites e ++ statement_sites a
  | SSwitch e gs => expression_sites e ++ flat_map (fun g => statement_sites (snd g)) gs
  | STry a hs => statement_sites a ++ flat_map (fun h => statement_sites (snd h)) hs
  | _ => []
  end
with initializer_sites (i : init) : list site :=
  match i with
  | INone => []
  | IEq e => expression_sites e
  | IParen es | IBrace es => flat_map expression_sites es
  end
with condition_sites (c : condition) : list site :=
  match c with CExpr e | CDecl _ _ e => expression_sites e end.

Definition body_sites (f : func) :=
  if at_heap_level f then [] else
    match fn_body f with Some s => statement_sites s | None => [] end.
Definition direct_calls := flat_map (fun fn => body_sites (snd fn)) kernel_functions.
Definition simple_site (p : site) := forallb simple_argument (snd p).
Definition read_calls := filter simple_site direct_calls.
Definition remaining_calls := filter (fun p => negb (simple_site p)) direct_calls.

Lemma site_partition : Permutation direct_calls (read_calls ++ remaining_calls).
Proof.
  unfold read_calls, remaining_calls. generalize direct_calls. intros calls.
  induction calls as [|p calls IH]; [constructor|].
  cbn [filter]. destruct (simple_site p); [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Theorem read_call_order : forall i es, In (i, es) read_calls ->
  forall platform call sc env order,
  let us := call_roles kernel_names kernel_global kernel_layout platform kernel_tables call sc env es in
  Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> forall d s,
    run (call i) d s =
    eval kernel_names kernel_global kernel_layout platform kernel_tables call sc env
      (ECall (EFunction i) es) d s.
Proof.
  intros i es Member platform call sc env order us Perm.
  unfold read_calls in Member. apply filter_In in Member as [_ Args].
  exact (simple_call_order _ _ _ _ _ _ _ _ _ _ Args order Perm).
Qed.

Lemma lookup_member : forall (fs : list (sym * func)) i f,
  table_lookup i fs = Some f -> In (i, f) fs.
Proof.
  induction fs as [|[j g] fs IH]; intros i f H; [discriminate|].
  cbn [table_lookup] in H. destruct (Pos.eqb_spec i j) as [->|Ne].
  - injection H as <-. now left.
  - right. now apply IH.
Qed.

Lemma public_calls_included : forall f, kernel_function entry_point = Some f ->
  incl (guards f) read_calls.
Proof.
  intros f H p Member. apply filter_In. split.
  - apply in_flat_map. exists (entry_point, f). split.
    + unfold kernel_function in H.
      destruct (table_lookup entry_point kernel_functions) as [g|] eqn:Found; [|discriminate].
      destruct (at_heap_level g); [discriminate|]. injection H as <-. now apply lookup_member.
    + change (In p (body_sites f)). injection H as <-.
      vm_compute in Member |- *. tauto.
  - destruct (check_guards _ H) as [_ All]. now apply forallb_forall with (x := p) in All.
Qed.
