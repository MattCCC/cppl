(* Instantiations for the ten direct calls that subscript an operand
   vector or the arguments of a term. The callee and depth in
   call_replayed are arbitrary. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition indexed_arguments id :=
  flat_map (fun fn => if Pos.eqb (fst fn) id then map snd (effect_calls (snd fn)) else [])
    relevant_functions.

Example indexed_counts :
  (length (indexed_arguments (arithmetic_function "normalize_primitive" 0)),
   length (indexed_arguments (float_term_function "normalize_float_primitive" 0)),
   length (indexed_arguments (context_function "type_of_impl" 0))) = (4,1,5).
Proof. vm_compute. reflexivity. Qed.

Ltac base_here :=
  match goal with B : forall x, memory x = memory _ -> vector_base _ _ _ x _ |- _ =>
    apply B; apply replay_memory end.

(* A name given up is a read, whatever the name is bound to: the element that
   normalize_primitive names `lhs` before the call needs no premise. *)
Lemma move_name_read : forall E sc env s x, assoc "std::move" env = None ->
  reads_here s (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env
    (ECall (EId "std::move" []) [EId x []])).
Proof.
  intros E sc env s x Free d t v Run. rewrite eval_call, Free in Run.
  cbn [roles_in drops_self] in Run.
  destruct (assoc x env) as [[ty p|ty p|g|ty|p]|] eqn:A.
  3: discriminate Run.
  all: change (chain (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env (EId x []))
    (fun r => NativeCxxMachine.ret (match r with RLoc p => RMove p | _ => r end)) d s =
    Some (Returned t v)) in Run.
  all: apply chain_returned in Run as (w & j & Arg & Result).
  all: injection Result as -> _.
  all: rewrite eval_name in Arg.
  all: destruct (String.eqb x "std::is_same_v"); [discriminate Arg|].
  all: exact (observes_name _ _ _ _ _ _ d s t j Arg).
Qed.

Ltac replay_indexed :=
  lazymatch goal with Site : In ?es (indexed_arguments ?id) |- _ =>
    let args := eval vm_compute in (indexed_arguments id) in
    change (In es args) in Site; cbn [In] in Site;
    repeat (destruct Site as [Site|Site]; [subst es|]); try contradiction
  end;
  apply replay_readers;
  repeat lazymatch goal with
    | |- Forall _ [] => constructor
    | |- Forall _ (_ :: _) => constructor
    end;
  first [lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (ECall (EId "std::move" []) [EId _ []]))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply move_name_read; assumption end
        | lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (ECall _ _))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply move_index_read; [assumption | base_here] end
        | lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (EIndex _ _))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply vector_index_read; [base_here | reflexivity] end
        | lazymatch goal with |- reads_here ?s (act (fact_arg ?E ?sc ?env ?e)) =>
            intros d t v H; exact (guard_observation E sc env e eq_refl d s t v H) end].

Theorem normalize_indices : forall E f env s ty p T vs es,
  In es (indexed_arguments (arithmetic_function "normalize_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  fetch (memory s) p = Some (VVec T vs) ->
  assoc "std::move" env = None -> call_replayed E f env es s.
Proof.
  intros E f env s ty p T vs es Site B F Move.
  assert (Base : forall x, memory x = memory s -> vector_base E (scope_of f) env x (EId "operands" []))
    by (intros x Mx; apply (operands_base E _ env x ty p T vs B); rewrite Mx; exact F).
  replay_indexed.
Qed.

(* normalize_indices asks nothing of `lhs`. What follows shows the binding the
   text gives it: the declaration `Term& lhs = operands[z];` hands the rest of
   its block the environment with `lhs` bound to the element, in the same
   state, and normalize_named states the call in that environment. *)
Section Declared.
Variable E : platform.
Variables (sc : scope) (env : environment) (s : state).
Variables (kind : result_kind) (current : option exception_kind).
Local Abbreviation evaluate := (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env).

(* An element of a represented vector is an object: indexing gives its place. *)
Lemma vector_index_place : forall a z, vector_base E sc env s a ->
  forall d t r, evaluate (EIndex a (EInt z SufNone)) d s = Some (Returned t r) ->
  t = s /\ exists q, r = RLoc q.
Proof.
  intros a z Base d t r Run.
  split; [exact (vector_index_read E sc env s a (EInt z SufNone) Base eq_refl d t r Run)|].
  destruct Base as (p & ty & vs & Base & F).
  rewrite eval_index in Run. unfold chain at 1 in Run. rewrite Base in Run.
  apply chain_returned in Run as (w & j & Arg & Access).
  pose proof (guard_observation E sc env (EInt z SufNone) eq_refl d s w j Arg) as Eq. subst w.
  unfold index_any in Access. unfold chain at 1 in Access.
  assert (Reader : read (RLoc p) d s = Some (Returned s (VVec ty vs)))
    by (unfold read, load; rewrite F; reflexivity).
  rewrite Reader in Access.
  apply chain_returned in Access as (w & n & Read & Sub).
  rewrite (observes_read _ _ _ _ _ Read) in Sub.
  unfold subscript in Sub. apply chain_returned in Sub as (w' & m & Index & Rest).
  destruct (NativeCxxMachine.index_value n); [|discriminate Index]. injection Index as <- _.
  unfold chain at 1 in Rest. change (load p d s) with (read (RLoc p) d s) in Rest. rewrite Reader in Rest.
  destruct (Nat.ltb m (List.length vs)); [|discriminate Rest].
  apply chain_returned in Rest as (w'' & q & Part & Result).
  injection Result as _ <-. now exists q.
Qed.

(* A reference bound to an object: no cell, no step, the object's place. *)
Lemma bound_location : forall A u q (k : place -> exec A) d t c,
  bind_reference E kernel_layout u (RLoc q) k d s = Some (Returned t c) -> k q d s = Some (Returned t c).
Proof.
  intros A u q k d t c H. unfold bind_reference in H.
  destruct u.
  all: lazymatch type of H with
    | chain _ _ _ _ = _ =>
        apply chain_returned in H as (w & v & Peek & Rest);
        unfold peek in Peek; destruct (fetch (memory s) q); [|discriminate Peek];
        injection Peek as <- <-;
        match type of Rest with (if ?b then _ else _) _ _ = _ => destruct b end;
        [exact Rest|discriminate Rest]
    | _ => exact H end.
Qed.

(* The declaration of a reference from an expression: the expression, then the binding. *)
Lemma reference_declared : forall t x e (k : environment -> exec control) d u c,
  is_reference t = true -> (forall a ps r body, e <> ELambda a ps r body) ->
  exec_stmt kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc kind current env
    (SDecl t x (IEq e)) k d s = Some (Returned u c) ->
  exists w r, evaluate e d s = Some (Returned w r) /\
    declare kernel_names kernel_layout E sc t x r env k d w = Some (Returned u c).
Proof.
  intros t x e k d u c Ref Plain Run. rewrite exec_declaration in Run.
  assert (Eq : plain_declaration kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
      sc env k t x (IEq e) d s = Some (Returned u c)).
  { destruct e; first [exact Run | exfalso; eapply Plain; reflexivity]. }
  clear Run. unfold plain_declaration in Eq. rewrite Ref in Eq.
  apply chain_returned in Eq as (w & r & Arg & Decl). exists w, r. split; [exact Arg|exact Decl].
Qed.

Lemma declare_reference : forall A t x r (k : environment -> exec A), is_reference t = true ->
  declare kernel_names kernel_layout E sc t x r env k =
  match resolved kernel_names sc t with
  | None => undefined
  | Some u => bind_reference E kernel_layout u r (fun p => k ((x, BRef u p) :: env))
  end.
Proof. intros A t x r k Ref. unfold declare. rewrite Ref. reflexivity. Qed.

Lemma declared_location : forall t x q (k : environment -> exec control) d u c,
  is_reference t = true ->
  declare kernel_names kernel_layout E sc t x (RLoc q) env k d s = Some (Returned u c) ->
  exists v, k ((x, BRef v q) :: env) d s = Some (Returned u c).
Proof.
  intros t x q k d u c Ref Decl. rewrite (declare_reference control t x (RLoc q) k Ref) in Decl.
  destruct (resolved kernel_names sc t) as [v|].
  - exists v. exact (bound_location control v q (fun p => k ((x, BRef v p) :: env)) d u c Decl).
  - exfalso. clear - Decl. unfold undefined in Decl. discriminate Decl.
Qed.

(* The declaration of the text. *)
Definition names_operand z :=
  SDecl (TyRef (TyName "Term" [])) "lhs" (IEq (EIndex (EId "operands" []) (EInt z SufNone))).

Lemma lhs_declared : forall z ty p T vs (k : environment -> exec control) d t c,
  assoc "operands" env = Some (BObj ty p) ->
  fetch (memory s) p = Some (VVec T vs) ->
  exec_stmt kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc kind current env
    (names_operand z) k d s = Some (Returned t c) ->
  exists u q, evaluate (EIndex (EId "operands" []) (EInt z SufNone)) d s = Some (Returned s (RLoc q)) /\
    k (("lhs", BRef u q) :: env) d s = Some (Returned t c).
Proof.
  intros z ty p T vs k d t c B F Run. unfold names_operand in Run.
  apply reference_declared in Run as (w & r & Arg & Decl); [|reflexivity|discriminate].
  destruct (vector_index_place (EId "operands" []) z
    (operands_base E sc env s ty p T vs B F) d w r Arg) as [-> [q ->]].
  apply declared_location in Decl as [u Bound]; [|reflexivity].
  exists u, q. split; [exact Arg|exact Bound].
Qed.
End Declared.

(* Where the text declares `lhs` before a call: the index it names and the
   arguments of the calls of the statement that follows. *)
Definition operand_index (e : expr) : option Z :=
  match e with
  | EIndex a j =>
      match a, j with
      | EId o [], EInt z SufNone => if String.eqb o "operands" then Some z else None
      | _, _ => None
      end
  | _ => None
  end.
Definition named_index (s : stmt) : option Z :=
  match s with
  | SDecl (TyRef (TyName n [])) x (IEq e) =>
      if String.eqb n "Term" && String.eqb x "lhs" then operand_index e else None
  | _ => None
  end.
Fixpoint named_in (s : stmt) : list (Z * list expr) :=
  match s with
  | SSeq a b =>
      match named_index a with
      | Some z => map (fun p => (z, snd p)) (statement_sites b)
      | None => named_in a ++ named_in b
      end
  | SBlock a => named_in a
  | SIf _ head _ a b => named_in head ++ named_in a ++ named_in b
  | SWhile _ a => named_in a
  | SFor head _ _ a => named_in head ++ named_in a
  | SForRange _ _ _ a => named_in a
  | SSwitch _ gs => flat_map (fun g => named_in (snd g)) gs
  | STry a hs => named_in a ++ flat_map (fun h => named_in (snd h)) hs
  | _ => []
  end.
Definition named_calls id :=
  flat_map (fun fn => if Pos.eqb (fst fn) id
    then match fn_body (snd fn) with Some s => named_in s | None => [] end else [])
    kernel_functions.

(* Every call of normalize_primitive that subscripts its operands follows such
   a declaration, of the first or the second operand. *)
Example named_arguments :
  named_calls (arithmetic_function "normalize_primitive" 0) =
  combine [0; 1; 1; 0]%Z (indexed_arguments (arithmetic_function "normalize_primitive" 0)).
Proof. vm_compute. reflexivity. Qed.

Theorem normalize_named : forall E f env s ty p T vs z es kind current
    (k : environment -> exec control) d t c,
  In (z, es) (named_calls (arithmetic_function "normalize_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  fetch (memory s) p = Some (VVec T vs) ->
  assoc "std::move" env = None ->
  exec_stmt kernel_names kernel_global kernel_layout E kernel_tables (kernel E) (scope_of f) kind current env
    (names_operand z) k d s = Some (Returned t c) ->
  exists u q,
    eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) (scope_of f) env
      (EIndex (EId "operands" []) (EInt z SufNone)) d s = Some (Returned s (RLoc q)) /\
    k (("lhs", BRef u q) :: env) d s = Some (Returned t c) /\
    call_replayed E f (("lhs", BRef u q) :: env) es s.
Proof.
  intros * Site B F Move Run.
  destruct (lhs_declared E (scope_of f) env s kind current z ty p T vs k d t c B F Run)
    as (u & q & Element & Bound).
  exists u, q. split; [exact Element|]. split; [exact Bound|].
  apply (normalize_indices E f (("lhs", BRef u q) :: env) s ty p T vs es);
    [|exact B|exact F|exact Move].
  rewrite named_arguments in Site. exact (in_combine_r _ _ _ _ Site).
Qed.

Theorem float_indices : forall E f env s ty p T vs es,
  In es (indexed_arguments (float_term_function "normalize_float_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  fetch (memory s) p = Some (VVec T vs) -> call_replayed E f env es s.
Proof.
  intros E f env s ty p T vs es Site B F.
  assert (Base : forall x, memory x = memory s -> vector_base E (scope_of f) env x (EId "operands" []))
    by (intros x Mx; apply (operands_base E _ env x ty p T vs B); rewrite Mx; exact F).
  replay_indexed.
Qed.

Theorem type_indices : forall E f env s ty p T vs es,
  In es (indexed_arguments (context_function "type_of_impl" 0)) ->
  assoc "node" env = Some (BRef ty p) ->
  fetch (memory s) (member p F_arguments) = Some (VVec T vs) -> call_replayed E f env es s.
Proof.
  intros E f env s ty p T vs es Site B F.
  assert (Base : forall x, memory x = memory s -> vector_base E (scope_of f) env x (EMember (EId "node" []) "arguments"))
    by (intros x Mx; apply (arguments_base E _ env x ty p T vs B); rewrite Mx; exact F).
  replay_indexed.
Qed.

Example stale_vector_is_not_a_base : forall E sc,
  let p := Place 0 (Some 1) [] in
  let env := [("operands", BObj RAny p)] in
  let s := State [(0, Cell 2 (VVec RAny []))] 1 in
  ~ vector_base E sc env s (EId "operands" []).
Proof.
  intros E sc p env s (q & T & vs & Read & F).
  specialize (Read 0). change (Some (Returned s (RLoc p)) = Some (Returned s (RLoc q))) in Read.
  injection Read as Eq. subst q. discriminate F.
Qed.
