(* In the captured program every operand of std::swap is a
   subscript. Carry its exact final path component through both
   operand orders, including string, span and map dispatch. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeKernelProgram NativeUnrMachine
  NativeUnrMarks NativeCxxOrder NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferPushText.
From CppL Require NativeUnrArgumentPositions NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Args := NativeUnrArgumentPositions.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation run_expr :=
  (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).

Lemma ordinary_operands : forall sc env,
  Text.object_class marks sc env (EId "operands" []) = None /\
  table_here marks sc (EId "operands" []) = false.
Proof.
  intros *; split.
  - cbn [Text.object_class]. destruct (assoc "operands" env) as [[| | | |]|]; try reflexivity.
    all: destruct (declared_class _ _ _) as [c|] eqn:Found; [|reflexivity];
      destruct (proj2 (local_objects _ _ _ Found)) as [E|[E|[E|[]]]]; discriminate.
  - vm_compute. reflexivity.
Qed.

Section Checking.
Context {review : traversal} {watch : monitor}.

Definition yields_index (m : L.prog rv) :=
  forall K k, (forall v, exchange_operand v -> scoped K closed (k v)) -> scoped K closed (m k).

Lemma index_result : forall K k p n, swap_home (root p) ->
  (forall v, exchange_operand v -> scoped K closed (k v)) ->
  scoped K closed (L.part p (PIdx n) (fun q => k (RLoc q))).
Proof.
  intros * Home Ret g. apply Ret. intros _. split; [|exact Home]. exists (NativeCxxValue.path p),(PIdx n).
  split; [reflexivity|left; now exists n].
Qed.

Lemma sequence_result : ordinary_swaps = true -> forall r i, yields_index (L.subscript r i).
Proof.
  intros Plain r i K k Ret.
  assert (Any : forall a, swap_home a).
  { destruct review; first [discriminate|exact (fun _ => I)]. } unfold L.subscript,L.sequel,L.given.
  destruct (index_value i) as [n|]; [|exact I]. unfold L.done.
  destruct r as [v|p|p]; [|apply load_scope; intros v|apply load_scope; intros v].
  all: destruct v; try exact I;
    repeat match goal with
    | |- context [Nat.ltb ?n ?limit] => destruct (Nat.ltb n limit)
    | |- context [String.get ?n ?s] => destruct (String.get n s)
    end; first [exact I|apply Ret; exact I|apply index_result; [apply Any|exact Ret]].
Qed.

Lemma map_result : forall layout o p key, swap_home (root p) ->
  yields_index (L.map_subscript layout (Text.map_order (functors kernel_tables) o) p key).
Proof.
  intros layout o p key Home K k Ret. unfold L.map_subscript,L.sequel.
  apply read_map. intros order kt vt rows Seen Source.
  apply given_scope. intro. apply position_scope; [apply order_scope|]. intro pair.
  assert (Field : forall g, scoped K closed
    (k (RLoc (NativeCxxValue.member (extend g p (PRow (fst pair))) s_second)))).
  { intros g. apply Ret. intros _. split; [|exact Home]. eexists _,(PField s_second). split; [reflexivity|now right]. }
  destruct (snd pair); [exact Field|].
  apply given_scope. intro. cbn [L.acquire L.store scoped].
  left. split; [apply Container|exact Field].
  - apply checked_store; [intro;exact Seen|exact I].
  - exists rows. exact Source.
Qed.

Lemma any_result : ordinary_swaps = true -> forall layout r v,
  yields_index (Text.index_any layout (functors kernel_tables) r (RVal v)).
Proof.
  intros Plain layout r v K k Ret. unfold Text.index_any,L.sequel. apply read_scope.
  assert (Seq : forall obj, scoped K closed (L.subscript obj v k))
    by (intros; apply sequence_result; assumption).
  intro got. destruct got; try apply Seq.
  destruct order, r; first [exact I|apply Seq|idtac].
  all: apply obtain_scope; intro; unfold Text.with_order,L.sequel; apply as_map_scope;
    intro; apply map_result;
    [destruct review; first [discriminate|exact I]|exact Ret].
Qed.

Lemma index_operand : ordinary_swaps = true -> forall sc env e, swap_index e = true -> yields_index (run_expr sc env e).
Proof.
  intros PlainSwaps sc env e Test. unfold swap_index in Test.
  repeat lazymatch type of Test with
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate Test end.
  destruct (ordinary_operands sc env) as [Plain Untabled].
  intros K k Ret. cbn [Text.eval]. rewrite Plain,Untabled.
  unfold L.sequel. apply variable_scope. intro. apply given_scope. intro.
  apply any_result; assumption.
Qed.

Lemma indexed_roles : ordinary_swaps = true -> forall sc env skip still es,
  forallb swap_index es = true ->
  Forall (fun u => yields_index (L.act u)) (Text.roles_in skip still (run_expr sc env) es).
Proof.
  intros Plain sc env skip still es. induction es as [|e es IH]; [constructor|].
  cbn [forallb Text.roles_in]. intros Good. apply andb_prop in Good as [E More].
  destruct (skip e); [now apply IH|]. constructor; [exact (index_operand Plain _ _ _ E)|now apply IH].
Qed.

Lemma arguments_indexed : forall i rs, Args.positions (fun _ => exchange_operand) i rs ->
  Forall exchange_operand rs.
Proof.
  intros i rs. revert i. induction rs as [|r rs IH]; [constructor|].
  intros i [R Rest]. constructor; [exact R|exact (IH _ Rest)].
Qed.

Theorem exchange_scope : forall sc env skip still es ts, ordinary_swaps && forallb swap_index es = true ->
  respects (L.operands false (Text.roles_in skip still (run_expr sc env) es)
    (Text.library_function kernel_layout "std::swap" ts)).
Proof.
  intros * Good K k Ret. apply andb_prop in Good as [Plain Good].
  refine (Args.operand_positions (fun _ => exchange_operand) (scoped K closed)
    _ _ _ _ _ I (fun _ Check => Check) (fun _ Check => Check) _ _).
  - intros i u Here. apply indexed_in in Here as [_ At].
    exact (proj1 (Forall_forall _ _) (indexed_roles Plain sc env skip still es Good) u
      (nth_error_In _ _ At) K).
  - intros rs _ Positions. apply free_scope; [intro; exact (arguments_indexed _ _ Positions)|exact Ret].
Qed.

End Checking.
