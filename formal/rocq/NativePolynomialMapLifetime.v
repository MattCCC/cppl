(* Operational refinement of Reader::accumulate's map mutation. The existing
   generic ordered-map model supplies allocation stamps, stable references and
   erase semantics. The factor comparator uses structural equality and the
   existing factor order. A proof that the native C++ comparator implements
   that order on every admitted object is still a separate obligation. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Normalize NativeExecution NativeContainers
  NativePolynomialExecution NativePolynomialSource.
From CppL Require Export NativeFactorMap.
Import ListNotations.
Local Open Scope Z_scope.

Definition accumulate_node modulus := factor_mutate (coefficient_add modulus).

(* The native try_emplace always supplies a live iterator, including when
   the key was already present. Both the write and optional erase occur
   before the size test, and the erased iterator is never used again. *)
Theorem accumulate_node_defined : forall modulus max_terms k c failure m,
  accumulate_node modulus max_terms k c failure m <> Undefined.
Proof. intros. apply factor_mutate_defined. Qed.
Theorem accumulate_node_exception_atomic : forall modulus max_terms k c failure m n ex,
  accumulate_node modulus max_terms k c failure m = Raised n ex -> n=m.
Proof. intros. eapply factor_mutate_exception_atomic; exact H. Qed.
Theorem accumulate_commit_value : forall max_terms m k c n status,
  accumulate_commit max_terms m k c = Returned n status ->
  factor_value n k = (if c =? 0 then None else Some c) /\ status = accumulate_limit max_terms n.
Proof.
  intros max_terms m k c n status E. unfold accumulate_commit in E.
  destruct (c =? 0); inversion E; subst; split; try reflexivity;
    auto using factor_remove_value,factor_write_value.
Qed.
Theorem accumulate_commit_other : forall max_terms m k q c n status,
  q <> k -> accumulate_commit max_terms m k c = Returned n status -> factor_value n q = factor_value m q.
Proof.
  intros max_terms m k q c n status N E. unfold accumulate_commit in E.
  destruct (c =? 0); inversion E; subst;
    rewrite ?factor_remove_other, factor_write_other by exact N; reflexivity.
Qed.
Theorem accumulate_node_success : forall modulus max_terms k c failure m n,
  coefficient_modulus modulus ->
  accumulate_node modulus max_terms k c failure m = Returned n AccumulateOK ->
  let old := match factor_value m k with Some v => v | None => 0 end in
  let exact := (old+c) mod modulus in
  factor_value n k = (if exact =? 0 then None else Some exact) /\
  (forall q, q <> k -> factor_value n q = factor_value m q) /\
  (factor_count n <= max_terms)%nat.
Proof.
  intros modulus max_terms k c failure m n M E. cbn beta zeta.
  unfold accumulate_node, factor_mutate in E. destruct (factor_emplace k 0 failure m) as [t inserted|t ex| |] eqn:F; try discriminate.
  pose proof (factor_emplace_present m k failure t inserted F) as P.
  destruct (factor_borrow_present _ _ _ P) as [r [B Read]]. rewrite B,Read in E.
  destruct (coefficient_add modulus (match factor_value m k with Some v => v | None => 0 end) c) as [v|] eqn:V; [|discriminate].
  destruct (accumulate_commit_value _ _ _ _ _ _ E) as [C Limit].
  split.
  - apply coefficient_add_exact in V; [|exact M]. now rewrite <- V.
  - split.
    + intros q N. rewrite (accumulate_commit_other _ _ _ _ _ _ _ N E). eapply factor_emplace_other; eauto.
    + unfold accumulate_limit in Limit. destruct (Nat.leb (factor_count n) max_terms) eqn:S; [now apply Nat.leb_le|discriminate].
Qed.

(* The source gate uses the existing complete Reader fragment, not a second
   hand-maintained string for accumulate. Success identifies the exact map
   operation; the raw-source equality is not a compiler correctness proof. *)
Definition execute_accumulate_map_source rs fs es modulus max_terms k c f m :=
  if compile_polynomial_source rs fs es then Some (accumulate_node modulus max_terms k c f m) else None.
Theorem accumulate_map_source_defined : forall rs fs es modulus max_terms k c f m,
  execute_accumulate_map_source rs fs es modulus max_terms k c f m <> Some Undefined.
Proof.
  intros. unfold execute_accumulate_map_source. destruct (compile_polynomial_source rs fs es); [|discriminate].
  intro E. injection E as E. eapply accumulate_node_defined; exact E.
Qed.

Definition factor_fixture_empty : factor_map := @map_empty (list term) Z 0%nat.
Definition factor_fixture_one := factor_write factor_fixture_empty [Var 0%nat] 7.
Example accumulate_cancellation_erases_node :
  match accumulate_node 0 1 [Var 0%nat] (-7) None factor_fixture_one with
  | Returned n AccumulateOK => factor_value n [Var 0%nat] = None /\ factor_count n = 0%nat
  | _ => False end.
Proof. vm_compute. auto. Qed.
Example accumulate_rejects_intermediate_oversize :
  match accumulate_node 0 1 [Var 1%nat] 1 None factor_fixture_one with
  | Returned n AccumulateTermLimit => factor_count n = 2%nat
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example accumulate_allocation_failure_keeps_map :
  accumulate_node 0 1 [Var 1%nat] 1 (Some AllocationFailure) factor_fixture_one =
  Raised factor_fixture_one AllocationFailure.
Proof. vm_compute. reflexivity. Qed.
