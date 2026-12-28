From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* The recursive calls of both overloads of shift and instantiate
   use the same group selector. A call outside this set keeps the
   interpreter. Only a strictly smaller height can enter a child. *)
Definition walk_body := grouping -> (positive -> list rv -> exec rv) -> rv -> rv -> rv -> exec rv.

(* Substitute only direct calls to the traversals, retaining the actual
   interpreter for member dispatch and the library primitives. *)
Ltac extract_walk E i :=
  let src := constr:(fun a b c => kernel_body E (kernel E) i [a; b; c]) in
  let t := eval residual in src in
  let s := constr:(kernel E (here "shift" 0)) in
  let p := constr:(kernel E (here "shift" 1)) in
  let a := constr:(kernel E (here "instantiate" 0)) in
  let q := constr:(kernel E (here "instantiate" 1)) in
  let grouped := eval pattern (@among rv), s, p, a, q in t in
  lazymatch grouped with
  | ?f _ _ _ _ _ =>
      exact (fun group call => f group (call (here "shift" 0)) (call (here "shift" 1))
        (call (here "instantiate" 0)) (call (here "instantiate" 1)))
  end.

Definition term_shift (E : platform) : walk_body := ltac:(extract_walk E (here "shift" 0)).
Definition prop_shift (E : platform) : walk_body := ltac:(extract_walk E (here "shift" 1)).
Definition term_inst (E : platform) : walk_body := ltac:(extract_walk E (here "instantiate" 0)).
Definition prop_inst (E : platform) : walk_body := ltac:(extract_walk E (here "instantiate" 1)).

Definition walk_for (E : platform) i : option walk_body :=
  if Pos.eqb i (here "shift" 0) then Some (term_shift E) else
  if Pos.eqb i (here "shift" 1) then Some (prop_shift E) else
  if Pos.eqb i (here "instantiate" 0) then Some (term_inst E) else
  if Pos.eqb i (here "instantiate" 1) then Some (prop_inst E) else None.

Theorem walk_source : forall E i body, walk_for E i = Some body ->
  forall a b c, body (@among rv) (kernel E) a b c = kernel_body E (kernel E) i [a; b; c].
Proof.
  intros E i body. unfold walk_for.
  repeat match goal with
  | |- context [if Pos.eqb i ?x then _ else _] =>
    destruct (Pos.eqb_spec i x) as [->|]; [intros H; injection H as <-; intros; reflexivity|]
  end. discriminate.
Qed.

Definition walk_step E pick child i args :=
  match walk_for E i with
  | Some f => match args with
              | [a; b; c] => f (table_group pick) child a b c
              | _ => undefined
              end
  | None => kernel E i args
  end.

Fixpoint walks (E : platform) (pick : selection) (height : nat) : positive -> list rv -> exec rv :=
  match height with
  | O => fun _ _ => diverge
  | S h => walk_step E pick (walks E pick h)
  end.

Example short_walk : forall E pick h x y,
  walks E pick (S h) (here "shift" 1) [x; y] = undefined.
Proof. reflexivity. Qed.

Fixpoint walk_size (P : prop) :=
  match P with
  | PEq _ x y => S (term_size x + term_size y)
  | PAll _ p | PEx _ p => S (walk_size p)
  | PImp p q | PAnd p q | POr p q => S (walk_size p + walk_size q)
  | PFalse => 1
  end.

#[export] Hint Extern 2 (walk_size _ < _) => cbn [walk_size] in *; lia : kernel_specs.
#[export] Hint Extern 2 (walk_size _ + _ < _) => cbn [walk_size] in *; lia : kernel_specs.
#[export] Hint Extern 2 (term_size _ + _ < _) => cbn [walk_size] in *; size_tac : kernel_specs.
#[export] Hint Extern 2 (term_size _ < _) => cbn [walk_size] in *; size_tac : kernel_specs.

Ltac enter_walk :=
  lazymatch goal with
  | |- pure (walks ?E ?pick (S ?h) ?i ?args) ?M ?n ?P ?X =>
    let body := eval lazy beta iota zeta delta [walk_step walk_for Pos.eqb term_shift prop_shift term_inst prop_inst table_group] in
      (walk_step E pick (walks E pick h) i args) in
    lazymatch body with context [selected pick _ _] => change (pure body M n P X) end
  end.

(* The indexed operands return places. Their generations are known
   only after evaluating them. Prove each operand safe on its own,
   then consume the tuple once with those exact places still in scope. *)
Ltac independent_arguments :=
  lazymatch goal with
  | |- wp (selected _ _ _) _ _ _ =>
      eapply (choose_arguments _ _ only_allocation);
      [repeat lazymatch goal with |- Forall _ [] => apply Forall_nil | |- Forall _ (_ :: _) => apply Forall_cons end;
         unfold argument_contract; later_row; cbn [act]; unfold pure
      |reflexivity
      |idtac
      |intros ? ? ? ?; cbv beta iota]
  | |- feed _ _ _ [] _ => later_row; cbn [spread]
  | |- feed _ _ _ (Operand _ (NativeCxxMachine.ret _) [] :: _) _ => apply feed_known
  | |- feed _ _ _ (_ :: _) _ => later_row; cbn [act]; unfold pure
  | |- returns _ _ (fun _ => True) _ _ => leave; exact Logic.I
  | |- returns _ _ (fun _ => feed _ _ _ _ _) _ _ => leave; cbv beta
  | |- returns _ _ only_allocation _ _ => leave; assumption
  | |- _ <= _ /\ _ => split; [lia | cbv beta]
  | |- True => exact Logic.I
  | |- only_allocation _ => assumption
  end.

Ltac walk_order :=
  lazymatch goal with
  | |- wp (walks _ _ _ _ _) _ _ _ =>
      try match goal with H : fits_index ?i |- context [(Z.of_nat ?i mod 4294967296)%Z] =>
        rewrite (Z.mod_small (Z.of_nat i) 4294967296 ltac:(split; [lia|exact H])) end;
      try change (VInt (KU 32) 0) with (V_index 0);
      eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shapes | cbv beta; intros]
  | |- wp (selected _ _ _) _ _ _ =>
      first [lazymatch goal with
             | |- wp (selected _ [_;_; Operand Name _ _] _) _ _ _ => independent_arguments
             end
            | apply selected_single;
             [solve [at_most_one] | cbv beta iota zeta delta [in_turn spread act]]
            | lazymatch goal with
              | |- wp (selected _ [Operand _ (NativeCxxMachine.ret _) _; _; _] _) _ _ _ =>
                  apply insert_first
              | _ => apply selected_branches
              end]
  | |- branches _ _ _ _ _ _ =>
      cbn [branches each_split List.length List.app act put_result firstn skipn spread];
      repeat lazymatch goal with
      | |- _ /\ _ => split
      | |- True => exact Logic.I
      end
  end.

Ltac walk_step_once :=
  lazymatch goal with
  | |- wp (walks _ _ _ _ _) _ _ _ => walk_order
  | |- wp (selected _ _ _) _ _ _ => walk_order
  | |- branches _ _ _ _ _ _ => walk_order
  | |- wp _ _ _ _ /\ _ => split
  | |- True => exact Logic.I
  | |- feed _ _ _ _ _ => independent_arguments
  | |- returns _ _ _ _ _ => first [independent_arguments | step]
  | _ => step
  end.

Ltac walk_steps :=
  repeat (repeat walk_step_once; try (split_if; try (exfalso; congruence))).

Ltac walk_collected :=
  lazymatch goal with
  | |- forall (j : nat), _ =>
      let V := fresh "V" in
      intros ? ? ? ? ? ? V ? ? ? ? ? ? ? ?; walk_steps; first [solve [overflowed] |
      lazymatch goal with HV : forall y g n, _ |- _ => eapply HV; [eassumption | assumption | lia] end ]
  | |- forall (ys : list _), _ =>
      let Cs := fresh "Cs" in let Ly := fresh "Ly" in
      intros ? ? ? Cs ? Ly ?; rewrite ?Ly in *; walk_steps; try (evaluate_units; walk_steps); first [ solve [overflowed] |
      open_arguments Cs; known_bounds; leave; eexists; split;
        [autorewrite with substitutions; rewrite ?Cs; known_parts; reflexivity | split; [tree_tac | fits_tac]] ]
  end.
