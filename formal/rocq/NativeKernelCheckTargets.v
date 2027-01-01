(* The ordinary checker frame with its recursive and arithmetic
   destinations explicit. Branch selection, fuel and the operand clock
   are those of the source evaluator. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxDepth NativeKernelProgram NativeKernelInterface NativeKernelEvidence
  NativeKernelLogic NativeKernelDepth NativeKernelUnder NativeKernelChildCases NativeKernelChildDrive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition selected_call (E : platform) (check : list rv -> exec rv)
    (external : platform -> positive -> list rv -> exec rv) (i : positive) :=
  if Pos.eqb i 321 then check else
  if Pos.eqb i 465 || Pos.eqb i 318 then external E i else kernel E i.

Definition calls_system : (platform -> positive -> list rv -> exec rv) -> Prop :=
  ltac:(let T := eval unfold arithmetic_system_refines in arithmetic_system_refines in
        let lifted := eval pattern kernel in T in
        lazymatch lifted with ?f _ => exact f end).
Definition calls_checker : (platform -> positive -> list rv -> exec rv) -> Prop :=
  ltac:(let T := eval unfold refutes_refines in refutes_refines in
        let lifted := eval pattern kernel in T in
        lazymatch lifted with ?f _ => exact f end).

Definition checking_body E check external :=
  kernel_body E (selected_call E check external) 321.

Lemma direct_children : forall E j, under_below E j -> child_cases (kernel E 321) j.
Proof.
  intros E j IH e Bound ds L G H pc pl pa b c pd depth P N n.
  exact (IH ds L G H pc pl pa b c pd depth P e N n Bound).
Qed.

Lemma direct_case : forall E e,
  frame_case (checking_body E (kernel E 321) kernel) e -> under_case E e.
Proof.
  intros E e Body ds L G H pc pl pa b c pd depth P N n St Gb FP Ab Gc Fc Ac Dp.
  destruct (Body ds L G H pc pl pa b c pd depth P N n St Gb FP Ab Gc Fc Ac Dp)
    as (o & (d & End) & Post).
  apply wp_enter. exists o. split;[|exact Post].
  exists d. intros k Le.
  assert (Pres : forall j args, follows (fun _ => True) k k
    (selected_call E (kernel E 321) kernel j args) (kernel E j args)).
  { intros j args. unfold selected_call. destruct (Pos.eqb_spec j 321) as [->|].
    - exact (kernel_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I)
        k k 321 args (le_n k)).
    - destruct (Pos.eqb j 465 || Pos.eqb j 318); exact (kernel_follows E (fun _ => True)
        (fun _ _ _ _ _ => I) (fun _ _ => I) k k j args (le_n k)). }
  pose proof (kernel_body_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I)
    k k _ _ 321 [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd;
       RVal (VInt (KU 32) (Z.of_nat depth))] (le_n k) Pres (State N n)) as Transfer.
  unfold checking_body in End. rewrite (End k Le) in Transfer.
  destruct o;[exact Transfer|exact (proj1 Transfer)|exact Transfer|exact Transfer].
Qed.

Ltac enter_checked :=
  lazymatch goal with
  | |- wp (checking_body ?E ?child ?external ?args) ?Q ?X ?s =>
      let body := residual_body E (selected_call E child external) 321%positive args in
      change (wp body Q X s)
  end.
