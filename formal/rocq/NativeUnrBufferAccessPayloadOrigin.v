(* The same first-loss argument which bounds facts.size also identifies
   the proof parent at every recursive check, including paths that never
   reserve anything. *)
From Stdlib Require Import List String Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferDefinitions NativeUnrBufferCountOrigin NativeUnrBufferLexical
  NativeUnrBufferOperandOrigin NativeUnrBufferSelectorPointer NativeUnrBufferCounts.
From CppL Require NativeUnrBufferFirst.
Module First := NativeUnrBufferFirst.
Local Open Scope nat_scope.

Theorem proof_intact : forall i G sigma x, checking i -> owed i ->
  led i G (sigma,x) -> First.intact i x.
Proof.
  intros * Check Ow Run. destruct (First.intact_decidable i x) as [Ok|Bad]; [exact Ok|].
  destruct (first_loss_redirect _ _ Check Ow
      (First.first_failure _ _ _ _ _ Ow Run Bad (rt_refl _ _ _)))
    as (y & path & parent & _ & _ & point & after & a & q & h & _ & _ & _ & Guard & Change).
  exact (False_rect _ (protected_selector _ _ _ _ _ Check Ow Guard Change)).
Qed.

Theorem proof_slot : forall i target path parent, checking i -> owed i ->
  linear i target path -> proof_parameter (on_path path) parent -> argument_slot i parent.
Proof.
  intros * Check Ow [Along _] Param. refine (First.parent_intact _ _ _ _ Param).
  intros x (G & sigma & y & On). exact (proof_intact _ _ _ _ Check Ow (proj1 (Along _ _ On))).
Qed.
