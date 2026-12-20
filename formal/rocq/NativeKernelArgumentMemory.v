From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A move from an aggregate can change the source cell. A scalar move
   or a rejected fetch performs no store. *)
Definition safe_argument (s : state) (r : rv) : bool :=
  match r with
  | RVal _ | RLoc _ => true
  | RMove p => match fetch (memory s) p with
    | None | Some VMoved | Some (VUninit _) => true
    | Some v => is_scalar v
    end
  end.

Lemma loaded_scalar : forall d s p t v,
  safe_argument s (RMove p) = true ->
  load p d s = Some (Returned t v) -> is_scalar v = true.
Proof.
  intros * Safe Run. unfold load in Run. cbn [safe_argument] in Safe.
  destruct (fetch (memory s) p) as [x|]; [destruct x|]; try discriminate;
    injection Run as <- <-; assumption.
Qed.

Lemma argument_memory : forall E r d s,
  safe_argument s r = true -> forall t v, obtain E r d s = Some (Returned t v) ->
  memory t = memory s /\ next s <= next t.
Proof.
  intros E [a|p|p] d s Safe t v Run.
  - exact (still_obtain_value E a d s t v Run).
  - exact (still_obtain_copy E p d s t v Run).
  - cbn [obtain]. cbn [obtain] in Run. unfold chain in Run.
    destruct (load p d s) as [[u x| | |]|] eqn:Read; try discriminate.
    rewrite (loaded_scalar _ _ _ _ _ Safe Read) in Run.
    injection Run as <- <-. exact (still_load p d s u x Read).
Qed.

Theorem argument_kept : forall E layout ty r d s,
  ty <> RSpan -> below (next s) (memory s) -> safe_argument s r = true ->
  keeps_input (into E layout ty r) d s.
Proof.
  intros * NonSpan Bound Safe t v Run. rewrite into_plain in Run by assumption.
  unfold chain in Run. destruct (obtain E r d s) as [[u x| | |]|] eqn:First; try discriminate.
  destruct (argument_memory _ _ _ _ Safe _ _ First) as [U L].
  destruct (still_initialize E layout ty x d u t v Run) as [T R].
  rewrite T, U. split; [apply extends_refl|]. eapply below_later; [exact Bound|lia].
Qed.

Definition fits_clock s :=
  forallb (fun a => Nat.ltb (fst a) (next s)) (memory s).

Lemma fits_bound : forall s, fits_clock s = true -> below (next s) (memory s).
Proof.
  intros [M n]. unfold fits_clock. cbn. induction M as [|[a c] M IH]; intros Test.
  - apply below_nil.
  - apply andb_true_iff in Test as [Lt Good].
    apply below_cons; [now apply IH|now apply Nat.ltb_lt].
Qed.

Lemma bound_fits : forall s, below (next s) (memory s) -> fits_clock s = true.
Proof.
  intros s B. apply forallb_forall. intros [a c] Member. apply Nat.ltb_lt. cbn [fst].
  enough (Hit : exists x, lookup a (memory s) = Some x)
    by (destruct Hit as [x H]; exact (B _ _ H)).
  generalize Member. generalize (memory s). intros M.
  induction M as [|[b x] M IH]; cbn; intros H; [contradiction|].
  destruct (Nat.eqb a b) eqn:Eq; [now exists x|]. apply IH.
  destruct H as [Same|Tail]; [injection Same as -> _; now rewrite Nat.eqb_refl in Eq|assumption].
Qed.
