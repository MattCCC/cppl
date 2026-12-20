From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelAdjacentReferences.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Scan.
Variable N : names.
Variable sc : scope.

Definition plain_value p :=
  negb (is_reference (par_type p)) &&
  match resolved N sc (par_type p) with
  | Some RSpan | None => false
  | Some _ => true
  end.

Lemma plain_value_exact : forall p,
  plain_value p = true <->
  is_reference (par_type p) = false /\
  exists ty, resolved N sc (par_type p) = Some ty /\ ty <> RSpan.
Proof.
  intros p. unfold plain_value. rewrite andb_true_iff, negb_true_iff.
  destruct (resolved N sc (par_type p)) as [ty|].
  - assert (H : (exists u, Some ty = Some u /\ u <> RSpan) <-> ty <> RSpan).
    { split; [intros [u [Eq Other]]; now injection Eq as ->|intros; now exists ty]. }
    rewrite H. destruct ty; intuition congruence.
  - split; [intros [_ H]; discriminate|intros [_ [u [H _]]]; discriminate].
Qed.

Fixpoint scan_value (ps : list param) : option nat :=
  match ps with
  | [] => None
  | p::rest =>
    if resolved_ref N sc p then option_map S (scan_value rest)
    else if plain_value p && forallb (resolved_ref N sc) rest then Some 0 else None
  end.

Theorem scan_value_exact : forall ps j, scan_value ps = Some j <->
  exists l p r, ps = l ++ p::r /\ j = length l /\ plain_value p = true /\
    forallb (resolved_ref N sc) l = true /\ forallb (resolved_ref N sc) r = true.
Proof.
  induction ps as [|a ps IH]; intros j.
  - split; [discriminate|intros ([|u l] & p & r & H & _); discriminate].
  - cbn [scan_value]. split.
    + destruct (resolved_ref N sc a) eqn:A.
      * destruct (scan_value ps) as [n|] eqn:Scan; [|discriminate].
        intros Eq. injection Eq as <-. destruct (proj1 (IH n) eq_refl) as (l & p & r & -> & -> & P & L & R).
        exists (a::l),p,r. cbn [app length forallb]. rewrite A,L. auto.
      * destruct (plain_value a && forallb (resolved_ref N sc) ps) eqn:Test; [|discriminate].
        intros Eq. injection Eq as <-. apply andb_true_iff in Test as [P R].
        exists [],a,ps. auto.
    + intros ([|u l] & p & r & Eq & -> & P & L & R).
      * injection Eq as <- <-. pose proof (proj1 (plain_value_exact _) P) as [Plain _].
        unfold resolved_ref at 1. rewrite Plain. cbn [andb]. now rewrite P,R.
      * injection Eq as <- ->. apply andb_true_iff in L as [U L]. rewrite U.
        rewrite (proj2 (IH (length l)) ltac:(exists l,p,r; auto)). reflexivity.
Qed.
End Scan.

Definition cut_signature (f : func) :=
  Nat.leb 2 (length (fn_params f)) &&
  match scan_value kernel_names (scope_of f) (fn_params f) with
  | Some _ => true | None => false
  end.
Definition cut_candidates := filter (fun e => cut_signature (snd e)) executable_bodies.
Definition cut_first (f : func) :=
  match scan_value kernel_names (scope_of f) (fn_params f) with
  | Some O => true | _ => false
  end.
Definition cut_counts := (length cut_candidates,
  length (filter (fun e => cut_first (snd e)) cut_candidates)).
Definition reorder_candidate f := cut_signature f || adjacent_refs f.
Definition reorder_candidates := filter (fun e => reorder_candidate (snd e)) executable_bodies.
Definition combined_counts :=
  (length reorder_candidates, length (filter (fun e => adjacent_refs (snd e)) cut_candidates)).

Lemma combined_members : forall id f,
  In (id,f) reorder_candidates <-> In (id,f) cut_candidates \/ In (id,f) adjacent_bodies.
Proof.
  intros id f. unfold reorder_candidates, cut_candidates, adjacent_bodies.
  generalize executable_bodies. intros fs. rewrite !filter_In. cbn [snd].
  unfold reorder_candidate. rewrite orb_true_iff. tauto.
Qed.

Lemma cut_witness : forall id f,
  In (id,f) cut_candidates ->
  exists j, scan_value kernel_names (scope_of f) (fn_params f) = Some j /\
    2 <= length (fn_params f).
Proof.
  intros id f. unfold cut_candidates. generalize executable_bodies.
  intros fs Member. apply filter_In in Member as [_ Test].
  unfold cut_signature in Test. cbn [snd] in Test.
  apply andb_true_iff in Test as [Len Found]. apply Nat.leb_le in Len.
  destruct (scan_value _ _ _) as [j|]; [now exists j|discriminate].
Qed.

Example cut_inventory : cut_counts = (39,3).
Proof. vm_compute. reflexivity. Qed.

Example combined_inventory : combined_counts = (75,11).
Proof. vm_compute. reflexivity. Qed.
