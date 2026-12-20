From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

(* Select the blocks belonging to a caller, keeping the residual
   reservations. Only a separate exhaustive check may discard the rest. *)
Fixpoint gather_grants ids (xs : grants) : option (grants * grants) :=
  match ids with
  | [] => Some ([],xs)
  | id::tail =>
      match take_grant id xs with
      | Some (b,rest) =>
          match gather_grants tail rest with
          | Some (taken,leftover) => Some ((id,b)::taken,leftover)
          | None => None
          end
      | None => None
      end
  end.

Theorem gather_partition : forall ids xs selected extra,
  gather_grants ids xs = Some (selected,extra) ->
  map fst selected = ids /\ Permutation xs (selected ++ extra).
Proof.
  induction ids as [|id tail IH]; intros xs selected extra Found.
  - injection Found as <- <-. split; reflexivity.
  - cbn [gather_grants] in Found.
    destruct (take_grant id xs) as [[b rest]|] eqn:Take; [|discriminate].
    destruct (gather_grants tail rest) as [[ys spare]|] eqn:Gather; [|discriminate].
    injection Found as <- <-. destruct (IH _ _ _ Gather) as [Names Parts].
    split; [cbn; now rewrite Names|].
    eapply Permutation_trans; [exact (take_perm _ _ _ _ Take)|]. now apply perm_skip.
Qed.

Theorem gather_complete : forall selected extra xs, NoDup (map fst xs) ->
  Permutation xs (selected ++ extra) ->
  exists leftover, gather_grants (map fst selected) xs = Some (selected,leftover) /\
    Permutation leftover extra.
Proof.
  induction selected as [|[id b] ys IH]; intros extra xs Keys Parts.
  - exists xs. auto.
  - cbn [app] in Parts.
    assert (Member : In (id,b) xs)
      by (eapply Permutation_in; [exact (Permutation_sym Parts)|now left]).
    destruct (take_member _ _ _ Keys Member) as [rest Take].
    assert (Rest : Permutation rest (ys ++ extra)).
    { exact (Permutation_cons_inv (Permutation_trans (Permutation_sym (take_perm _ _ _ _ Take)) Parts)). }
    destruct (IH _ _ (proj2 (take_unique _ _ _ _ Keys Take)) Rest) as [out [Get Perm]].
    exists out. split; [|exact Perm]. cbn [map fst gather_grants]. now rewrite Take,Get.
Qed.

Lemma gathered_keys : forall ids xs selected extra, NoDup (map fst xs) ->
  gather_grants ids xs = Some (selected,extra) ->
  NoDup (ids ++ map fst extra).
Proof.
  intros * Keys Found. destruct (gather_partition _ _ _ _ Found) as [<- Perm].
  rewrite <- map_app. exact (Permutation_NoDup (Permutation_map fst Perm) Keys).
Qed.

Definition exhaust_grants ids xs :=
  match gather_grants ids xs with Some (selected,[]) => Some selected | _ => None end.

Theorem exhaustive_iff : forall ids xs selected, NoDup (map fst xs) ->
  (exhaust_grants ids xs = Some selected <-> map fst selected = ids /\ Permutation xs selected).
Proof.
  intros * Keys. split.
  - unfold exhaust_grants. destruct (gather_grants ids xs) as [[ys [|z rest]]|] eqn:Get;
      try discriminate. intros Found. injection Found as ->.
    destruct (gather_partition _ _ _ _ Get) as [Names Perm]. now rewrite app_nil_r in Perm.
  - intros [<- Parts]. assert (Whole : Permutation xs (selected ++ [])) by now rewrite app_nil_r.
    destruct (gather_complete _ _ _ Keys Whole) as [leftover [Get Perm]].
    apply Permutation_sym, Permutation_nil in Perm. subst leftover. unfold exhaust_grants. now rewrite Get.
Qed.

Corollary missing_count : forall ids xs, NoDup (map fst xs) ->
  length ids <> length xs -> exhaust_grants ids xs = None.
Proof.
  intros * Keys Diff. destruct (exhaust_grants ids xs) as [ys|] eqn:Get; [|reflexivity].
  apply (proj1 (exhaustive_iff _ _ _ Keys)) in Get as [<- Perm].
  exfalso. apply Diff. rewrite length_map. now apply Permutation_length, Permutation_sym.
Qed.

Corollary ticket_repeated : forall ids xs, NoDup (map fst xs) ->
  ~ NoDup ids -> gather_grants ids xs = None.
Proof.
  intros * Keys Dup. destruct (gather_grants ids xs) as [[ys extra]|] eqn:Found; [|reflexivity].
  pose proof (gathered_keys _ _ _ _ Keys Found) as Clean.
  exfalso. apply Dup. clear - Clean. induction ids as [|id ids IH]; [constructor|].
  inversion Clean as [|? ? Fresh Nd]. constructor; [intro InIds; apply Fresh; apply in_or_app; now left|now apply IH].
Qed.
