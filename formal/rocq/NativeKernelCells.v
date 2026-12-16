(* Running a function that changes an object of its caller in place. The object
   is a cell of the store, `lookup c M = Some _`; after a change the store is
   `update c _ M`, under the cells the function has made itself. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees
  NativeKernelLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma fetch_past_update : forall a c d p M, lookup a M = Some d -> root p <> a -> fetch (update a c M) p = fetch M p.
Proof.
  intros a c d p M Lk Ne. unfold fetch. rewrite (lookup_update a c (root p) M d Lk).
  destruct (Nat.eqb_spec (root p) a); [contradiction | reflexivity].
Qed.
Lemma fetch_cell_at : forall a g v q M, lookup a M = Some (Cell g v) -> fetch M (Place a (Some g) q) = path_get q v.
Proof. intros a g v q M H. unfold fetch, current. cbn [root version path]. rewrite H. cbn [generation contents]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma same_place_refl : forall p, same_place p p = true.
Proof. intros p. apply same_place_paths; reflexivity. Qed.
Lemma wp_iterators_differ : forall refuse p i j v (Q : state -> value -> Prop) E s,
  fetch (memory s) p = Some v -> Q s (VBool (negb (Nat.eqb i j))) -> wp (binary refuse BNe (VIter p i) (VIter p j)) Q E s.
Proof.
  intros refuse p i j v Q E s F H. unfold binary, equality. apply wp_chain. apply wp_chain. eapply wp_peek; [exact F|].
  apply wp_chain. eapply wp_peek; [exact F|]. rewrite same_place_refl. apply wp_ret. apply wp_ret. exact H.
Qed.
Lemma wp_initialize_class : forall refuse c v w (Q : state -> value -> Prop) E s,
  coerce kernel_layout conversion_depth (RClass c) v = Some w -> Q s w -> wp (initialize refuse kernel_layout (RClass c) v) Q E s.
Proof. intros refuse c v w Q E s H HQ. unfold initialize. cbv beta iota. eapply wp_of_option; eassumption. Qed.

(* A read that is not of a changed cell. *)
Ltac fetch_past :=
  match goal with Lk : lookup ?c0 ?N = Some _ |- fetch _ ?p = Some _ =>
    repeat rewrite fetch_there by (cbn [root at_cell]; lia);
    repeat rewrite (fetch_past_update c0 _ _ _ N Lk) by (first [assumption | cbn [root at_cell]; lia]);
    first [eassumption | fetch_tac] end.
Ltac element_there :=
  rewrite ?nth_error_map; repeat match goal with H : nth_error ?l ?j = Some _ |- context [nth_error ?l ?j] => rewrite H end.
Ltac own_fetch :=
  lazymatch goal with
  | |- fetch _ (member (extend _ _ _) _) = _ => unfold extend, at_cell; cbn [is_dynamic root version path List.app]; own_fetch
  | |- fetch _ (member _ _) = _ => eapply fetch_member; [own_fetch | step_get_tac]
  | |- fetch _ (extend _ _ _) = _ => unfold extend, at_cell; cbn [is_dynamic root version path List.app]; own_fetch
  | |- fetch _ (at_cell _) = _ => first [eapply fetch_cell; lookup_tac | fetch_tac]
  | |- fetch _ (Place _ (Some _) _) = _ =>
      first [erewrite fetch_cell_at by lookup_tac; cbn [path_get step_get field_get Pos.eqb nth_error Nat.eqb List.app];
             element_there; reflexivity
            | fetch_tac]
  | |- fetch _ (Place _ None _) = _ =>
      first [erewrite fetch_cell_path by lookup_tac; cbn [path_get step_get field_get Pos.eqb nth_error Nat.eqb List.app]; reflexivity
            | fetch_tac]
  | |- fetch ((_, _) :: _) _ = _ => first [rewrite fetch_there by (cbn [root at_cell]; lia); own_fetch | fetch_tac]
  | |- fetch (update _ _ _) _ = _ => first [fetch_past | fetch_tac]
  | _ => fetch_tac
  end.
(* `step`, with the caller's object among the places read and written. *)
Ltac own_step := first
  [ lazymatch goal with
    | |- wp (load _) _ _ _ => eapply wp_load; [cbn [memory]; own_fetch | first [reflexivity | assumption] | cbv beta iota]
    | |- wp (peek _) _ _ _ => eapply wp_peek; [cbn [memory]; own_fetch | cbv beta iota]
    | |- wp (store_converted _ _ (VInt _ _)) _ _ _ =>
        eapply wp_store_int; [cbn [memory]; own_fetch | first [left; reflexivity | right; eexists; reflexivity] | convert_tac |]
    | |- wp (copy _ _) _ _ _ => copy_once
    | |- wp (binary _ BNe (VIter _ _) (VIter _ _)) _ _ _ => eapply wp_iterators_differ; [cbn [memory]; own_fetch | cbv beta iota]
    | |- wp (part _ _) _ _ _ => eapply wp_part_at; [cbn [root memory at_cell member]; lookup_tac
        | unfold current; cbn [version generation at_cell member]; rewrite ?Nat.eqb_refl; reflexivity
        | cbn [extend is_dynamic root version path at_cell member generation List.app]; cbv beta iota]
    | |- wp (anchor _) _ _ _ => eapply wp_anchor_at; [cbn [root memory at_cell member]; lookup_tac
        | unfold current; cbn [version generation at_cell member]; rewrite ?Nat.eqb_refl; reflexivity
        | cbn [root version path at_cell generation member]; cbv beta iota]
    | |- wp (destroying _ _) _ _ _ => apply wp_destroying
    | |- forall n' : nat, _ <= n' -> _ => let n1 := fresh "n" in let L := fresh "L" in intros n1 L
    end
  | step ].
Ltac own_run := repeat (repeat own_step; try (split_if; try (exfalso; congruence))).
