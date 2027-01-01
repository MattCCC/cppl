(* The test is the member parsed from check.hpp. Its arguments can be
   copies at new addresses, even if the original objects are gone. *)
From Stdlib Require Import String List Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeKernelProgram NativeKernelEncoding NativeKernelInterface NativeKernelCapabilityMembers
  NativeObligations NativeKernelReachedTokens NativeKernelCallPoints NativeUnrMachine NativeUnrRun
  NativeUnrRevisionHistory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition refuses_match token r :=
  forall E a p v b ctx M n,
    fetch M a = Some (acceptance_object p r v) ->
    fetch M b = Some (VObj C_Context ctx) ->
    step_get (PField F_revision) (VObj C_Context ctx) = Some (VShared (Some token)) -> below n M ->
    exists t, leads E kernel_enter kernel_open (fun _ => True)
      (Running (Invoke (acceptance_member "Acceptance::matches_context" 0)
        [RLoc a; RLoc b] Return) [] (State M n))
      (Stopped (Returned t (RVal (VBool false)))) /\ memory t = M /\ n <= next t.

Lemma stale_refused : forall token p r v,
  carries token (acceptance_object p r v) = false -> refuses_match token r.
Proof.
  intros token p r v Old E a q w b ctx M n A B Revision Lo.
  assert (Ne : same_revision r (Some token) = false).
  { destruct (same_revision _ _) eqn:S; [|reflexivity]. apply same_revision_iff in S. subst r.
    cbn [acceptance_object carries] in Old. rewrite Nat.eqb_refl, Bool.orb_true_r in Old. discriminate. }
  destruct (matches_at (choosing_as E) _ _ _ _ _ _ _ _ _ A B Revision Lo)
    as ([t res|t e| |] & [d Run] & Post); try contradiction.
  destruct Post as [-> Rest]. rewrite Ne, Bool.andb_false_r in Run.
  exists t. split; [|exact Rest].
  exact (call_runs E _ _ _ _ _ (Run d (le_n d))).
Qed.

Theorem prior_acceptance_refused : forall s t token old loc p r v,
  fresh_for_history s t token -> reached old -> next old <= next s ->
  fetch (memory old) loc = Some (acceptance_object p r v) ->
  refuses_match token r.
Proof.
  intros s t token old loc p r v [_ Fresh] R Le F.
  exact (stale_refused token p r v (proj2 (Fresh old R Le) _ _ F)).
Qed.

Theorem middle_acceptance_refused : forall x N global layout T functions above i args d s k e after res given token,
  tables_at (next s) N global layout -> reached s -> Forall (passes_below (next s)) args ->
  calls_define x N global layout T functions above i args d s k e -> extendable x ->
  kernel_at (host x) k define_point [RLoc (context_place x); definition_argument x] e (store_before x) =
    Some (Returned after res) ->
  fetch (memory after) (context_place x) = Some (enc_context (context_definitions x ++ [given]) (Some token)) ->
  forall a g p r v, lookup a (memory (store_before x)) = Some (Cell g (acceptance_object p r v)) ->
    refuses_match token r.
Proof.
  intros x N global layout T functions above i args d s k e after res given token Free R A Mid Ext Run F a g p r v L.
  exact (stale_refused token p r v (middle_revision_is_new x N global layout T functions above
    i args d s k e after res given token Free R A Mid Ext Run F a _ L)).
Qed.
