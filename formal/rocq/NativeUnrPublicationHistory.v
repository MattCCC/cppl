(* The first successful check on a new revision. Even if arbitrary
   older objects survived the call, a valid Acceptance with this revision
   after any sequence of special members comes from this publication. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxTokens NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  KernelEntry NativeObligations NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine
  NativeKernelLentCheck NativeKernelReachedTokens NativeKernelCapabilityMembers
  NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrLentMachine NativeUnrContextPlace NativeUnrRevisionHistory
  NativeUnrLocation NativeUnrLentPublication NativeUnrMemberHistory NativeUnrOwnedPublication.
From CppL Require NativeKernelLentCallers NativeKernelTokens.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma claim_shape : forall w v r, claim w = Some (v,r) -> w = acceptance_object v r true.
Proof.
  intros w v r H. unfold claim in H.
  repeat match type of H with
  | context [if ?u && ?b then _ else _] => destruct (u && b) eqn:Test; [|discriminate]
  | context [match ?w with _ => _ end] => destruct w; try discriminate
  end.
  repeat rewrite Bool.andb_true_iff in Test.
  destruct Test as [[[[C P] R] V] O].
  apply Pos.eqb_eq in C, P, R, V. apply Z.eqb_eq in O.
  injection H as E F. subst. reflexivity.
Qed.

Lemma free_carries : forall v, value_under 0 v -> forall token, carries token v = false.
Proof.
  intros v Free k. rewrite NativeKernelTokens.carries_same.
  destruct (mentions k v) eqn:M; [exact (False_rect _ (Nat.nlt_0_r k (Free _ M)))|reflexivity].
Qed.

Lemma prop_carries : forall P k, carries k (enc_prop P) = false.
Proof.
  intros P k. induction P; unfold enc_prop in *; cbn [enc_prop_node carries box] in *;
    repeat rewrite Bool.orb_false_r in *;
    repeat first [reflexivity | rewrite (free_carries _ (type_free _) k)
      | rewrite (free_carries _ (term_free _) k)
      | match goal with H : _ = false |- _ => rewrite H end].
Qed.

Lemma definition_free : forall d, value_under 0 (enc_definition d).
Proof.
  intros d. unfold enc_definition. apply under_obj.
  repeat constructor; cbn [snd]; try (apply under_free; reflexivity).
  - apply under_vec. unfold values_under. rewrite Forall_map.
    apply Forall_forall. intros. apply type_free.
  - apply type_free.
  - apply term_free.
Qed.

Lemma no_live_payload : forall q p token v,
  value_under token v -> path_get q v = Some (acceptance_object p (Some token) true) -> False.
Proof.
  intros q p token v Free Get. apply (Nat.lt_irrefl token).
  apply (under_path_get _ _ _ _ Get Free). rewrite <- NativeKernelTokens.carries_same.
  cbn [acceptance_object carries]. rewrite Nat.eqb_refl, Bool.orb_true_r. reflexivity.
Qed.

Lemma revision_apart : forall M p f ds r a v token,
  fetch M p = Some (under f (enc_context ds r)) ->
  fetch M a = Some (acceptance_object v (Some token) true) ->
  apart (member a F_revision) p.
Proof.
  intros M p f ds r a v token F L.
  assert (Get : fetch M (member a F_revision) = Some (VShared (Some token))).
  { eapply fetch_member; [exact L|reflexivity]. }
  intros Same. split.
  - intros rest Eq. destruct rest as [|last prefix] using rev_ind.
    + pose proof (path_read _ _ _ _ _ _ F Get Same Eq) as Bad. discriminate.
    + change (NativeCxxValue.path a ++ [PField F_revision] =
        NativeCxxValue.path p ++ prefix ++ [last]) in Eq.
      rewrite app_assoc in Eq. apply app_inj_tail in Eq as [Sub _].
      pose proof (path_read _ _ _ _ _ _ F L Same Sub) as Read.
      destruct prefix as [|st q]; [discriminate|].
      cbn [path_get] in Read. destruct (step_get st _) as [x|] eqn:Step; [|discriminate].
      destruct st; try discriminate Step. cbn [under enc_context step_get] in Step.
      apply field_get_in in Step. destruct Step as [Hit|[Hit|[]]]; injection Hit as _ <-.
      * refine (no_live_payload _ _ _ _ _ Read). apply under_zero, under_vec.
        unfold values_under. rewrite Forall_map. apply Forall_forall. intros. apply definition_free.
      * destruct q as [|[] q]; discriminate.
  - intros rest Eq. pose proof (path_read _ _ _ _ _ _ Get F (eq_sym Same) Eq) as Bad.
    destruct rest as [|st rest]; [discriminate|destruct st; discriminate].
Qed.

Lemma no_claim_at : forall s p M N f ds token,
  next s <= token -> heap_under (next s) M ->
  assign false M p (under f (enc_context ds (Some token))) = Some N ->
  fetch N p = Some (under f (enc_context ds (Some token))) ->
  forall a v, fetch N a <> Some (acceptance_object v (Some token) true).
Proof.
  intros s p M N f ds token Lo Bound SetAt Read a v L.
  pose proof (revision_apart _ _ _ _ _ _ _ _ Read L) as Apart.
  assert (Get : fetch N (member a F_revision) = Some (VShared (Some token))).
  { eapply fetch_member; [exact L|reflexivity]. }
  rewrite (apart_reads_as_before _ _ _ _ _ SetAt Apart) in Get.
  pose proof (fetch_under _ _ _ _ Get Bound) as U.
  exact (proj1 (Nat.lt_nge _ _) (proj1 (under_shared _ _) U) Lo).
Qed.

Lemma no_matching_claim : forall s p M N f ds token,
  next s <= token -> heap_under (next s) M ->
  assign false M p (under f (enc_context ds (Some token))) = Some N ->
  fetch N p = Some (under f (enc_context ds (Some token))) ->
  forall a c v, lookup a N = Some c -> claim (contents c) <> Some (v,Some token).
Proof.
  intros s p M N f ds token Lo Bound SetAt Read a [g w] v L Claim.
  cbn [contents] in Claim. apply claim_shape in Claim. subst w.
  exact (no_claim_at s _ _ _ _ _ _ Lo Bound SetAt Read (at_cell a) v (NativeCxxFrames.fetch_cell _ _ _ _ L)).
Qed.

Definition success := RVal (VExp RUnit (RClass C_CoreError) true VUnit).

Lemma successful_write : forall beyond x g f es t,
  past_names kernel_names beyond -> lendable x g f -> f <> F_revision ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped (Returned t success)) ->
  installed x g f t.
Proof.
  intros beyond x g f es t Past H Name Steps.
  exact (installed_reply _ _ _ _ _ H Name (proj1 (define_exit _ _ _ _ _ _ t Past H Name Steps eq_refl))).
Qed.

Lemma fresh_at_location : forall beyond x g f es c h,
  past_names kernel_names beyond -> reached (store_before x) -> lendable x g f -> f <> F_revision ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped (Returned (before c) success)) ->
  reads_at c (reached_by x g) h ->
  reached (before c) /\ exists token, revision c = Some token /\
    fresh_for_history (store_before x) (before c) token /\
    forall a obj v, lookup a (memory (before c)) = Some obj -> claim (contents obj) <> Some (v,revision c).
Proof.
  intros beyond x g f es c h Past R Ready Name Define Ref.
  destruct (define_run_history beyond x g f _ _ (before c) R Ready Name Define eq_refl) as (Rc & _ & Fresh & _).
  destruct (successful_write _ _ _ _ _ _ Past Ready Name Define)
    as (d & token & k & M & _ & _ & [_ Prior] & As & F & Bound).
  pose proof (proj1 (reads_value _ _ _ Ref)) as Read.
  unfold context_held in Read. rewrite Read in F. apply some_same in F.
  pose proof (proj1 (NativeKernelLentCallers.same_revision _ _ _ _ _ _ F)) as Rev.
  split; [exact Rc|]. exists token. split; [exact Rev|]. rewrite Rev in Read |- *.
  rewrite Rev in F. rewrite F in Read.
  split; [exact (Fresh _ d token Read)|].
  eapply no_matching_claim; [exact Bound| |exact As|exact Read].
  exact (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ (Prior R))).
Qed.

Lemma fresh_before_check : forall beyond x g f es c h,
  past_names kernel_names beyond -> reached (store_before x) -> lendable x g f -> is_loan x g f ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped (Returned (before c) success)) ->
  at_reference c (reached_by x g) h ->
  reached (before c) /\ exists token, revision c = Some token /\
    fresh_for_history (store_before x) (before c) token /\
    forall a obj v, lookup a (memory (before c)) = Some obj -> claim (contents obj) <> Some (v,revision c).
Proof.
  intros beyond x g f es c h Past R Ready Loan Define Ref.
  exact (fresh_at_location _ _ _ _ _ _ _ Past R Ready (lent_named _ _ _ Loan) Define (or_introl Ref)).
Qed.

Definition unique_origin t cap v r :=
  forall u, member_history (born cap t) u ->
    reached u /\ next t < next u /\
    forall a obj w, lookup a (memory u) = Some obj ->
      claim (contents obj) = Some (w,r) -> contents obj = cap /\ w = v.

Lemma only_publication : forall c result v t token,
  publication c result v -> revision c = Some token -> token < next t -> reached t ->
  (forall a obj w, lookup a (memory t) = Some obj -> claim (contents obj) <> Some (w,revision c)) ->
  exists cap, result = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true cap) /\
    claim cap = Some (v,revision c) /\ unique_origin t cap v (revision c).
Proof.
  intros c result v t token (P & k & cap & Eq & Acc & -> & _) Rev Bound R NoneOld.
  assert (Claim : claim cap = Some (enc_of_prop P,revision c)) by (rewrite Acc; reflexivity).
  assert (Start : reached (born cap t)).
  { apply reached_keep; [exact R|]. intros j Carr. apply claim_shape in Claim. rewrite Claim, Rev in Carr.
    unfold acceptance_object, enc_of_prop in Carr. cbn [carries] in Carr.
    rewrite prop_carries, !Bool.orb_false_r in Carr. cbn in Carr.
    apply Nat.eqb_eq in Carr. now subst j. }
  exists cap. split; [exact Eq|]. split; [exact Claim|].
  intros u Hist. destruct (members_preserve _ _ Start Hist) as (Ru & Time & _).
  split; [exact Ru|]. split; [exact Time|].
  intros a obj w Lookup Got.
  destruct (members_preserve_claims _ _ _ _ _ _ Start Hist Lookup Got) as (b & old & Prior & Same).
  rewrite <- Same in Got |- *. cbn [born memory lookup] in Prior.
  destruct (Nat.eqb b (next t)).
  - injection Prior as <-. cbn [contents] in Got. split; [reflexivity|congruence].
  - exact (False_rect _ (NoneOld _ _ _ Prior Got)).
Qed.

Definition reads_at_place E t a v :=
  exists u, comes E kernel_enter kernel_open
    (member_start t (acceptance_member "Acceptance::proposition" 0) [RLoc a])
    (Stopped (Returned u (RLoc (member a F_proposition_)))) /\
    memory u = memory t /\ next t <= next u /\
    fetch (memory u) (member a F_proposition_) = Some v.

(* The caller can test any retained handle against the new Context.
   Whenever the source test returns true the source accessor succeeds
   and reads exactly the published proposition. *)
Lemma matching_places : forall u E a p token valid b f ds r,
  below (next u) (memory u) ->
  (claim (acceptance_object p token valid) = Some (p,r) -> proposition_object p) ->
  fetch (memory u) a = Some (acceptance_object p token valid) ->
  fetch (memory u) b = Some (under f (enc_context ds r)) -> f <> F_revision ->
  exists z ok, comes E kernel_enter kernel_open
    (member_start u (acceptance_member "Acceptance::matches_context" 0)
      [RLoc a; RLoc b]) (Stopped (Returned z (RVal (VBool ok)))) /\
    memory z = memory u /\ next u <= next z /\ (ok = true ->
      claim (acceptance_object p token valid) = Some (p,r) /\ reads_at_place E z a p).
Proof.
  intros u E a p token valid b f ds r B Object L Ctx Name.
  assert (Field : step_get (PField F_revision) (under f (enc_context ds r)) = Some (VShared r)).
  { cbn [step_get under enc_context field_get]. apply Pos.eqb_neq in Name.
    rewrite Pos.eqb_sym, Name. reflexivity. }
  destruct (matches_at (choosing_as E) _ _ _ _ _ _ _ _ _ L Ctx Field B)
    as ([z res|z e| |] & [d Run] & Post); try contradiction.
  destruct Post as (-> & Same & Le).
  replace (State (memory u) (next u)) with u in Run by (destruct u; reflexivity).
  exists z, (valid && same_revision token r). split; [exact (call_runs E _ _ _ _ _ (Run d (le_n d)))|].
  split; [exact Same|]. split; [exact Le|]. intro Yes.
  apply andb_true_iff in Yes as [-> Eq]. apply same_revision_iff in Eq. subst token.
  pose proof (claim_acceptance p r true) as C. split; [exact C|].
  pose proof (Object C) as Pr.
  rewrite <- Same in L. assert (Bz : below (next z) (memory z)).
  { rewrite Same. intros i c F. exact (Nat.lt_le_trans _ _ _ (B _ _ F) Le). }
  destruct (proposition_at (choosing_as E) _ _ _ _ _ _ L Bz Pr)
    as ([y x|y e| |] & [m Get] & Good); try contradiction.
  - destruct Good as (_ & -> & Read & M & Time).
    replace (State (memory z) (next z)) with z in Get by (destruct z; reflexivity).
    exists y. split; [exact (call_runs E _ _ _ _ _ (Get m (le_n m)))|].
    split; [exact M|]. split; [exact Time|]. now rewrite M.
  - discriminate (proj1 Good).
Qed.

Definition reads_publication E t a v := reads_at_place E t (at_cell a) v.

Lemma matching_reads : forall u E a g p token valid b j ds r,
  below (next u) (memory u) ->
  (claim (acceptance_object p token valid) = Some (p,r) -> proposition_object p) ->
  lookup a (memory u) = Some (Cell g (acceptance_object p token valid)) ->
  lookup b (memory u) = Some (Cell j (enc_context ds r)) ->
  exists z ok, comes E kernel_enter kernel_open
    (member_start u (acceptance_member "Acceptance::matches_context" 0)
      [RLoc (at_cell a); RLoc (at_cell b)]) (Stopped (Returned z (RVal (VBool ok)))) /\
    memory z = memory u /\ next u <= next z /\ (ok = true ->
      claim (acceptance_object p token valid) = Some (p,r) /\ reads_publication E z a p).
Proof.
  intros u E a g p token valid b j ds r Low Val A C.
  exact (matching_places u E (at_cell a) p token valid (at_cell b) F_definitions ds r Low Val
    (NativeCxxFrames.fetch_cell _ _ _ _ A) (NativeCxxFrames.fetch_cell _ _ _ _ C) ltac:(discriminate)).
Qed.

Theorem matching_member_reads : forall t cap v r u E a g p token valid b j ds,
  unique_origin t cap v r -> proposition_object v -> member_history (born cap t) u ->
  lookup a (memory u) = Some (Cell g (acceptance_object p token valid)) ->
  lookup b (memory u) = Some (Cell j (enc_context ds r)) ->
  exists z ok, comes E kernel_enter kernel_open
    (member_start u (acceptance_member "Acceptance::matches_context" 0)
      [RLoc (at_cell a); RLoc (at_cell b)]) (Stopped (Returned z (RVal (VBool ok)))) /\
    memory z = memory u /\ next u <= next z /\ (ok = true -> reads_publication E z a v).
Proof.
  intros t cap v r u E a g p token valid b j ds Unique Pr Hist L Ctx.
  destruct (Unique _ Hist) as (R & _ & Orig).
  assert (Same : claim (acceptance_object p token valid) = Some (p,r) -> p = v).
  { intro C. exact (proj2 (Orig _ _ p L C)). }
  destruct (matching_reads _ E _ _ _ _ _ _ _ _ r (reached_cells_below _ R)
    (fun C => eq_ind_r proposition_object Pr (Same C)) L Ctx) as (z & ok & Run & M & Time & Read).
  exists z, ok. split; [exact Run|]. split; [exact M|]. split; [exact Time|].
  intro Yes. destruct (Read Yes) as [C Get]. now rewrite <- (Same C).
Qed.

Theorem first_at_location : forall beyond x g f es c h fs t r v,
  past_names kernel_names beyond -> reached (store_before x) -> lendable x g f -> f <> F_revision ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped (Returned (before c) success)) ->
  reads_at c (reached_by x g) h ->
  runs (machine c) kernel_enter kernel_open (check_start beyond c) fs (Stopped (Returned t r)) ->
  verdict_of r = Publishes v ->
  memory t = memory (before c) /\ reached t /\ next (before c) <= next t /\
  publication c r v /\ owned c r v t /\ proposition_object v /\
  exists token cap, revision c = Some token /\ fresh_for_history (store_before x) (before c) token /\
    r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true cap) /\
    claim cap = Some (v,revision c) /\ unique_origin t cap v (revision c).
Proof.
  intros beyond x g f es c h fs t r v Past R Ready Name Define Ref Check Verdict.
  destruct (fresh_at_location _ _ _ _ _ _ _ Past R Ready Name Define Ref)
    as (Rc & token & Rev & Fresh & No).
  destruct (location_then_check _ _ _ _ _ _ _ _ _ _ _ _ Past Ready Name Define eq_refl Ref Check Verdict)
    as [[M Later] [_ Pub]].
  pose proof (proj1 (resume_unchanged _ _ Rc M Later)) as Rt.
  split; [exact M|]. split; [exact Rt|]. split; [exact Later|].
  split; [exact Pub|]. split; [exact (publication_owned _ _ _ Pub t)|]. split.
  - destruct Pub as (P & k & cap & _ & _ & -> & _). apply encoded_proposition_object.
  - rewrite <- M in No.
    destruct (only_publication c r v t token Pub Rev (Nat.lt_le_trans _ _ _ (proj2 (proj1 Fresh)) Later) Rt No)
      as [cap Result]. exists token, cap. exact (conj Rev (conj Fresh Result)).
Qed.

Theorem first_publication : forall beyond x g f es c h fs t r v,
  past_names kernel_names beyond -> reached (store_before x) -> lendable x g f -> is_loan x g f ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped (Returned (before c) success)) ->
  at_reference c (reached_by x g) h ->
  runs (machine c) kernel_enter kernel_open (check_start beyond c) fs (Stopped (Returned t r)) ->
  verdict_of r = Publishes v ->
  publication c r v /\ owned c r v t /\ proposition_object v /\
  exists token cap, revision c = Some token /\ fresh_for_history (store_before x) (before c) token /\
    r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true cap) /\
    claim cap = Some (v,revision c) /\ unique_origin t cap v (revision c).
Proof.
  intros beyond x g f es c h fs t r v Past R Ready Loan Define Ref Check Verdict.
  destruct (first_at_location _ _ _ _ _ _ _ _ _ _ _ Past R Ready (lent_named _ _ _ Loan) Define
    (or_introl Ref) Check Verdict) as (_ & _ & _ & Result). exact Result.
Qed.
