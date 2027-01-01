(* Assign the retained Context to a live caller object. Even two
   elements of one vector have the same root. Check both generations
   before deciding whether the member sees a self-assignment. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelLentPlaces NativeKernelProjectionApart NativeUnrTarget NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree
  NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialStores
  NativeUnrSpecialCode NativeUnrSpecialEffects NativeUnrSpecialGive NativeUnrSpecialCapability
  NativeUnrSpecialContext.
From CppL Require NativeCxxSemantics NativeKernelCapabilityMembers NativeUnrBufferContracts
  NativeUnrDefinitionParameter NativeUnrLent.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation view := NativeUnrDefinitionParameter.local_view.
Module C := NativeKernelCapabilityMembers.

Local Lemma locations : forall M p q ds r other old,
  fetch M p = Some (enc_context ds r) -> fetch M q = Some (enc_context other old) ->
  view q = view p \/ beside (spot_place (view q)) (spot_place (view p)).
Proof.
  intros M p q ds r other old P Q.
  destruct (Nat.eq_dec (root q) (root p)) as [E|N]; [|right; left; exact N].
  destruct (divergent (NativeCxxValue.path q) (NativeCxxValue.path p)) eqn:D; [right; right; exact D|].
  left. unfold NativeUnrDefinitionParameter.local_view. rewrite E.
  destruct (not_divergent _ _ D) as [(rest & H)|(rest & H)].
  - pose proof (NativeUnrLent.context_within _ _ _ _ _
      (path_read _ _ _ _ _ _ Q P (eq_sym E) H)) as Empty. subst rest. now rewrite H, app_nil_r.
  - pose proof (NativeUnrLent.context_within _ _ _ _ _
      (path_read _ _ _ _ _ _ P Q E H)) as Empty. subst rest. now rewrite H, app_nil_r.
Qed.

Local Lemma separate : forall p q, beside (spot_place (view q)) (spot_place (view p)) ->
  untouched (view q) (view p).
Proof.
  intros p q B b h u t Write. rewrite assign_is in Write.
  eapply putting_other; [exact Write|reflexivity|reflexivity|right; exact B].
Qed.

(* Run the test and then the accessor at the clock left by the test.
   An invalid handle raises even when the two revisions are equal. *)
Definition inspected s l r :=
  forall E a p token valid, fetch (memory s) a = Some (C.acceptance_object p token valid) ->
    wp (kernel E (C.acceptance_member "Acceptance::matches_context" 0) [RLoc a; RLoc (spot_place l)])
      (fun z result => memory z = memory s /\ next s <= next z /\
        result = RVal (VBool (valid && C.same_revision token r)) /\
        (result = RVal (VBool true) <-> C.claim (C.acceptance_object p token valid) = Some (p,r)) /\
        (C.proposition_object p ->
          wp (kernel E (C.acceptance_member "Acceptance::proposition" 0) [RLoc a])
            (fun u x => valid = true /\ x = RLoc (member a F_proposition_) /\
              fetch (memory z) (member a F_proposition_) = Some p /\ memory u = memory z /\ next z <= next u)
            (fun u e => valid = false /\ e = NativeCxxSemantics.exception_named "InvalidAcceptanceAccess" /\
              memory u = memory z /\ next z <= next u) z))
      (fun _ _ => False) s.

Local Lemma inspect : forall h p ds r, below (next (client h)) (memory (client h)) ->
  settled_at h (view p) (enc_context ds r) -> inspected (client h) (view p) r.
Proof.
  intros h p ds r Low [Read _].
  change (fetch (memory (client h)) (spot_place (view p)) = Some (enc_context ds r)) in Read.
  unfold inspected. destruct (client h) as [M n]. intros E a v token valid At.
  eapply wp_mono; [exact (C.matches_at E a v token valid _ _ r M n At Read eq_refl Low)| |now intros].
  intros [N j] result [-> [Same Le]]. cbn [memory next] in *. subst N.
  split; [reflexivity|]. split; [exact Le|]. split; [reflexivity|]. split.
  - rewrite C.claim_acceptance. destruct valid; [|split; discriminate].
    cbn [andb]. split.
    + destruct (C.same_revision token r) eqn:S; [|discriminate].
      apply C.same_revision_iff in S. now subst token.
    + intro Yes. injection Yes as Yes. rewrite (proj2 (C.same_revision_iff _ _) Yes). reflexivity.
  - intro Obj. exact (C.proposition_at E a v token valid M j At (below_later _ _ _ Low Le) Obj).
Qed.

Local Lemma write_below : forall n l v M N k, version l = None ->
  rewritten n l v M = Some N -> below k M -> below k N.
Proof.
  intros * V R Low. destruct (rewritten_inv _ _ _ _ _ R V) as (g & x & y & _ & _ & ->).
  now apply NativeCxxHeapLogic.below_update.
Qed.

Local Lemma put_below : forall n p v h t, putting n (view p) v h = Some t ->
  below (next (client h)) (memory (client h)) -> below (next (client t)) (memory (client t)).
Proof.
  intros * W Low. destruct (putting_some _ _ _ _ _ W) as (M & R & ->).
  exact (write_below _ (spot_place (view p)) _ _ _ _ eq_refl R Low).
Qed.

(* A successful copy writes only the target path. A refusal precedes
   that write, with the original objects and owned storage intact. *)
Definition copied_to E h l m v r old := forall k K,
  let c := next (client h) in
  exists es t x,
    truns E kernel_special (TRunning (TCall false of_any 44%positive [HLoc l; HLoc m] k) K h)
      es (spelled E c v) (lands k K t x) /\ Forall defined es /\
    next (client t) = NativeUnrBufferContracts.copy_clock c v /\
    inspected (client t) m r /\
    match gives E c v v with
    | Normal _ => x = Normal (HLoc l) /\ blocks t = blocks h /\ memory (autos t) = memory (autos h) /\
        settled_at t l v /\ settled_at t m v /\ inspected (client t) l r /\
        exists n, rewritten n (spot_place l) v (memory (client h)) = Some (memory (client t))
    | Thrown e => x = Thrown e /\ restored h t /\ rested h t /\ caused E es e /\ inspected (client t) l old
    end.

Local Lemma copy_to : forall E h p q ds r other old,
  let l := view q in let m := view p in let v := enc_context ds r in
  settled_at h l (enc_context other old) -> settled_at h m v ->
  beside (spot_place l) (spot_place m) -> apart l m -> numbered h ->
  below (next (client h)) (memory (client h)) -> copied_to E h l m v r old.
Proof.
  intros E h p q ds r other old l m v Sl Sm B Ap Nu Low k K c.
  pose proof (inline_context ds r) as I. pose proof (intact_context ds r) as Ok.
  assert (C : copying v <> CopyMoved) by (unfold v; rewrite Ok; discriminate).
  assert (Ak : alike (enc_context other old) v) by (repeat split).
  pose proof (capability_assign_goal_holds eq E h l m C_Context 44%positive
    (enc_context other old) (enc_context other old) [] (context_members (map enc_definition ds) r) v []
    (or_intror eq_refl) eq_refl Sl Sm Ap (aside_nil l) (aside_nil m)
    (inline_stands _ (inline_context other old) eq _) (inline_stands _ I eq _) Ak (NoDup_nil _) Nu C (proj1 I)) as W.
  destruct (member_called E 44%positive _ _ _ eq_refl W k K)
    as (es & ns & y & Run & Def & t & x & -> & Sp & Clock & As & End).
  change (ns = spelled E c v) in Sp. change (ends_as x (gives E c v v)) in End.
  exists es, t, x. rewrite <- Sp. split; [exact Run|]. split; [exact Def|]. split; [exact Clock|].
  assert (Lo : below (next (client t)) (memory (client h))).
  { eapply below_later; [exact Low|]. change (next (client t) = NativeUnrBufferContracts.copy_clock c v) in Clock.
    rewrite Clock. unfold NativeUnrBufferContracts.copy_clock. destruct (NativeUnrBufferContracts.copy_asks v);
      [apply Nat.le_succ_diag_r|apply Nat.le_refl]. }
  destruct (gives E c v v) as [z|e] eqn:G.
  - destruct End as [u ->]. destruct As as (-> & w & a & b & New & [M [A _]] & Put & [N [T _]] & Blocks & S).
    destruct (proj1 (proj2 I _ _ _ _) S) as [-> _].
    apply (put_at_is l v a b eq_refl) in Put as [n Write].
    unfold putting in Write. change (heap_of (kind l) a) with (memory (client a)) in Write.
    rewrite M in Write. destruct (rewritten n (spot_place l) v (memory (client h))) as [U|] eqn:R;
      [injection Write as <-|discriminate].
    change (memory (client t) = U) in N. subst U.
    pose proof (write_below n (spot_place l) _ _ _ _ eq_refl R Lo) as Fresh.
    assert (L : settled_at t l v).
    { split; [|repeat split]. eapply rewritten_fetch; [exact R|exact (proj1 Sl)|reflexivity|].
      eexists; split; reflexivity. }
    assert (H : settled_at t m v).
    { split; [|repeat split]. rewrite fetch_is. change (heap_of (kind m) t) with (memory (client t)).
      rewrite (rewritten_other _ _ (spot_place m) _ _ _ R eq_refl eq_refl B). exact (proj1 Sm). }
    split; [exact (inspect t p ds r Fresh H)|].
    rewrite without_nil in Blocks. split; [reflexivity|].
    split; [rewrite Blocks; exact (no_new_blocks _ _ New)|]. split; [rewrite T; exact A|].
    exact (conj L (conj H (conj (inspect t q ds r Fresh L) (ex_intro _ n R)))).
  - cbn [ends_as] in End. subst x. destruct As as [Restore Rest].
    pose proof (proj1 Rest) as Same. rewrite <- Same in Lo.
    split; [|split; [reflexivity|]; split; [exact Restore|]; split; [exact Rest|]; split;
      [exact (copy_refusal _ _ _ _ _ _ _ _ _ Run Sp Ok G)|]].
    + apply (inspect t p ds r Lo). split; [|repeat split]. cbn [spot_fetch NativeUnrDefinitionParameter.local_view].
      rewrite Same. exact (proj1 Sm).
    + apply (inspect t q other old Lo). split; [|repeat split]. cbn [spot_fetch NativeUnrDefinitionParameter.local_view].
      rewrite Same. exact (proj1 Sl).
Qed.

Definition destinations h p ds r :=
  let m := view p in let v := enc_context ds r in
  forall q other old, fetch (memory (client h)) q = Some (enc_context other old) ->
    let l := view q in forall E,
    if same_spot l m then
      let kept := fun ns t x => ns = [] /\ aged h t /\ x = Normal (HLoc l) in
      l = m /\ inspected (client h) l r /\
      twp E kernel_special (call false of_any 44%positive [HLoc l; HLoc m]) h kept /\
      twp E kernel_special (call false of_any 46%positive [HLoc l; HMove m]) h kept
    else
      copied_to E h l m v r old /\
      twp E kernel_special (call false of_any 46%positive [HLoc l; HMove m]) h
        (fun ns t x => ns = [] /\ x = Normal (HLoc l) /\
          exchanged l v m (enc_context [] None) [] h t /\
          settled_at t l v /\ settled_at t m (enc_context [] None) /\
          inspected (client t) l r /\ inspected (client t) m None).

Theorem assign_retained : forall h p ds r,
  numbered h -> below (next (client h)) (memory (client h)) ->
  fetch (memory (client h)) p = Some (enc_context ds r) -> destinations h p ds r.
Proof.
  intros h p ds r Nu Low P. cbv beta delta [destinations]. intros m v q other old Q l E.
  pose proof (NativeUnrDefinitionParameter.live _ _ _ P) as Sm.
  pose proof (NativeUnrDefinitionParameter.live _ _ _ Q) as Sl.
  destruct (locations _ _ _ _ _ _ _ P Q) as [Same|B].
  - unfold l, m. rewrite Same, (same_spot_refl _ _ _ Sm). split; [reflexivity|].
    exact (conj (inspect h p ds r Low Sm) (context_self E h _ ds r Sm)).
  - assert (D : distinct l m) by (right; exact B).
    assert (Ap : apart l m) by (split; [exact (separate p q B)|exact (separate q p (beside_sym _ _ B))]).
    rewrite (distinct_spots h l m _ _ Sl Sm D). split.
    + exact (copy_to E h p q ds r other old Sl Sm B Ap Nu Low).
    + intros k K. eapply reach_mono; [exact (proj2 (context_moves E h l m other old ds r Sl Sm Ap Nu) k K)|].
      intros ns y (t & x & -> & -> & -> & Ex). exists t, (Normal (HLoc l)).
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ex|].
      destruct (exchanged_settled h l m _ _ v (enc_context [] None) [] t Sl Sm ltac:(eexists; split; reflexivity)
        ltac:(eexists; split; reflexivity) D (aside_nil l) (aside_nil m) Ex) as [L H].
      split; [exact L|]. split; [exact H|].
      destruct Ex as (n & j & k' & a & b & U & W & ->).
      pose proof (put_below _ q _ _ _ W (put_below _ p _ _ _ U Low)) as Fresh.
      exact (conj (inspect _ q ds r Fresh L) (inspect _ p [] None Fresh H)).
Qed.
