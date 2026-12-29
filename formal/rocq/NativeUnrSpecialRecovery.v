(* A caller moves its successful CheckResult to a local, then copies
   the local back into the still-engaged result. The active arms use
   Acceptance's written move constructor and copy assignment. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelTreeCopies NativeKernelValues KernelEntry NativeObligations NativeSourceOctets
  NativeUnrTarget NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialLibrary NativeUnrSpecialSource
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialCode
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialEnd
  NativeUnrSpecialGive NativeUnrSpecialBoxAssign NativeUnrSpecialCapability NativeUnrSpecialContext
  NativeUnrSpecialAcceptanceStorage NativeUnrSpecialAcceptance NativeUnrSpecialReturn.
From CppL Require NativeUnrSource NativeUnrBufferSorted NativeUnrBufferContracts.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

Lemma payload_copy : forall P r b,
  copying (payload P r b) = CopyOk /\ plain_tables (payload P r b).
Proof.
  intros P r b. unfold payload, C.acceptance_object. split.
  - apply copies_object, copies_field; [|reflexivity]. induction P;
      rewrite ?enc_prop_eq, ?enc_prop_all, ?enc_prop_imp, ?enc_prop_and, ?enc_prop_or, ?enc_prop_false, ?enc_prop_ex;
      copy_with ltac:(first [assumption | apply intact_type | apply intact_term | apply copies_box; [reflexivity|]]).
  - change (plain_tables (enc_of_prop P) /\ True /\ True /\ True).
    split; [|repeat split]. induction P;
      rewrite ?enc_prop_eq, ?enc_prop_all, ?enc_prop_imp, ?enc_prop_and, ?enc_prop_or, ?enc_prop_false, ?enc_prop_ex;
      repeat first [assumption | exact I | apply (proj1 (inline_type _)) | apply (proj1 (inline_term _)) | split].
Qed.

Lemma emptied_alike : forall p r b, proposition p -> alike C.emptied (C.acceptance_object p r b).
Proof.
  intros p r b (i & x & -> & Same). unfold C.emptied, C.acceptance_object.
  rewrite enc_prop_false. destruct (Nat.eqb_spec 5 i) as [<-|Ne].
  - rewrite (Same _ enc_prop_false). destruct b; repeat split.
  - assert (D : Nat.eqb 5 i = false) by (apply Nat.eqb_neq; exact Ne).
    repeat split; [|destruct b; reflexivity].
    change (if Nat.eqb 5 i then alike (VObj C_Falsity []) x else True). rewrite D. exact I.
Qed.

(* Leave the owning local on either exit, restoring the caller's
   automatic cells. Its blocks are distinct from the copy's blocks. *)
Definition retired h A t :=
  HStore (client t) (State (memory (autos h)) (next (autos t)))
    (blocks (without A t)) (operation t) (asked t).

Lemma owning_local : forall E B v w A (m : spot -> tprog B) h (Q : list note -> hstore -> ending B -> Prop),
  NoDup A ->
  twp E kernel_special (m (newest h)) (pushed w h) (fun ns t x =>
    memory (autos t) = memory (autos (pushed w h)) /\
    next (autos (pushed w h)) <= next (autos t) /\ numbered t /\
    stands eq (memory (blocks t)) v w A /\ Q ns (retired h A t) x) ->
  twp E kernel_special (scoped w m) h Q.
Proof.
  intros E B v w A m h Q Nd W k K. unfold scoped, with_auto, destroying.
  apply reach_begin. apply reach_enter.
  eapply reach_twp; [exact W|]. intros ns t x (Mem & Le & Nu & S & Post).
  assert (F : settled_at t (newest h) w).
  { destruct (settled_newest w h) as (Read & U & O & V).
    split; [|exact (conj U (conj (outer_le _ _ _ Le O) V))].
    rewrite fetch_is in Read |- *. cbn [heap_of kind newest] in Read |- *. now rewrite Mem. }
  assert (Pop : popped (next (autos h)) (without A t) = Some (retired h A t)).
  { unfold popped, release. cbn [without autos]. rewrite Mem. cbn [pushed autos memory].
    rewrite Nat.eqb_refl. reflexivity. }
  destruct x as [b|e]; cbn [lands]; unfold sequel, peek, delete.
  - apply reach_leave_cleanup. eapply reach_look; [exact F|].
    eapply end_goal_holds; [exact S|exact Nd|exact Nu|].
    eapply reach_leave_auto; [exact Pop|]. apply reach_here. exists (retired h A t), (Normal b).
    split; [reflexivity|rewrite app_nil_r; exact Post].
  - apply reach_unwind_cleanup. eapply reach_look; [exact F|].
    eapply end_goal_holds; [exact S|exact Nd|exact Nu|]. apply reach_resume.
    eapply reach_unwind_auto; [exact Pop|]. apply reach_here. exists (retired h A t), (Thrown e).
    split; [reflexivity|rewrite app_nil_r; exact Post].
Qed.

Definition active (a : nat) := part_spot (Raw (at_cell a)) PSome.
Definition placed_result h w t := exists g,
  memory (client t) = (next (client h), Cell g (wrapped true w)) :: memory (client h).

Lemma placed_cell : forall h w t, placed_result h w t ->
  settled_at t (Raw (at_cell (next (client h)))) (wrapped true w).
Proof.
  intros h w t (g & M). apply raw_cell with (g := g). rewrite M. apply lookup_cons_eq.
Qed.

Lemma replaced_arm : forall h o t u z, placed_result h o t ->
  put_at (active (next (client h))) u t z ->
  blocks z = blocks t /\ autos z = autos t /\ placed_result h u z.
Proof.
  intros h o t u z L P.
  pose proof (proj1 (placed_cell _ _ _ L)) as F. destruct L as (g & M).
  apply put_at_is in P as (d & P); [|reflexivity]. unfold active in P.
  rewrite (putting_part d _ PSome u _ t F eq_refl ltac:(discriminate)) in P.
  assert (W : put_at (Raw (at_cell (next (client h)))) (wrapped true u) t z).
  { apply put_at_is; [reflexivity|]. exists d. exact P. }
  destruct (raw_write (next (client h)) g (wrapped true o) _ t z ltac:(rewrite M; apply lookup_cons_eq) W)
    as (Bl & Au & n & U).
  split; [exact Bl|]. split; [exact Au|]. exists (n + g). rewrite U, M. apply update_cons_eq.
Qed.

(* On refusal the invalid target stays invalid. On success it owns
   only the new blocks. Destroying it returns the entire original heap. *)
Definition recovered E h n v w t x :=
  let a := next (client h) in
  let c := S a in
  next (client t) = NativeUnrBufferContracts.copy_clock c v /\
  memory (autos t) = memory (autos h) /\ next (autos h) <= next (autos t) /\ numbered t /\
  match gives E c v w with
  | Normal _ => x = Normal (HLoc (active a)) /\ exists u,
      placed_result h u t /\
      stands eq (memory (blocks t)) (wrapped true v) (wrapped true u) (seq (next (blocks h) + n) n) /\
      restored h (without (seq (next (blocks h) + n) n) t)
  | Thrown e => x = Thrown e /\ placed_result h C.emptied t /\ restored h t
  end.

Definition recover (a : nat) : tprog hrv :=
  w <- moving false (Raw (at_cell a)) ;
  scoped w (fun l => call false of_any 32%positive [HLoc (active a); HLoc (part_spot l PSome)]).

Lemma copy_back : forall E h n P p r b z,
  let w := C.acceptance_object p r b in
  let v := payload P r b in
  let a := next (client h) in
  numbered h -> enlarged n h z -> placed_result h C.emptied z ->
  memory (autos z) = memory (autos h) -> next (autos h) <= next (autos z) ->
  next (client z) = S a ->
  stands eq (memory (blocks z)) (wrapped true v) (wrapped true w) (seq (next (blocks h)) n) ->
  twp E kernel_special
    (scoped (wrapped true w) (fun l =>
      call false of_any 32%positive [HLoc (active a); HLoc (part_spot l PSome)])) z
    (fun ns t x => ns = spelled E (S a) v /\ recovered E h n v w t x).
Proof.
  intros E h n P p r b z w v a Nu New Old Au Le Clock Rep.
  set (A := seq (next (blocks h)) n) in *.
  set (y := pushed (wrapped true w) z).
  set (l := active a). set (m := part_spot (newest z) PSome).
  assert (G : enlarged n h y) by exact New.
  pose proof (numbered_enlarged _ _ _ G Nu) as N.
  assert (Sl : settled_at y l C.emptied).
  { exact (settled_part _ _ PSome _ _ (settled_pushed (wrapped true w) _ _ _ (placed_cell _ _ _ Old)) eq_refl). }
  assert (Sm : settled_at y m w).
  { exact (settled_part _ _ PSome _ _ (settled_newest (wrapped true w) z) eq_refl). }
  assert (Ap : apart l m).
  { split; intros flag q u t W; rewrite assign_is in W;
      (eapply putting_other; [exact W|reflexivity|reflexivity|left; discriminate]). }
  destruct (payload_copy P r b) as [Ok Plain].
  assert (Can : copying v <> CopyMoved) by (unfold v; rewrite Ok; discriminate).
  assert (Bare : stands eq (memory (blocks y)) v w A) by exact (proj2 (proj2 (proj2 Rep))).
  pose proof (lies_takeable _ _ _ _ _ (stands_lies _ _ _ _ _ Bare) (movable_payload P r b false)) as Tk.
  pose proof (emptied_alike p r b (proj2 (child_takeable _ _ _ Tk))) as Al.
  assert (Empty : stands eq (memory (blocks y)) VMoved C.emptied []) by exact (conj emptied_hollow eq_refl).
  pose proof (capability_assign_goal_holds eq E y l m C_Acceptance 32%positive VMoved C.emptied []
    (acceptance_members (enc_of_prop P) r b) w A (or_introl eq_refl) eq_refl Sl Sm Ap
    (aside_nil l) (aside_nil m) Empty Bare Al (NoDup_nil _) N Can Plain) as W.
  eapply owning_local with (v := wrapped true v) (A := A); [apply seq_NoDup|].
  eapply twp_mono; [exact (member_called E 32%positive _ _ _ eq_refl W)|].
  intros ns t x (Sp & Cost & As & End).
  change (ns = spelled E (next (client z)) v) in Sp.
  change (next (client t) = NativeUnrBufferContracts.copy_clock (next (client z)) v) in Cost.
  change (ends_as x (gives E (next (client z)) v w)) in End.
  change (assigned eq y l [] (List.length A) v t x) in As.
  rewrite Clock in Sp, Cost, End.
  assert (Size : List.length A = n) by apply length_seq. rewrite Size in As.
  unfold recovered. fold a. destruct (gives E (S a) v w) as [u|e] eqn:EndCopy.
  - destruct End as [q ->]. destruct As as (-> & u' & t1 & t2 & More & R1 & Put & R2 & Bl & Fresh).
    rewrite without_nil in Bl. destruct R1 as (M1 & U1 & L1). destruct R2 as (M2 & U2 & L2).
    change (memory (client t1) = memory (client z)) in M1.
    assert (O : placed_result h C.emptied t1) by (unfold placed_result; rewrite M1; exact Old).
    destruct (replaced_arm _ _ _ _ _ O Put) as (B & U & Cell).
    assert (Growth : enlarged n y t) by (unfold enlarged; rewrite Bl, B; exact More).
    pose proof (numbered_enlarged _ _ _ Growth N) as Nt.
    split; [now rewrite U2, U, U1|]. split; [unfold y in L1; rewrite U in L2; lia|].
    split; [exact Nt|]. split.
    + exact (lies_stands _ _ _ _ _ (lies_enlarged _ _ _ _ _ _ _ N (stands_lies _ _ _ _ _ Rep) Growth)).
    + split; [exact Sp|]. split; [exact Cost|]. split; [exact Au|]. split.
      * change (next (autos h) <= next (autos t)). cbn [y pushed autos next] in L1. rewrite U in L2. lia.
      * split; [exact (numbered_without A t Nt)|]. split; [reflexivity|]. exists u'. split.
        -- change (placed_result h u' t). unfold placed_result. rewrite M2. exact Cell.
        -- rewrite (proj1 G) in Fresh. split.
           ++ apply lies_stands. eapply lies_frame; [|exact (LExpected _ _ _ _ _ _ _ _ (stands_lies _ _ _ _ _ Fresh))].
              intros d I0. apply lookup_cleared. unfold A. rewrite in_seq in I0 |- *. lia.
           ++ change (restored h (without (seq (next (blocks h) + n) n) (without A t))).
              rewrite without_without. unfold A. rewrite <- seq_app.
              exact (give_back_new h (n + n) t Nu (enlarged_trans _ _ _ _ _ G Growth)).
  - cbn [ends_as] in End. subst x. destruct As as [R (M & U & L)].
    destruct (enlarged_restored _ _ _ _ G R) as [Used Cleared]. destruct R as [B Lt].
    assert (Nt : numbered t).
    { split; [rewrite B; exact (proj1 N)|]. intros d cell Look. rewrite B in Look.
      specialize (proj2 N _ _ Look) as Bound. lia. }
    split; [exact U|]. split; [exact L|]. split; [exact Nt|].
    split; [rewrite B; exact Rep|]. split; [exact Sp|]. split; [exact Cost|]. split; [exact Au|].
    split; [change (next (autos h) <= next (autos t)); cbn [y pushed autos next] in L; lia|].
    split; [exact (numbered_without A t Nt)|]. split; [reflexivity|]. split.
    + change (placed_result h C.emptied t). unfold placed_result. rewrite M. exact Old.
    + exact (conj (Cleared Nu) Used).
Qed.

Lemma recover_run : forall E h n P p r b,
  let v := payload P r b in let w := C.acceptance_object p r b in
  let a := next (client h) in
  forall u, numbered h -> enlarged n h u ->
  client u = client h -> memory (autos u) = memory (autos h) -> next (autos h) <= next (autos u) ->
  stands eq (memory (blocks u)) (wrapped true v) (wrapped true w) (seq (next (blocks h)) n) ->
  twp E kernel_special (recover a) (at_source u u (wrapped true w))
    (fun ns t x => ns = spelled E (S a) v /\ recovered E h n v w t x).
Proof.
  intros E h n P p r b v w a u Nu G Cl Au Le Rep.
  set (s := at_source u u (wrapped true w)).
  assert (M : lookup a (memory (client s)) = Some (Cell 0 (wrapped true w))).
  { unfold s, at_source, a. cbn [client]. rewrite Cl. apply lookup_cons_eq. }
  unfold recover. eapply twp_sequel.
  - exact (acceptance_obtained E false s _ P p r b true eq _ (raw_cell _ _ _ _ M) Rep).
  - intros ns z x (-> & -> & Left & _ & Blocks & Clock & Own & _).
    destruct Left as (d & j & t & Putt & ->).
    assert (Put : put_at (Raw (at_cell a)) (wrapped true C.emptied) s t).
    { apply put_at_is; [reflexivity|]. exists d. exact Putt. }
    destruct (raw_write _ _ _ _ _ _ M Put) as (_ & Aut & g & Write).
    eapply (copy_back E h n P p r b (later j t)); [exact Nu| | | | | |exact Own].
    + unfold enlarged. rewrite Blocks. exact G.
    + exists (g + 0). cbn [later client]. rewrite Write.
      unfold s, at_source, a. cbn [client]. rewrite Cl. apply update_cons_eq.
    + cbn [later autos]. rewrite Aut. exact Au.
    + cbn [later autos next]. rewrite Aut. change (next (autos h) <= j + next (autos u)). lia.
    + rewrite Clock. unfold s, at_source, a. cbn [client]. now rewrite Cl.
Qed.

(* The valid bit, revision and complete proposition are those of the
   publication, including propositions with physical Box pointers. *)
Lemma recovered_claim : forall M P r w B,
  stands eq M (wrapped true (payload P r true)) (wrapped true w) B ->
  exists p, C.claim w = Some (p, r) /\ stands eq M (enc_of_prop P) p B.
Proof.
  intros M P r w B Whole.
  assert (Rep : stands eq M (payload P r true) w B) by exact (proj2 (proj2 (proj2 Whole))).
  destruct (lies_of_object eq M C_Acceptance _ _ B ltac:(discriminate) (stands_lies _ _ _ _ _ Rep))
    as (gs & -> & (_ & Acc & _) & _).
  destruct (Acc eq_refl) as (p & s & b & -> & _).
  destruct Rep as (_ & _ & _ & A & D & -> & H & _ & X & Y & -> & [Sh ->] & _ & T & F & -> & [Bit ->] & ->).
  injection Sh as ->. destruct b; [|discriminate Bit].
  exists p. split; [reflexivity|]. rewrite app_nil_r. exact H.
Qed.

(* End the surviving object using the value in its actual cell. The
   surrounding automatic storage can then release that cell. *)
Definition dispose E h t := forall k K,
  reach E kernel_special (TRunning (peek (Raw (at_cell (next (client h)))) (fun w => TDelete w k)) K t)
    (fun ns y => ns = [] /\ exists d, y = TRunning k K d /\ restored h d /\ numbered d /\
      autos d = autos t /\ release (next (client h)) (client d) =
        Some (State (memory (client h)) (next (client t)))).

Lemma dispose_result : forall E h t v w A, placed_result h w t -> numbered t ->
  stands eq (memory (blocks t)) (wrapped true v) (wrapped true w) A ->
  NoDup A -> restored h (without A t) -> dispose E h t.
Proof.
  intros E h t v w A Cell N Rep Nd Back k K.
  unfold peek. eapply reach_look; [exact (placed_cell _ _ _ Cell)|].
  eapply end_goal_holds; [exact Rep|exact Nd|exact N|]. apply reach_here.
  split; [reflexivity|]. exists (without A t). split; [reflexivity|].
  split; [exact Back|]. split; [apply numbered_without; exact N|]. split; [reflexivity|].
  destruct Cell as (g & Mem). unfold release. cbn [without client]. rewrite Mem, Nat.eqb_refl. reflexivity.
Qed.

Definition caller E h n P p r u :=
  let v := payload P r true in let w := C.acceptance_object p r true in
  let a := next (client h) in
  forall k K, exists es t x,
    truns E kernel_special (TRunning (recover a k) K (at_source u u (wrapped true w)))
      es (spelled E (S a) v) (lands k K t x) /\
    Forall defined es /\ recovered E h n v w t x /\ dispose E h t /\
    match x with
    | Normal _ => exists o q, placed_result h o t /\ C.claim o = Some (q, r) /\
        stands eq (memory (blocks t)) (enc_of_prop P) q (seq (next (blocks h) + n) n)
    | Thrown e => caused E es e /\ placed_result h C.emptied t /\ C.claim C.emptied = None
    end.

Lemma caller_observed : forall E h n P p r u,
  numbered h -> enlarged n h u ->
  client u = client h -> memory (autos u) = memory (autos h) -> next (autos h) <= next (autos u) ->
  stands eq (memory (blocks u)) (wrapped true (payload P r true))
    (wrapped true (C.acceptance_object p r true)) (seq (next (blocks h)) n) ->
  caller E h n P p r u.
Proof.
  intros E h n P p r u Nu G Cl Au Le Rep k K.
  destruct (recover_run E h n P p r true u Nu G Cl Au Le Rep k K)
    as (es & ns & y & Run & Def & t & x & -> & Sp & R).
  exists es, t, x. rewrite <- Sp. split; [exact Run|]. split; [exact Def|]. split; [exact R|].
  destruct R as (_ & _ & _ & Nt & Step).
  destruct (gives E (S (next (client h))) (payload P r true) (C.acceptance_object p r true)) as [w|e] eqn:End.
  - destruct Step as (-> & o & Cell & Stored & Back). split.
    + exact (dispose_result _ _ _ _ _ _ Cell Nt Stored (seq_NoDup _ _) Back).
    + destruct (recovered_claim _ _ _ _ _ Stored) as (q & Claim & S).
      exists o, q. exact (conj Cell (conj Claim S)).
  - destruct Step as (-> & Cell & Back). split.
    + eapply dispose_result with (v := VMoved) (A := []); [exact Cell|exact Nt| |constructor|now rewrite without_nil].
      exact (conj eq_refl (conj eq_refl (conj eq_refl (conj emptied_hollow eq_refl)))).
    + split; [|exact (conj Cell eq_refl)].
      exact (copy_refusal _ _ _ _ _ _ _ _ _ Run Sp (proj1 (payload_copy P r true)) End).
Qed.

Theorem checked_recovery_at : forall H, NativeUnrScope.m7 H -> forall c im s es u t result v,
  start H source_octets entry_point s ->
  observe_arguments H s = Some (Check c im) ->
  NativeUnrTarget.path H s es u ->
  observe_exit H u = Some (Returned t result) -> verdict_of result = Publishes v ->
  publication c result v /\
  forall a D op j, let h := HStore t a D op j in numbered h ->
  exists P n z p,
    result = RVal (wrapped true (payload P (revision c) true)) /\
    C.claim (payload P (revision c) true) = Some (v, revision c) /\
    enlarged n h z /\
    let w := C.acceptance_object p (revision c) true in
    let init := HStore (client h) (autos h) (blocks z) (operation h) (asked h) in
    forall k K, reach (machine c) kernel_special (TRunning (into_expected w k) K init)
      (fun ns y => ns = [] /\ exists d,
        y = TRunning (k (wrapped true w)) K d /\ aged init d /\
        caller (machine c) h n P p (revision c) d).
Proof.
  intros H Ref c im s es u t result v St Args Path Exit Verdict.
  destruct (checked_result_at H Ref _ _ _ _ _ _ _ _ St Args Path Exit Verdict) as [Pub Run].
  split; [exact Pub|]. intros a D op j h Nu.
  destruct (Run a D op j Nu) as (P & n & z & p & Eq & Claim & G & _ & [_ Convert] & _).
  exists P, n, z, p. split; [exact Eq|]. split; [exact Claim|]. split; [exact G|].
  intros w init k K. eapply reach_mono; [exact (Convert k K)|].
  intros ns y (-> & d & -> & Age & _ & Rep & _). split; [reflexivity|]. exists d.
  split; [reflexivity|]. split; [exact Age|]. destruct Age as (Cl & Bl & _ & _ & Au & Le).
  eapply caller_observed; [exact Nu| |exact Cl|exact Au|exact Le|exact Rep].
  unfold enlarged. rewrite Bl. exact G.
Qed.

Local Abbreviation buffer := NativeUnrBufferSorted.sorted_buffer.

(* The conversion is inside check. Everything from the placement of
   its returned value in the caller's cell belongs to the ABI client. *)
Theorem checked_recovery : forall c im s es u t result v,
  start buffer source_octets entry_point s ->
  observe_arguments buffer s = Some (Check c im) ->
  NativeUnrTarget.path buffer s es u ->
  observe_exit buffer u = Some (Returned t result) -> verdict_of result = Publishes v ->
  publication c result v /\
  forall a first, let h := HStore t a (State [] first) (next t) 0 in
  exists P n z p,
    result = RVal (wrapped true (payload P (revision c) true)) /\
    C.claim (payload P (revision c) true) = Some (v, revision c) /\
    enlarged n h z /\
    let w := C.acceptance_object p (revision c) true in
    let init := HStore (client h) (autos h) (blocks z) (operation h) (asked h) in
    forall k K, reach (machine c) kernel_special (TRunning (into_expected w k) K init)
      (fun ns y => ns = [] /\ exists d,
        y = TRunning (k (wrapped true w)) K d /\ aged init d /\
        caller (machine c) h n P p (revision c) d).
Proof.
  intros c im s es u t result v St Args Path Exit Verdict.
  destruct (checked_recovery_at buffer NativeUnrBufferSorted.sorted_buffer_refined
    _ _ _ _ _ _ _ _ St Args Path Exit Verdict) as [Pub Run].
  split; [exact Pub|]. intros a first h. apply Run. apply numbered_none.
Qed.
