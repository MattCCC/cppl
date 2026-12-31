(* Context::define takes its Definition by value. Replay that delivery
   on the actual caller storage, including a move from a sibling of the
   receiver. Validate a versioned access before exposing a private root
   to the member machine. The two stores may describe a moved-from
   Definition differently, but neither operation changes its Context. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelOpenObjects NativeObligations NativeUnrTarget
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic NativeUnrTableNames
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialCopy
  NativeUnrSpecialContext NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialSource.
From CppL Require NativeUnrTableSource NativeUnrTableLibrary NativeUnrSpecialLibrary
  NativeUnrSpecialBoxAccess NativeUnrSpecialCapability NativeUnrSpecialBoxAssign
  NativeKernelProjectionApart NativeKernelDefine NativeKernelDefinitionRefinement
  NativeKernelOpenDefinition NativeKernelOpenDefinitionRefusal.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module D := NativeKernelDefine.
Module G := NativeUnrSpecialGoals.

Definition local_view p := Raw (Place (root p) None (NativeCxxValue.path p)).
Definition handing r :=
  match r with
  | RVal v => HVal v
  | RLoc p => HLoc (local_view p)
  | RMove p => HMove (local_view p)
  end.
Definition delivered E h c ctx r v :=
  let s := client h in
  let ns := match r with RLoc _ => G.spelled E (next s) v | _ => [] end in
  let code := NativeUnrSpecialLibrary.obtain kernel_written NativeUnrTableSource.kernel_shape false (handing r) in
  forall k K, exists es t x N,
    truns E kernel_special (TRunning (code k) K h) es ns (lands k K t x) /\ Forall defined es /\
    D.passed (memory s) r N /\ fetch N c = Some ctx /\
    settled_at t (Raw c) ctx /\ numbered t /\
    (forall d, let u := State N (next (client t)) in
     NativeCxxMachine.obtain E r d s = Some
       match x with Normal w => Returned u w | Thrown ex => Raised u ex end) /\
    match x with
    | Normal w => w = v /\ blocks t = blocks h /\
        match r with
        | RMove p =>
            leaves (local_view p) (left_by v) h t /\ settled_at t (local_view p) (left_by v) /\
            stands eq (memory (blocks t)) (moved_from v) (left_by v) [] /\
            next (client t) = next s
        | _ => client t = State N (next (client t)) /\ rested h t
        end
    | Thrown ex => caused E es ex /\ client t = State N (S (next s)) /\ rested h t /\ restored h t
    end.

Local Lemma live : forall h p v, fetch (memory (client h)) p = Some v ->
  settled_at h (local_view p) v.
Proof.
  intros * Read. split; [|repeat split].
  change (fetch (memory (client h)) (Place (root p) None (NativeCxxValue.path p)) = Some v).
  unfold fetch in Read |- *. cbn [local_view root current version NativeCxxValue.path].
  destruct (lookup (root p) (memory (client h))) as [cl|]; [|discriminate].
  destruct (current p cl); [exact Read|discriminate].
Qed.

Local Lemma inline_argument : forall d, inline (enc_any_definition d).
Proof.
  intros [id name Ps R t]. unfold enc_any_definition.
  cbn [any_id any_name any_parameters any_result any_body].
  pose proof (NativeUnrSpecialBoxAccess.inline_open_type R).
  pose proof (NativeUnrSpecialBoxAccess.inline_open_term t).
  assert (Forall (fun u => inline (enc_any_type u)) Ps)
    by (apply Forall_forall; intros; apply NativeUnrSpecialBoxAccess.inline_open_type).
  encoded_parts.
Qed.

Local Lemma by_value : forall E h c ctx r d,
  let v := enc_any_definition d in
  numbered h -> settled_at h (Raw c) ctx ->
  D.passes (memory (client h)) r v ->
  (forall p, r = RMove p -> distinct (local_view p) (Raw c)) ->
  (forall M, D.passed (memory (client h)) r M -> fetch M c = Some ctx) ->
  delivered E h c ctx r v.
Proof.
  intros E h c ctx r d v Nu Receiver Pass Apart Stay.
  pose proof (inline_argument d) as In.
  pose proof (inline_stands _ In eq (memory (blocks h))) as Rep.
  pose proof (NativeKernelOpenDefinition.any_definition_copies d) as Ok.
  fold v in Rep,Ok. assert (Can : copying v <> CopyMoved) by congruence.
  destruct r as [w|p|p]; cbn [D.passes] in Pass.
  - subst w. cbv beta delta [delivered]. intros s ns code k K.
    destruct (twp_done E kernel_special _ v h (fun notes b a => notes = [] /\ b = h /\ a = Normal v)
      (conj eq_refl (conj eq_refl eq_refl)) k K) as (fs & _ns & z & Step & Safe & u & a & -> & -> & -> & ->).
    exists fs,h,(Normal v),(memory s). split; [exact Step|]. split; [exact Safe|].
    split; [reflexivity|]. split; [exact (Stay _ eq_refl)|].
    split; [exact Receiver|]. split; [exact Nu|].
    unfold s. destruct (client h). split; [intros; reflexivity|]. repeat split; try reflexivity; try lia.
  - cbv beta delta [delivered]. intros s ns code k K.
    pose proof (live _ _ _ Pass) as Slot.
    pose proof (copy_goal_holds eq E h (local_view p) v v [] (proj1 Slot) Rep Nu Can (proj1 In)) as Copy.
    destruct (numbered_twp _ _ _ _ _ _ Copy Nu k K)
      as (es & ops & y & Run & Def & t & x & -> & (-> & Rest & Clock & a & -> & Post) & Nt).
    exists es,t,(G.gives E (next s) v a),(memory s).
    unfold looked in Run. rewrite (proj1 (proj2 Slot)) in Run.
    split; [exact Run|]. split; [exact Def|].
    split; [reflexivity|]. split; [exact (Stay _ eq_refl)|].
    split.
    { destruct Receiver as [Get Tail]. split; [|exact Tail].
      change (fetch (memory (client t)) c = Some ctx). now rewrite (proj1 Rest). }
    split; [exact Nt|].
    pose proof (NativeUnrSpecialBoxAssign.gives_case E (next s) v a v) as Result.
    fold s in Clock,Post,Run.
    split.
    { intro j.
      assert (Get : NativeCxxMachine.load p j s = Some (Returned s v)).
      { unfold NativeCxxMachine.load. fold s in Pass. now rewrite Pass. }
      unfold NativeCxxMachine.obtain, chain. rewrite Get. cbv beta iota.
      rewrite (G.library_copy E v j s Can), Clock.
      destruct (G.gives E (next s) v a) as [z|e].
      - destruct Result as [-> Same]. destruct Post as [More Child].
        destruct (proj1 (proj2 In _ _ _ _) Child) as [-> _]. now rewrite Same.
      - now rewrite Result. }
    destruct (G.gives E (next s) v a) as [z|e] eqn:Answer.
    + destruct Result as [-> Same]. destruct Post as [More Child].
      destruct (proj1 (proj2 In _ _ _ _) Child) as [-> _]. split; [reflexivity|].
      split; [exact (no_new_blocks _ _ More)|]. split; [|exact Rest].
      unfold s. rewrite <- (proj1 Rest). now destruct (client t).
    + split; [exact (copy_refusal _ _ _ _ _ _ _ _ _ Run eq_refl Ok Answer)|].
      split; [|exact (conj Rest Post)].
      assert (Asks : NativeUnrBufferContracts.copy_asks v = true).
      { unfold G.gives, NativeUnrBufferContracts.copy_gives in Answer.
        destruct (NativeUnrBufferContracts.copy_asks v); [reflexivity|discriminate]. }
      unfold NativeUnrBufferContracts.copy_clock in Clock. rewrite Asks in Clock.
      rewrite <- Clock. unfold s. rewrite <- (proj1 Rest). now destruct (client t).
  - cbv beta delta [delivered]. intros s ns code k K.
    pose proof (live _ _ _ Pass) as Slot.
    pose proof (stands_lies _ _ _ _ _ Rep) as Lies.
    pose proof (NativeUnrSpecialCapability.copy_movable _ _ _ _ _ Lies Ok) as Move.
    pose proof (lies_takeable _ _ _ _ _ Lies Move) as Take.
    assert (Do : twp E kernel_special code h
      (fun ops t x => ops = [] /\ x = Normal v /\ leaves (local_view p) (left_by v) h t)).
    { unfold code. cbn [handing NativeUnrSpecialLibrary.obtain].
      eapply twp_have; [exact Slot|reflexivity|]. exact (take_does E v Take _ _ Slot). }
    destruct (Do k K) as (es & ops & y & Run & Def & t & x & -> & -> & -> & Left).
    destruct (D.assign_some false _ _ _ VMoved Pass ltac:(intros; discriminate)) as [u Written].
    exists es,t,(Normal v),(update (root p) u (memory s)).
    split; [exact Run|]. split; [exact Def|]. split; [exact Written|]. split; [exact (Stay _ Written)|].
    split; [exact (leaves_other _ _ _ _ _ _ Left eq_refl (Apart _ eq_refl) Receiver)|].
    split; [exact (leaves_numbered _ _ _ _ Left eq_refl Nu)|].
    pose proof (proj1 (proj2 (proj2 (leaves_clocks _ _ _ _ Left)))) as Clock. fold s in Clock.
    split.
    { intro j.
      assert (Get : NativeCxxMachine.load p j s = Some (Returned s v)).
      { unfold NativeCxxMachine.load. fold s in Pass. now rewrite Pass. }
      unfold NativeCxxMachine.obtain, chain, NativeCxxMachine.store. rewrite Get. cbv beta iota.
      assert (Scalar : is_scalar v = false) by reflexivity.
      assert (Spent : moved_from v = VMoved) by reflexivity.
      fold s in Written. rewrite Scalar, Spent, Written, Clock. reflexivity. }
    split; [reflexivity|].
    split.
    { destruct Left as (n & j & z & Put & ->).
      destruct (putting_some _ _ _ _ _ Put) as (M & _ & ->). reflexivity. }
    split; [exact Left|]. split; [exact (leaves_settled _ _ _ _ _ Slot (left_fits _ Take) Left)|].
    exact (conj (left_goal_holds _ _ _ _ _ Rep Move _) Clock).
Qed.

Definition on_entry i :=
  match i with
  | Define x => forall h,
      memory (client h) = memory (store_before x) -> numbered h ->
      delivered (host x) h (context_place x) (context_before x)
        (definition_argument x) (given_definition x)
  | DefineGap x => forall h,
      memory (client h) = memory (open_store x) -> numbered h ->
      delivered (open_host x) h (open_context_place x) (open_context_before x)
        (open_definition_argument x) (enc_any_definition (open_given x))
  | _ => True
  end.

Local Lemma open_entry : forall x, open_extendable x -> on_entry (DefineGap x).
Proof.
  intros x Open h Image Nu. apply by_value; [exact Nu| | | |].
  - split; [|repeat split].
    change (fetch (memory (client h)) (open_context_place x) = Some (open_context_before x)).
    rewrite Image. exact (proj1 (proj2 Open)).
  - rewrite Image. exact (NativeKernelOpenDefinitionRefusal.open_argument_passes _ Open).
  - intros p Source. right. destruct (Nat.eq_dec (root p) (open_context_cell x)) as [Equal|Other].
    + right. apply NativeKernelProjectionApart.divergent_exact.
      destruct Open as (_ & _ & _ & _ & Apart & _). exact (Apart p Source Equal).
    + left. exact Other.
  - rewrite Image. intros N Passed. exact (NativeKernelOpenDefinitionRefusal.open_context_passed x N Open Passed).
Qed.

(* The same operation serves both entries. The image of a complete
   Definition supplies the fit needed to expose its open encoding. *)
Theorem from_caller : forall i, represented i -> on_entry i.
Proof.
  intros [c im|x|c im|x] Rep; [exact I| |exact I|exact (open_entry x (proj1 Rep))].
  change (extendable x) in Rep.
  pose proof Rep as (_ & _ & _ & _ & _ & _ & Given).
  apply NativeKernelDefinitionRefinement.hosted_representable,
    NativeKernelDefinitionRefinement.definition_object_fits in Given.
  destruct Given as (_ & _ & _ & Ps & Result & Body).
  destruct (NativeKernelOpenDefinition.registered_extension_is_open x Rep Ps Result Body) as [Open Whole].
  pose proof (open_entry _ Open) as Delivery.
  cbn [on_entry] in Delivery. rewrite (NativeKernelOpenDefinition.walked_definition _ Whole) in Delivery.
  destruct (NativeKernelOpenDefinition.fits_walk_definition (given_id x) (given_name x)
    _ _ _ Ps Result Body) as [_ Same].
  cbn [NativeKernelOpenDefinition.open_of_extension open_given] in Delivery.
  rewrite Same in Delivery. exact Delivery.
Qed.
