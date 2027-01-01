(* Overwrite the owner of an earlier publication or a new copy. The
   source and destination are active arms of two expected objects. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelPublicStack
  KernelEntry NativeObligations NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialLibrary NativeUnrSpecialSource
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialCode
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialGive
  NativeUnrSpecialCapability NativeUnrSpecialContext NativeUnrSpecialAcceptanceStorage
  NativeUnrSpecialAcceptance NativeUnrSpecialReturn NativeUnrSpecialRecovery NativeUnrSpecialEnd NativeUnrSpecialBoxAssign
  NativeUnrValueMoves NativeUnrReturnMoves.
From CppL Require NativeCxxLogic NativeKernelReachedTokens NativeKernelCapabilityMembers NativeKernelSoundness NativeUnrPublicationHistory
  NativeUnrMachine NativeUnrBufferContracts NativeUnrReturnCopies NativeUnrPublicationReturn NativeUnrPublishedHeap.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module C := NativeKernelCapabilityMembers.
Module R := NativeUnrReturnCopies.

(* The scalar conversions in an assignment are identities on represented
   inputs. A vector takes the buffer and a Box takes the pointer. *)
Local Ltac scalar_fields sub :=
  cbn [enc_int representable] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat first [exact I | reflexivity | solve [sub] | split |
    solve [cbv beta iota delta [adapt]; rewrite convert_in_kind by assumption; reflexivity] |
    contradiction].

(* The active variant may change. In the equal arm, only the incoming
   scalar has to fit. A Box moves its owner, independently of the object
   stored through that owner. *)
Local Lemma type_target : forall E under old T,
  representable E under (enc_type T) -> alike (enc_ty old) (enc_type T).
Proof.
  intros E under [] [] Fit; unfold enc_ty, enc_type in *;
    cbn [NativeTypeAdmission.encode_native_type enc_type_node enc_int] in *;
    scalar_fields ltac:(fail).
Qed.

Local Lemma term_target : forall E under old t,
  representable E under (enc_term t) -> alike (enc_of_term old) (enc_term t).
Proof.
  intros E under [] [] Fit; unfold enc_of_term, enc_term in *; cbn [native_of_term enc_term_node enc_int] in *;
    scalar_fields ltac:(eapply type_target; eassumption).
Qed.

Local Lemma prop_target : forall E under old P,
  representable E under (enc_prop P) -> alike (enc_of_prop old) (enc_prop P).
Proof.
  intros E under [] [] Fit; unfold enc_of_prop, enc_prop in *; cbn [native_of_prop enc_prop_node] in *;
    scalar_fields ltac:(first [eapply type_target; eassumption | eapply term_target; eassumption]).
Qed.

Local Lemma node : forall M i x p A,
  stands eq M (node_value i x) p A ->
  exists y, p = node_value i y /\ lies eq M x y A.
Proof.
  intros * Rep. destruct (lies_of_object eq M C_Proposition _ _ _ ltac:(discriminate)
    (stands_lies _ _ _ _ _ Rep)) as (gs & -> & _ & Ms).
  inversion Ms as [|f v w fs tail B D U T]; subst. inversion T; subst.
  destruct (lies_of_alternative _ _ _ _ _ _ U) as (y & -> & L).
  rewrite app_nil_r. now exists y.
Qed.

Local Lemma pointer : forall M v w A, lies eq M (box v) w A -> exists a, w = box_at a.
Proof.
  intros * Rep. inversion Rep; subst; try contradiction; try (exfalso; congruence). eauto.
Qed.

Local Ltac reveal_fields :=
  repeat match goal with
  | X : lies eq _ (enc_ty ?t) _ _ |- _ =>
      destruct (proj1 (proj2 (inline_type t) _ _ _ _) (lies_stands _ _ _ _ _ X)) as [-> _]; clear X
  | X : lies eq _ (enc_of_term ?t) _ _ |- _ =>
      destruct (proj1 (proj2 (inline_term t) _ _ _ _) (lies_stands _ _ _ _ _ X)) as [-> _]; clear X
  | X : lies eq _ (box _) _ _ |- _ => destruct (pointer _ _ _ _ X) as [? ->]; clear X
  | X : lies eq ?M (VObj ?c ?fs) ?z ?A |- _ =>
      destruct (lies_of_object eq M c fs z A ltac:(discriminate) X) as (? & ? & _ & ?); clear X; subst z
  | X : members (lies eq _) _ _ _ |- _ => inversion X; subst; clear X
  end.

Local Lemma stored_pair : forall M Q q A P p B,
  stands eq M (enc_of_prop Q) q A -> stands eq M (enc_of_prop P) p B ->
  alike (enc_of_prop Q) (enc_of_prop P) -> alike q p.
Proof.
  intros M [] q A P rhs B Old New Self;
    rewrite ?enc_prop_eq, ?enc_prop_all, ?enc_prop_ex, ?enc_prop_imp, ?enc_prop_and,
      ?enc_prop_or, ?enc_prop_false in Old,Self;
    destruct (node _ _ _ _ _ Old) as (u & -> & Left); clear Old;
    destruct P; rewrite ?enc_prop_eq, ?enc_prop_all, ?enc_prop_ex, ?enc_prop_imp, ?enc_prop_and,
      ?enc_prop_or, ?enc_prop_false in New,Self;
    destruct (node _ _ _ _ _ New) as (v & -> & Right); clear New;
    try solve [repeat split].
  all: reveal_fields; cbn [alike Nat.eqb] in Self |- *; exact Self.
Qed.

Local Lemma inside : forall M P p r b A,
  stands eq M (payload P r b) (C.acceptance_object p r b) A -> stands eq M (enc_of_prop P) p A.
Proof.
  intros * (_ & _ & _ & B & D & -> & Rep & _ & X & Y & -> & [_ ->] & _ & T & F & -> & [_ ->] & ->).
  rewrite app_nil_r. exact Rep.
Qed.

(* The successful assignment retires the previous owner. The entire
   source proposition is still represented by its original block names. *)
Definition retired_owner t v w cells old :=
  numbered t /\ stands eq (memory (blocks t)) v w cells /\
  forall a, In a old -> lookup a (memory (blocks t)) = None.

Local Lemma retire : forall h t v w cells old,
  numbered h -> stands eq (memory (blocks h)) v w cells ->
  (forall a, In a old -> ~ In a cells) -> blocks t = blocks (without old h) ->
  retired_owner t v w cells old.
Proof.
  intros * Nu Rep Sep End. split; [exact (numbered_blocks _ _ End (numbered_without _ _ Nu))|].
  rewrite End. split.
  - apply lies_stands. eapply lies_frame; [|exact (stands_lies _ _ _ _ _ Rep)].
    intros a InA. apply lookup_cleared. exact (fun Old => Sep a Old InA).
  - intros a InA. exact (lookup_cleared_in a old (memory (blocks h)) InA).
Qed.

(* The assignment target is the younger object. End both active arms
   in that order, reading the source only after the first destructor.
   The allocation names stay spent even on the exceptional path. *)
Definition cleanup E base l m t := forall k K,
  reach E kernel_special
    (TRunning (peek l (fun a => TDelete a (peek m (fun b => TDelete b k)))) K t)
    (fun ns y => ns = [] /\ exists d, y = TRunning k K d /\
      restored base d /\ numbered d /\ client d = client t /\ autos d = autos t /\
      next (blocks d) = next (blocks t)).

Local Lemma end_pair : forall E base l m t o a X v b Y,
  numbered t -> settled_at t l a -> settled_at t m b -> aside m X ->
  stands eq (memory (blocks t)) o a X -> NoDup X ->
  restored base (without X t) ->
  stands eq (memory (blocks base)) v b Y -> NoDup Y ->
  cleanup E (without Y base) l m t.
Proof.
  intros * Nu L R Free Dst A [Mem Time] Src B k K.
  unfold peek. eapply reach_look; [exact L|].
  eapply end_goal_holds; [exact Dst|exact A|exact Nu|].
  eapply reach_look; [exact (settled_without _ _ _ _ Free R)|].
  eapply (end_goal_holds eq E _ v b Y); [rewrite Mem; exact Src|exact B|apply numbered_without; exact Nu|].
  apply reach_here. split; [reflexivity|]. exists (without Y (without X t)).
  split; [reflexivity|]. split.
  - split; [cbn [without blocks] in Mem |- *; now rewrite Mem|exact Time].
  - split; [now apply numbered_without, numbered_without|]. repeat split.
Qed.

Local Lemma end_copy : forall h n u t old,
  numbered h -> enlarged n h u -> blocks t = blocks (without old u) ->
  restored (without old h) (without (seq (next (blocks h)) n) t).
Proof.
  intros * Nu More Gone. pose proof (give_back_new _ _ _ Nu More) as [Mem Time].
  set (xs := seq (next (blocks h)) n) in *.
  change (cleared xs (memory (blocks u)) = memory (blocks h)) in Mem.
  change (cleared xs (memory (blocks t)) = cleared old (memory (blocks h)) /\
    next (blocks h) <= next (blocks t)).
  rewrite Gone, <- Mem. split; [|exact Time].
  change (cleared xs (cleared old (memory (blocks u))) = cleared old (cleared xs (memory (blocks u)))).
  rewrite !cleared_app. apply cleared_same. intro a. rewrite !in_app_iff. tauto.
Qed.

Definition replace E h q P p r (cells : list nat) u old :=
  let v := payload P r true in let w := C.acceptance_object p r true in
  let y := pushed u h in let l := part_spot (newest h) PSome in
  let m := part_spot (Raw q) PSome in let c := next (client h) in
  (forall k K, exists es t x,
    truns E kernel_special (TRunning (TCall false of_any 32%positive [HLoc l; HLoc m] k) K y)
      es (spelled E c v) (lands k K t x) /\ Forall defined es /\
    next (client t) = NativeUnrBufferContracts.copy_clock c v /\
    assigned eq y l old (length cells) v t x /\
    cleanup E (without cells (without old h)) l m t /\
    match gives E c v w with
    | Normal _ => x = Normal (HLoc l) /\ memory (client t) = memory (client h) /\
        retired_owner t v w cells old /\ exists a, settled_at t l a /\
        R.copied_claim P r (memory (blocks t)) (wrapped true a) (seq (next (blocks h)) (length cells))
    | Thrown ex => x = Thrown ex /\ caused E es ex
    end) /\
  twp E kernel_special (call false of_any 34%positive [HLoc l; HMove m]) y
    (fun ns t x => ns = [] /\ x = Normal (HLoc l) /\ exchanged l w m C.emptied old y t /\
      settled_at t l w /\ settled_at t m C.emptied /\ retired_owner t v w cells old /\
      cleanup E (without cells (without old h)) l m t).

Local Lemma overwrite : forall E h q P p r cells Q p' r' valid old,
  numbered h -> version q = None -> alike (enc_of_prop Q) (enc_of_prop P) ->
  spot_fetch h (Raw q) = Some (wrapped true (C.acceptance_object p r true)) ->
  stands eq (memory (blocks h)) (payload P r true) (C.acceptance_object p r true) cells ->
  NoDup cells -> (forall a, In a old -> ~ In a cells) ->
  NoDup old -> stands eq (memory (blocks h)) (payload Q r' valid) (C.acceptance_object p' r' valid) old ->
  replace E h q P p r cells (wrapped true (C.acceptance_object p' r' valid)) old.
Proof.
  intros E h q P p r cells Q p' r' valid old Nu V Al Here Src Unique Sep Nd Old.
  cbv beta delta [replace]. intros v w y l m c.
  set (w' := C.acceptance_object p' r' valid).
  assert (From : settled_at h (Raw q) (wrapped true w)) by (split; [exact Here|repeat split; exact V]).
  assert (Sm : settled_at y m w).
  { eapply settled_part; [exact (settled_pushed _ _ _ _ From)|reflexivity]. }
  assert (Sl : settled_at y l w').
  { eapply settled_part; [exact (settled_newest _ _)|reflexivity]. }
  pose proof (proj1 (proj2 (retire h (without old h) v w cells old Nu Src Sep eq_refl))) as Left.
  assert (Source : forall t, memory (client t) = memory (client h) -> settled_at t m w).
  { intros t T. eapply (settled_part t (Raw q) PSome (wrapped true w)); [|reflexivity].
    change (settled_at t (Raw q) (wrapped true w)).
    split; [|repeat split; exact V]. change (fetch (memory (client t)) q = Some (wrapped true w)).
    rewrite T. exact Here. }
  assert (Ap : apart l m).
  { split; intros flag b z t W; rewrite assign_is in W;
      (eapply putting_other; [exact W|first [reflexivity|exact V]|first [reflexivity|exact V]|left; discriminate]). }
  assert (D : distinct l m) by (left; discriminate).
  destruct (payload_copy P r true) as [Ok Plain].
  pose proof (stands_lies _ _ _ _ _ Old) as O. pose proof (stands_lies _ _ _ _ _ Src) as S.
  pose proof (stored_pair _ _ _ _ _ _ _ (inside _ _ _ _ _ _ Old) (inside _ _ _ _ _ _ Src) Al) as Pair.
  assert (Ak : alike w' w) by (destruct valid; repeat first [exact Pair | split]).
  split.
  - assert (Can : copying v <> CopyMoved) by (unfold v; rewrite Ok; discriminate).
    pose proof (capability_assign_goal_holds eq E y l m C_Acceptance 32%positive (payload Q r' valid) w' old
      (acceptance_members (enc_of_prop P) r true) w cells (or_introl eq_refl) eq_refl Sl Sm Ap
      I I Old Src Ak Nd Nu Can Plain) as W.
    intros k K. destruct (member_called E 32%positive _ _ _ eq_refl W k K)
      as (es & ns & z & Run & Def & t & x & -> & Sp & Cost & As & End).
    change (ns = spelled E c v) in Sp. change (ends_as x (gives E c v w)) in End.
    exists es,t,x. rewrite <- Sp. split; [exact Run|]. split; [exact Def|].
    split; [exact Cost|]. split; [exact As|].
    destruct (gives E c v w) as [z'|ex] eqn:G.
    + destruct End as [b ->]. destruct As as (-> & a & t1 & t2 & More & A & Put & B & Gone & Fresh).
      assert (Wrapped : stands eq (memory (blocks t)) (wrapped true v) (wrapped true a)
        (seq (next (blocks h)) (length cells))) by exact (conj eq_refl (conj eq_refl (conj eq_refl Fresh))).
      destruct (recovered_claim _ _ _ _ _ Wrapped) as (prop & H & Rep).
      apply (put_at_is l _ _ _ eq_refl) in Put as [n Write].
      destruct (putting_some _ _ _ _ _ Write) as (M & _ & Store).
      assert (Client : memory (client t) = memory (client h)).
      { rewrite (proj1 B), Store. exact (proj1 A). }
      assert (Gone' : blocks t = blocks (without old t1)) by (rewrite Gone, Store; reflexivity).
      assert (Kept : retired_owner t v w cells old).
      { refine (retire t1 t v w cells old (numbered_enlarged _ _ _ More Nu) _ Sep Gone').
        apply lies_stands. exact (lies_enlarged _ _ y t1 _ _ _ Nu S More). }
      assert (Target : settled_at t l a).
      { apply NativeUnrPublicationHistory.claim_shape in H. subst a.
        apply (settled_rested _ _ l _ B eq_refl).
        eapply settled_put; [exact (settled_rested _ _ l _ A eq_refl Sl)| |exact Write].
        eexists; split; reflexivity. }
      split.
      * exact (end_pair E (without old h) l m t v a _ v w cells (proj1 Kept) Target
          (Source t Client) I Fresh (seq_NoDup _ _) (end_copy y _ _ _ old Nu More Gone') Left Unique).
      * split; [reflexivity|]. split; [exact Client|]. split; [exact Kept|].
        exists a. split; [exact Target|]. exists a. split; [reflexivity|]. exists prop. exact (conj H Rep).
    + split; [|exact (conj End (copy_refusal _ _ _ _ _ _ _ _ _ Run Sp Ok G))].
      rewrite End in As. destruct As as [[Mem Time] Rest].
      assert (Num : numbered t).
      { unfold numbered. rewrite Mem. split; [exact (proj1 Nu)|].
        exact (NativeCxxLogic.below_later _ _ _ (proj2 Nu) Time). }
      refine (end_pair E (without old h) l m t (payload Q r' valid) w' old v w cells Num
        (settled_rested _ _ l _ Rest eq_refl Sl) (Source t (proj1 Rest)) I _ Nd _ Left Unique).
      * rewrite Mem. exact Old.
      * split; [cbn [without blocks]; now rewrite Mem|exact Time].
  - pose proof (lies_takeable _ _ _ _ _ S (movable_payload P r true false)) as Tk.
    destruct (child_takeable _ _ _ Tk) as [Take Pr].
    apply member_called; [reflexivity|]. intros k K.
    eapply reach_mono; [exact (accepted_given E false of_any eq y l m (payload Q r' valid) p' r' valid p r true old
      (give_does E p Take) Take Pr Pair O Nd Nu Sl Sm D I I k K)|].
    intros ns z (t & x & -> & -> & -> & Ex). exists t, (Normal (HLoc l)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ex|].
    destruct (exchanged_settled y l m w' w w C.emptied old t Sl Sm
      ltac:(eexists; split; reflexivity) ltac:(eexists; split; reflexivity) D I I Ex) as [L R].
    split; [exact L|]. split; [exact R|].
    assert (Gone : blocks t = blocks (without old h)).
    { destruct Ex as (i & j & step & s1 & s2 & U & W & ->).
      destruct (putting_some _ _ _ _ _ W) as (M & _ & ->).
      destruct (putting_some _ _ _ _ _ U) as (N & _ & ->). reflexivity. }
    pose proof (retire h t v w cells old Nu Src Sep Gone) as Kept. split; [exact Kept|].
    rewrite <- (without_nil (without cells (without old h))).
    refine (end_pair E _ l m t v w cells VMoved C.emptied [] (proj1 Kept) L R I
      (proj1 (proj2 Kept)) Unique _ (conj emptied_hollow eq_refl) (NoDup_nil _)).
    split; cbn [without blocks]; rewrite Gone; [reflexivity|apply Nat.le_refl].
Qed.

(* The blocks of an earlier owner belong to the initial store. No name
   issued to the new publication can occur in that owner. *)
Local Lemma prior_bound : forall n h z, enlarged n h z -> numbered z ->
  NativeCxxLogic.below (next (blocks h)) (memory (blocks h)).
Proof.
  intros n h z (Clock & M & Seq & Mem) [Nd Low] a c L.
  pose proof (NativeKernelReachedTokens.lookup_root _ _ _ L) as Used.
  rewrite Mem, map_app in Nd. rewrite Mem in Low.
  destruct (named_in a (M ++ memory (blocks h)) ltac:(rewrite map_app; now apply in_or_app; right))
    as [b Read].
  specialize (Low _ _ Read). rewrite Clock in Low.
  destruct (Nat.lt_ge_cases a (next (blocks h))) as [Lt|Ge]; [exact Lt|].
  exfalso. refine (NativeUnrSpecialEnd.nodup_apart _ _ a Nd _ Used).
  rewrite Seq, <- in_rev, in_seq. exact (conj Ge Low).
Qed.

Definition earlier_owners h n P p r t q :=
  let cells := seq (next (blocks h)) n in
  forall Q other token valid old,
    let w := C.acceptance_object other token valid in
    NoDup old -> stands eq (memory (blocks h)) (payload Q token valid) w old ->
    (forall a, In a old -> ~ In a cells) /\
    stands eq (memory (blocks t)) (payload Q token valid) w old /\
    forall E, replace E t q P p r cells (wrapped true w) old.

(* Earlier owners survive both exits of the named copy. A successful
   copy can itself be the destination, at the clock left by the copy. *)
Definition after_copy h n P p r d :=
  let v := wrapped true (payload P r true) in
  let w := wrapped true (C.acceptance_object p r true) in
  let ty := result_type true in let q := at_cell (next (client d)) in
  let b := at_source d d w in let cells := seq (next (blocks h)) n in
  forall E T sc par env binding k K,
    (binding = B.BLvalue ty (Raw q) \/ (binding = B.BObj ty (Raw q) /\ constant (par_type par) = true)) ->
    let body := named_body false T sc par ty ((par_name par,binding) :: env) in
    exists es t out, truns E kernel_special (TRunning (body k) K b) es
      (spelled E (next (client b)) v) (lands k K t out) /\
      Forall defined es /\ numbered t /\ spot_fetch t (Raw q) = Some w /\
      stands eq (memory (blocks t)) v w cells /\
      R.copy_effect b v cells (R.copied_claim P r)
        (R.recorded (NativeUnrMachine.born (payload P r true) (client d)) (payload P r true)) E es t out /\
      earlier_owners h n P p r t q /\
      match out with
      | Normal (HReturn (HVal u)) => replace E t q P p r cells u (seq (next (blocks b)) (length cells))
      | Thrown ex => caused E es ex
      | _ => False
      end.

Local Lemma continued : forall G h n P p r d,
  NativeCxxLogic.below (next (blocks h)) (memory (blocks h)) ->
  (forall a, a < next (blocks h) -> lookup a (memory (blocks d)) = lookup a (memory (blocks h))) ->
  next (blocks d) = next (blocks h) + n ->
  (forall Q, alike (enc_of_prop Q) (enc_of_prop P)) ->
  NativeUnrPublicationReturn.forwarded G h n P p r d -> after_copy h n P p r d.
Proof.
  intros G h n P p r d Low Kept Clock Al Forward. cbv beta delta [after_copy].
  intros v w ty q b cells E T sc par env binding k K Arg body.
  destruct (proj2 (proj1 Forward) E T sc par env binding k K Arg)
    as (es & t & out & Run & Good & Nu & Here & Src & Effect).
  exists es,t,out. split; [exact Run|]. split; [exact Good|]. split; [exact Nu|].
  split; [exact Here|]. split; [exact Src|]. split; [exact Effect|].
  destruct Effect as (_ & Preserved & End). split.
  { intros Q other token valid old handle Distinct Old.
    pose proof (stands_lies _ _ _ _ _ Old) as Own.
    assert (Earlier : forall a, In a old -> a < next (blocks h)).
    { intros a A. destruct (lies_owned _ _ _ _ _ Own a A) as [c Get]. exact (Low a c Get). }
    assert (Sep : forall a, In a old -> ~ In a cells).
    { intros a A New. apply in_seq in New. exact (proj1 (Nat.lt_nge _ _) (Earlier a A) (proj1 New)). }
    assert (Live : stands eq (memory (blocks t)) (payload Q token valid) handle old).
    { apply lies_stands. eapply lies_frame; [|exact Own]. intros a A.
      rewrite Preserved; [exact (Kept a (Earlier a A))|].
      change (a < next (blocks d)). rewrite Clock.
      exact (Nat.lt_le_trans _ _ _ (Earlier a A) (Nat.le_add_r _ _)). }
    split; [exact Sep|]. split; [exact Live|]. intro F.
    eapply overwrite; [exact Nu|reflexivity|exact (Al Q)|exact Here|exact (proj2 (proj2 (proj2 Src)))|
      apply seq_NoDup|exact Sep|exact Distinct|exact Live]. }
  destruct out as [control|ex]; [|exact (proj2 (proj2 (proj2 End)))].
  destruct control; try contradiction. match goal with x : hrv |- _ => destruct x end; try contradiction.
  destruct End as (_ & _ & _ & Dst & Claim & _).
  destruct Claim as (a & -> & other & Claim & _).
  apply NativeUnrPublicationHistory.claim_shape in Claim. subst a.
  eapply overwrite; [exact Nu|reflexivity|exact (Al P)|exact Here|exact (proj2 (proj2 (proj2 Src)))|
    apply seq_NoDup| |apply seq_NoDup|exact (proj2 (proj2 (proj2 Dst)))].
  intros a Old InA. apply in_seq in Old. apply in_seq in InA.
  change (next (blocks d) <= a < next (blocks d) + length cells) in Old.
  rewrite Clock in Old. exact (proj1 (Nat.lt_nge _ _) (proj2 InA) (proj1 Old)).
Qed.

(* Both the constructor and the use of its result start on the member
   heap of this exit, including any earlier live allocations. *)
Module Heap := NativeUnrPublishedHeap.
Definition on_exit i t exit h :=
  forall c im result v, i = Check c im -> exit = Normal result -> verdict_of result = Publishes v ->
  exists P n z p, let r := revision c in
    result = RVal (wrapped true (payload P r true)) /\
    C.claim (payload P r true) = Some (v,r) /\
    enlarged n h z /\ numbered z /\ conversion (machine c) h n z P p r true /\
    let w := C.acceptance_object p r true in
    let init := HStore t (autos h) (blocks z) (operation h) (asked h) in
    forall k K, reach (machine c) kernel_special (TRunning (into_expected w k) K init)
      (fun ns y => ns = [] /\ exists d, y = TRunning (k (wrapped true w)) K d /\
        aged init d /\ numbered d /\
        NativeUnrPublicationReturn.forwarded (machine c) h n P p r d /\
        after_copy h n P p r d).

Theorem assign_published : forall prior i es t exit h,
  represented i -> post i es (Heap.observed t exit) ->
  Heap.transfers prior i t exit h -> on_exit i t exit h.
Proof.
  intros prior i es t exit h Rep Post [Publish _] c im result v -> -> Yes.
  destruct (Publish c im result v eq_refl eq_refl Yes)
    as (P & n & z & p & Same & Claim & More & Nz & Built & After).
  destruct (proj2 (proj2 Post)) as (_ & _ & _ & _ & Accepted).
  destruct (Accepted v Yes) as (Q & k & cap & _ & _ & V & Goal & _).
  assert (Value : enc_of_prop P = v).
  { change (Some (enc_of_prop P,revision c) = Some (v,revision c)) in Claim. now injection Claim. }
  assert (Al : forall old, alike (enc_of_prop old) (enc_of_prop P)).
  { intro old. rewrite Value, V. change (alike (enc_of_prop old) (enc_prop (native_of_prop Q))).
    rewrite <- Goal. destruct (caller_supplied c im (proj1 Rep)) as (_ & _ & _ & _ & _ & _ & Fits & _).
    exact (prop_target _ _ _ _ (NativeKernelSoundness.lies_representable _ _ Fits)). }
  exists P,n,z,p. split; [exact Same|]. split; [exact Claim|].
  split; [exact More|]. split; [exact Nz|]. split; [exact Built|].
  intros w init k' K. eapply reach_mono; [exact (After k' K)|].
  intros ns y (-> & d & -> & Age & Nd & Keep & _ & _ & Forward).
  split; [reflexivity|]. exists d. split; [reflexivity|]. split; [exact Age|].
  split; [exact Nd|]. split; [exact Forward|].
  refine (continued _ _ _ _ _ _ _ (prior_bound _ _ _ More Nz) Keep _ Al Forward).
  rewrite (proj1 (proj2 Age)). exact (proj1 More).
Qed.
