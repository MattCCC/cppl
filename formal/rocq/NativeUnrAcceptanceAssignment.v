(* The owner returned by a successful named copy can be overwritten
   while the first owner is still live. The source and destination are
   the active arms of two expected objects with disjoint storage. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelPublicStack
  KernelEntry NativeObligations NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialLibrary NativeUnrSpecialSource
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialCode
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialGive
  NativeUnrSpecialCapability NativeUnrSpecialContext NativeUnrSpecialAcceptanceStorage
  NativeUnrSpecialAcceptance NativeUnrSpecialReturn NativeUnrSpecialRecovery
  NativeUnrValueMoves NativeUnrReturnMoves.
From CppL Require NativeKernelCapabilityMembers NativeKernelSoundness NativeUnrPublicationHistory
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

Local Lemma type_self : forall E under T,
  representable E under (enc_type T) -> alike (enc_type T) (enc_type T).
Proof.
  intros E under T Fit. destruct T; unfold enc_type in *; cbn [enc_type_node enc_int] in *;
    scalar_fields ltac:(fail).
Qed.

Local Lemma term_self : forall E under t,
  representable E under (enc_term t) -> alike (enc_term t) (enc_term t).
Proof.
  intros E under t Fit. destruct t; unfold enc_term in *; cbn [enc_term_node enc_int] in *;
    scalar_fields ltac:(eapply type_self; eassumption).
Qed.

Local Lemma prop_self : forall E under P,
  representable E under (enc_prop P) -> alike (enc_prop P) (enc_prop P).
Proof.
  intros E under P Fit. destruct P; unfold enc_prop in *; cbn [enc_prop_node] in *;
    scalar_fields ltac:(first [eapply type_self; eassumption | eapply term_self; eassumption]).
Qed.

Local Lemma stored_self : forall M v w A, lies eq M v w A -> alike v v -> alike w w.
Proof.
  intros M. apply (lies_nested eq M (fun v w _ => alike v v -> alike w w)).
  - intros w _ [Bad _]. discriminate.
  - intros v _ Same. exact Same.
  - intros Same. exact Same.
  - intros. repeat split.
  - intros c fs gs A _ _ Ms [_ Al]. split; [reflexivity|].
    change (alike_members fs fs) in Al. change (alike_members gs gs).
    induction Ms as [|f v w fs gs B A [_ IH] Ms Rest]; [exact I|].
    destruct Al as (_ & H & T). exact (conj eq_refl (conj (IH H) (Rest T))).
  - intros. exact I.
  - intros. exact I.
  - intros t v w A [_ IH] [_ H]. exact (conj eq_refl (IH H)).
  - intros t e b v w A [_ IH] H. destruct b; exact (conj eq_refl (conj eq_refl (IH (proj2 (proj2 H))))).
  - intros v w A _ [Bad _]. discriminate.
  - intros i v w A [_ IH] H. cbn [alike] in H |- *. rewrite Nat.eqb_refl in H |- *. exact (IH H).
  - intros. repeat split.
  - intros p q -> H. exact H.
  - intros p q -> H. exact H.
  - intros p q i n -> H. exact H.
  - intros p q i -> H. exact H.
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
    match gives E c v w with
    | Normal _ => x = Normal (HLoc l) /\ exists a, settled_at t l a /\
        R.copied_claim P r (memory (blocks t)) (wrapped true a) (seq (next (blocks h)) (length cells))
    | Thrown ex => x = Thrown ex /\ caused E es ex
    end) /\
  twp E kernel_special (call false of_any 34%positive [HLoc l; HMove m]) y
    (fun ns t x => ns = [] /\ x = Normal (HLoc l) /\ exchanged l w m C.emptied old y t /\
      settled_at t l w /\ settled_at t m C.emptied).

Local Lemma overwrite : forall E h q P p r cells u old,
  numbered h -> version q = None -> alike (enc_of_prop P) (enc_of_prop P) ->
  spot_fetch h (Raw q) = Some (wrapped true (C.acceptance_object p r true)) ->
  stands eq (memory (blocks h)) (payload P r true) (C.acceptance_object p r true) cells ->
  NoDup old -> stands eq (memory (blocks h)) (wrapped true (payload P r true)) u old ->
  R.copied_claim P r (memory (blocks h)) u old ->
  replace E h q P p r cells u old.
Proof.
  intros E h q P p r cells u old Nu V Al Here Src Nd Dst (a & -> & p' & Claim & _).
  apply NativeUnrPublicationHistory.claim_shape in Claim. subst a.
  cbv beta delta [replace]. intros v w y l m c.
  set (w' := C.acceptance_object p' r true).
  assert (From : settled_at h (Raw q) (wrapped true w)) by (split; [exact Here|repeat split; exact V]).
  assert (Sm : settled_at y m w).
  { eapply settled_part; [exact (settled_pushed _ _ _ _ From)|reflexivity]. }
  assert (Sl : settled_at y l w').
  { eapply settled_part; [exact (settled_newest _ _)|reflexivity]. }
  assert (Ap : apart l m).
  { split; intros flag b z t W; rewrite assign_is in W;
      (eapply putting_other; [exact W|first [reflexivity|exact V]|first [reflexivity|exact V]|left; discriminate]). }
  assert (D : distinct l m) by (left; discriminate).
  assert (Old : stands eq (memory (blocks y)) v w' old) by exact (proj2 (proj2 (proj2 Dst))).
  destruct (payload_copy P r true) as [Ok Plain].
  pose proof (stands_lies _ _ _ _ _ Old) as O. pose proof (stands_lies _ _ _ _ _ Src) as S.
  assert (Self : alike v v) by (repeat first [exact Al | split]).
  pose proof (compatible_copy eq _ _ _ _ O Ok _ _ _ S w' (stored_self _ _ _ _ O Self)) as Ak.
  split.
  - assert (Can : copying v <> CopyMoved) by (unfold v; rewrite Ok; discriminate).
    pose proof (capability_assign_goal_holds eq E y l m C_Acceptance 32%positive v w' old
      (acceptance_members (enc_of_prop P) r true) w cells (or_introl eq_refl) eq_refl Sl Sm Ap
      I I Old Src Ak Nd Nu Can Plain) as W.
    intros k K. destruct (member_called E 32%positive _ _ _ eq_refl W k K)
      as (es & ns & z & Run & Def & t & x & -> & Sp & Cost & As & End).
    change (ns = spelled E c v) in Sp. change (ends_as x (gives E c v w)) in End.
    exists es,t,x. rewrite <- Sp. split; [exact Run|]. split; [exact Def|].
    split; [exact Cost|]. split; [exact As|].
    destruct (gives E c v w) as [z'|ex] eqn:G.
    + destruct End as [b ->]. destruct As as (-> & a & t1 & t2 & _ & A & Put & B & _ & Fresh).
      assert (Wrapped : stands eq (memory (blocks t)) (wrapped true v) (wrapped true a)
        (seq (next (blocks h)) (length cells))) by exact (conj eq_refl (conj eq_refl (conj eq_refl Fresh))).
      destruct (recovered_claim _ _ _ _ _ Wrapped) as (prop & H & Rep).
      split; [reflexivity|]. exists a. split.
      * apply NativeUnrPublicationHistory.claim_shape in H. subst a.
        apply (put_at_is l _ _ _ eq_refl) in Put as [n Write].
        apply (settled_rested _ _ l _ B eq_refl).
        eapply settled_put; [exact (settled_rested _ _ l _ A eq_refl Sl)| |exact Write].
        eexists; split; reflexivity.
      * exists a. split; [reflexivity|]. exists prop. exact (conj H Rep).
    + exact (conj End (copy_refusal _ _ _ _ _ _ _ _ _ Run Sp Ok G)).
  - pose proof (lies_takeable _ _ _ _ _ S (movable_payload P r true false)) as Tk.
    destruct (child_takeable _ _ _ Tk) as [Take Pr].
    apply member_called; [reflexivity|]. intros k K.
    eapply reach_mono; [exact (accepted_given E false of_any eq y l m v p' r true p r true old
      (give_does E p Take) Take Pr (proj1 (proj2 (proj2 Ak))) O Nd Nu Sl Sm D I I k K)|].
    intros ns z (t & x & -> & -> & -> & Ex). exists t, (Normal (HLoc l)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ex|].
    exact (exchanged_settled y l m w' w w C.emptied old t Sl Sm
      ltac:(eexists; split; reflexivity) ltac:(eexists; split; reflexivity) D I I Ex).
Qed.

(* Keep the named return trace even on refusal. Only a successful
   return has an owner to assign over, at the clock of the copy. *)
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
      match out with
      | Normal (HReturn (HVal u)) => replace E t q P p r cells u (seq (next (blocks b)) (length cells))
      | Thrown ex => caused E es ex
      | _ => False
      end.

Local Lemma continued : forall G h n P p r d,
  alike (enc_of_prop P) (enc_of_prop P) ->
  NativeUnrPublicationReturn.forwarded G h n P p r d -> after_copy h n P p r d.
Proof.
  intros G h n P p r d Al Forward. cbv beta delta [after_copy].
  intros v w ty q b cells E T sc par env binding k K Arg body.
  destruct (proj2 (proj1 Forward) E T sc par env binding k K Arg)
    as (es & t & out & Run & Good & Nu & Here & Src & Effect).
  exists es,t,out. split; [exact Run|]. split; [exact Good|]. split; [exact Nu|].
  split; [exact Here|]. split; [exact Src|]. split; [exact Effect|].
  destruct Effect as (_ & _ & End).
  destruct out as [control|ex]; [|exact (proj2 (proj2 (proj2 End)))].
  destruct control; try contradiction. match goal with x : hrv |- _ => destruct x end; try contradiction.
  destruct End as (_ & _ & _ & Dst & Claim & _).
  eapply overwrite; [exact Nu|reflexivity|exact Al|exact Here|exact (proj2 (proj2 (proj2 Src)))|
    apply seq_NoDup|exact Dst|exact Claim].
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
  assert (Al : alike (enc_of_prop P) (enc_of_prop P)).
  { rewrite Value, V. change (alike (enc_prop (native_of_prop Q)) (enc_prop (native_of_prop Q))).
    rewrite <- Goal. destruct (caller_supplied c im (proj1 Rep)) as (_ & _ & _ & _ & _ & _ & Fits & _).
    exact (prop_self _ _ _ (NativeKernelSoundness.lies_representable _ _ Fits)). }
  exists P,n,z,p. split; [exact Same|]. split; [exact Claim|].
  split; [exact More|]. split; [exact Nz|]. split; [exact Built|].
  intros w init k' K. eapply reach_mono; [exact (After k' K)|].
  intros ns y (-> & d & -> & Age & Nd & _ & _ & _ & Forward).
  split; [reflexivity|]. exists d. split; [reflexivity|]. split; [exact Age|].
  exact (conj Nd (conj Forward (continued _ _ _ _ _ _ _ Al Forward))).
Qed.
