(* The argument and its subobjects are slices of the image supplied
   at entry. The scalar bytes, storage and generation refer to this
   image, including a Definition borrowed from within a larger owner. *)
From Stdlib Require Import List Bool ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelRepresentation NativeKernelObjectMatch NativeKernelImageSlices
  NativeKernelInteriorImage NativeKernelArgumentPlacement NativeKernelArgumentOwners
  NativeKernelObservedInputs NativeKernelArgumentImage NativeKernelCallerLifetime
  NativeKernelPublicStack NativeKernelOpenCaller NativeKernelOpenRefusal
  KernelEntry NativeObligations NativeUnrTarget NativeUnrHost NativeUnrCompose.
From CppL Require NativeUnrFrameCallerImage.
Import ListNotations.
Local Open Scope list_scope.

Local Abbreviation order := NativeUnrFrameCallerImage.byte_order.
Local Abbreviation intact := NativeUnrFrameCallerImage.untouched.
Local Abbreviation given := NativeUnrFrameCallerImage.supplied.

Definition spells_field low f bs :=
  match f with Scalar k z => spells low k bs z | Unavailable => False end.

Local Lemma scalar : forall low f bs,
  reads_field low f bs = true <-> spells_field low f bs.
Proof.
  intros low [k z|] bs; cbn [reads_field spells_field].
  - rewrite <- decode_exact. destruct (decode_integer low k bs) as [v|].
    + rewrite Z.eqb_eq. split; congruence.
    + split; discriminate.
  - split; [discriminate|contradiction].
Qed.

Definition literal i im v sub :=
  contains_image im sub /\
  Forall2 (spells_field (order i)) (scalar_fields kernel_underlying v) (integers sub) /\
  disjoint (allocations sub) /\
  Forall2 (houses (environment i)) (stored v) (allocations sub) /\
  forall m n, intact (allocations im) m n -> intact (allocations sub) m n.

Local Lemma project : forall i im v sub,
  contains_image im sub ->
  read_image (environment i) (order i) kernel_underlying [v] sub = true -> literal i im v sub.
Proof.
  intros i im v sub Part Read. split; [exact Part|].
  apply single_image in Read as (Bytes & Clear & Storage).
  apply (matches_exact _ _ _ _ (scalar _)) in Bytes.
  apply (matches_exact _ _ _ _ (houses_exact _)) in Storage.
  split; [exact Bytes|]. split; [exact Clear|]. split; [exact Storage|].
  destruct Part as [_ (xs & ys & Same)]. intros m n Unchanged c z Member.
  apply Unchanged. rewrite Same. apply in_or_app. right. apply in_or_app. now left.
Qed.

Definition located i r w :=
  argument_value (memory (store_at i)) r = Some w /\
  match r with RVal _ => True | RLoc p | RMove p => ~ expired (store_at i) p end.

Local Lemma exposure : forall i owners r w, exposes (memory (store_at i)) owners r w ->
  located i r w /\ exists v p, In v owners /\ path_get p v = Some w.
Proof.
  intros i owners [v|q|q] w Seen.
  { destruct Seen as [-> Member]. split; [now split|]. exists w,[]. now split. }
  all: split; [exact (conj (borrow_fetch _ _ _ _ Seen) (borrow_valid _ _ _ _ Seen))|].
  all: destruct Seen as (c & pre & post & v & _ & _ & _ & _ & InList & Get);
    exists v,post; now split.
Qed.

Local Lemma passed : forall i owners im r, given i owners im -> In r (arguments i) ->
  exists w, exposes (memory (store_at i)) owners r w.
Proof.
  intros [c img|x|c img|x] owners im r Supplied Member.
  - destruct Supplied as (-> & -> & Test).
    destruct (checked_slot _ _ _ _ Test Member) as (tag & fields & Get).
    exists (VObj tag fields). apply inspect_exact.
    apply (argument_slot _ (public_arguments c) _ _ Member). now apply exact_argument.
  - destruct Supplied as (_ & Context & Value).
    destruct Member as [<-|[<-|[]]]; eexists; eassumption.
  - destruct Supplied as (-> & -> & Test).
    destruct (open_caller_live _ _ _ Test) as [_ Slots]. unfold open_slots in Slots.
    rewrite !andb_true_iff in Slots. destruct Slots as [[[A B] D] L].
    assert (Read : exists w, matches_argument (memory (open_before c)) r w = true).
    { destruct Member as [<-|[<-|[<-|[<-|[]]]]]; eexists; eassumption. }
    destruct Read as [w Match]. exists w. apply inspect_exact.
    exact (proj1 (argument_slot _ (open_arguments c) _ _ Member) Match).
  - destruct Supplied as (_ & Context & Value).
    destruct Member as [<-|[<-|[]]]; eexists; eassumption.
Qed.

Definition arguments_in i :=
  forall owners im r, given i owners im -> In r (arguments i) ->
  exists w sub, located i r w /\ literal i im w sub /\
    forall p u, path_get p w = Some u ->
      literal i im u (path_image kernel_underlying p w u sub).

Lemma at_entry : forall i, arguments_in i.
Proof.
  intros i owners im r Given Member.
  pose proof (NativeUnrFrameCallerImage.inspect _ _ _ Given) as Read.
  destruct (passed _ _ _ _ Given Member) as (w & Present).
  destruct (exposure _ _ _ _ Present) as (Found & v & path & Part & Get).
  apply in_split in Part as (pre & post & ->).
  pose proof (read_subimage _ _ _ pre [v] post _ Read) as Owner.
  pose proof (read_path_image _ _ _ _ _ _ _ Owner Get) as Image.
  set (sub := path_image kernel_underlying path v w (subimage kernel_underlying pre [v] im)).
  assert (Inside : contains_image im sub).
  { refine (nested_images _ _ _ (subimage_contained kernel_underlying pre [v] im) _).
    split; [apply path_byte_interval|apply path_block_interval]. }
  exists w, sub. split; [exact Found|]. split; [exact (project _ _ _ _ Inside Image)|].
  intros p u ReadField. refine (project _ _ _ _ _ (read_path_image _ _ _ _ _ _ _ Image ReadField)).
  refine (nested_images _ _ _ Inside _). split; [apply path_byte_interval|apply path_block_interval].
Qed.
