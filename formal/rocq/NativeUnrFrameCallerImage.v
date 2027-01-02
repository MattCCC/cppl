(* The reserved header fields and the storage supplied at the public
   entry occupy disjoint parts of the same address space. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeX86Wide NativeX86Linear NativeWideSubtract
  NativeKernelRepresentation NativeKernelImageStorage NativeKernelPublicStack
  NativeKernelOpenCaller NativeKernelArgumentImage NativeKernelOpenRefusal
  NativeKernelBufferHeader NativeKernelBufferRange NativeKernelNodeCapacity NativeKernelAllocationCoverage
  KernelEntry NativeObligations NativeUnrTarget NativeUnrCompose NativeUnrHost
  NativeUnrBufferMachine NativeUnrKernelMembers NativeUnrTableRouting.
From CppL Require NativeUnrFrameStorage NativeUnrFrameSites NativeUnrFrameBank
  NativeUnrFrameSequence NativeUnrFrameMapped NativeUnrFrameHistory NativeUnrFrameProvenance.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Module Q := NativeUnrTableRouting.
Module Hdr := NativeUnrFrameSites.

Definition supplied i owners im :=
  match i with
  | Check c img => im = img /\ owners = stack_objects c (before c) /\
                    check_caller c img (before c) = true
  | CheckGap c img => im = img /\
      owners = owners_of (memory (open_before c)) (open_arguments c) /\
      open_caller c img (open_before c) = true
  | Define x => definition_image x owners im
  | DefineGap x => open_definition_image x owners im end.

Definition byte_order i :=
  match i with
  | Check c _ => low_byte_first c
  | Define x => host_low_byte_first x
  | CheckGap c _ => open_low_byte_first c
  | DefineGap x => open_host_low_byte_first x end.

Local Lemma inspect : forall i owners im, supplied i owners im ->
  read_image (environment i) (byte_order i) kernel_underlying owners im = true.
Proof.
  intros [c img|x|c img|x] owners im Given.
  - destruct Given as (-> & -> & Test). apply andb_true_iff in Test. exact (proj2 Test).
  - exact (proj1 Given).
  - destruct Given as (-> & -> & Test). apply andb_true_iff in Test. exact (proj2 Test).
  - exact (proj1 Given).
Qed.

Definition untouched (bs : list NativeCxxRepresentation.block) (m n : bank) :=
  forall c z, In c bs -> NativeCxxRepresentation.base c <= z < NativeCxxRepresentation.base c + NativeCxxRepresentation.extent c -> n z = m z.

Local Lemma one : forall names b extra bs f p m n,
  Hdr.fits b names -> disjoint (Hdr.headers b names ++ extra) ->
  NativeUnrFrameSequence.update names (Hdr.address b names) bs f p m n -> untouched extra m n.
Proof.
  intros * Fits Clear Update c z Member Inside.
  assert (Safe : forall a, In a names ->
    z <> Hdr.address b names a + 8 /\ z <> Hdr.address b names a + 16 /\
    z <> Hdr.address b names a + 24).
  { intros a Used.
    destruct (Hdr.entry _ _ _ Fits Used) as (_ & _ & Present).
    destruct (NativeUnrFrameMapped.pull _ _ _ Present) as (rest & Perm).
    pose proof (disjoint_transport _ _ Clear (Permutation_app_tail extra Perm)) as All.
    apply scan_exact in All. cbn [app scan_blocks] in All.
    apply andb_true_iff in All as [Head _]. unfold room_between in Head.
    apply andb_true_iff in Head as [_ Apart].
    rewrite forallb_forall in Apart.
    specialize (Apart c (in_or_app _ _ _ (or_intror Member))).
    unfold NativeKernelSubscriptAllocation.separate in Apart.
    rewrite orb_true_iff, !Z.leb_le in Apart. cbn [header_region NativeCxxRepresentation.base NativeCxxRepresentation.extent] in Apart. lia. }
  unfold NativeUnrFrameSequence.update in Update. destruct (snd (snd p)); try (subst n; reflexivity).
  all: apply (proj2 (proj2 (proj2 Update)) z); intros a cl Used _ _; exact (Safe a Used).
Qed.

Local Lemma preserved : forall names b extra bs f x es y m n,
  Hdr.fits b names -> disjoint (Hdr.headers b names ++ extra) ->
  NativeUnrFrameSequence.sequence names (Hdr.address b names) bs f x es y m n -> untouched extra m n.
Proof.
  intros * Fits Clear Run.
  induction Run as [x m n Write|x e y es t m n u Write Step Tail IH].
  - exact (one _ _ _ _ _ _ _ _ Fits Clear Write).
  - intros c z InBlock Inside. rewrite (IH c z InBlock Inside).
    exact (one _ _ _ _ _ _ _ _ Fits Clear Write c z InBlock Inside).
Qed.

(* The check at the grant includes every reserved header. It protects
   the whole NativeCxxRepresentation.extent, including unconstructed slots, even across a later
   release and reuse of the address. *)
Definition shields bs f m n :=
  forall x es y h a, NativeUnrFrameProvenance.origin bs f x es y h a ->
    untouched [f a] m n.

Local Lemma arrays : forall names b extra f x es y m n,
  let bs := Hdr.headers b names ++ extra in
  Hdr.fits b names ->
  NativeUnrFrameSequence.sequence names (Hdr.address b names) bs f x es y m n ->
  shields bs f m n.
Proof.
  intros names b extra f x es y m n bs Fits Trace start events last h a Grant.
  destruct Grant as (fs & before & e & after & gs & old & fresh & t & cap & p &
    _ & _ & _ & _ & _ & _ & _ & _ & Where & Check & _).
  destruct (proj1 (array_check_exact _ _ _ _ _) Check) as [_ Clear].
  rewrite <- Where in Clear.
  pose proof (disjoint_transport _ _ Clear
    (Permutation_app_comm (f a :: map f (NativeUnrFrameHistory.keys old)) bs)) as Safe.
  unfold bs in Safe. rewrite <- app_assoc in Safe.
  intros c z [<-|[]] InRange.
  refine (preserved _ _ _ _ _ _ _ _ _ _ Fits Safe Trace _ z _ InRange).
  apply in_or_app. right. now left.
Qed.

Definition above extra := align_up (Z.max 1 (high_water extra)) 8.

Local Lemma suffix : forall extra names, disjoint extra ->
  let b := above extra in b + 32 * Z.of_nat (length names) <= radix ->
  Hdr.fits b names /\ disjoint (Hdr.headers b names ++ extra).
Proof.
  intros extra names Clear b Bound.
  destruct (align_up_spec (Z.max 1 (high_water extra)) 8 ltac:(lia)) as [Low Aligned].
  change (Z.max 1 (high_water extra) <= b) in Low.
  assert (Fits : Hdr.fits b names) by (split; [lia|exact (conj Aligned Bound)]).
  split; [exact Fits|]. assert (Past : high_water extra <= b) by lia.
  clear Bound Low Aligned. clearbody b. revert b Fits Past.
  induction names as [|a names IH]; intros b Fits Past; [exact Clear|].
  pose proof (Hdr.separate _ _ Fits) as Alone. apply scan_exact in Alone.
  cbn [Hdr.headers scan_blocks] in Alone. apply andb_true_iff in Alone as [Head _].
  apply scan_exact. cbn [Hdr.headers app scan_blocks]. apply andb_true_iff. split.
  - unfold room_between in Head |- *. rewrite forallb_app, andb_assoc. apply andb_true_iff.
    split; [exact Head|]. apply forallb_forall. intros c Member. apply orb_true_iff.
    right. apply Z.leb_le. exact (Z.le_trans _ _ _ (proj2 (watermark_bounds _) _ Member) Past).
  - apply scan_exact. exact (IH _ (proj2 (Hdr.advance _ _ _ Fits)) ltac:(lia)).
Qed.

Definition covers i init es z :=
  (exists owners im, supplied i owners im) /\
  exists names, NativeUnrFrameSequence.roster (Q.initial i init) es names /\
  forall owners im, supplied i owners im ->
    let extra := allocations im in let E := environment i in
    let needs := flat_map NativeCxxRepresentation.stored owners in
    Forall (NativeCxxRepresentation.written (byte_order i) kernel_underlying) owners /\
    disjoint extra /\ Forall2 (houses E) needs extra /\
    NativeCxxRepresentation.sum E needs <= total extra <= size_max + 1 /\ Forall (fitting E) needs /\
    (above extra + 32 * Z.of_nat (length names) <= radix ->
      Hdr.fits (above extra) names /\ disjoint (Hdr.headers (above extra) names ++ extra)) /\
    forall b, Hdr.fits b names ->
      let bs := Hdr.headers b names ++ extra in
      disjoint bs -> exists f,
        NativeUnrFrameStorage.choice (allocator E) names b bs f (Q.initial i init) es z /\
        forall x fs y m n, NativeUnrFrameSequence.sequence names (Hdr.address b names) bs f x fs y m n ->
          untouched extra m n /\ shields bs f m n.

Lemma housed : forall i init es z, owed i -> NativeUnrFrameStorage.allocated i init es z -> covers i init es z.
Proof.
  intros i init es z Owed (names & Listed & Place). split.
  - destruct i as [c img|x|c img|x].
    + exists (stack_objects c (before c)),img. exact (conj eq_refl (conj eq_refl (proj1 Owed))).
    + exact (proj2 (proj2 Owed)).
    + exists (owners_of (memory (open_before c)) (open_arguments c)),img.
      exact (conj eq_refl (conj eq_refl (proj1 Owed))).
    + exact (proj2 (proj2 (proj2 Owed))).
  - exists names. split; [exact Listed|]. intros owners im Given extra E needs.
    pose proof (inspect _ _ _ Given) as Test.
    destruct (image_storage _ _ _ _ _ Test) as (Write & Clear & Housed).
    destruct (image_bounds _ _ _ _ _ Test) as [Bound Fit].
    refine (conj Write (conj Clear (conj Housed (conj Bound (conj Fit (conj (suffix _ _ Clear) _)))))).
    intros b Fits bs Space. destruct (proj2 (Place _ Fits) extra Space) as [f Layout].
    exists f. split; [exact Layout|]. intros x fs y m n Trace.
    split; [exact (preserved _ _ _ _ _ _ _ _ _ _ Fits Space Trace)|].
    exact (arrays _ _ extra _ _ _ _ _ _ Fits Trace).
Qed.
