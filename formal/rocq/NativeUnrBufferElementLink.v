(* A link in a stored element must have crossed the actual push call.
   Follow it through the conversion and selector, retaining its exact
   place and generation. Caller siblings outside the argument trees
   are deliberately unconstrained. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferUnwind NativeUnrBufferVisible NativeUnrBufferOrigins NativeUnrBufferWorld
  NativeUnrBufferStored NativeUnrBufferTransfers NativeUnrBufferProjections
  NativeUnrBufferStructural.
Import ListNotations.
Local Open Scope nat_scope.

Definition plain_node x :=
  match x with VPtr (Some _) | VSpan _ _ _ | VIter _ _ | VRef _ => false | _ => true end.
Lemma plain_node_spec : forall x, plain_node x = true <-> ~ is_link x.
Proof.
  destruct x; try (split; [intros _ H; exact H|intros; reflexivity]);
    try (split; [discriminate|intro H; contradiction H; exact I]).
  match goal with p : option place |- _ => destruct p end.
  - split; [discriminate|intro H; contradiction H; exact I].
  - split; [intros _ H; exact H|intros; reflexivity].
Qed.

Definition plain_default (d : option value) :=
  match d with None => true | Some v => forallb plain_node (O.nodes v) end.

Lemma captured_defaults : forallb (fun row =>
  forallb (fun f => plain_default (snd f)) (snd row)) kernel_layouts = true.
Proof. vm_compute. reflexivity. Qed.

Theorem layout_links : forall (P : value -> Prop), (forall x, ~ is_link x -> P x) ->
  forall c fs, kernel_layout c = Some fs ->
  Forall (fun f => allowed_default P (snd f)) fs.
Proof.
  intros P Plain c fs Get. unfold kernel_layout in Get. apply lookup_in in Get.
  pose proof captured_defaults as All. rewrite forallb_forall in All.
  specialize (All _ Get). rewrite forallb_forall in All.
  apply Forall_forall. intros [g [v|]] Here; [|exact I].
  specialize (All _ Here). cbn [snd plain_default] in All. rewrite forallb_forall in All.
  intros x Inside. apply Plain, plain_node_spec. exact (All _ Inside).
Qed.

Section Trace.
Variable link : value.
Hypothesis Alias : is_link link.
Local Abbreviation missing := (fun x => x <> link).

Lemma nonlink_other : forall x, ~ is_link x -> missing x.
Proof. intros x H ->. exact (H Alias). Qed.

Theorem conversion_origin : forall n t v w, coerce kernel_layout n t v = Some w ->
  In link (O.nodes w) -> In link (O.nodes v).
Proof.
  intros * Co Present. destruct (chooses_link link Alias v) as [Hit|No]; [exact Hit|].
  pose proof (coerced_links missing nonlink_other kernel_layout
    (layout_links missing nonlink_other) n t v w Co No) as NoneIn.
  exact (False_rect _ (NoneIn link Present eq_refl)).
Qed.

Theorem projection_origin : forall route v w, path_get route v = Some w ->
  In link (O.nodes w) -> In link (O.nodes v).
Proof.
  intros * Fetch Present. destruct (chooses_link link Alias v) as [Hit|No]; [exact Hit|].
  exact (False_rect _ (absent_get link Alias route v w Fetch No link Present eq_refl)).
Qed.

Definition borrowed_link i G sigma K s j p k r v :=
  In link (O.nodes v) /\
  (r = RVal v \/ exists q, r = RLoc q /\ ~ O.whole q /\ fetch (memory s) q = Some v /\
    (published link i G (sigma,Running (Invoke j [RLoc p;r] k) K s) \/
     root q < next (store_at i) /\ ~ under_argument i q)).

Theorem operand_link : forall i G sigma K s j p k r v,
  checking i -> owed i -> led i G (sigma,Running (Invoke j [RLoc p;r] k) K s) ->
  safe_operand r -> read_operand (memory s) r v -> In link (O.nodes v) ->
  borrowed_link i G sigma K s j p k r v.
Proof.
  intros * Check Ow Run Safe Read Here. split; [exact Here|].
  destruct r as [w|q|q]; [left; cbn [read_operand] in Read; now subst w| |contradiction].
  right. exists q. split; [reflexivity|]. split; [exact Safe|]. split; [exact Read|].
  destruct (absent_or_published link Alias _ _ _ Check Ow Run) as [Empty|Prior].
  - right. split.
    + apply Nat.nle_gt. intro New.
      exact (absent_fetch link Alias _ _ Empty q v (or_introl New) Read Here).
    + intro Under. exact (absent_fetch link Alias _ _ Empty q v (or_intror Under) Read Here).
  - left. exact Prior.
Qed.

(* Even a read of a nested member of the element accounts for its
   links at the same push, before the member received its grant. *)
Theorem element_link : forall i point M p b w route old,
  checking i -> owed i -> written_element i point M p b w ->
  fetch M p = Some old -> forall part,
  path_get route old = Some part -> In link (O.nodes part) ->
  exists G sigma K s j q k r v H h after,
    let start := (G,(sigma,Running (Invoke j [RLoc q;r] k) K s)) in
    let read := (H,(sigma,Running (Load q h) (Caller k :: K) s)) in
    led i G (snd start) /\ advances i start read /\ led i H (snd read) /\
    O.grant H = Some (root p) /\ root q = root p /\
    (j = 96%positive \/ j = 97%positive) /\ borrowed_link i G sigma K s j q k r v /\
    advances i read after /\ follows i after point.
Proof.
  intros * Check Ow (g & cl & xs & n & tail & fs & x &
    _ & _ & _ & _ & _ & Grant & Seen & Get & _) Read part Project Hit.
  rewrite Seen in Read. injection Read as <-.
  destruct Grant as (G & sigma & q & j & r & k & K & s & ys & v & h & H &
    Run & Enter & Next & Mark & _ & Root & Push & Safe & _ & _ & Input & Co &
    after & Edge & Later).
  pose proof (projection_origin _ _ _ Get (projection_origin _ _ _ Project Hit)) as Inside.
  pose proof (conversion_origin _ _ _ _ Co Inside) as Before.
  exists G,sigma,K,s,j,q,k,r,v,H,h,after.
  exact (conj Run (conj Enter (conj Next (conj Mark (conj Root (conj Push
    (conj (operand_link _ _ _ _ _ _ _ _ _ _ Check Ow Run Safe Input Before) (conj Edge Later)))))))).
Qed.
End Trace.
