(* Moving the active payload or the whole successful expected. The
   source constructor is selected by the special-member dispatch table. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrSpecialLibrary NativeUnrSpecialSource
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialCode
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialContext
  NativeUnrSpecialAcceptanceStorage.
From CppL Require NativeUnrLibrary NativeUnrMachine NativeUnrTableSource NativeObligations.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.
Definition source_part (wrapper : bool) (l : spot) :=
  if wrapper then part_spot l PSome else l.
Definition moving (batch : bool) (l : spot) :=
  NativeUnrSpecialLibrary.obtain kernel_written NativeUnrTableSource.kernel_shape batch (HMove l).
Lemma child_takeable : forall p r b, takeable (C.acceptance_object p r b) -> takeable p /\ proposition p.
Proof.
  intros p r b H. apply takeable_object in H; [|discriminate].
  destruct H as ((_ & Cap & _) & T). destruct (Cap eq_refl) as (q & s & f & Eq & Pr).
  injection Eq as <- _ _. inversion T as [|? ? First _]; subst. exact (conj First Pr).
Qed.

(* The implicit call uses the batch flag of take. The numbered
   constructor does not request storage or perform a copy. *)
Theorem acceptance_constructor : forall E h l p r b,
  settled_at h l (C.acceptance_object p r b) -> takeable (C.acceptance_object p r b) ->
  twp E kernel_special (call true of_any 33%positive [HMove l]) h (fun ns t x =>
    ns = [] /\ x = Normal (HVal (C.acceptance_object p r b)) /\ leaves l C.emptied h t).
Proof.
  intros E h l p r b S Tk k K. destruct (child_takeable _ _ _ Tk) as [T Pr].
  unfold call. eapply special_called; [reflexivity|exact (accepted_moved E true of_any h l p r b (take_does E p T) T Pr S)|].
  intros ns t x H. apply reach_here. exists t, x. rewrite app_nil_r. split; [reflexivity|exact H].
Qed.

(* Both taking the object itself and taking the active arm dispatch
   through the same move constructor. *)
Lemma acceptance_taken : forall E h l p r b wrapper,
  settled_at h l (wrapped wrapper (C.acceptance_object p r b)) -> takeable (C.acceptance_object p r b) ->
  twp E kernel_special (ktake l (wrapped wrapper (C.acceptance_object p r b))) h (fun ns t x =>
    ns = [] /\ x = Normal (wrapped wrapper (C.acceptance_object p r b)) /\ leaves l (wrapped wrapper C.emptied) h t).
Proof.
  intros E h l p r b wrapper S Tk.
  assert (Take : forall m, settled_at h m (C.acceptance_object p r b) ->
    twp E kernel_special (ktake m (C.acceptance_object p r b)) h (fun ns t x =>
      ns = [] /\ x = Normal (C.acceptance_object p r b) /\ leaves m C.emptied h t)).
  { intros m M. unfold C.acceptance_object.
    rewrite (take_written m C_Acceptance _ 33%positive ltac:(rewrite kernel_written_acceptance; reflexivity)).
    eapply twp_look; [exact M|]. eapply twp_sequel; [exact (acceptance_constructor E h m p r b M Tk)|].
    intros ns t x (-> & -> & L). apply twp_done. exact (conj eq_refl (conj eq_refl L)). }
  destruct wrapper; [|exact (Take l S)].
  change (ktake l (wrapped true (C.acceptance_object p r b))) with
    (_ <- peek l ; w <- ktake (part_spot l PSome) (C.acceptance_object p r b) ; done (wrapped true w)).
  eapply twp_look; [exact S|].
  eapply twp_sequel; [apply Take; eapply settled_part; [exact S|reflexivity]|].
  intros ns t x (-> & -> & L). apply twp_done. split; [reflexivity|]. split; [reflexivity|].
  eapply leaves_part; [exact S| | |exact L]; reflexivity.
Qed.

(* A move hands over the same blocks. A reader of the concrete source
   sees an invalid Acceptance. The abstract object's VMoved has precisely
   the required ownership interpretation, including under expected. *)
Definition delivered (points : place -> place -> Prop) h q v w (A : list nat) wrapper (ns : list note) t x :=
  ns = [] /\ x = Normal w /\ leaves (Raw q) (wrapped wrapper C.emptied) h t /\
  settled_at t (Raw q) (wrapped wrapper C.emptied) /\ blocks t = blocks h /\
  next (client t) = next (client h) /\ stands points (memory (blocks t)) v w A /\
  stands points (memory (blocks t)) (moved_from v) (wrapped wrapper C.emptied) [].

Theorem acceptance_obtained : forall E batch h q P p r b wrapper points A,
  let v := wrapped wrapper (payload P r b) in
  let w := wrapped wrapper (C.acceptance_object p r b) in
  settled_at h (Raw q) w -> stands points (memory (blocks h)) v w A ->
  twp E kernel_special (moving batch (Raw q)) h (delivered points h q v w A wrapper).
Proof.
  intros E batch h q P p r b wrapper points A v w Sm Rep.
  pose proof (movable_payload P r b wrapper) as Mv.
  pose proof (lies_takeable _ _ _ _ _ (stands_lies _ _ _ _ _ Rep) Mv) as Tk.
  assert (T : takeable (C.acceptance_object p r b)) by (destruct wrapper; exact Tk).
  unfold moving. cbn [NativeUnrSpecialLibrary.obtain].
  eapply twp_have; [exact Sm|destruct wrapper; reflexivity|].
  eapply twp_mono; [exact (acceptance_taken E h _ p r b wrapper Sm T)|].
  intros ns t x (-> & -> & L).
  assert (Left : left_by w = wrapped wrapper C.emptied) by (destruct wrapper; reflexivity).
  assert (Blocks : blocks t = blocks h).
  { destruct L as (n & k & y & Put & ->). destruct (putting_some _ _ _ _ _ Put) as (M & _ & ->). reflexivity. }
  split; [reflexivity|]. split; [reflexivity|]. split; [exact L|].
  split; [eapply leaves_settled; [exact Sm|rewrite <- Left; now apply left_fits|exact L]|].
  split; [exact Blocks|]. split; [exact (proj1 (proj2 (proj2 (leaves_clocks _ _ _ _ L))))|].
  split; [rewrite Blocks; exact Rep|]. rewrite <- Left. exact (left_goal_holds _ _ _ _ _ Rep Mv _).
Qed.
Theorem invalidated_moved : forall E h l wrapper batch, settled_at h l (wrapped wrapper C.emptied) ->
  twp E kernel_special (moving batch l) h (fun ns t x =>
    ns = [] /\ x = Normal (wrapped wrapper C.emptied) /\ leaves l (wrapped wrapper C.emptied) h t).
Proof.
  intros E h l wrapper batch S. unfold moving. cbn [NativeUnrSpecialLibrary.obtain].
  eapply twp_have; [exact S|destruct wrapper; reflexivity|].
  exact (acceptance_taken E h l (enc_of_prop PFalse) None false wrapper S (hollow_takeable _ emptied_hollow)).
Qed.

Module A := NativeUnrMachine.
Module L := NativeUnrLibrary.

(* The abstract operation observes exactly the returned value. At the
   moved-from source it records no information about the object except
   that no part of its ownership remains there. *)
Theorem source_obtains : forall E enter open s P r b wrapper k K,
  let v := wrapped wrapper (payload P r b) in
  A.comes E enter open
    (A.Running (L.obtain (RMove (at_cell (next s))) k) K (A.born v s))
    (A.Running (k v) K (A.born (moved_from v) s)).
Proof.
  intros E enter open s P r b wrapper k K v.
  eapply A.comes_step.
  - intros pick. cbn [A.step A.perform L.obtain L.load L.sequel A.born memory].
    rewrite fetch_cell with (g := 0) (v := v) by apply lookup_cons_eq. destruct wrapper; reflexivity.
  - eapply A.comes_one. intros pick. assert (C : is_scalar v = false) by (destruct wrapper; reflexivity).
    rewrite C. cbn [A.step A.perform L.store L.sequel L.done A.born memory];
      rewrite assign_cell_here; reflexivity.
Qed.

Lemma source_value : forall E enter open s P r b k K,
  let v := payload P r b in
  A.comes E enter open
    (A.Running (L.sequel (L.part (at_cell (next s)) PSome) (fun u => L.obtain (RMove u)) k)
      K (A.born (wrapped true v) s))
    (A.Running (k v) K (A.born (wrapped true (moved_from v)) s)).
Proof.
  intros E enter open s P r b k K v.
  eapply A.comes_step.
  - intros pick. cbn [A.step A.perform L.part L.sequel A.born memory root at_cell].
    rewrite lookup_cons_eq. reflexivity.
  - eapply A.comes_step.
    + intros pick. cbn [A.step A.perform L.obtain L.load L.sequel A.born memory].
      unfold fetch. cbn [root at_cell extend]. rewrite lookup_cons_eq. reflexivity.
    + eapply A.comes_one. intros pick. assert (C : is_scalar v = false) by reflexivity. rewrite C.
      cbn [A.step A.perform L.store L.sequel L.done A.born memory]. unfold assign.
      cbn [root at_cell extend]. rewrite lookup_cons_eq. cbn [current version generation path_set step_get step_set
        contents NativeCxxValue.path extend at_cell wrapped app]. rewrite update_cons_eq. reflexivity.
Qed.

Definition at_source (h t : hstore) (w : value) :=
  HStore (A.born w (client h)) (autos h) (blocks t) (operation h) (asked h).

(* The representation is chosen once. Moving the whole expected and
   moving a bare Acceptance both preserve all block names. *)
Definition moved_result (P : prop) r b wrapper p h t n :=
  let v := wrapped wrapper (payload P r b) in
  let w := wrapped wrapper (C.acceptance_object p r b) in
  let q := at_cell (next (client h)) in
  let S := at_source h t w in
  let cells := seq (next (blocks h)) n in
  forall E, (forall batch points,
    stands points (memory (blocks S)) v w cells /\
    twp E kernel_special (moving batch (Raw q)) S (delivered points S q v w cells wrapper)) /\
    forall enter open k K, A.comes E enter open
      (A.Running (L.obtain (RMove q) k) K (A.born v (client h)))
      (A.Running (k v) K (A.born (moved_from v) (client h))).

Theorem implicit_moves : forall P h, exists n t p,
  enlarged n h t /\ (numbered h -> numbered t) /\
  forall r b wrapper, moved_result P r b wrapper p h t n.
Proof.
  intros P h. destruct (acceptance_storage P h) as (n & t & p & G & N & _ & S).
  exists n, t, p. split; [exact G|]. split; [exact N|]. intros r b wrapper E. split.
  - intros batch points. split; [exact (S points r b wrapper)|].
    eapply acceptance_obtained; [apply raw_cell with (g := 0); apply lookup_cons_eq|exact (S points r b wrapper)].
  - intros. apply source_obtains.
Qed.

(* This is the actual payload of a published check result. The ordinary
   return of the prvalue itself does not move it. The constructor runs
   when a client subsequently moves from that result or its value. *)
Theorem publication_move : forall c result v h, publication c result v ->
  exists P n t p,
    result = RVal (wrapped true (payload P (NativeObligations.revision c) true)) /\
    C.claim (payload P (NativeObligations.revision c) true) = Some (v, NativeObligations.revision c) /\
    enlarged n h t /\ (numbered h -> numbered t) /\
    forall wrapper, moved_result P (NativeObligations.revision c) true wrapper p h t n.
Proof.
  intros c result v h (P & k & cap & -> & Acc & -> & _).
  destruct (implicit_moves P h) as (n & t & p & G & N & Run).
  exists P, n, t, p. split; [rewrite Acc; reflexivity|]. split; [apply C.claim_acceptance|].
  exact (conj G (conj N (Run _ true))).
Qed.

(* A client can also move the object inside expected directly. The
   abstract projection chooses its current generation. The concrete
   member executes at a subobject of the same, still engaged wrapper. *)
Theorem active_payload : forall P r b p h t n, moved_result P r b true p h t n ->
  let v := payload P r b in
  let w := C.acceptance_object p r b in
  let q := at_cell (next (client h)) in
  let S := at_source h t (wrapped true w) in
  forall E, (forall batch points,
    twp E kernel_special (moving batch (source_part true (Raw q))) S (fun ns u x =>
      delivered points S (Place (root q) None [PSome]) v w (seq (next (blocks h)) n) false ns u x /\
      settled_at u (Raw q) (wrapped true C.emptied))) /\
    forall enter open k K, A.comes E enter open
      (A.Running (L.sequel (L.part q PSome) (fun u => L.obtain (RMove u)) k)
        K (A.born (wrapped true v) (client h)))
      (A.Running (k v) K (A.born (wrapped true (moved_from v)) (client h))).
Proof.
  intros P r b p h t n Move v w q S E. split; [|intros; apply source_value].
  intros batch points. pose proof (proj1 (proj1 (Move E) batch points)) as Rep.
  assert (Stored : settled_at S (Raw q) (wrapped true w)).
  { apply raw_cell with (g := 0). apply lookup_cons_eq. }
  assert (Part : settled_at S (Raw (Place (root q) None [PSome])) w)
    by (exact (settled_part _ _ PSome _ w Stored eq_refl)).
  pose proof (acceptance_obtained E batch S _ P p r b false points _ Part
    (proj2 (proj2 (proj2 Rep)))) as Taken.
  eapply twp_mono; [exact Taken|]. intros ns u x D. split; [exact D|].
  pose proof (leaves_part _ _ _ PSome w C.emptied (wrapped true C.emptied) _ Stored eq_refl eq_refl
    (proj1 (proj2 (proj2 D)))) as L.
  eapply leaves_settled; [exact Stored|exact I|exact L].
Qed.
