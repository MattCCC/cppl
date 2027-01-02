(* Assign addresses to the actual block names. A grant has to coexist
   with every block that is still live at that point, including the old
   array during growth. A free removes just its own region. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeCxxRepresentation NativeKernelAllocationCoverage
  NativeKernelBufferPointers NativeKernelBufferRange NativeKernelBufferSearch
  NativeUnrTarget NativeUnrAdaptive NativeUnrAnswering NativeUnrMachine NativeUnrBufferMachine NativeUnrBufferClient
  NativeUnrBufferHost NativeUnrBufferEndpoint NativeUnrTableNames NativeUnrFreshHost.
From CppL Require NativeKernelOrderedTableSteps NativeUnrPublishedHeap
  NativeUnrFrameHistory.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module H := NativeUnrFrameHistory.
Module P := NativeUnrPublishedHeap.

Definition regions bs (f : nat -> block) h := map f (H.keys h) ++ bs.
Definition separated bs f y :=
  forall h, H.here y = Some h -> disjoint (regions bs f h).

(* All addresses already issued are fixed, including retired names.
   An address, unlike its allocation identity, may be reused. *)
Definition extends y (f g : nat -> block) :=
  forall b, (forall h, H.here y = Some h -> b < next (blocks h)) -> g b = f b.

Lemma named_here : forall y h, P.present (snd (snd y)) -> H.here y = Some h -> numbered h.
Proof.
  intros y h Present Here. destruct y as [E [rho [| |m [| |[| | |]]|]]];
    cbn [H.here H.store snd] in Here; inversion Here; subst; exact Present.
Qed.

Local Lemma live_regions : forall bs f g y h, P.present (snd (snd y)) ->
  H.here y = Some h -> extends y f g -> regions bs g h = regions bs f h.
Proof.
  intros bs f g y h Present Here Agree.
  pose proof (named_here _ _ Present Here) as Names.
  unfold regions. f_equal. apply map_ext_in. intros b Member. apply Agree.
  intros u Other. rewrite Here in Other. injection Other as <-.
  destruct (named_in _ _ Member) as [c Get]. exact (proj2 Names _ _ Get).
Qed.

Local Lemma pull : forall a M N, remove_cell a M = Some N ->
  Permutation (map fst M) (a :: map fst N).
Proof.
  intros a M. induction M as [|[b c] M IH]; intros N Out; [discriminate|].
  cbn [remove_cell] in Out. destruct (Nat.eqb_spec a b) as [->|Ne].
  - injection Out as <-. apply Permutation_refl.
  - destruct (remove_cell a M) as [R|]; [|discriminate]. injection Out as <-.
    cbn [map fst]. eapply Permutation_trans.
    + apply perm_skip. exact (IH _ eq_refl).
    + apply perm_swap.
Qed.

Definition request (y : point) e h g t n :=
  exists m k K, let E := fst y in let ds := [Slots t (object_size E t) n] in
    snd (snd y) = PInside m (BRunning (BClaim t n k) K h) /\
    e = RequestAt (operation h) (asked h) ds /\
    serve E (operation h) (asked h) ds = None /\ g = claimed t n h.

Definition reserved bs (f : nat -> block) y e z :=
  forall h g, H.here y = Some h -> H.here z = Some g ->
    next (blocks h) < next (blocks g) ->
    exists t cap p,
      request y e h g t (Z.of_nat cap) /\
      f (next (blocks h)) = array_region (fst y) t p cap /\
      array_check (fst y) t p cap (regions bs f h) = true /\
      forall b i addr, In b (regions bs f h) -> i < cap ->
        (element_at (fst y) t p i <= addr < element_at (fst y) t p i + object_size (fst y) t)%Z ->
        (addr < base b \/ base b + extent b <= addr)%Z.

Definition exhausted bs f y e z :=
  exists h g t cap,
    H.here y = Some h /\ H.here z = Some g /\ request y e h g t (Z.of_nat cap) /\
    ~ exists p, live_array (fst y) t p cap /\
        disjoint (array_region (fst y) t p cap :: regions bs f h).

Local Lemma retained : forall bs f g x, P.present (snd (snd x)) ->
  separated bs f x -> extends x f g -> separated bs g x.
Proof.
  intros * Names Before Kept h Here. rewrite (live_regions _ _ _ _ _ Names Here Kept).
  exact (Before _ Here).
Qed.

Local Lemma same : forall y f, extends y f f.
Proof. intros y f b _. reflexivity. Qed.

Section Trace.
Variable Y : Type.
Variable move : Y -> option (event * Y).
Variable read : Y -> point.
Local Abbreviation walks := (walk Y event move).

Definition layout_on bs f x es :=
  forall fs gs y, es = fs ++ gs -> walks x fs y ->
    separated bs f (read y) /\
    forall e z, gs <> [] -> move y = Some (e,z) -> reserved bs f (read y) e (read z).

(* A shortage is specific to the earlier placements, and is distinct
   from a refusal by the allocator in the execution. *)
Definition placement_on bs f x es z :=
  layout_on bs f x es \/
  exists fs y e w gs,
    es = fs ++ e :: gs /\ walks x fs y /\ move y = Some (e,w) /\
    layout_on bs f x fs /\ exhausted bs f (read y) e (read w) /\ walks w gs z.

Local Lemma empty : forall bs f x, separated bs f (read x) -> layout_on bs f x [].
Proof.
  intros bs f x Ready [|a fs] gs y Eq Run; [|discriminate].
  cbn [app] in Eq. subst gs. inversion Run; subst. split; [exact Ready|]. intros e z Nonempty. contradiction.
Qed.

Local Lemma prepend : forall bs f x e y es, move x = Some (e,y) ->
  separated bs f (read x) -> reserved bs f (read x) e (read y) -> layout_on bs f y es ->
  layout_on bs f x (e :: es).
Proof.
  intros bs f x e y es Step Ready Paid Later [|a fs] gs w Eq Run.
  - inversion Run; subst. split; [exact Ready|].
    intros d z _ Next. rewrite Step in Next. now injection Next as <- <-.
  - injection Eq as <- Tail. inversion Run as [|? ? v ? ? First Rest]; subst.
    rewrite Step in First. inversion First; subst. eapply Later; eauto.
Qed.

Local Lemma continued : forall bs f x e y es z, move x = Some (e,y) ->
  separated bs f (read x) -> reserved bs f (read x) e (read y) -> placement_on bs f y es z ->
  placement_on bs f x (e :: es) z.
Proof.
  intros * Step Ready Paid [Done|(fs & v & a & w & gs & -> & Before & First & Good & No & Tail)].
  - left. exact (prepend _ _ _ _ _ _ Step Ready Paid Done).
  - right. exists (e :: fs),v,a,w,gs. split; [reflexivity|]. split; [econstructor; eassumption|].
    split; [exact First|]. split; [exact (prepend _ _ _ _ _ _ Step Ready Paid Good)|]. auto.
Qed.

Variable holds : Y -> Prop.
Variable charge : Y -> event -> nat.
Hypothesis follow : forall x e y, move x = Some (e,y) -> holds x ->
  P.present (snd (snd (read x))) /\ holds y /\ H.footprint (read x) e (read y) (charge x e).

Lemma feasible : forall x es z, walks x es z -> holds x ->
  forall bs f, separated bs f (read x) -> exists g, extends (read x) f g /\ placement_on bs g x es z.
Proof.
  intros x es z Run. induction Run as [x|x e y es z Step Tail IH]; intros Live bs f Ready.
  - exists f. split; [apply same|]. left. now apply empty.
  - destruct (follow _ _ _ Step Live) as [Names [Next Eff]].
    specialize (IH Next bs). unfold H.footprint in Eff.
    assert (Quiet : (forall h g, H.here (read x) = Some h -> H.here (read y) = Some g ->
        next (blocks g) = next (blocks h)) -> separated bs f (read y) ->
        exists out, extends (read x) f out /\ placement_on bs out x (e :: es) z).
    { intros Clock After. destruct (IH _ After) as (out & Fixed & Placed).
      assert (Keep : extends (read x) f out).
      { intros b Old. apply Fixed. intros g New. destruct (H.here (read x)) as [h|] eqn:Here.
        - rewrite (Clock _ _ eq_refl New). exact (Old _ eq_refl).
        - rewrite New in Eff. try rewrite Here in Eff. contradiction. }
      exists out. split; [exact Keep|]. refine (continued _ _ _ _ _ _ _ Step
        (retained _ _ _ _ Names Ready Keep) _ Placed).
      intros h g Old New Grow. rewrite (Clock _ _ Old New) in Grow. lia. }
    destruct (H.here (read y)) as [g|] eqn:New.
    2: { apply Quiet; [intros h u _ Now|intros u Now]; congruence. }
    destruct (H.here (read x)) as [h|] eqn:Old; [|contradiction].
    destruct Eff as [[[Clock Keys] _]|[[Grant _]|[[b Free] _]]].
    + apply Quiet; [intros; congruence|]. intros u Now. rewrite New in Now. injection Now as <-.
      unfold regions. rewrite Keys. exact (Ready _ Old).
    + destruct Grant as (m & t & n & k & K & Where & Event & Served & Claim).
      pose proof (Forall_inv (serve_held _ _ _ _ Served)) as Held.
      change (0 <= n * object_size (fst (read x)) t <= difference_max)%Z in Held.
      assert (Nonneg : (0 <= n)%Z) by (pose proof (object_positive (fst (read x)) t); nia).
      set (cap := Z.to_nat n).
      assert (Req : request (read x) e h g t (Z.of_nat cap)).
      { unfold cap. rewrite Z2Nat.id by exact Nonneg. exists m,k,K. exact (conj Where (conj Event (conj Served Claim))). }
      destruct (pick_array (fst (read x)) t cap (regions bs f h)) as [p|] eqn:Pick.
      2: { exists f. split; [apply same|]. right. exists [],x,e,y,es.
        split; [reflexivity|]. split; [constructor|]. split; [exact Step|].
        split; [now apply empty|]. split; [|exact Tail].
        exists h,g,t,cap. split; [exact Old|]. split; [exact New|]. split; [exact Req|].
        exact (proj1 (pick_exhausted _ _ _ _ (Ready _ Old)) Pick). }
      pose proof (pick_valid _ _ _ _ _ (Ready _ Old) Pick) as Check.
      set (a := next (blocks h)). set (r := array_region (fst (read x)) t p cap).
      set (f' := fun b => if Nat.eqb b a then r else f b).
      assert (Kept : extends (read x) f f').
      { intros b Was. specialize (Was _ Old). unfold f',a. now rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Was)). }
      assert (Fresh : f' a = r) by (unfold f'; now rewrite Nat.eqb_refl).
      assert (After : separated bs f' (read y)).
      { intros u Now. rewrite New in Now. injection Now as <-. rewrite Claim.
        change (disjoint (f' a :: regions bs f' h)).
        rewrite (live_regions _ _ _ _ _ Names Old Kept), Fresh.
        exact (proj2 (proj1 (array_check_exact _ _ _ _ _) Check)). }
      destruct (IH _ After) as (out & Fixed & Placed).
      assert (Keep : extends (read x) f out).
      { intros b Was. rewrite <- (Kept b Was). apply Fixed. intros u Now.
        rewrite New in Now. injection Now as <-. rewrite Claim.
        exact (proj2 (Nat.lt_succ_r _ _) (Nat.lt_le_incl _ _ (Was _ Old))). }
      exists out. split; [exact Keep|]. refine (continued _ _ _ _ _ _ _ Step
        (retained _ _ _ _ Names Ready Keep) _ Placed).
      intros u v Here There _. rewrite Old in Here. rewrite New in There.
      injection Here as <-. injection There as <-. exists t,cap,p. split; [exact Req|]. split.
      * rewrite Fixed; [exact Fresh|]. intros w Now. rewrite New in Now. injection Now as <-.
        rewrite Claim. apply Nat.lt_succ_diag_r.
      * rewrite (live_regions _ _ _ _ _ Names Old Keep). split; [exact Check|].
        intros. eapply array_byte_ownership; eassumption.
    + destruct Free as (m & n & k & K & _ & _ & Freed).
      destruct (H.released_at _ _ _ _ Freed) as (a & _ & Clock & Removed).
      apply Quiet; [intros; congruence|]. intros u Now. rewrite New in Now. injection Now as <-.
      apply (NativeKernelOrderedTableSteps.disjoint_tail (f a)).
      exact (disjoint_transport _ _ (Ready _ Old)
        (Permutation_app_tail bs (Permutation_map f (pull _ _ _ Removed)))).
Qed.

End Trace.

Definition layout := layout_on point stepP (fun p => p).
Definition placement := placement_on point stepP (fun p => p).

Local Lemma client_trace : forall p e q, stepP p = Some (e,q) -> P.present (snd (snd p)) ->
  P.present (snd (snd p)) /\ P.present (snd (snd q)) /\ H.footprint p e q (H.releases [e]).
Proof.
  intros * Step Names. split; [exact Names|]. split; [|exact (H.client_step _ _ _ Step)].
  exact (proj1 (P.numbered_walk _ _ _ (H.append_step p [] p e q (Stay _ _ _ p) Step) Names)).
Qed.

Definition addresses prior i sigma es (u : stage point) :=
  match u with
  | Calling _ _ _ _ => True
  | Within _ z =>
      exists fs, es = Action Control :: fs /\
        forall bs, disjoint bs ->
        exists f, placement bs f (initial (prepare prior i) sigma) fs z
  end.

Theorem prefix : forall prior i sigma es u, H.accounted prior i sigma es u ->
  addresses prior i sigma es u.
Proof.
  intros prior i sigma es [|z] History; [exact I|].
  destruct History as (fs & -> & Run & _). exists fs. split; [reflexivity|].
  intros bs Clear. pose proof (feasible point stepP (fun p => p) (fun p => P.present (snd (snd p)))
    (fun _ e => H.releases [e]) client_trace _ _ _ Run (numbered_none _ _ _ _ _) bs
    (fun _ => Block 0 0)) as Place.
  destruct Place as (f & _ & Found).
  - intros h Here. injection Here as <-. exact Clear.
  - now exists f.
Qed.
