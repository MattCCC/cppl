(* Invert a store in the actual source traversal. The location read for
   conversion must be the one overwritten. The two sides of an exchange
   have separate pre-states, including when both places share a root. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferReview NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferClosures
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferOrigins NativeUnrBufferCountOrigin NativeUnrBufferOperandOrigin
  NativeUnrBufferGeneration NativeUnrBufferRecovery NativeUnrBufferFirst
  NativeUnrBufferFactSubject NativeUnrBufferRepairShape.
From CppL Require NativeCxxUnits NativeCxxUnitRules NativeUnrBufferFields NativeUnrBufferDirect.
Import ListNotations.
Local Open Scope nat_scope.

Definition exchange_at (s : state) b p w k :=
  (exists q x r, fetch (memory s) q = Some w /\ b = exchange_flag p q w /\
      k = Write (negb (is_scalar x)) q x r) \/
  (b = negb (is_scalar w) /\ exchanged s p).

Definition member_store p := exists q f, p = NativeCxxValue.member q f.

Definition store_effect (watch : monitor) s b p w k :=
  (b = true /\ container_value w) \/
  (b = false /\ (exists q f, p = NativeCxxValue.member q f /\ range_field f = false /\ f <> F_node /\ member_initialized f w) /\
    @constructor_root watch p) \/
  (exists old, fetch (memory s) p = Some old /\ changed old b w) \/
  (subscript_place p /\ exchange_at s b p w k).

Lemma classified_store : forall watch K s b p w k,
  @in_frames watch with_closures (Running (Write b p w k) K s) ->
  store_effect watch s b p w k.
Proof.
  intros * (H & _ & fresh & Code & _ & _ & Read & SecondRead).
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret & _)].
  - destruct Site as [p w TypeOf _|p f w Born Key Member|b p old w Seen Op _|q x Seen Index].
    + left. exact (conj eq_refl (@store_rest watch _ _ _ TypeOf)).
    + unfold explicit_member in Key. apply negb_true_iff, orb_false_iff in Key as [Range Node].
      right. left. split; [reflexivity|]. split; [|exact (proj1 Born)].
      exists p,f. split; [reflexivity|]. split; [exact Range|]. split;[now apply Pos.eqb_neq|exact Member].
    + right. right. left. exists old. exact (conj (Read _ _ Seen) (@store_rest watch _ _ _ Op)).
    + right. right. right. split; [exact (proj1 (Index eq_refl))|]. right. exact (conj eq_refl (SecondRead _ _ Seen)).
  - right. right. right. split; [exact (proj1 (Index eq_refl))|]. left. exists q,x,r. exact (conj (Read _ _ Seen) (conj Flag Ret)).
Qed.

Lemma reviewed_store : forall watch K s b p w k,
  @in_frames watch with_closures (Running (Write b p w k) K s) ->
  (b = true /\ container_value w) \/
  (b = false /\ member_store p /\ @constructor_root watch p) \/
  (exists old, fetch (memory s) p = Some old /\ changed old b w) \/
  (subscript_place p /\ exchange_at s b p w k).
Proof.
  intros * Run. destruct (classified_store _ _ _ _ _ _ _ Run)
    as [Sized|[[Flag [(q & f & Eq & _) Root]]|Other]]; [now left| |now right; right].
  right. left. exact (conj Flag (conj (ex_intro _ q (ex_intro _ f Eq)) Root)).
Qed.

Theorem reachable_store : forall i G sigma K s b p w k,
  owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  (b = true /\ container_value w) \/
  (b = false /\ member_store p) \/
  (exists old, fetch (memory s) p = Some old /\ changed old b w) \/
  exchange_at s b p w k.
Proof.
  intros * Ow Run.
  destruct (reviewed_store _ _ _ _ _ _ _ (frames_along _ _ _ Ow Run))
    as [Sized|[[Flag [Field _]]|[Op|[_ Swap]]]].
  - now left.
  - right. left. now split.
  - right. right. now left.
  - right. right. now right.
Qed.

Lemma subscript_not_whole : forall p, subscript_place p -> ~ O.whole p.
Proof.
  intros p (prefix & last & Path & _) Whole.
  unfold O.whole in Whole. rewrite Path in Whole. apply app_eq_nil in Whole as [_ Bad]. discriminate.
Qed.

Theorem whole_store : forall i G sigma K s b p w k,
  owed i -> led i G (sigma,Running (Write b p w k) K s) -> O.whole p ->
  (b = true /\ container_value w) \/
  (exists old, fetch (memory s) p = Some old /\ changed old b w).
Proof.
  intros * Ow Run Whole.
  destruct (reviewed_store _ _ _ _ _ _ _ (frames_along _ _ _ Ow Run))
    as [Sized|[[_ [(q & f & ->) _]]|[Op|[Index _]]]]; [now left| |now right|].
  - exact (False_rect _ (O.inner_place _ _ _ _ Whole)).
  - exact (False_rect _ (subscript_not_whole _ Index Whole)).
Qed.

(* Computed integers, reset of a shared owner and every successful
   nonstructural conversion preserve the view at every projection. *)
Lemma nonstructural : forall old w, changed old false w ->
  (leaf w = true /\ same_leaf old w) \/
  (is_scalar old = false /\ w = moved_from old).
Proof.
  intros old w Op. inversion Op; subst.
  1: { match goal with Eq : negb (is_scalar _) = false |- _ =>
      apply negb_false_iff in Eq; left; split; [exact (scalar_leaf _ Eq)|eapply adapted; eassumption] end. }
  1: { right. now split. }
  all: left; split; [reflexivity|split; reflexivity].
Qed.

Definition disruptive s p old w k :=
  member_store p \/ (is_scalar old = false /\ w = moved_from old) \/
  exchange_at s false p w k.

Theorem repair_source : forall i G sigma K s p w k old,
  owed i -> led i G (sigma,Running (Write false p w k) K s) ->
  fetch (memory s) p = Some old -> ~ (leaf w = true /\ same_leaf old w) ->
  disruptive s p old w k.
Proof.
  intros * Ow Run Read Diff.
  destruct (reachable_store _ _ _ _ _ _ _ _ _ Ow Run)
    as [[Bad _]|[[_ Field]|[(v & Get & Op)|Swap]]]; [discriminate|now left| |right; now right].
  rewrite Read in Get. injection Get as <-.
  destruct (nonstructural _ _ Op) as [Same|Move]; [contradiction|right; now left].
Qed.

Lemma pointer_change : forall before b w, changed (VPtr before) b w ->
  b = false /\ exists after, w = VPtr after.
Proof.
  intros * Op. inversion Op; subst; try discriminate.
  match goal with Co : adapt _ _ ?v = Some _ |- _ =>
    destruct v; try discriminate Co; injection Co as <-; split; [reflexivity|eexists; reflexivity] end.
Qed.

Definition pointer_store b w :=
  (b = true /\ container_value w) \/ (b = false /\ exists q, w = VPtr q).

Theorem selector_source : forall i G sigma K s b p w k before,
  owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  O.whole p -> lookup (root p) (memory s) = Some (Cell 0 (VPtr before)) ->
  pointer_store b w.
Proof.
  intros * Ow Run Whole At.
  destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Whole) as [Sized|(old & Get & Op)]; [now left|].
  unfold fetch in Get. rewrite At in Get. destruct (current _ _); [|discriminate].
  unfold O.whole in Whole. rewrite Whole in Get. injection Get as <-.
  right. exact (pointer_change _ _ _ Op).
Qed.

Lemma converted_vector : forall layout n t v w, coerce layout n (RVec t) v = Some w ->
  negb (is_scalar w) = true /\ container_value w.
Proof.
  intros layout [|n] t v w Eq; [discriminate|].
  pose proof (NativeCxxUnitRules.coerce_not_braced _ _ _ _ _ Eq) as NotList.
  pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Eq 0) as Test.
  destruct w; try discriminate Test; [exact (conj eq_refl I)|exfalso; eapply NotList; reflexivity].
Qed.

Lemma converted_container : forall layout old v w, adapt layout old v = Some w ->
  match old with
  | VVec _ _ => negb (is_scalar w) = true /\ container_value w
  | _ => True
  end.
Proof.
  intros * Eq. unfold adapt in Eq. generalize dependent conversion_depth.
  intros n Co. destruct old; try exact I.
  exact (converted_vector _ _ _ _ _ Co).
Qed.

Lemma vector_change : forall t xs b w, changed (VVec t xs) b w ->
  (b = true /\ container_value w) \/ (b = false /\ w = VVec t []).
Proof.
  intros * Op. inversion Op; subst; try discriminate.
  - left. match goal with Eq : adapt _ _ _ = Some _ |- _ =>
      exact (converted_container _ _ _ _ Eq) end.
  - right. now split.
Qed.

(* For a whole client target, none of the reference output, field
   initialization, owner assignment or integer cases can be the source. *)
Theorem whole_client_store : forall i G sigma K s b p w k, owed i ->
  client_target i G sigma (Write b p w k) K s p -> O.whole p ->
  (b = true /\ container_value w) \/ (b = false /\ exists t, w = VVec (RClass t) []).
Proof.
  intros * Ow (Run & _ & Tags & _ & [Held _] & _) Whole.
  destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Whole) as [Sized|(old & Get & Op)]; [now left|].
  unfold fetch in Get. destruct (lookup _ _) as [c|] eqn:Here; [|discriminate].
  destruct (current _ _); [|discriminate]. unfold O.whole in Whole. rewrite Whole in Get.
  injection Get as <-.
  destruct (Tags _ _ (O.lookup_in _ _ _ Here) (proj2 (listed_in _ _) Held)) as (t & xs & Eq).
  rewrite Eq in Op. destruct (vector_change _ _ _ _ Op) as [Sized|[-> ->]]; [now left|].
  right. split; [reflexivity|now exists t].
Qed.

Definition selector_at i path parent point start s b p w (k : command) :=
  exists a picked init,
    Lex.from_node (on_path path) parent a picked /\
    NativeUnrBufferDirect.allocation i point a (VPtr picked) init /\
    History.follows i start point /\ root p = a /\ O.whole p /\
    lookup a (memory s) = Some (Cell 0 (VPtr picked)) /\ pointer_store b w.

Definition repair_at i point start s b p w k :=
  exists r old, argument_slot i r /\ root p = root r /\ b = false /\
    History.follows i point start /\ fetch (memory s) p = Some old /\
    disruptive s p old w k.

Theorem reserve_store : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists y path parent point after H tau J t b dest w ret,
    let start := (H,(tau,Running (Write b dest w ret) J t)) in
    linear i y path /\ argument_slot i parent /\ path point after /\
    led i H (snd start) /\
    (selector_at i path parent point start t b dest w ret \/
     repair_at i point start t b dest w ret).
Proof.
  intros * Check Ow Target.
  destruct (reserve_requires_shape _ _ _ _ _ _ _ _ Check Ow Target)
    as (q & v & h & y & path & parent & _ & _ & _ & _ & _ & Whole & Slot & _ &
      point & after & Here & [Select|Repair]).
  - destruct Select as (a & picked & init & Chosen & Born & _ & G0 & tau0 & J0 & t0 & Le & Eq &
      H & tau & b & dest & w & ret & J & t & M & Run & _ & Root & W & Read & Put & Step & End).
    exists y,path,parent,point,after,H,tau,J,t,b,dest,w,ret.
    split; [exact Whole|]. split; [exact Slot|]. split; [exact Here|]. split; [exact Run|].
    left. exists a,picked,init. split; [exact Chosen|]. split; [exact Born|].
    split; [exact (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Step) End)|].
    split; [exact Root|]. split; [exact W|]. split; [exact Read|].
    eapply selector_source; [exact Ow|exact Run|exact W|rewrite Root; exact Read].
  - destruct Repair as (r & P & H & tau & dest & old & w & ret & J & t & N & Arg & _ &
      Run & Steps & Root & Read & _ & _ & _ & _ & Diff).
    exists y,path,parent,point,after,H,tau,J,t,false,dest,w,ret.
    split; [exact Whole|]. split; [exact Slot|]. split; [exact Here|]. split; [exact Run|].
    right. exists r,old. split; [exact Arg|]. split; [exact Root|]. split; [reflexivity|].
    split; [exact Steps|]. split; [exact Read|]. exact (repair_source _ _ _ _ _ _ _ _ _ Ow Run Read Diff).
Qed.
