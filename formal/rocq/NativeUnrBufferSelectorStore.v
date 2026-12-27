(* A selector used by an arrow cannot have been replaced by a
   container. Once a cell holds a container, subsequent writes preserve
   that fact throughout its lifetime, even across a generation change. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxHeapLogic NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferClosures NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect
  NativeUnrBufferCountOrigin NativeUnrBufferOperandOrigin NativeUnrBufferRetained
  NativeUnrBufferFactSubject NativeUnrBufferRepairShape NativeUnrBufferStoreSites
  NativeUnrBufferDamage NativeUnrBufferContainerView NativeUnrBufferExchangeRoots.
From CppL Require NativeUnrBufferAgreement NativeUnrBufferFields NativeUnrBufferLexical.
Import ListNotations.
Local Open Scope nat_scope.

Lemma write_before_use : forall i point H tau J t b p w h M picked,
  let start := (H,(tau,Running (Write b p w h) J t)) in
  let finish := (H,(tau,Running h J (State M (next t)))) in
  checking i -> owed i -> led i H (snd start) -> O.whole p ->
  lookup (root p) (memory t) = Some (Cell 0 (VPtr picked)) ->
  assign b (memory t) p w = Some M -> advances i start finish ->
  follows i finish point -> dereferenced (root p) point ->
  b = false /\ exists q, w = VPtr q.
Proof.
  intros i point H tau J t b p w h M picked start finish Check Ow Run Whole At Put Step End
    (s & v & StateAt & Read & NotContainer).
  destruct (selector_source _ _ _ _ _ _ _ _ _ _ Ow Run Whole At)
    as [[Flag Tag]|Pointer]; [|exact Pointer].
  assert (Present : holds_at (at_cell (root p)) container_tag finish = true).
  { unfold assign in Put. rewrite At in Put. destruct (current _ _); [|discriminate].
    unfold O.whole in Whole. rewrite Whole in Put. injection Put as <-.
    unfold holds_at, finish, fetch. cbn [snd O.store_of root at_cell memory].
    rewrite (lookup_update_same _ _ _ _ At). exact (proj2 (container_tag_spec _) Tag). }
  pose proof (proj1 (suffix_later i start finish Check Ow (rt_step _ _ _ _ Step) Run)) as Next.
  assert (Bound : root p < O.bound (world_at finish)).
  { destruct (frames_along _ _ _ Ow Run) as (_ & (_ & _ & Below & _) & _).
    apply Below. exact (in_map (@fst nat cell) _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ At)). }
  pose proof (container_suffix _ _ _ _ Check Ow Next Bound End Present) as Final.
  unfold holds_at in Final. rewrite StateAt, Read in Final.
  exact (False_rect _ (NotContainer (proj1 (container_tag_spec _) Final))).
Qed.

Definition reassigned i point a picked init :=
  exists H sigma K t G tau p q k J s M,
    let start := Running (Begin (VPtr picked) init) K t in
    let write := (G,(tau,Running (Write false p (VPtr q) k) J s)) in
    let finish := (G,(tau,Running k J (State M (next s)))) in
    led i H (sigma,start) /\ next t = a /\
    follows i (ghosted H start,
      (sigma,Running (init (at_cell a)) (Automatic a :: K) (born (VPtr picked) t))) write /\
    led i G (snd write) /\ root p = a /\ O.whole p /\
    lookup a (memory s) = Some (Cell 0 (VPtr picked)) /\
    assign false (memory s) p (VPtr q) = Some M /\ advances i write finish /\ follows i finish point.

Lemma selector_reassigned : forall i point a picked init, checking i -> owed i ->
  dereferenced a point -> overwritten i point a (VPtr picked) init -> reassigned i point a picked init.
Proof.
  intros * Check Ow Use (H & sigma & K & t & Start & Eq & G & tau & b & p & w & k & J & s & M &
    Run & Before & Root & Whole & At & Put & Step & End).
  rewrite <- Root in At, Use.
  destruct (write_before_use _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Whole At Put Step End Use)
    as [-> [q ->]].
  rewrite Root in At. exists H,sigma,K,t,G,tau,p,q,k,J,s,M.
  exact (conj Start (conj Eq (conj Before (conj Run (conj Root (conj Whole
    (conj At (conj Put (conj Step End))))))))).
Qed.

Theorem reserve_pointer : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists y path parent x after a picked init,
    linear i y path /\ argument_slot i parent /\ path x after /\
    NativeUnrBufferLexical.from_node (on_path path) parent a picked /\
    dereferenced a x /\ reassigned i x a picked init.
Proof.
  intros * Check Ow Target.
  destruct (reserve_selector _ _ _ _ _ _ _ _ Check Ow Target) as
    (y & path & parent & x & after & Whole & Slot & Here & a & picked & init & Origin & _ & Use & Replaced).
  exists y,path,parent,x,after,a,picked,init.
  exact (conj Whole (conj Slot (conj Here (conj Origin (conj Use
    (selector_reassigned _ _ _ _ _ Check Ow Use Replaced)))))).
Qed.
