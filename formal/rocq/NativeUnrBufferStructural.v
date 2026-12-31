(* A surviving element came from a marked append to that receiver, at
   that index. Reserve preserves the evidence, pop forgets the tail,
   and clear discards the entire list. At the first client access we
   can recover the published values and their input operands. *)
From Stdlib Require Import List String Bool Arith ZArith Relations Operators_Properties.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrMarks NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferReview NativeUnrBufferInput NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferSteps NativeUnrBufferOrigins NativeUnrBufferTags NativeUnrBufferHost
  NativeUnrBufferCalls NativeUnrBufferAgreement NativeUnrBufferProtection
  NativeUnrBufferMemberAccess NativeUnrBufferGrants NativeUnrBufferStoreSites
  NativeUnrBufferHeldWrite NativeUnrBufferPrecedingWrite NativeUnrBufferProjections.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeCxxUnits NativeCxxUnitRules.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation any_class := (fun (_ : nat) (_ : positive) => True).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.

Section Publication.
Variable i : invocation.
Variable limit : O.ghost * drawing.

Definition offered a cl n x :=
  exists G sigma p j r k K s xs v,
    let start := (G,(sigma,Running (Invoke j [RLoc p;r] k) K s)) in
    led i G (snd start) /\ follows i start limit /\
    object_place G p /\ root p = a /\ pushing j = true /\ safe_operand r /\
    fetch (memory s) p = Some (VVec (RClass cl) xs) /\ List.length xs = n /\
    read_operand (memory s) r v /\ coerce kernel_layout conversion_depth (RClass cl) v = Some x.

Definition supplied a cl xs := forall n x, nth_error xs n = Some x -> offered a cl n x.
Definition buffer_rows a v := forall cl xs, v = VVec (RClass cl) xs -> supplied a cl xs.
Definition published_rows a (c : cell) := buffer_rows a (contents c).

Lemma supplied_empty : forall a cl, supplied a cl [].
Proof. intros a cl [|n] x Eq; discriminate. Qed.

Lemma supplied_append : forall a cl xs w, supplied a cl xs ->
  offered a cl (List.length xs) w -> supplied a cl (xs ++ [w]).
Proof.
  intros * Before Last n x Read.
  destruct (lt_dec n (List.length xs)) as [Early|Late].
  - rewrite nth_error_app1 in Read by exact Early. exact (Before _ _ Read).
  - rewrite nth_error_app2 in Read by exact (proj1 (Nat.nlt_ge _ _) Late).
    destruct (n - List.length xs) eqn:D; [|destruct n0; discriminate].
    injection Read as <-. apply Nat.sub_0_le in D.
    now rewrite (Nat.le_antisymm _ _ D (proj1 (Nat.nlt_ge _ _) Late)).
Qed.

Lemma supplied_pop : forall a cl xs, supplied a cl xs -> supplied a cl (removelast xs).
Proof.
  intros * Before n x Read. apply Before. destruct xs as [|y ys]; [exact Read|].
  rewrite (app_removelast_last y (l:=y::ys)) at 1 by discriminate.
  rewrite nth_error_app1; [exact Read|]. apply nth_error_Some. congruence.
Qed.

(* Inside the grant, the load of the receiver and any read of a
   copy operand use the same heap. An acquisition changes the clock
   alone. The sole write finishes the member. *)
Fixpoint emits M c :=
  match c with
  | Load p h => forall v, fetch M p = Some v -> emits M (h v)
  | Part _ _ h => forall q, emits M (h q)
  | Acquire _ h => emits M h
  | Write _ p w k => buffer_rows (root p) w /\ k = Return (RVal VUnit)
  | _ => True
  end.

Lemma receiver_values : forall G s p v, tagged (listed G) (memory s) ->
  tagged_with published_rows (listed G) (memory s) -> object_place G p ->
  fetch (memory s) p = Some v -> exists cl xs, v = VVec (RClass cl) xs /\ supplied (root p) cl xs.
Proof.
  intros * T R [Whole Held] Get. apply listed_in in Held. unfold fetch in Get.
  destruct (lookup _ _) as [c|] eqn:Look; [|discriminate].
  destruct (current _ _); [|discriminate]. rewrite Whole in Get. injection Get as <-.
  pose proof (O.lookup_in _ _ _ Look) as Here.
  destruct (T _ _ Here Held) as (cl & xs & Eq). exists cl,xs.
  exact (conj Eq (R _ _ Here Held _ _ Eq)).
Qed.

Lemma copy_emits : forall M v k, emits M (k v) -> emits M (L.copy v k).
Proof.
  intros * Out. unfold L.copy, L.sequel.
  destruct (copying v); [destruct (owns_storage v); exact Out|exact I|exact I].
Qed.

Lemma push_emits : forall G sigma p j r k K s cl xs,
  led i G (sigma,Running (Invoke j [RLoc p;r] k) K s) ->
  follows i (G,(sigma,Running (Invoke j [RLoc p;r] k) K s)) limit ->
  object_place G p -> pushing j = true -> safe_operand r ->
  fetch (memory s) p = Some (VVec (RClass cl) xs) -> supplied (root p) cl xs ->
  emits (memory s) (L.into kernel_layout (RClass cl) r
    (fun w => Write true p (VVec (RClass cl) (xs ++ [w])) (Return (RVal VUnit)))).
Proof.
  intros * Run Path Held Push Safe Read Supply.
  assert (Made : forall v, read_operand (memory s) r v ->
    emits (memory s) (L.initialize kernel_layout (RClass cl) v
      (fun w => Write true p (VVec (RClass cl) (xs ++ [w])) (Return (RVal VUnit))))).
  { intros * Operand. cbn [L.initialize].
    destruct (coerce _ _ _ _) as [w|] eqn:Ok; [|exact I].
    split; [|reflexivity]. intros cl' ys Eq. injection Eq as <- <-.
    apply supplied_append; [exact Supply|].
    exists G,sigma,p,j,r,k,K,s,xs,v.
    exact (conj Run (conj Path (conj Held (conj eq_refl (conj Push (conj Safe
      (conj Read (conj eq_refl (conj Operand Ok))))))))). }
  destruct r as [v|q|q]; [exact (Made v eq_refl)| |contradiction].
  intros v Get. apply copy_emits. exact (Made v Get).
Qed.

Lemma method_emits : forall G sigma p j args k K s m,
  led i G (sigma,Running (Invoke j (RLoc p::args) k) K s) ->
  follows i (G,(sigma,Running (Invoke j (RLoc p::args) k) K s)) limit ->
  object_place G p -> tagged (listed G) (memory s) ->
  tagged_with published_rows (listed G) (memory s) ->
  In m [MSize; MClear; MPopBack; MReserve; MPushBack] ->
  (m = MPushBack -> pushing j = true /\ push_args (RLoc p :: args)) ->
  emits (memory s) (L.call_method kernel_layout m (RLoc p) args Return).
Proof.
  intros G sigma p j args k K s m Run Path Held Tag Rows [<-|[<-|[<-|[<-|[<-|[]]]]]] Push;
    destruct args as [|r [|r' rest]]; cbn [L.call_method]; try exact I.
  - intros v Get. destruct (receiver_values _ _ _ _ Tag Rows Held Get) as (c & ys & -> & _). exact I.
  - intros v Get. destruct (receiver_values _ _ _ _ Tag Rows Held Get) as (c & ys & -> & _).
    split; [|reflexivity]. intros cl' zs Eq. injection Eq as <- <-. apply supplied_empty.
  - intros v Get. destruct (receiver_values _ _ _ _ Tag Rows Held Get) as (c & [|x ys] & -> & Supply); [exact I|].
    split; [|reflexivity]. intros cl' zs Eq. injection Eq as <- <-. exact (supplied_pop _ _ _ Supply).
  - destruct r as [u|q|q]; [|intros u H|intros u H]; intros v Get;
      destruct (receiver_values _ _ _ _ Tag Rows Held Get) as (c & ys & -> & Supply);
      destruct u; try exact I; (split; [|reflexivity]; intros cl' zs Eq; injection Eq as <- <-; exact Supply).
  - intros v Get. destruct (receiver_values _ _ _ _ Tag Rows Held Get) as (c & ys & Eq & Supply).
    subst v. destruct (Push eq_refl) as [Mark Safe].
    exact (push_emits _ _ _ _ _ _ _ _ _ _ Run Path Held Mark Safe Get Supply).
Qed.

Definition checked_method_name name :=
  negb (NativeCxxParser.member_of name ["find";"erase";"emplace";"try_emplace"]) &&
  match assoc name library_methods with
  | None | Some (MSize | MClear | MPopBack | MReserve) => true
  | Some MPushBack => String.eqb name "push_back"
  | _ => false end.

Lemma marked_name : forall j mk name, mark_at marks j = Some mk ->
  mark_role mk = Method name -> checked_method_name name = true.
Proof.
  assert (All : forallb (fun entry => match mark_role (snd entry) with
    | Method n => checked_method_name n | _ => true end) mark_table = true)
    by (vm_compute; reflexivity).
  intros * Mk Role. apply forallb_forall with (x:=(j,mk)) in All; [|exact (marked_in _ _ Mk)].
  cbn [snd] in All. now rewrite Role in All.
Qed.

Lemma member_emits : forall G sigma j p args k K s,
  owed i -> led i G (sigma,Running (Invoke j (RLoc p::args) k) K s) ->
  follows i (G,(sigma,Running (Invoke j (RLoc p::args) k) K s)) limit ->
  object_place G p -> tagged (listed G) (memory s) ->
  tagged_with published_rows (listed G) (memory s) ->
  mark_member marks j = true -> emits (memory s) (enter j (RLoc p::args)).
Proof.
  intros * Ow Run Path Held Tag Rows Member.
  unfold mark_member in Member.
  destruct (mark_at marks j) as [mk|] eqn:Mk; [|discriminate Member].
  rewrite (entered_member j mk _ Mk). unfold Text.member_program.
  destruct (mark_role mk) eqn:Role; [discriminate Member|..].
  - destruct args; exact I.
  - destruct (chosen _ _ _ _); [|exact I]. destruct (Pos.eqb _ _); [|exact I].
    pose proof (marked_name _ _ _ Mk Role) as Name.
    unfold checked_method_name in Name. apply andb_true_iff in Name as [Plain Name].
    apply negb_true_iff in Plain. unfold Text.library_method. rewrite Plain.
    destruct (assoc _ _) as [meth|]; [|exact I].
    refine (method_emits _ _ _ _ _ _ _ _ meth Run Path Held Tag Rows _ _).
    + destruct meth; try discriminate Name; cbn [In]; tauto.
    + intro Eq. subst meth. apply String.eqb_eq in Name. subst. split.
      * unfold pushing. now rewrite Mk,Role.
      * destruct args as [|r [|b rest]]; try exact I.
        exact (reachable_push _ _ _ _ _ _ _ _ _ _ Ow Run Mk Role).
  - destruct args as [|r [|b rest]]; [exact I| |exact I].
    intros u Get. destruct (receiver_values _ _ _ _ Tag Rows Held Get) as (c & ys & -> & Supply).
    assert (Index : forall v, emits (memory s) (L.subscript (RLoc p) v Return)).
    { intro v. unfold L.subscript, L.sequel. destruct (index_value v) as [n|]; [|exact I].
      intros w Found. rewrite Get in Found. injection Found as <-.
      destruct (Nat.ltb n (List.length ys)); [intro; exact I|exact I]. }
    destruct r; [apply Index|intros v _; exact (Index v)|intros v _; exact (Index v)].
  - destruct args; [|exact I]. intros v Get.
    destruct (receiver_values _ _ _ _ Tag Rows Held Get) as (c & ys & -> & Supply).
    intro. exact I.
Qed.

Definition emits_now x :=
  match x with Running c _ s => emits (memory s) c | _ => True end.
Definition publication_state G x :=
  tags_with published_rows (listed G) x /\
  (forall a, listed G a = true -> O.grant G = Some a -> emits_now x).

Lemma recorded_outside : forall G x, accounts (listed G) G ->
  tags_with published_rows (listed G) x -> publication_state G x.
Proof.
  intros * A T. split; [exact T|]. intros a H Grant.
  exact (False_rect _ (no_grant _ _ _ A H Grant)).
Qed.

Lemma recorded_call : forall G sigma j args k K s,
  owed i -> led i G (sigma,Running (Invoke j args k) K s) ->
  follows i (G,(sigma,Running (Invoke j args k) K s)) limit ->
  tagged (listed G) (memory s) -> tagged_with published_rows (listed G) (memory s) ->
  publication_state (ghosted G (Running (Invoke j args k) K s))
    (Running (enter j args) (Caller k :: K) s).
Proof.
  intros * Ow Run Path Tag Rows. unfold ghosted, O.after. destruct (mark_begins marks j) eqn:B.
  - destruct (constructor_granted _ _ _ _ _ _ _ _ Ow Run B)
      as (p & -> & [(g & cl & L) [One _]] & _).
    split; [|rewrite (starts_body _ _ B); intros; exact I].
    intros a u InM H. apply listed_in in H. destruct H as [<-|Old].
    + rewrite (in_lookup _ _ _ One InM) in L. injection L as ->.
      intros d xs Eq. injection Eq as <- <-. apply supplied_empty.
    + exact (Rows a u InM (proj2 (listed_in _ _) Old)).
  - split; [exact Rows|]. intros a Held Grant.
    destruct (mark_member marks j) eqn:M; [|discriminate Grant].
    destruct args as [|[v|p|q] args]; try discriminate Grant.
    cbn [O.grant O.grant_of O.grants O.receiver O.cell_of] in Grant.
    destruct (O.wholeb p) eqn:W; [|discriminate Grant]. injection Grant as <-.
    exact (member_emits _ _ _ _ _ _ _ _ Ow Run Path
      (conj (proj1 (O.wholeb_whole p) W) (proj1 (listed_in _ _) Held)) Tag Rows M).
Qed.

Lemma recorded_grant : forall G x E pick ev y a,
  listed G a = true -> O.grant G = Some a ->
  accounts (listed G) (released_grant G) -> on_top any_class a x ->
  publication_state G x -> NativeUnrMachine.step E enter open pick x = Some (ev,y) ->
  publication_state (ghosted G x) y.
Proof.
  intros G [c K s|ex K s|o] E pick ev y a Held Grant Lower Top [Rows Active] Step; [| |discriminate].
  2: { destruct K as [|[] K]; try contradiction. injection Step as _ <-.
       apply recorded_outside; [exact Lower|exact Rows]. }
  destruct K as [|[] K]; try contradiction.
  specialize (Active a Held Grant). cbn [on_top] in Top. cbn [NativeUnrMachine.step] in Step.
  destruct c; try contradiction; cbn [perform] in Step.
  - destruct (fetch _ _) as [v|] eqn:Read; [|injection Step as _ <-; split; [exact I|intros; exact I]].
    specialize (Active v Read). destruct v; injection Step as _ <-; split;
      first [exact Rows|exact I|intros; first [exact Active|exact I]].
  - destruct structural; try contradiction. destruct v; try contradiction.
    match goal with t : rty |- _ => destruct t; try contradiction end.
    destruct Top as [_ [Whole _]]. destruct Active as [Update ->].
    unfold assign in Step. destruct (lookup _ _); [|injection Step as _ <-; split; [exact I|intros; exact I]].
    destruct (current _ _); [|injection Step as _ <-; split; [exact I|intros; exact I]].
    unfold O.whole in Whole. rewrite Whole in Step. injection Step as _ <-.
    split; [|intros; exact I]. intros addr cl InM H. apply NativeUnrBufferVisible.update_member in InM.
    destruct InM as [Eq|Old]; [injection Eq as <- <-; exact Update|exact (Rows addr cl Old H)].
  - destruct (lookup _ _); [destruct (current _ _)|]; injection Step as _ <-;
      (split; [first [exact Rows|exact I]|intros; first [apply Active|exact I]]).
  - destruct (serve _ _ _ _); injection Step as _ <-;
      (split; [exact Rows|intros; first [exact Active|exact I]]).
  - injection Step as _ <-. apply recorded_outside; [exact Lower|exact Rows].
  - injection Step as _ <-. split; [exact Rows|intros; exact I].
  - injection Step as _ <-. split; [exact I|intros; exact I].
Qed.

End Publication.

(* Stop at the first access. Quantifying over suffixes in
   [collected_rows] keeps the invocation that supplied each element
   on the prefix leading to that access. *)
Definition client_clear G x := accounts (listed G) G ->
  (forall j args k K s, x <> Running (Invoke j args k) K s) ->
  strayb join (listed G) x = false.

Lemma silent_outside : forall G c K s p, client_clear G (Running c K s) ->
  accounts (listed G) G -> reads_writes c p -> listed G (root p) = true -> False.
Proof.
  intros * Clear A RW Held. destruct c; try contradiction RW.
  1-2: destruct RW as [<- W]; destruct (whole_false _ _ (Clear A ltac:(discriminate)))
      as [Bad|Bad]; [congruence|exact (Bad W)].
  cbn [reads_writes] in RW. subst. pose proof (Clear A ltac:(discriminate)). cbn [strayb] in *. congruence.
Qed.

Definition collected_rows i G d :=
  guarded any_class G (snd d) /\
  tags_with (origin i (G,d)) (listed G) (snd d) /\
  forall z, follows i (G,d) z -> publication_state i z G (snd d).

Lemma at_publication : forall i G sigma x, checking i -> owed i -> led i G (sigma,x) ->
  collected_rows i G (sigma,x) -> client_clear G x \/
  exists c K s p, x = Running c K s /\ client_target i G sigma c K s p.
Proof.
  intros * Check Ow Run [[T [A|(a & L & Grant & _)]] [Rows R]].
  2: { left. intros A. exact (False_rect _ (no_grant _ _ _ A L Grant)). }
  destruct (call_or_other x) as [(j & args & k & J & s & ->)|Non].
  { left. intros _ N. exact (False_rect _ (N _ _ _ _ _ eq_refl)). }
  destruct (strayb join (listed G) x) eqn:B; [right|left; intros _ _; exact B].
  destruct x as [c K s| |]; try discriminate B.
  assert (Hit : exists p, reads_writes c p /\ listed G (root p) = true).
  { destruct c; try discriminate B.
    1-2: destruct (object_held _ _ _ (fun a H => proj1 (A a H)) B) as [W I];
      exact (ex_intro _ p (conj (conj eq_refl W) (proj2 (listed_in _ _) I))).
    - exact (ex_intro _ p (conj eq_refl B)).
    - exact (False_rect _ (Non _ _ _ _ _ eq_refl)). }
  destruct Hit as (p & RW & H).
  pose proof (actual_access _ _ _ _ _ _ _ Check Ow Run RW) as Done.
  destruct (successful_fetch _ _ _ Done) as [v Fetch].
  pose proof (proj1 (listed_in _ _) H) as InH.
  pose proof (held_automatic _ _ _ _ _ _ _ _ Check Ow Run InH Fetch) as Auto.
  pose proof (forget_labels any_class _ _ T) as Tag.
  pose proof (recorded_access _ _ _ _ _ _ Tag Rows H Fetch) as Route.
  exists c,K,s,p. exact (conj eq_refl (conj Run (conj A (conj Tag (conj Rows
    (conj (conj InH Auto) (conj RW (conj Done Route)))))))).
Qed.

Lemma collect_step : forall i G sigma x b e d, checking i -> owed i ->
  led i G (sigma,x) -> stepping i b (sigma,x) = Some (e,d) ->
  collected_rows i G (sigma,x) -> client_clear G x -> collected_rows i (ghosted G x) d.
Proof.
  intros * Check Ow Run Step [[T Mode] [Origins Prefix]] Clear.
  assert (Edge : advances i (G,(sigma,x)) (ghosted G x,d)).
  { split; [reflexivity|now exists b,e]. }
  pose proof (advance_origin _ _ _ _ _ Edge Origins) as Future.
  assert (Prior : forall z, follows i (ghosted G x,d) z -> follows i (G,(sigma,x)) z).
  { intros * Rest. exact (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Edge) Rest). }
  pose proof Step as One. unfold stepping,pace in One. cbn [snd] in One.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:Tick; [|discriminate One].
  injection One as <- <-.
  destruct Mode as [A|(a & L & Grant & Lower & Top)].
  - destruct (call_or_other x) as [(j & args & k & J & s & ->)|Non].
    + injection Tick as _ <-. split.
      * refine (invoke_guarded any_class _ _ _ _ _ _ _ _ Ow Run T A _). intros. exact I.
      * split; [exact (called_origin _ _ _ _ _ _ _ _ _ Ow Run Future)|].
        intros z Rest. exact (recorded_call _ _ _ _ _ _ _ _ _ Ow Run (Prior z Rest)
          (forget_labels any_class _ _ T) (proj1 (Prefix z (Prior z Rest)))).
    + destruct (outside_tags _ _ _ _ _ _ _ _ Check Ow Run A Non (Clear A Non) Tick) as [Next Keep].
      split; [split; [exact (Keep _ T)|now left]|]. split; [exact (Keep _ Future)|].
      intros z Rest. apply recorded_outside; [exact Next|exact (Keep _ (proj1 (Prefix z (Prior z Rest))))].
  - split; [exact (granted_step any_class _ _ _ _ _ _ _ T L Grant Lower Top Tick)|].
    split; [exact (posted_step _ _ _ _ _ _ _ _ Run Grant Top Future Step)|].
    intros z Rest. exact (recorded_grant _ _ _ _ _ _ _ _ _ L Grant Lower Top (Prefix z (Prior z Rest)) Tick).
Qed.

Definition published_client i point :=
  exists G sigma c K s p,
    let start := (G,(sigma,Running c K s)) in
    client_target i G sigma c K s p /\ ~ repeated_access c /\
    tagged_with (published_rows i start) (listed G) (memory s) /\ follows i start point.

Lemma first_occurrence : forall i H tau x b e sigma c K s p,
  owed i -> led i H (tau,x) -> client_clear H x ->
  stepping i b (tau,x) = Some (e,(sigma,Running c K s)) ->
  client_target i (ghosted H x) sigma c K s p -> ~ repeated_access c.
Proof.
  intros * Ow Run Clear Step (_ & A & _ & _ & [Held _] & RW & _) Repeat.
  destruct c; cbn [repeated_access] in Repeat; try contradiction.
  destruct structural; [contradiction|]. cbn [reads_writes] in RW. subst p.
  unfold stepping,pace in Step. cbn [snd] in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:Tick; [|discriminate Step].
  injection Step as _ _ ->.
  destruct (write_predecessor _ _ _ _ _ (frames_along _ _ _ Ow Run) Tick
    _ _ _ _ eq_refl Repeat (fun H => diff_false_true (proj1 H))) as
    (old & h & Before & _).
  cbn [snd] in Before. destruct Before as [->| ->];
    exact (silent_outside _ _ _ _ _ Clear A (conj eq_refl Repeat) (proj2 (listed_in _ _) Held)).
Qed.

Theorem first_publication : forall i G d, checking i -> owed i -> led i G d ->
  published_client i (G,d) \/ collected_rows i G d /\ client_clear G (snd d).
Proof.
  intros * Check Ow Run. induction Run as [sigma|G [tau x] b e [sigma y] Run IH Step].
  - right. split.
    + split.
      * split; [intros addr cl Member Bad; discriminate Bad|left; intros addr Bad; discriminate Bad].
      * split; [intros addr cl Member Bad; discriminate Bad|].
        intros z _. apply recorded_outside; [intros addr Bad; discriminate Bad|].
        intros addr cl Member Bad. discriminate Bad.
    + intros _ Non. exact (False_rect _ (Non _ _ _ _ _ eq_refl)).
  - assert (Edge : advances i (G,(tau,x)) (ghosted G x,(sigma,y))).
    { split; [reflexivity|now exists b,e]. }
    destruct IH as [(H & mu & cmd & J & s & p & Hit & N & Rows & Past)|[Ready Clear]].
    + left. exists H,mu,cmd,J,s,p. exact (conj Hit (conj N
        (conj Rows (rt_trans _ _ _ _ _ Past (rt_step _ _ _ _ Edge))))).
    + pose proof (collect_step _ _ _ _ _ _ _ Check Ow Run Step Ready Clear) as Next.
      destruct (at_publication _ _ _ _ Check Ow (LedNext _ _ _ _ _ _ Run Step) Next)
        as [Clean|(c & K & s & p & -> & Hit)]; [right; now split|].
      left. exists (ghosted G x),sigma,c,K,s,p.
      split; [exact Hit|]. split; [exact (first_occurrence _ _ _ _ _ _ _ _ _ _ _ Ow Run Clear Step Hit)|].
      split; [exact (proj1 (proj2 (proj2 Next) _ (rt_refl _ _ _)))|apply rt_refl].
Qed.

Theorem prior_or_recorded : forall i G sigma c K s p, checking i -> owed i ->
  client_target i G sigma c K s p ->
  let point := (G,(sigma,Running c K s)) in
  (exists previous, published_client i previous /\ advances i previous point) \/
  (~ repeated_access c /\ tagged_with (published_rows i point) (listed G) (memory s)).
Proof.
  intros * Check Ow Hit. pose proof (proj1 Hit) as Run.
  remember (sigma,Running c K s) as d eqn:Here.
  destruct Run as [tau|H [tau x] b e d Start Step].
  - destruct Hit as (_ & _ & _ & _ & [[] _] & _).
  - subst d. destruct (first_publication _ _ _ Check Ow Start) as [Prior|[Ready Before]].
    + left. exists (H,(tau,x)). split; [exact Prior|]. split; [reflexivity|now exists b,e].
    + pose proof (collect_step _ _ _ _ _ _ _ Check Ow Start Step Ready Before) as Next.
      right. split; [exact (first_occurrence _ _ _ _ _ _ _ _ _ _ _ Ow Start Before Step Hit)|].
      exact (proj1 (proj2 (proj2 Next) _ (rt_refl _ _ _))).
Qed.

Lemma converted_class_shape : forall layout n t cl v w,
  (t = RClass cl \/ (t = RPair RAny RAny /\ cl = s_pair)) ->
  coerce layout n t v = Some w -> exists fs, w = VObj cl fs.
Proof.
  intros layout [|n] t cl v w Kind Ok; [discriminate Ok|].
  pose proof (NativeCxxUnitRules.coerce_not_braced _ _ _ _ _ Ok) as Unbraced.
  pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Ok 0) as Reuse.
  destruct Kind as [->|[-> ->]]; destruct w; try discriminate Reuse;
    try solve [exfalso; eapply Unbraced; reflexivity].
  all: cbn [coerce has_type] in Reuse;
    match type of Reuse with context [Pos.eqb ?a ?b] =>
      destruct (Pos.eqb_spec a b) as [->|]; [eexists; reflexivity|discriminate Reuse]
    end.
Qed.

Lemma assignment_kind : forall cl, let t := if Pos.eqb cl s_pair then RPair RAny RAny else RClass cl in
  t = RClass cl \/ (t = RPair RAny RAny /\ cl = s_pair).
Proof. intro cl. destruct (Pos.eqb_spec cl s_pair); [now right|now left]. Qed.

Local Opaque conversion_depth.

Lemma adapted_object : forall layout cl fs v w,
  adapt layout (VObj cl fs) v = Some w -> exists fields, w = VObj cl fields.
Proof.
  intros * Adapt. exact (converted_class_shape layout conversion_depth _ cl v w (assignment_kind cl) Adapt).
Qed.

Lemma replaced_object : forall cl fs b w, changed (VObj cl fs) b w ->
  (b = true /\ exists fields, w = VObj cl fields) \/
  (b = false /\ w = moved_from (VObj cl fs)).
Proof.
  intros * Op. inversion Op; subst; try discriminate.
  - left. destruct (adapted_object _ _ _ _ _ H)
      as [fields ->]. split; [reflexivity|now exists fields].
  - right. now split.
Qed.

(* Even if several later member calls have reposted an element,
   its supplying call performed a successful whole read with the
   receiver's grant. The prefix after that read is retained. *)
Definition granted_load i point a cl n x :=
  exists G sigma p j r k K s xs v h H,
    let start := (G,(sigma,Running (Invoke j [RLoc p;r] k) K s)) in
    let read := (H,(sigma,Running (Load p h) (Caller k :: K) s)) in
    led i G (snd start) /\ advances i start read /\ led i H (snd read) /\
    O.grant H = Some a /\ object_place G p /\ root p = a /\
    (j = 96%positive \/ j = 97%positive) /\ safe_operand r /\
    fetch (memory s) p = Some (VVec (RClass cl) xs) /\ List.length xs = n /\
    read_operand (memory s) r v /\ coerce kernel_layout conversion_depth (RClass cl) v = Some x /\
    exists after, advances i read after /\ follows i after point.

Lemma marked_push : forall j mk, mark_at marks j = Some mk ->
  mark_role mk = Method "push_back" -> j = 96%positive \/ j = 97%positive.
Proof.
  assert (All : forallb (fun entry => match mark_role (snd entry) with
    | Method n => negb (String.eqb n "push_back") || Pos.eqb (fst entry) 96 || Pos.eqb (fst entry) 97
    | _ => true end) mark_table = true) by (vm_compute; reflexivity).
  intros * Mk Role. apply forallb_forall with (x:=(j,mk)) in All; [|exact (marked_in _ _ Mk)].
  cbn [fst snd] in All. rewrite Role in All.
  change ((Pos.eqb j 96 || Pos.eqb j 97) = true) in All.
  now rewrite orb_true_iff, !Pos.eqb_eq in All.
Qed.

Lemma offered_read : forall i J mu b dest w ret F t a cl n x,
  let point := (J,(mu,Running (Write b dest w ret) F t)) in
  checking i -> owed i -> offered i point a cl n x -> granted_load i point a cl n x.
Proof.
  intros i J mu b dest w ret F t a cl n x point Check Ow (G & sigma & p & j & r & k & K & s & xs & v &
    Run & Walk & Object & Root & Push & Safe & Fetch & Length & Arg & Convert).
  unfold pushing in Push. destruct (mark_at marks j) as [mk|] eqn:Mk; [|discriminate Push].
  destruct (mark_role mk) eqn:Role; try discriminate Push.
  apply String.eqb_eq in Push. subst m.
  pose proof (marked_push _ _ Mk Role) as Which.
  pose proof (marked_role _ _ Mk) as [B M]. rewrite Role in B,M.
  set (H := ghosted G (Running (Invoke j [RLoc p;r] k) K s)).
  assert (Granted : O.grant H = Some a).
  { unfold H, ghosted, O.after. rewrite B,M.
    cbn [O.grant O.grant_of O.grants O.receiver O.cell_of].
    now rewrite (proj2 (O.wholeb_whole p) (proj1 Object)), Root. }
  assert (Here : led i H (sigma,Running (enter j [RLoc p;r]) (Caller k :: K) s)).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (Action Control)
      (sigma,Running (enter j [RLoc p;r]) (Caller k :: K) s) Run eq_refl). }
  assert (First : exists h, enter j [RLoc p;r] = Load p h).
  { pose proof (checking_fault _ _ _ _ _ _ Control Check Ow Here) as Ok.
    rewrite (entered_member j mk _ Mk) in Ok |- *. unfold Text.member_program in Ok |- *.
    rewrite Role in Ok |- *. destruct (chosen _ _ _ _); [|contradiction (Ok eq_refl)].
    destruct (Pos.eqb _ _); [eexists; reflexivity|contradiction (Ok eq_refl)]. }
  destruct First as [h Entry]. rewrite Entry in Here.
  exists G,sigma,p,j,r,k,K,s,xs,v,h,H. split; [exact Run|]. split.
  - rewrite <- Entry. split; [reflexivity|exists (reply_at (environment i) 0),(Action Control); reflexivity].
  - refine (conj Here (conj Granted (conj Object (conj Root (conj Which
      (conj Safe (conj Fetch (conj Length (conj Arg (conj Convert _)))))))))).
    apply clos_rt_rt1n in Walk. inversion Walk as [|[D d] z Edge Rest].
    destruct Edge as [Eq (resp & e & Step)]. cbn [fst snd] in Eq,Step. subst D.
    injection Step as _ <-. rewrite Entry in Rest.
    inversion Rest as [|y' z' Read Tail].
    exists y'. split; [exact Read|now apply clos_rt1n_rt].
Qed.

(* A projected destination is the object itself, or a descendant of
   one of its fields. A direct conversion cannot install an unrelated
   class, an owner or a scalar. A library container store is retained
   separately since the store-site traversal permits it unconditionally. *)
Definition written_element i point M p b w :=
  exists g cl xs j tail fs old,
    lookup (root p) M = Some (Cell (S g) (VVec (RClass cl) xs)) /\
    posted i point (root p) (Cell (S g) (VVec (RClass cl) xs)) /\
    (version p = None \/ version p = Some (S g)) /\
    NativeCxxValue.path p = PIdx j :: tail /\ nth_error xs j = Some (VObj cl fs) /\
    granted_load i point (root p) cl j (VObj cl fs) /\
    fetch M p = Some old /\ path_get tail (VObj cl fs) = Some old /\
    ((b = true /\ container_value w) \/ changed old b w) /\
    ((tail = [] /\ old = VObj cl fs /\
      ((b = true /\ (container_value w \/ exists fields, w = VObj cl fields)) \/
       (b = false /\ w = moved_from old))) \/
     exists f rest, tail = PField f :: rest).

Definition write_cases i point M p b w :=
  (O.whole p /\ b = true /\ container_value w) \/ written_element i point M p b w.

Lemma recorded_write : forall i G sigma K s b p w k, checking i -> owed i ->
  let point := (G,(sigma,Running (Write b p w k) K s)) in
  client_target i G sigma (Write b p w k) K s p ->
  ~ repeated_access (Write b p w k) ->
  tagged_with (published_rows i point) (listed G) (memory s) ->
  write_cases i point (memory s) p b w.
Proof.
  intros * Check Ow point Hit N R.
  pose proof (held_write _ _ _ _ _ _ _ _ _ Check Ow Hit) as Source.
  pose proof Hit as (_ & _ & _ & _ & [Held _] & _ & Done & Route).
  destruct Route as [Whole|(g & cl & xs & j & tail & x & Read & Posted & Route & At & Gen)].
  - left. split; [exact Whole|]. destruct b; [|exact (False_rect _ (N Whole))].
    destruct (whole_client_store _ _ _ _ _ _ _ _ _ Ow Hit Whole) as [Ok|[Bad _]];
      [exact Ok|discriminate Bad].
  - right. pose proof (R _ _ (O.lookup_in _ _ _ Read) (proj2 (listed_in _ _) Held)
      cl xs eq_refl j x At) as Issued.
    pose proof Issued as (H & tau & q & tag & arg & ret & J & t & ys & v &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & Co).
    destruct (converted_class_shape _ _ _ cl _ _ (or_introl eq_refl) Co) as [fs ->].
    pose proof (offered_read i G sigma b p w k K s _ _ _ _ Check Ow Issued) as Earlier.
    destruct (successful_fetch _ _ _ Done) as [old Found].
    assert (Get : path_get tail (VObj cl fs) = Some old).
    { unfold fetch in Found. rewrite Read in Found. destruct (current _ _); [|discriminate Found].
      rewrite Route in Found. cbn [contents path_get step_get] in Found. now rewrite At in Found. }
    assert (From : (b = true /\ container_value w) \/ changed old b w).
    { destruct Source as [Ok|(y & Look & Op)]; [now left|right].
      rewrite Found in Look. injection Look as <-. exact Op. }
    exists g,cl,xs,j,tail,fs,old.
    refine (conj Read (conj Posted (conj Gen (conj Route (conj At (conj Earlier
      (conj Found (conj Get (conj From _))))))))).
    destruct tail as [|st rest].
    + left. injection Get as <-. split; [reflexivity|]. split; [reflexivity|].
      destruct From as [[-> Site]|Op]; [left; split; [reflexivity|now left]|].
      destruct (replaced_object _ _ _ _ Op) as [[-> Obj]|Moved]; [|now right].
      left. split; [reflexivity|now right].
    + right. destruct st; try discriminate Get. eexists _,rest. reflexivity.
Qed.

Theorem first_write : forall i G sigma K s b p w k, checking i -> owed i ->
  client_target i G sigma (Write b p w k) K s p ->
  let point := (G,(sigma,Running (Write b p w k) K s)) in
  (exists previous, published_client i previous /\ advances i previous point) \/
  write_cases i point (memory s) p b w.
Proof.
  intros * Check Ow Hit.
  destruct (prior_or_recorded _ _ _ _ _ _ _ Check Ow Hit) as [Earlier|[N Rows]];
    [now left|right].
  exact (recorded_write _ _ _ _ _ _ _ _ _ Check Ow Hit N Rows).
Qed.

(* The remaining checks for the original client property can use
   the actual borrowed object and the argument from which it was made.
   No separation hypothesis or extra entry condition is required. *)
Theorem published_targets : client_access <-> forall i G sigma c K s p,
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  client_target i G sigma c K s p ->
  match c with
  | Write b q w _ => write_cases i (G,(sigma,Running c K s)) (memory s) q b w
  | _ => True
  end -> False.
Proof.
  split.
  - intros Access * Check Ow Fit Hit _. exact (proj1 client_targets Access _ _ _ _ _ _ _ Check Ow Fit Hit).
  - intros Exclude. apply (proj2 client_targets). intros * Check Ow Fit Hit.
    destruct (first_publication _ _ _ Check Ow (proj1 Hit))
      as [(H & tau & cmd & J & t & q & Target & N & Rows & _)|[_ Clear]].
    + apply (Exclude _ _ _ _ _ _ _ Check Ow Fit Target). destruct cmd; try exact I.
      pose proof Target as (_ & _ & _ & _ & _ & Eq & _). cbn [reads_writes] in Eq. subst q.
      exact (recorded_write _ _ _ _ _ _ _ _ _ Check Ow Target N Rows).
    + destruct Hit as (_ & A & _ & _ & [Held _] & RW & _).
      exact (silent_outside _ _ _ _ _ Clear A RW (proj2 (listed_in _ _) Held)).
Qed.
