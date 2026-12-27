(* The comparison and both projections use the same heap. Keep the heap
   rather than the whole state, since choice of order advances the clock. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxInteger NativeCxxSyntax NativeCxxLogic
  NativeCxxOperands NativeCxxParser NativeCxxTyping NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDirect
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms
  NativeUnrBufferAccessArithmetic NativeUnrBufferAccessPlans.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrCalls NativeUnrRunWithin
  NativeUnrBufferFuel NativeUnrBufferAccessSpecial
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessPayloadSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition current_part M p st :=
  option_map (fun cl => extend (generation cl) p st) (lookup (root p) M).
Definition pointee_at M p :=
  match fetch M p with
  | Some (VPtr q) => q
  | Some (VOpt _ (Some _)) | Some (VExp _ _ true _) => current_part M p PSome
  | Some (VUniq (Some _)) => current_part M p POwn
  | Some (VIter b j) =>
      match fetch M b with
      | Some (VVec _ _) => current_part M b (PIdx j)
      | Some (VMap _ _ _ _) => current_part M b (PRow j)
      | _ => None end
  | _ => None end.

Section Reads.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation reads := (read_place i a).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation here s K c := (excludes i a n (Running c K s)).

Definition on_heap M K c := forall s, memory s = M -> here s K c.

Lemma heap_step : forall M K c,
  (forall p, reads_writes c p -> root p <> a) ->
  (forall s, provides (permitted_node i a) (Running c K s)) ->
  (forall s E pick ev y, memory s = M -> permits i (permitted_node i a) (Running c K s) ->
    perform E enter open pick c K s = (ev,y) -> excludes i a n y) ->
  on_heap M K c.
Proof.
  intros * Ordinary Given Next s Mem G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try Ordinary (Given s))
    as (m & E & pick & ev & y & Le & Step & Pending).
  destruct Try as (_ & _ & _ & _ & _ & Heap & _).
  exact (Next s E pick ev y Mem Heap Step _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.

Lemma heap_load : forall M K p k, reads p ->
  (forall v, fetch M p = Some v -> results v -> on_heap M K (k v)) ->
  on_heap M K (Load p k).
Proof.
  intros * Read Next s <- G sigma Try.
  pose proof Try as (Check & Ow & _ & _ & Run & Heap & _).
  destruct (NativeUnrBufferDirect.read_next _ _ _ _ _ _ _ Check Ow Run) as (v & Fetch & _).
  exact (NativeUnrBufferAccessSpecial.known_load i a n K p k s v Read Fetch
    (Next v Fetch (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap (proj1 Read) Fetch)
      s eq_refl) _ _ Try).
Qed.

Lemma heap_peek : forall M K p k, reads p ->
  (forall v, fetch M p = Some v -> on_heap M K (k v)) -> on_heap M K (Peek p k).
Proof.
  intros * [_ Other] Next. apply heap_step; [intros q [-> Whole]; exact (Other Whole)|intro; exact I|].
  intros * <- _ Step. cbn [perform] in Step. destruct (fetch _ _) as [v|] eqn:Read;
    injection Step as _ <-; [exact (Next v eq_refl s eq_refl)|apply no_stop].
Qed.

Local Ltac ordinary := apply heap_step;
  [intros unused []|intro; exact I|intros s E pick ev y Mem Heap Step; cbn [perform] in Step].

Lemma heap_part : forall M K p st k, reads p ->
  (forall q, current_part M p st = Some q -> reads q -> on_heap M K (k q)) ->
  on_heap M K (Part p st k).
Proof.
  intros * Read Next. ordinary. rewrite Mem in Step.
  destruct (lookup _ M) as [cl|] eqn:At; [destruct (current _ _)|];
    injection Step as _ <-; try apply no_stop.
  eapply Next; [unfold current_part; now rewrite At|apply part_read; exact (proj1 Read)|exact Mem].
Qed.

Lemma heap_fault : forall M K op, on_heap M K (Stuck op).
Proof. intros M K op s _. apply protect_fault. Qed.

Theorem heap_pointee : forall M K p k, reads p ->
  (forall q, pointee_at M p = Some q -> reads q -> on_heap M K (k q)) ->
  on_heap M K (L.pointee (RLoc p) k).
Proof.
  intros * Read Next. apply heap_load; [exact Read|]. intros v Fetch Value.
  pose proof (Value _ (O.nodes_self _)) as Node.
  unfold pointee_at in Next. rewrite Fetch in Next. destruct v; try apply heap_fault.
  - destruct o; [now apply heap_part|apply heap_fault].
  - destruct good; [now apply heap_part|apply heap_fault].
  - destruct o; [now apply heap_part|apply heap_fault].
  - destruct p0; [exact (Next _ eq_refl Node)|apply heap_fault].
  - apply heap_load; [exact Node|]. intros w Get _. rewrite Get in Next.
    destruct w; try apply heap_fault.
    + destruct (Nat.ltb _ _); [now apply heap_part|apply heap_fault].
    + now apply heap_part.
Qed.

Lemma heap_call : forall M K j args k, on_heap M (Caller k :: K) (enter j args) ->
  on_heap M K (Invoke j args k).
Proof. intros * Next. ordinary. injection Step as _ <-. exact (Next _ Mem). Qed.

Lemma heap_return : forall M K r k, on_heap M K (k r) ->
  on_heap M (Caller k :: K) (Return r).
Proof. intros * Next. ordinary. injection Step as _ <-. exact (Next _ Mem). Qed.

Lemma heap_acquire : forall M K ds k, catch K -> on_heap M K k -> on_heap M K (Acquire ds k).
Proof.
  intros * Catch Next. ordinary. destruct (serve _ _ _ _); injection Step as _ <-;
    [apply Catch|exact (Next (tick s) Mem)].
Qed.

Lemma heap_copy : forall M K v k, catch K ->
  on_heap M K (k v) -> on_heap M K (L.copy v k).
Proof.
  intros * Catch Next. unfold L.copy. destruct (copying v).
  - destruct (owns_storage v); [apply heap_acquire; [exact Catch|]|]; exact Next.
  - apply heap_acquire; [exact Catch|]. intros s _. exact (protect_raise _ _ _ _ _ Catch s).
  - apply heap_fault.
Qed.

Lemma heap_flag : forall M K p k, reads p ->
  (forall v, on_heap M K (k (RVal v))) -> on_heap M K (Invoke 28 [RLoc p] k).
Proof.
  intros * Read Next. apply heap_call. rewrite flag_program.
  assert (Field : reads (NativeUnrBufferFuel.entered_flag p)).
  { exact (part_read _ _ p 0 (PField 106%positive) (proj1 Read)). }
  assert (Body : forall r, on_heap M (Noexcept :: Caller k :: K) (Leave (Return (RVal r)))).
  { intro r. ordinary. injection Step as _ <-. exact (heap_return _ _ _ _ (Next r) _ Mem). }
  assert (Ready : on_heap M (Noexcept :: Caller k :: K)
    (L.into kernel_layout (RInt KBool) (RLoc (NativeUnrBufferFuel.entered_flag p))
      (fun v => Leave (Return (RVal v))))).
  { apply heap_load; [exact Field|]. intros v _ _.
    apply heap_copy; [apply catch_noexcept|]. cbn [L.initialize].
    destruct (coerce _ _ _ _); [apply Body|apply heap_fault]. }
  ordinary. injection Step as _ <-. exact (Ready _ Mem).
Qed.

Lemma heap_truthy : forall M K v k,
  (forall b, on_heap M K (k b)) -> on_heap M K (L.truthy v k).
Proof.
  intros * Next. destruct v; first [apply heap_fault|apply Next|destruct k0; first [apply heap_fault|apply Next]].
Qed.

(* A truth conversion can call Scope::operator bool only on class 9.
   That same object cannot dispatch to Box::operator* (class 7) in
   the next read. No shape assumption on an owner field is needed. *)
Lemma heap_truth : forall M K p k, reads p ->
  (forall b, (forall c fs, fetch M p = Some (VObj c fs) -> c = 9%positive) ->
    on_heap M K (k b)) ->
  on_heap M K (Text.truth (casts kernel_tables) (RLoc p) k).
Proof.
  intros * Read Next. apply heap_load; [exact Read|]. intros v Fetch _.
  rewrite Fetch in Next. destruct v; try solve [apply heap_truthy; intro; apply Next; intros; discriminate].
  change (casts kernel_tables) with [(9%positive,28%positive)].
  cbn [for_class]. destruct (Pos.eqb_spec c 9) as [->|]; [|apply heap_fault].
  apply heap_flag; [exact Read|]. intro w. apply heap_truthy. intro b.
  apply Next. intros d fs Eq. now injection Eq.
Qed.

Lemma owner_part : forall M K p k, reads p ->
  (forall c fs, fetch M p = Some (VObj c fs) -> c = 9%positive) ->
  (forall q, pointee_at M p = Some q -> reads q -> on_heap M K (k (RLoc q))) ->
  on_heap M K (Text.dereference (stars kernel_tables) (RLoc p) k).
Proof.
  intros * Read Kind Next. apply heap_load; [exact Read|]. intros v Fetch _.
  pose proof (heap_pointee M K p (fun q => k (RLoc q)) Read Next) as Plain.
  destruct v; try exact Plain. rewrite (Kind _ _ Fetch). apply heap_fault.
Qed.

Lemma heap_get : forall M K p k, catch K -> reads p ->
  (forall q, pointee_at M (NativeCxxValue.member p F_own) = Some q -> reads q ->
    on_heap M K (k (RLoc q))) ->
  on_heap M K (Invoke 18 [RLoc p] k).
Proof.
  intros * Catch Read Next. apply heap_call. NativeUnrBufferAccessDispatch.box_code 18%positive (RLoc p).
  lazy -[on_heap Text.truth Text.dereference L.throw NativeCxxValue.member kernel_tables].
  pose proof (part_read i a p 0 (PField F_own) (proj1 Read)) as Own.
  apply heap_truth; [exact Own|]. intros [] Kind.
  - apply owner_part; [exact Own|exact Kind|]. intros q Source Q.
    apply heap_return. exact (Next q Source Q).
  - intros s _. apply protect_raise, catch_caller. exact Catch.
Qed.

Definition selected_at M p :=
  match fetch M p with
  | Some (VObj _ _) => pointee_at M (NativeCxxValue.member p F_own)
  | _ => pointee_at M p end.

Lemma heap_operator : forall M K p k (j : positive),
  j = 15%positive \/ j = 16%positive -> catch K -> reads p ->
  (forall q, pointee_at M (NativeCxxValue.member p F_own) = Some q -> reads q ->
    on_heap M K (k (if Pos.eqb j 15 then RLoc q else RVal (VPtr (Some q))))) ->
  on_heap M K (Invoke j [RLoc p] k).
Proof.
  intros * [->| ->] Catch Read Next; apply heap_call;
    [NativeUnrBufferAccessDispatch.box_code 15%positive (RLoc p)
    |NativeUnrBufferAccessDispatch.box_code 16%positive (RLoc p)].
  all: lazy -[on_heap Text.call_member]; unfold Text.call_member;
    apply heap_peek; [exact Read|]; intros v _.
  all: destruct v; try apply heap_fault.
  all: cbn [L.sequel]; destruct (Pos.eqb 7 c); [|apply heap_fault].
  all: apply heap_get; [now apply catch_caller|exact Read|].
  all: intros q Source Q; apply heap_return; exact (Next q Source Q).
Qed.

Theorem heap_star : forall M K p k, catch K -> reads p ->
  (forall q, selected_at M p = Some q -> reads q -> on_heap M K (k (RLoc q))) ->
  on_heap M K (Text.dereference (stars kernel_tables) (RLoc p) k).
Proof.
  intros * Catch Read Next. apply heap_load; [exact Read|]. intros v Fetch _.
  unfold selected_at in Next. rewrite Fetch in Next.
  destruct v; try solve [apply heap_pointee; [exact Read|exact Next]].
  change (stars kernel_tables) with [(7%positive,15%positive)].
  cbn [for_class]. destruct (Pos.eqb _ _); [|apply heap_fault].
  exact (heap_operator _ _ _ _ 15 (or_introl eq_refl) Catch Read Next).
Qed.

Theorem heap_arrow : forall M K p k, catch K -> reads p ->
  (forall q, selected_at M p = Some q -> reads q -> on_heap M K (k (RLoc q))) ->
  on_heap M K (Text.arrow (arrows kernel_tables) (RLoc p) k).
Proof.
  intros * Catch Read Next. apply heap_load; [exact Read|]. intros v Fetch _.
  unfold selected_at in Next. rewrite Fetch in Next.
  destruct v; try solve [apply heap_pointee; [exact Read|exact Next]].
  change (arrows kernel_tables) with [(7%positive,16%positive)].
  cbn [for_class]. destruct (Pos.eqb _ _); [|apply heap_fault].
  apply heap_operator; [now right|exact Catch|exact Read|]. intros q Source Q.
  exact (Next q Source Q).
Qed.

Definition parent_name (deep rhs : bool) :=
  if rhs then if deep then "implication" else "quantified" else "introduction".
Definition watched_term deep rhs :=
  let v := EId (parent_name deep rhs) [] in
  if deep then EUn UDeref (EArrow v "premise") else EArrow v "binder".
Definition selected_term M b (deep : bool) :=
  match selected_at M b with
  | Some q => if deep then selected_at M (NativeCxxValue.member q F_premise)
              else Some (NativeCxxValue.member q F_binder)
  | None => None end.

Lemma heap_field : forall M K env b x f g k,
  catch K -> reads b -> source_binding env x b -> NativeUnrBufferAccessPayloadSites.arrow_site x f g ->
  (forall p, selected_at M b = Some p -> reads (NativeCxxValue.member p g) ->
    on_heap M K (k (RLoc (NativeCxxValue.member p g)))) ->
  on_heap M K (evaluated check_scope env (EArrow (EId x []) f) k).
Proof.
  intros * Catch Read (t & Bound) (Plain & Iter & Token & Ref) Next.
  assert (Eval : evaluated check_scope env (EArrow (EId x []) f) =
     L.sequel (Text.arrow (arrows kernel_tables) (RLoc b)) (Text.field_access false g)).
  { unfold evaluated. cbn [Text.eval]. rewrite Plain,Iter,Token,Ref.
    unfold Text.variable_named. destruct Bound as [Eq|Eq]; now rewrite Eq. }
  rewrite Eval. apply heap_arrow; [exact Catch|exact Read|]. intros p At Right.
  exact (Next p At (part_read i a p 0 (PField g) (proj1 Right))).
Qed.

Theorem operand_at : forall M K env b deep rhs k,
  catch K -> reads b -> source_binding env (parent_name deep rhs) b ->
  (forall q, selected_term M b deep = Some q -> reads q -> on_heap M K (k (RLoc q))) ->
  on_heap M K (evaluated check_scope env (watched_term deep rhs) k).
Proof.
  intros * Catch Read Bound Next. unfold selected_term in Next.
  destruct deep.
  - change (on_heap M K (evaluated check_scope env
      (EArrow (EId (parent_name true rhs) []) "premise")
      (fun r => Text.dereference (stars kernel_tables) r k))).
    eapply (heap_field _ _ _ _ _ _ F_premise _ Catch Read Bound).
    + destruct rhs; repeat split; reflexivity.
    + intros p At Right. apply heap_star; [exact Catch|exact Right|].
      now rewrite At in Next.
  - eapply (heap_field _ _ _ _ _ _ F_binder _ Catch Read Bound).
    + destruct rhs; repeat split; reflexivity.
    + intros p At Right. rewrite At in Next. exact (Next _ eq_refl Right).
Qed.

End Reads.
