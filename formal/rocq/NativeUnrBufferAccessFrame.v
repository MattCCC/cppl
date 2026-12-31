(* Arithmetic calls preserve a projection of an older automatic cell.
   Locals may be mutated, released, or unwound on their actual stack. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeCxxOperands NativeCxxOrder
  NativeCxxHeapLogic NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferActive NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessBuiltins NativeUnrBufferAccessIndirect
  NativeUnrBufferAccessSteps.
From CppL Require NativeUnrBufferEmplace NativeUnrBufferOperands.
From CppL Require NativeCxxUnits NativeCxxUnitRules NativeCxxLogic NativeUnrLibrary NativeUnrSource NativeUnrRun
  NativeUnrArgumentPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Args := NativeUnrArgumentPositions.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition bound_slot b q j s :=
  b < next s /\ fetch (memory s) (NativeUnrBufferEmplace.first_field b) = Some (VIter q j).

Section Frame.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n b : nat.
Variable q : place.
Variable j : nat.
Local Abbreviation slot := (bound_slot b q j).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).
Definition younger p := writes p /\ b < root p.
Definition safe_in K c := forall s, slot s -> excludes i a n (Running c K s).
Definition keeps_slot {A} (p : L.prog A) (Q : A -> Prop) :=
  forall K k, catch K -> (forall v, Q v -> safe_in K (k v)) -> safe_in K (p k).

Lemma frame_step : forall K c,
  (forall p, reads_writes c p -> root p <> a) ->
  (forall s, provides (permitted_node i a) (Running c K s)) ->
  (forall s E pick ev y, slot s -> permits i (permitted_node i a) (Running c K s) ->
    perform E enter open pick c K s = (ev,y) -> excludes i a n y) ->
  safe_in K c.
Proof.
  intros * Ordinary Given Next s Slot G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try Ordinary (Given s))
    as (m & E & pick & ev & y & Le & Step & Pending).
  destruct Try as (_ & _ & _ & _ & _ & Heap & _).
  exact (Next s E pick ev y Slot Heap Step _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.

Lemma frame_done : forall A (v : A) P, P v -> keeps_slot (L.done v) P.
Proof. intros * Fact K k C Ret. exact (Ret v Fact). Qed.
Lemma frame_fault : forall A op (P : A -> Prop), keeps_slot (L.fault op) P.
Proof. intros * K k C Ret s _. apply protect_fault. Qed.
Lemma frame_given : forall A op (v : option A) P, (forall x, v = Some x -> P x) ->
  keeps_slot (L.given op v) P.
Proof.
  intros A op [v|] P Fact; [apply frame_done; exact (Fact v eq_refl)|apply frame_fault].
Qed.
Lemma frame_bind : forall A B (p : L.prog A) (f : A -> L.prog B) P Q,
  keeps_slot p P -> (forall x, P x -> keeps_slot (f x) Q) -> keeps_slot (L.sequel p f) Q.
Proof.
  intros * Get Next K k C Ret. unfold L.sequel. apply Get; [exact C|].
  intros x X. exact (Next x X K k C Ret).
Qed.
Lemma frame_post : forall A (p : L.prog A) P Q,
  keeps_slot p P -> (forall x, P x -> Q x) -> keeps_slot p Q.
Proof. intros * Get Next K k C Ret. apply Get; [exact C|intros x X; now apply Ret,Next]. Qed.

Lemma frame_load : forall p, reads p -> keeps_slot (L.load p) results.
Proof.
  intros p [Seen Plain] K k C Next. apply frame_step.
  - intros q' [-> Whole]. exact (Plain Whole).
  - intros. exact I.
  - intros * Slot Heap Step. cbn [L.load L.peek L.store L.acquire L.with_cell Text.call perform] in Step.
    destruct (fetch (memory s) p) as [v|] eqn:Read; [|injection Step as _ <-; apply no_stop].
    pose proof (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap Seen Read) as Value.
    destruct v; injection Step as _ <-; first [apply no_stop|exact (Next _ Value s Slot)].
Qed.
Lemma frame_peek : forall p, reads p -> keeps_slot (L.peek p) results.
Proof.
  intros p [Seen Plain] K k C Next. apply frame_step.
  - intros q' [-> Whole]. exact (Plain Whole).
  - intros. exact I.
  - intros * Slot Heap Step. cbn [L.load L.peek L.store L.acquire L.with_cell Text.call perform] in Step.
    destruct (fetch (memory s) p) as [v|] eqn:Read; injection Step as _ <-; [|apply no_stop].
    exact (Next v (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap Seen Read) s Slot).
Qed.
Lemma frame_read : forall r, gives r -> keeps_slot (L.read r) results.
Proof.
  intros [v|p|p] Good; first [apply frame_done; exact Good|apply frame_load; exact Good|
    apply frame_load,writable_read; exact Good].
Qed.
Lemma frame_store : forall p w, younger p -> results w -> keeps_slot (L.store false p w) (fun _ => True).
Proof.
  intros p w [[Seen Away] Later] Value K k C Next. apply frame_step.
  - intros r ->. exact Away.
  - intros s M Put. exact Value.
  - intros * [Earlier Get] Heap Step.
    cbn [L.load L.peek L.store L.acquire L.with_cell Text.call perform] in Step.
    destruct (assign false (memory s) p w) as [M|] eqn:Put; injection Step as _ <-; [|apply no_stop].
    apply Next; [exact I|]. split; [exact Earlier|].
    unfold assign in Put. destruct (lookup _ _) as [old|]; [|discriminate].
    destruct (current _ _); [|discriminate]. destruct (path_set _ _ _); [|discriminate].
    injection Put as <-. unfold fetch. cbn [memory].
    rewrite lookup_update_other; [exact Get|exact (Nat.lt_neq _ _ Later)].
Qed.

Lemma slot_tick : forall s, slot s -> slot (tick s).
Proof. intros s [Before Get]. split; [now apply Nat.lt_lt_succ_r|exact Get]. Qed.
Local Abbreviation here K c s := (excludes i a n (Running c K s)).
Lemma tick_choose : forall K k s, (forall v, here K (k v) (tick s)) -> here K (Choose k) s.
Proof.
  intros * Next G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-. exact (Next _ _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.
Lemma same_arrange : forall K k s, (forall v, here K (k v) s) -> here K (Arrange k) s.
Proof.
  intros * Next G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-. exact (Next _ _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.
Lemma frame_choose : forall K k, (forall m, safe_in K (k m)) -> safe_in K (Choose k).
Proof. intros * Next s Slot. apply tick_choose. intro m. exact (Next m _ (slot_tick _ Slot)). Qed.
Lemma frame_arrange : forall K k, (forall m, safe_in K (k m)) -> safe_in K (Arrange k).
Proof. intros * Next s Slot. apply same_arrange. intro m. exact (Next m _ Slot). Qed.
Local Ltac ordinary := apply frame_step;
  [intros p0 []|intro; exact I|intros * Slot Heap Step;
   cbn [L.load L.peek L.store L.acquire L.with_cell Text.call perform] in Step].

Lemma frame_acquire : forall ds, keeps_slot (L.acquire ds) (fun _ => True).
Proof.
  intros ds K k C Next. ordinary. destruct (serve _ _ _ _); injection Step as _ <-;
    [apply C|exact (Next tt I _ (slot_tick _ Slot))].
Qed.
Lemma frame_raise : forall A ex (P : A -> Prop), keeps_slot (L.throw ex) P.
Proof. intros * K k C Next s _. now apply protect_raise. Qed.

Lemma frame_leave : forall K d k, b < d -> safe_in K k ->
  safe_in (Automatic d::K) (Leave k).
Proof.
  intros * Earlier Next. ordinary.
  unfold release in Step. destruct (memory s) as [|[a' cell] M] eqn:Mem;
    [injection Step as _ <-; apply no_stop|].
  destruct (Nat.eqb_spec d a') as [<-|]; injection Step as _ <-; [|apply no_stop].
  apply Next. destruct Slot as [Early Get]. split; [exact Early|].
  rewrite Mem,NativeCxxLogic.fetch_there in Get; [exact Get|exact (Nat.lt_neq _ _ Earlier)].
Qed.
Lemma frame_cell : forall A v (body : place -> L.prog A) Q, results v ->
  (forall t, v <> VVec (RClass t) []) ->
  (forall p, younger p -> keeps_slot (body p) Q) ->
  keeps_slot (L.with_cell v body) Q.
Proof.
  intros * Value Plain Body K k Catch Next s [Early Get] G sigma Try.
  pose proof Try as (_ & _ & _ & _ & Run & _).
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Value)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  pose proof (ordinary_begin _ _ _ _ _ _ _ _ _ Pending G eq_refl Run
    (fun h => match h with
      ex_intro _ t (ex_intro _ _ (ex_intro _ _ (conj same _))) => Plain t same end)) as Right.
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  refine (Body _ (conj Right Early) _ _ (catch_automatic _ _ _ _ _ Catch) _ _ _ _ _ Pending).
  - intros x X. apply frame_leave; [exact Early|exact (Next x X)].
  - split; [now apply Nat.lt_lt_succ_r|]. cbn [memory born].
    rewrite NativeCxxLogic.fetch_there; [exact Get|exact (Nat.lt_neq _ _ Early)].
Qed.
Lemma frame_return : forall K k r, safe_in K (k r) -> safe_in (Caller k::K) (Return r).
Proof. intros * Next. ordinary. injection Step as _ <-. exact (Next s Slot). Qed.
Lemma frame_call : forall h rs (p : L.prog rv) P, enter h rs = p Return ->
  keeps_slot p P -> keeps_slot (Text.call h rs) P.
Proof.
  intros * Eq Body K k C Next. ordinary. injection Step as _ <-. rewrite Eq.
  exact (Body (Caller k::K) Return (catch_caller _ _ _ _ _ C)
    (fun r H => frame_return _ _ _ (Next r H)) s Slot).
Qed.

Lemma frame_remember : forall K k, (forall M, safe_in K (k M)) -> safe_in K (Remember k).
Proof. intros * Next. ordinary. injection Step as _ <-. exact (Next _ s Slot). Qed.
Lemma frame_unchanged : forall K M k, safe_in K k -> safe_in K (Unchanged M k).
Proof.
  intros * Next. ordinary. destruct (heap_same _ _); injection Step as _ <-;
    [exact (Next s Slot)|apply no_stop].
Qed.
Lemma frame_operands : forall A braces us (k : list rv -> L.prog A) P Q,
  (forall l u, In (l,u) (indexed 0 us) -> keeps_slot (L.act u) (P l)) ->
  (forall rs, List.length rs = List.length us -> Args.positions P 0 rs -> keeps_slot (k rs) Q) ->
  keeps_slot (L.operands braces us k) Q.
Proof.
  intros * Each Done K ret C Next. apply (Args.operand_positions P (safe_in K)).
  - intros s _. apply protect_fault.
  - apply frame_choose.
  - apply frame_arrange.
  - intros l u Here cont More. exact (Each l u Here K cont C More).
  - intros rs Len All. exact (Done rs Len All K ret C Next).
Qed.

(* Only new cells may be consumed. A reference parameter may be old. *)
Definition argument r :=
  match r with RVal v => results v | RLoc p => reads p | RMove p => younger p end.
Lemma argument_read : forall r, argument r -> gives r.
Proof. intros [v|p|p] Good; first [exact Good|exact (proj1 Good)]. Qed.
Lemma frame_operator : forall calls u, keeps_slot (L.act u) argument ->
  keeps_slot (L.act (L.operator_operand calls u)) argument.
Proof.
  intros [|] u U.
  - cbn [L.operator_operand L.act]. eapply frame_bind; [exact U|]. intros r Good.
    eapply frame_bind; [apply frame_read,argument_read; exact Good|].
    intros v V. apply frame_done. exact V.
  - unfold L.operator_operand,L.unsequenced. destruct (L.kind u); try exact U.
    intros K k C Ret. apply frame_remember. intro M.
    apply U; [exact C|]. intros v V. apply frame_unchanged, Ret. exact V.
Qed.
Lemma frame_copy : forall v, results v -> keeps_slot (L.copy v) results.
Proof.
  intros v Value. unfold L.copy. destruct (copying v).
  - destruct (owns_storage v); [eapply frame_bind; [apply frame_acquire|intros]|];
      now apply frame_done.
  - eapply frame_bind; [apply frame_acquire|]. intros. apply frame_raise.
  - apply frame_fault.
Qed.
Lemma frame_obtain : forall r, argument r -> keeps_slot (L.obtain r) results.
Proof.
  intros [v|p|p] Good.
  - apply frame_done. exact Good.
  - eapply frame_bind; [apply frame_load; exact Good|exact frame_copy].
  - eapply frame_bind; [apply frame_load,writable_read; exact (proj1 Good)|].
    intros v V. destruct (is_scalar v).
    + now apply frame_done.
    + eapply frame_bind; [apply frame_store; [exact Good|now apply permitted_move]|].
      intros. now apply frame_done.
Qed.

Definition local_type_ok t :=
  match t with RClass _ | RInt _ | RStr | REnum _ => true | _ => false end.
Definition value_type_ok t :=
  match t with RExp _ _ | RAny => true | _ => local_type_ok t end.
Definition fixed_value t v := results v /\ coerce kernel_layout 1 t v = Some v.
Lemma fixed_short : forall t v, local_type_ok t = true -> fixed_value t v ->
  forall c, v <> VVec (RClass c) [].
Proof.
  intros t v Ty [_ Fixed] c ->. destruct t; try discriminate Ty; discriminate Fixed.
Qed.
Lemma frame_init : forall t v, value_type_ok t = true -> results v ->
  keeps_slot (L.initialize kernel_layout t v) (fixed_value t).
Proof.
  intros t v Ty Value.
  assert (Conversion : keeps_slot (L.given Construct (coerce kernel_layout conversion_depth t v))
      (fixed_value t)).
  { apply frame_given. intros w Eq. split.
    - exact (permitted_conversion _ _ _ _ _ _ Eq Value).
    - exact (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Eq 0). }
  destruct t; try discriminate Ty; try exact Conversion.
  unfold L.initialize.
  repeat lazymatch goal with
  | |- keeps_slot (L.given _ _) _ => exact Conversion
  | |- keeps_slot (L.sequel (L.load _) _) _ =>
    eapply frame_bind; [apply frame_load; exact (range_base _ _ _ _ _ Value)|];
    intros w W; destruct w; try apply frame_fault;
    eapply frame_bind; [apply frame_acquire|]; intros; apply frame_done; split;
      [apply O.every_leaf; [reflexivity|exact I]|reflexivity]
  | |- keeps_slot (match ?u with _ => _ end) _ => destruct u
  end.
Qed.
Lemma frame_into : forall t r, value_type_ok t = true -> argument r ->
  keeps_slot (L.into kernel_layout t r) (fixed_value t).
Proof.
  intros t r Ty Good.
  assert (No : L.into kernel_layout t r =
      L.sequel (L.obtain r) (L.initialize kernel_layout t)).
  { destruct t; try discriminate Ty; destruct r; reflexivity. }
  rewrite No. eapply frame_bind; [exact (frame_obtain _ Good)|]. intros. now apply frame_init.
Qed.

(* Built-in numerical tests never dispatch a user-defined conversion.
   Comparisons of pointers or iterators can still inspect both pointees. *)
Definition atomic_value v := results v /\ match v with VObj _ _ => False | _ => True end.
Definition atomic_result r := match r with RVal v => atomic_value v | _ => False end.
Lemma atomic_argument : forall r, atomic_result r -> argument r.
Proof. intros [v|p|p] Good; first [exact (proj1 Good)|contradiction]. Qed.
Lemma atomic_ok : forall u v, fixed_value (RInt u) v -> atomic_value v.
Proof. intros u v [Ok Fix]. split; [exact Ok|]. destruct v; first [exact I|discriminate Fix]. Qed.
Lemma frame_truth : forall r, atomic_result r ->
  keeps_slot (Text.truth (casts kernel_tables) r) (fun _ => True).
Proof.
  intros [v|p|p] Good; try contradiction. destruct Good as [Ok Plain].
  destruct v; try contradiction; try apply frame_fault; try solve [apply frame_done; exact I].
  destruct k; first [apply frame_done; exact I|apply frame_fault].
Qed.
Local Ltac leaf := apply frame_done; split; [apply O.every_leaf; [reflexivity|exact I]|exact I].
Lemma frame_integer : forall o, keeps_slot (L.integer o) atomic_value.
Proof. intros [[k z]|]; [leaf|apply frame_fault]. Qed.
Lemma frame_pointer : forall x y, results (VPtr x) -> results (VPtr y) ->
  keeps_slot (L.same_pointer x y) (fun _ => True).
Proof.
  intros [p|] [r|] X Y; try solve [apply frame_done; exact I].
  eapply frame_bind; [apply frame_peek; exact (X _ (O.nodes_self _))|]. intros _ _.
  eapply frame_bind; [apply frame_peek; exact (Y _ (O.nodes_self _))|]. intros _ _.
  apply frame_done. exact I.
Qed.
Lemma frame_equal : forall x y, results x -> results y -> keeps_slot (L.equality x y) (fun _ => True).
Proof.
  intros x y X Y. unfold L.equality.
  repeat lazymatch goal with
    | |- keeps_slot (L.done _) _ => apply frame_done; exact I
    | |- keeps_slot (L.fault _) _ => apply frame_fault
    | |- keeps_slot (L.given _ _) _ => apply frame_given; intros; exact I
    | |- keeps_slot (L.same_pointer ?p ?r) _ => apply frame_pointer; assumption
    | |- keeps_slot (L.sequel (L.peek _) _) _ =>
        eapply frame_bind; [apply frame_peek; exact (X _ (O.nodes_self _))|]; intros _ _;
        eapply frame_bind; [apply frame_peek; exact (Y _ (O.nodes_self _))|]; intros _ _
    | |- keeps_slot (match ?t with _ => _ end) _ => destruct t
    end.
Qed.
Lemma frame_binary : forall op x y, results x -> results y ->
  keeps_slot (L.binary op x y) atomic_value.
Proof.
  intros op x y X Y K k C Ret.
  apply (NativeUnrBufferOperands.binary_at (safe_in K) x y).
  - intros fault s _. apply protect_fault.
  - intros ds c Next. exact (frame_acquire ds K (fun _ => c) C (fun _ _ => Next)).
  - intros h Next. exact (frame_equal x y X Y K h C (fun b _ => Next b)).
  - intros v Kind. apply Ret. destruct v; try contradiction.
    all: split; [apply O.every_leaf; [reflexivity|exact I]|exact I].
Qed.
Lemma frame_ordered : forall op left right, keeps_slot left argument -> keeps_slot right argument ->
  keeps_slot (L.sequel left (fun r => L.sequel (L.read r) (fun x =>
    L.sequel right (fun t => L.sequel (L.read t) (fun y =>
      L.sequel (L.binary op x y) (fun z => L.done (RVal z))))))) atomic_result.
Proof.
  intros * Left Right. eapply frame_bind; [exact Left|]. intros r R.
  eapply frame_bind; [apply frame_read,argument_read; exact R|]. intros x X.
  eapply frame_bind; [exact Right|]. intros t T.
  eapply frame_bind; [apply frame_read,argument_read; exact T|]. intros y Y.
  eapply frame_bind; [apply frame_binary; assumption|]. intros z Z. apply frame_done. exact Z.
Qed.
Lemma frame_unordered : forall op calls u v,
  keeps_slot (L.act u) argument -> keeps_slot (L.act v) argument ->
  keeps_slot (L.operands false (map (L.operator_operand calls) [u;v]) (fun rs =>
    match rs with
    | [r;t] => L.sequel (L.read r) (fun x => L.sequel (L.read t) (fun y =>
               L.sequel (L.binary op x y) (fun z => L.done (RVal z))))
    | _ => L.fault Control
    end)) atomic_result.
Proof.
  intros * Left Right. apply frame_operands with (P:=fun _ => argument).
  - intros m w Here. apply indexed_in in Here as [_ At]. apply nth_error_In in At.
    destruct At as [<-|[<-|[]]]; apply frame_operator; assumption.
  - intros [|r [|t [|z rs]]] Len All; try discriminate Len.
    destruct All as [R [T _]]. exact (frame_ordered op (L.done r) (L.done t)
      (frame_done _ _ _ R) (frame_done _ _ _ T)).
Qed.
Lemma frame_logical : forall a' b' (op : bool), keeps_slot a' atomic_result -> keeps_slot b' atomic_result ->
  keeps_slot (L.sequel a' (fun r => L.sequel (Text.truth (casts kernel_tables) r) (fun t =>
    let rhs := L.sequel b' (fun p => L.sequel (Text.truth (casts kernel_tables) p)
        (fun v => L.done (RVal (VBool v)))) in
    if t then (if op then L.done (RVal (VBool true)) else rhs)
    else (if op then rhs else L.done (RVal (VBool false)))))) atomic_result.
Proof.
  intros * Left Right. eapply frame_bind; [exact Left|]. intros r R.
  eapply frame_bind; [now apply frame_truth|]. intros t _.
  destruct t, op; try solve [leaf].
  all: eapply frame_bind; [exact Right|]; intros p P; eapply frame_bind; [now apply frame_truth|];
    intros v _; leaf.
Qed.
Lemma frame_cast : forall t v, keeps_slot (L.cast t v) atomic_value.
Proof.
  intros t v. destruct t; try apply frame_fault. destruct v; try apply frame_fault.
  - destruct k0; first [apply frame_fault|leaf].
  - leaf.
Qed.
Lemma frame_arm : forall rule how m, keeps_slot m atomic_result ->
  (forall v, rule = ArmValue v -> results v) -> keeps_slot (Text.take_arm rule how m) argument.
Proof.
  intros rule how m Run Constant.
  assert (Arg : keeps_slot m argument) by (eapply frame_post; [exact Run|exact atomic_argument]).
  destruct rule; cbn [Text.take_arm].
  - destruct how; [exact Arg| |].
    + eapply frame_bind; [exact Arg|]. intros r R. eapply frame_bind; [now apply frame_obtain|].
      intros v V. apply frame_done. exact V.
    + eapply frame_bind; [exact Run|]. intros [v|p|p] R; try contradiction.
      apply frame_done. exact (proj1 R).
  - eapply frame_bind; [exact Arg|]. intros r R.
    eapply frame_bind; [apply frame_read,argument_read; exact R|]. intros v _.
    destruct v; try apply frame_fault. destruct (ikind_eqb _ _); [|apply frame_fault].
    apply frame_done, O.every_leaf; [reflexivity|exact I].
  - apply frame_done. exact (Constant _ eq_refl).
  - eapply frame_bind; [exact Run|]. intros [v|p|p] R; try contradiction.
    eapply frame_bind; [apply frame_done; exact (proj1 R)|]. intros w W.
    assert (Settle : keeps_slot (match how with
      | CopyValue => L.sequel (L.obtain (RVal v)) (fun w => L.done (RVal w))
      | _ => L.done (RVal v) end) argument).
    { destruct how; apply frame_done; exact (proj1 R). }
    destruct w; first [apply frame_fault|exact Settle].
  - apply frame_fault.
Qed.

Lemma frame_field : forall f r, argument r -> keeps_slot (Text.field_access false f r) argument.
Proof.
  intros f [v|p|p] Good.
  - destruct v; try apply frame_fault. cbn [Text.field_access].
    destruct (field_get f _) as [w|] eqn:Found; [|apply frame_fault].
    assert (Value : results w).
    { intros z Here. apply Good. right. exact (O.nodes_field_get _ _ _ Found z Here). }
    destruct w; apply frame_done; try exact Value.
    apply member_read. exact (Value _ (O.nodes_self _)).
  - apply frame_done. exact (part_read _ _ p 0 (PField f) (proj1 Good)).
  - apply frame_done. split; [|exact (proj2 Good)].
    eapply write_projection; [exact (proj1 Good)|split; [reflexivity|now exists [PField f]]].
Qed.
Lemma frame_construct : forall t rs, local_type_ok t = true ->
  (List.length rs = 1 \/ List.length rs = 2) ->
  Forall argument rs -> keeps_slot (Text.constructed kernel_layout kernel_tables t true rs) results.
Proof.
  intros t rs Ty Len Args. unfold Text.constructed.
  destruct (aggregate _ _ _); [|apply frame_fault].
  assert (Build : forall vs, Forall results vs ->
    keeps_slot (L.initialize kernel_layout t (VInit vs)) results).
  { intros vs All. eapply frame_post.
    - apply frame_init; [destruct t; first [exact Ty|reflexivity]|now apply initial_values].
    - intros v [Good _]. exact Good. }
  destruct rs as [|r [|p [|q' rs]]]; try (destruct Len; discriminate).
  - assert (One : Text.construct kernel_layout t true [r] =
        L.sequel (L.obtain r) (fun v => L.initialize kernel_layout t (VInit [v]))).
    { destruct t; first [reflexivity|discriminate Ty]. }
    rewrite One. eapply frame_bind; [apply frame_obtain; exact (Forall_inv Args)|].
    intros v V. apply Build. now constructor.
  - unfold Text.construct. eapply frame_bind; [|exact Build].
    eapply frame_bind; [apply frame_obtain; exact (Forall_inv Args)|]. intros x X.
    eapply frame_bind with (P:=Forall results); [|intros vs All; apply frame_done; now constructor].
    eapply frame_bind; [apply frame_obtain; exact (Forall_inv (Forall_inv_tail Args))|].
    intros y Y. apply frame_done. repeat constructor; assumption.
Qed.

Lemma frame_overflow : forall x y p, younger p ->
  keeps_slot (L.overflowing BAdd x y (VPtr (Some p))) atomic_value.
Proof.
  intros x y p Place. destruct x; try apply frame_fault. destruct y; try apply frame_fault.
  eapply frame_bind; [apply frame_peek,writable_read; exact (proj1 Place)|].
  intros old _. destruct old; try apply frame_fault.
  all: eapply frame_bind;
    [apply frame_store; [exact Place|apply O.every_leaf; [reflexivity|exact I]]|]; intros; leaf.
Qed.

Lemma frame_roles : forall A braced skip still one es (k : list rv -> L.prog A) P Q,
  (forall e, In e es -> skip e = false) ->
  (forall l e, nth_error es l = Some e -> keeps_slot (one e) (P l)) ->
  (forall rs, List.length rs = List.length es -> Args.positions P 0 rs -> keeps_slot (k rs) Q) ->
  keeps_slot (L.operands braced (Text.roles_in skip still one es) k) Q.
Proof.
  intros * Keep Each Done. rewrite filtered_roles.
  assert (KeepAll : filter (fun e => negb (skip e)) es = es).
  { clear Each Done. induction es as [|e es IH]; [reflexivity|].
    cbn [filter]. rewrite Keep by now left. rewrite IH; [reflexivity|intros; apply Keep; now right]. }
  rewrite KeepAll. apply frame_operands with (P:=P).
  - intros m u Here. apply indexed_in in Here as [_ At].
    rewrite Nat.sub_0_r,nth_error_map in At. destruct (nth_error es m) as [e|] eqn:E;
      [|discriminate]. injection At as <-. exact (Each m e E).
  - intros rs Len. apply Done. now rewrite Len,map_length.
Qed.
Lemma frame_uniform : forall A braced skip still one es (k : list rv -> L.prog A) Q,
  (forall e, In e es -> skip e = false) ->
  (forall e, In e es -> keeps_slot (one e) argument) ->
  (forall rs, List.length rs = List.length es -> Forall argument rs -> keeps_slot (k rs) Q) ->
  keeps_slot (L.operands braced (Text.roles_in skip still one es) k) Q.
Proof.
  intros * Keep Each Done. eapply frame_roles with (P:=fun _ => argument); [exact Keep| |].
  - intros l e At. exact (Each e (nth_error_In _ _ At)).
  - intros rs Len Good. apply Done; [exact Len|].
    apply Forall_forall. intros x Here. apply In_nth_error in Here as [l At].
    exact (Args.at_position _ _ _ _ _ Good At).
Qed.
Definition numeric_modes (ms : option (list NativeCxxUnits.taking)) :=
  match ms with
  | None => true
  | Some modes => forallb (fun mode =>
      match mode with
      | NativeCxxUnits.ByReference => true
      | NativeCxxUnits.ByValue t => value_type_ok t end) modes
  end.

Lemma frame_parameter : forall code modes d r, numeric_modes modes = true -> argument r ->
  keeps_slot (fun h => Args.passing kernel_layout NativeUnrRun.kernel_marks code modes d r h) argument.
Proof.
  intros code [ms|] d r Test Good; [|exact (frame_done _ r _ Good)].
  unfold Args.passing. destruct (nth_error ms d) as [[|t]|] eqn:Mode;
    try exact (frame_done _ r _ Good).
  pose proof (proj1 (forallb_forall _ _) Test _ (nth_error_In _ _ Mode)) as Ok.
  change (value_type_ok t = true) in Ok.
  assert (Receive : keeps_slot
    (L.sequel (L.into kernel_layout t r) (fun v => L.done (RVal v))) argument).
  { eapply frame_bind; [exact (frame_into _ _ Ok Good)|].
    intros v [V _]. apply frame_done. exact V. }
  destruct t; first [exact Receive | discriminate Ok].
Qed.

Lemma frame_units : forall A code modes skip still one es (k : list rv -> L.prog A) Q,
  numeric_modes modes = true ->
  (forall e, In e es -> keeps_slot (one e) argument) ->
  (forall rs, Forall argument rs -> keeps_slot (k rs) Q) ->
  keeps_slot (Text.parameter_units kernel_layout NativeUnrRun.kernel_marks code modes
    (Text.roles_in skip still one es) k) Q.
Proof.
  intros * Modes Each Enter K ret Catch Next.
  apply (Args.unit_positions (fun _ => argument) (safe_in K)).
  - intros s _. apply protect_fault.
  - apply frame_choose.
  - apply frame_arrange.
  - intros d u At h Then. rewrite filtered_roles,nth_error_map in At.
    destruct (nth_error _ d) as [e|] eqn:Hit; [|discriminate At]. injection At as <-.
    apply nth_error_In,filter_In in Hit as [InArgs _].
    apply (Each _ InArgs K _ Catch). intros r V.
    exact (frame_parameter code modes d r Modes V K h Catch Then).
  - intros rs _ All. refine (Enter _ _ K _ Catch Next).
    apply Forall_forall. intros x Here. apply In_nth_error in Here as [d At].
    exact (Args.at_position _ _ _ _ _ All At).
Qed.
End Frame.
