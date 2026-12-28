(* A hypothetical grant to an address beyond the clock cannot survive
   until a fresh object is built. The only possible prefix of a marked
   method there is a failed read (optionally after reading the argument).
   This covers even led prefixes for which no safety theorem is available. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeKernelSourceDispatch NativeKernelProgram
  NativeCxxInteger NativeUnrTarget NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferCalls
  NativeUnrBufferInput NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings
  NativeUnrBufferStatements NativeUnrBufferAccess NativeUnrBufferClosures NativeUnrScope.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeCxxLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Fixpoint blocked (s : state) (c : command) : Prop :=
  match c with
  | Stuck _ => True
  | Load p k => fetch (memory s) p = None \/ forall v, blocked s (k v)
  | _ => False
  end.

Definition failing (x : config) :=
  match x with Running c _ s => blocked s c | Stopped Undefined => True | _ => False end.

Lemma failing_step : forall x E pick e y, failing x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) -> failing y.
Proof.
  intros [c K s|ex K s|o] E pick ev y Fail Step; [|contradiction|discriminate].
  destruct c; try contradiction.
  - cbn [NativeUnrMachine.step perform] in Step.
    destruct (fetch (memory s) p) as [v|] eqn:Read; [|injection Step as _ <-; exact I].
    destruct Fail as [Missing|Next]; [congruence|].
    destruct v; injection Step as _ <-; first [exact I|apply Next].
  - injection Step as _ <-. exact I.
Qed.

Lemma absent_method : forall la p s m args,
  fetch (memory s) p = None -> In m [MSize; MClear; MPopBack; MReserve; MPushBack] ->
  blocked s (L.call_method la m (RLoc p) args Return).
Proof.
  intros la p s m args Missing [<-|[<-|[<-|[<-|[<-|[]]]]]];
    destruct args as [|a [|b rest]]; cbn [L.call_method]; try exact I;
    try solve [left; exact Missing].
  destruct a; [left; exact Missing|right; intro; left; exact Missing|right; intro; left; exact Missing].
Qed.

Lemma absent_library : forall j mk name p s args, mark_at marks j = Some mk ->
  mark_role mk = Method name -> fetch (memory s) p = None ->
  blocked s (Text.library_method kernel_layout (functors kernel_tables) name (RLoc p) args Return).
Proof.
  intros j mk name p s args Mk Role Missing.
  apply marked_in in Mk. unfold mark_table in Mk. cbn [In] in Mk.
  repeat (destruct Mk as [Mk|Mk]; [injection Mk as <- <- | ]); try contradiction;
    cbn [mark_role] in Role; try discriminate; injection Role as <-.
  all: lazymatch goal with |- blocked _ (Text.library_method ?la ?us ?m _ _ _) =>
    let k := eval vm_compute in (assoc m library_methods) in
    lazymatch k with
    | Some ?k => change (blocked s (L.call_method la k (RLoc p) args Return));
        apply absent_method; [exact Missing|cbn [In]; tauto]
    | None => exact I
    end end.
Qed.

Lemma absent_member : forall j p s args, mark_member marks j = true ->
  fetch (memory s) p = None -> (j = 88%positive -> args <> []) ->
  blocked s (enter j (RLoc p :: args)).
Proof.
  intros j p s args M Missing End. unfold mark_member in M.
  destruct (mark_at marks j) as [mk|] eqn:Mk; [|discriminate].
  rewrite (entered_member j mk _ Mk). unfold Text.member_program.
  destruct (mark_role mk) eqn:Role; [discriminate M|..].
  - destruct args; [|exact I]. exfalso. apply End; [|reflexivity].
    apply marked_in in Mk. unfold mark_table in Mk. cbn [In] in Mk.
    repeat (destruct Mk as [Mk|Mk]; [injection Mk as <- <- | ]); try contradiction;
      try discriminate; reflexivity.
  - destruct (chosen _ _ _ _); [|exact I]. destruct (Pos.eqb _ _); [|exact I].
    exact (absent_library j mk _ p s args Mk Role Missing).
  - destruct args as [|a [|b rest]]; [exact I|left; exact Missing|exact I].
  - destruct args as [|a rest]; [left; exact Missing|exact I].
Qed.

Lemma future_absent : forall p s, bounded s -> next s <= root p -> fetch (memory s) p = None.
Proof.
  intros p s B Future. unfold fetch. destruct (lookup (root p) (memory s)) as [cl|] eqn:Look; [|reflexivity].
  exfalso. apply (Nat.lt_irrefl (next s)). eapply Nat.le_lt_trans; [exact Future|].
  exact (B _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look))).
Qed.

Lemma grant_or_failure : forall base G j args k K s,
  history base G (Running (Invoke j args k) K s) ->
  (mark_member marks j = true -> forall a, O.receiver args = Some a -> a < next s) \/
  blocked s (enter j args).
Proof.
  intros base G j args k K s H. destruct (mark_member marks j) eqn:M; [|left; discriminate].
  destruct args as [|[v|p|p] rest]; try solve [left; intros _ a; discriminate].
  cbn [O.receiver O.cell_of]. destruct (O.wholeb p); [|left; intros _ a; discriminate].
  destruct (lt_dec (root p) (next s)) as [Old|Future].
  - left. intros _ a Eq. injection Eq as <-. exact Old.
  - right. apply absent_member; [exact M| |].
    + destruct H as [((_ & _ & B & _) & _) _]. exact (future_absent _ _ B (proj1 (Nat.nlt_ge _ _) Future)).
    + intros -> ->. exact (Future (live_bound _ _ _ _ _ _ H)).
Qed.

Lemma entry_or_failure : forall base G x E pick e y,
  history base G x -> scoped_body x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  entry x \/ failing y.
Proof.
  intros base G [c K s| |] E pick ev y H Body Step; [|left; exact I|discriminate].
  destruct c; try solve [left; exact I].
  all: lazymatch goal with
  | |- entry (Running (Apply _ _ _) _ _) \/ _ => cbn [scoped_body] in Body; left; cbn [entry]; exact Body
  | |- entry (Running (Invoke ?j ?args _) _ _) \/ _ =>
     cbn [scoped_body] in Body; cbn [entry];
     destruct (grant_or_failure _ _ _ _ _ _ _ H) as [Bound|Fail];
     [left; exact (conj Body Bound)|right; injection Step as _ <-; exact Fail]
  end.
Qed.

Theorem prefix_or_failure : forall i G d, owed i -> led i G d ->
  history (next (store_at i)) G (snd d) \/ failing (snd d).
Proof.
  intros i G d Ow Run. induction Run as [sigma|G d a e d' Run IH Step].
  - left. split; [exact (begun_by _ i Ow)|]. split; [constructor|].
    right. split; [apply Nat.le_refl|intros a []].
  - unfold stepping, pace in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as <- <-.
    destruct IH as [Prefix|Fail]; [|right; exact (failing_step _ _ _ _ _ Fail One)].
    pose proof (body_checked _ (libraries_checked _ (source_checked eq_refl captured_functions _
      (applied_along i G d Ow Run)))) as Body.
    destruct (entry_or_failure _ _ _ _ _ _ _ Prefix Body One) as [Entry|Fail];
      [left; exact (history_step _ _ _ _ _ _ _ Prefix Entry One)|right; exact Fail].
Qed.

Theorem at_invoke : forall i sigma G j args k K s, owed i ->
  led i G (sigma, Running (Invoke j args k) K s) ->
  history (next (store_at i)) G (Running (Invoke j args k) K s).
Proof.
  intros i sigma G j args k K s Ow Run.
  destruct (prefix_or_failure _ _ _ Ow Run) as [Prefix|Fail]; [exact Prefix|contradiction].
Qed.

Theorem constructor_granted : forall i sigma G j args k K s, owed i ->
  led i G (sigma, Running (Invoke j args k) K s) -> mark_begins marks j = true ->
  exists p, args = [RLoc p] /\ unused (next (store_at i)) G p s.
Proof.
  intros i sigma G j args k K s Ow Run.
  exact (no_reuse _ _ _ _ _ _ _ (at_invoke _ _ _ _ _ _ _ _ Ow Run)).
Qed.

(* The remaining checks are solely on actual held names. There is no
   bound to prove on arbitrary operands of a method or on a load outside
   a buffer. A push of a value imposes no condition on its contents. *)
Definition respects_objects G x :=
  match x with
  | Running (Load p _) _ _ | Running (Peek p _) _ _ =>
      object_place G p -> O.grant G = Some (root p)
  | Running (Write _ p _ _) _ _ =>
      In (root p) (O.objects G) -> O.grant G = Some (root p)
  | Running (Invoke j [RLoc p;r] _) _ _ =>
      forall mk, mark_at marks j = Some mk -> mark_role mk = Method "push_back" ->
        object_place G p ->
        match r with RMove _ => False | RLoc q => ~ object_place G q | RVal _ => True end
  | _ => True
  end.

Definition object_access := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> respects_objects G (snd d).

Definition sufficient_space := forall i sigma G p n k K s t xs z,
  owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) -> object_place G p ->
  fetch (memory s) p = Some (VVec t xs) -> asks_for s n z ->
  NativeUnrKernelMembers.roomy (environment i) t (convert (KU 64) z) = true.

Theorem space_from_origin : reserve_origin -> sufficient_space.
Proof.
  intros Origin i sigma G p n k K s t xs z Ow Fit Run Obj Vec Ask.
  exact (reserve_room _ _ _ Ow (Origin _ _ _ _ _ _ _ _ _ _ _ Ow Fit Run Obj Vec Ask)).
Qed.

Theorem buffer_safe_with_space : object_access -> sufficient_space -> forall i G d, owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G d ->
  ~ wayward (environment i) G (snd d).
Proof.
  intros Access Origin i G [sigma x] Ow Fit Run.
  pose proof (Access i G _ Ow Fit Run) as Use. cbn [snd] in Use |- *.
  intros Bad. destruct Bad as [x Astray|j p k K s B N|j mk p q k K s Mk Role Obj|
    j mk p q k K s Mk Role Obj Arg|j mk p n k K s t xs z Mk Role Obj Vec Ask No].
  - destruct Astray as [p k K s [W [H N]]|p k K s [W [H N]]|b p v k K s H N|j args k K s B N].
    + exact (N (Use (conj W H))).
    + exact (N (Use (conj W H))).
    + exact (N (Use H)).
    + destruct (constructor_granted _ _ _ _ _ _ _ _ Ow Run B) as (p & Eq & _ & W & _ & Free).
      apply N. exists p. exact (conj Eq (conj W Free)).
  - destruct (constructor_granted _ _ _ _ _ _ _ _ Ow Run B) as (q & Eq & Fresh & _).
    injection Eq as <-. exact (N Fresh).
  - exact (Use mk Mk Role Obj).
  - exact (Use mk Mk Role Obj Arg).
  - pose proof (reserve_number _ _ Mk Role) as ->.
    rewrite (Origin _ _ _ _ _ _ _ _ _ _ _ Ow Fit Run Obj Vec Ask) in No. discriminate.
Qed.

Theorem buffer_safe : object_access -> reserve_origin -> forall i G d, owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G d ->
  ~ wayward (environment i) G (snd d).
Proof. intros Access Origin. exact (buffer_safe_with_space Access (space_from_origin Origin)). Qed.

Theorem object_stays : object_access -> reserve_origin -> stays.
Proof.
  intros Access Origin i sigma pi d _ _ (j & G & Ow & Fit & Run & Bad).
  exact (buffer_safe Access Origin j G d Ow Fit Run Bad).
Qed.

Theorem after_grants : object_access -> reserve_origin -> m7 host.
Proof. intros Access Origin. exact (after_closures (object_stays Access Origin)). Qed.
