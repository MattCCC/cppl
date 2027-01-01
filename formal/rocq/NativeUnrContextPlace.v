(* The two writes in Context::append_definition at a caller's place.
   Growing the vector changes its name. The revision is then written
   through the original receiver, with the original generation. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeKernelProgram NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine
  NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrLentMachine.
From CppL Require NativeCxxFrames NativeKernelDefine.
Import ListNotations.
Local Open Scope list_scope.

(* Two writes through the same reference compose even when the path
   crosses a dynamic object. The second may target a member. *)
Lemma write_through : forall M p v w h z u N,
  fetch M p = Some v -> (forall a b, v <> VPair a b) ->
  path_set [PField h] z w = Some u ->
  assign false M p u = Some N ->
  exists L, assign false M p w = Some L /\
    fetch L p = Some w /\ assign false L (member p h) z = Some N.
Proof.
  intros M p v w h z u N Read Shape Field Assign.
  destruct (NativeKernelDefine.assign_some false M p v w Read Shape) as [c Write].
  eexists. split; [exact Write|]. split; [exact (written_place _ _ _ _ _ Read Shape Write)|].
  destruct p as [a g q]. unfold assign, fetch, member, current in *.
  cbn [root version NativeCxxValue.path current] in *.
  destruct (lookup a M) as [[m old]|] eqn:Get; [|discriminate].
  cbn [contents generation current version] in *.
  destruct (match g with Some n => Nat.eqb n m | None => true end) eqn:Now; [|discriminate].
  destruct (path_set q w old) as [new|] eqn:First; [|discriminate].
  injection Write as Image. rewrite <- Image, (NativeCxxFrames.update_same _ _ _ _ Get).
  cbn [contents generation]. rewrite Now, NativeKernelDefine.path_set_app,
    (NativeKernelDefine.path_get_set _ _ _ _ _ Read Shape First), Field,
    (NativeKernelDefine.path_set_set _ _ _ _ u _ Read Shape First).
  destruct (path_set q u old); [now rewrite NativeCxxFrames.update_update|discriminate].
Qed.

Definition retained M N p f w :=
  (forall q, apart q p -> fetch N q = fetch M q) /\
  (forall h q rest u, NativeCxxValue.path p = q ++ rest ->
    fetch M (Place (root p) h q) = Some u ->
    exists u', path_set rest w u = Some u' /\ fetch N (Place (root p) h q) = Some u') /\
  (forall q h rest, root q = root p ->
    NativeCxxValue.path q = NativeCxxValue.path p ++ PField h :: rest ->
    (h <= f)%positive -> h <> F_revision -> fetch N q = None).

Lemma grow_retains : forall beyond M N p f v w, fetch M p = Some v ->
  kept_under v = Some f -> kept_under w = Some F_definitions ->
  assign false M p (under (renewed beyond f) w) = Some N ->
  retained M N p f (under (renewed beyond f) w).
Proof.
  intros beyond M N p f v w Read Old New Assign. split.
  - intros q. exact (apart_reads_as_before _ _ _ q _ Assign).
  - split.
    + destruct p as [a g path]. cbn [root NativeCxxValue.path].
      intros h q rest u ->. exact (holders_stay _ _ _ _ _ _ _ _ _ h u Read Old Assign).
    + intros q h rest. exact (definitions_end beyond M N p q f h v w rest Read Old New Assign).
Qed.

(* M includes the effects of parameter initialization, including a move
   from a sibling in the same cell. The old token is still readable
   between the two writes. No old vector reference revives at commit. *)
Definition committed beyond x g f t :=
  let p := reached_by x g in let name := renewed beyond f in
  exists M L d token,
    let ds := context_definitions x ++ [d] in
    let grown := under name (enc_context ds (context_revision x)) in
    let final := under name (enc_context ds (Some token)) in
    handed_over x M /\ denoted x d /\
    assign false M p grown = Some L /\ fetch L p = Some grown /\
    retained M L p f grown /\
    assign false L (member p F_revision) (VShared (Some token)) = Some (memory t) /\
    fetch (memory t) p = Some final /\ retained M (memory t) p f final /\
    is_lent p final = true.

Lemma commit_named : forall beyond x g f t, past_names kernel_names beyond ->
  lendable x g f -> f <> F_revision ->
  extends_in_place beyond x g f (Some (Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)))) ->
  committed beyond x g f t.
Proof.
  intros beyond x g f t Past (_ & Read & _ & _ & Apart & _) Name
    (_ & M & Passed & [(d & token & _ & D & _ & Assign & End & _)|(e & Bad & _)]).
  2: discriminate Bad.
  assert (Before : fetch M (reached_by x g) = Some (under f (context_before x))).
  { unfold handed_over in Passed. destruct (definition_argument x) as [v|q|q] eqn:Arg;
      try (subst M; exact Read).
    rewrite (apart_reads_as_before _ _ _ _ _ Passed); [exact Read|].
    intros Same. destruct (Apart q eq_refl (eq_sym Same)) as [X Y]. exact (conj Y X). }
  pose proof (context_named x _ Name) as Old.
  set (ds := context_definitions x ++ [d]) in *.
  set (name := renewed beyond f) in *.
  pose proof (proj2 (renewed_not_first beyond f Past)) as Fresh. fold name in Fresh.
  assert (Field : path_set [PField F_revision] (VShared (Some token))
    (under name (enc_context ds (context_revision x))) = Some (under name (enc_context ds (Some token)))).
  { cbn [under enc_context path_set step_get step_set field_get field_set].
    apply Pos.eqb_neq in Fresh. rewrite Pos.eqb_sym, Fresh. reflexivity. }
  destruct (write_through _ _ _ _ _ _ _ _ Before (context_differs x f) Field Assign) as (L & First & Mid & Last).
  exists M, L, d, token. cbn zeta.
  split; [exact Passed|]. split; [exact D|]. split; [exact First|]. split; [exact Mid|].
  split; [exact (grow_retains beyond _ _ _ _ _ (enc_context ds (context_revision x)) Before Old eq_refl First)|].
  split; [exact Last|]. split; [exact End|]. split.
  - exact (grow_retains beyond _ _ _ _ _ (enc_context ds (Some token)) Before Old eq_refl Assign).
  - fold ds name. unfold is_lent. rewrite (kept_renamed (enc_context ds (Some token)) F_definitions name eq_refl Fresh).
    pose proof (proj1 (renewed_not_first beyond f Past)) as Later. apply Pos.eqb_neq in Later.
    fold name in Later. rewrite Later. reflexivity.
Qed.

Lemma commit_in_place : forall beyond x g f t, past_names kernel_names beyond ->
  lendable x g f -> is_loan x g f ->
  extends_in_place beyond x g f (Some (Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)))) ->
  committed beyond x g f t.
Proof.
  intros beyond x g f t Past H Loan.
  exact (commit_named _ _ _ _ _ Past H (lent_named _ _ _ Loan)).
Qed.

Definition define_start beyond x g := Running
  (at_caller beyond define_point [RLoc (reached_by x g); definition_argument x] Return) [] (store_before x).

(* Every prefix has a defined continuation, with the allocator failure
   on that same trace. The plain case keeps the registered postcondition. *)
Theorem define_every_place : forall beyond x g f, past_names kernel_names beyond ->
  lendable x g f -> f <> F_revision ->
  exists o, define_result beyond x g f o /\
    (forall t, is_loan x g f ->
      o = Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)) -> committed beyond x g f t) /\
    leads (host x) kernel_enter kernel_open
      (fun es => match o with Raised _ e => caused (host x) es e | _ => True end)
      (define_start beyond x g) (Stopped o).
Proof.
  intros beyond x g f Past H Name.
  destruct (define_evaluated beyond x g f H Name) as (d & o & Eval & W).
  exists o. split; [exact W|]. split.
  - intros t L ->. apply commit_in_place; try assumption.
    unfold define_result in W. unfold is_loan in L. now rewrite L in W.
  - eapply lent_ends with (d := d); [exact Eval|].
    unfold define_result in W. destruct (is_lent _ _), o; try exact I; try exact W; exact (proj1 W).
Qed.
