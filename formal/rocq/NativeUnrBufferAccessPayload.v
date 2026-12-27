(* The encoder supplies arbitrary argument subobjects, including gaps.
   Exclude maps and braced lists at their actual projections. Copies keep
   those projections, and a move can erase a path or move its payload. *)
From Stdlib Require Import List Arith Bool ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxMachine
  NativeCxxOperands NativeCxxHeapLogic
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeKernelSelectorReplacement NativeKernelPathReplacement
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferRoots
  NativeUnrBufferUnwind NativeUnrBufferCountOrigin NativeUnrBufferGeneration NativeUnrBufferRecovery
  NativeUnrBufferRepairShape NativeUnrBufferStoreSites NativeUnrBufferMoveView
  NativeUnrBufferPlacement NativeUnrBufferDamage NativeUnrBufferExchangeRoots
  NativeUnrBufferProjections NativeUnrBufferReview NativeUnrBufferStructural
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps
  NativeUnrBufferAccessGrant NativeUnrBufferAccessMembers.
From CppL Require NativeUnrBufferFactPath NativeUnrBufferSelected NativeUnrLibrary.
From CppL Require Import NativeUnrBufferAccessSubscript.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition payload_node v :=
  match v with VInit _ | VMap _ _ _ _ => false | _ => true end.
Definition payload v :=
  forall route w, path_get route v = Some w -> payload_node w = true.

Lemma payload_part : forall route v w, path_get route v = Some w -> payload v -> payload w.
Proof.
  intros * Get Tree suffix x Inner. apply (Tree (route ++ suffix)).
  now rewrite path_get_app, Get.
Qed.

Lemma payload_move : forall v, payload_node v = true -> payload_node (moved_from v) = true.
Proof.
  intros v Good. destruct v; try discriminate Good; try reflexivity.
  cbn [moved_from]. destruct (Pos.eqb _ _); reflexivity.
Qed.

Lemma moved_payload : forall v, payload v -> payload (moved_from v).
Proof.
  intros v Tree route w Seen.
  destruct (moved_projection _ _ _ Seen) as (x & Read & ->).
  exact (payload_move _ (Tree _ _ Read)).
Qed.

Lemma payload_parent : forall st v x y u, step_get st v = Some x ->
  step_set st y v = Some u -> payload_node v = payload_node u.
Proof.
  intros * Read Put. destruct st, v; try discriminate Read.
  all: try solve [destruct (row_replacement _ _ _ _ _ _ _ Put) as
    (? & ? & ? & ? & ? & ? & _ & -> & _); reflexivity].
  all: cbn [step_set] in Put;
    repeat match type of Put with
    | option_map _ ?r = _ => destruct r; cbn [option_map] in Put
    | context [match ?r with _ => _ end] => destruct r
    end; try discriminate Put; now injection Put as <-.
Qed.

(* A nonstructural store can have a scalar result or leave the moved
   value. The row case uses the canonical pair actually read there. *)
Lemma payload_replacement : forall path old w v u,
  changed old false w -> path_get path v = Some old -> path_set path w v = Some u ->
  forall q, qualifies payload_node (path_get q v) = true ->
    qualifies payload_node (path_get q u) = true.
Proof.
  induction path as [|st tail IH]; intros old w v u Op Get Put q Good.
  - injection Get as ->. injection Put as <-.
    destruct (nonstructural _ _ Op) as [[Leaf _]|[_ ->]].
    + destruct q as [|a rest]; [destruct w; try discriminate Leaf; reflexivity|].
      cbn [path_get]. now rewrite (leaf_step _ Leaf).
    + destruct (path_get q (moved_from old)) as [z|] eqn:Read; [|reflexivity].
      destruct (moved_projection _ _ _ Read) as (x & Seen & ->).
      rewrite Seen in Good. exact (payload_move _ Good).
  - apply path_write_parts in Put as (x & y & Read & Sub & Put).
    cbn [path_get] in Get. rewrite Read in Get.
    destruct q as [|a rest].
    + exact (eq_trans (eq_sym (payload_parent _ _ _ _ _ Read Put)) Good).
    + cbn [path_get] in Good |- *. destruct (step_same a st) eqn:Test.
      * apply step_same_iff in Test. subst a. rewrite Read in Good.
        assert (Again : step_get st u = Some y).
        { destruct tail as [|b suffix].
          - injection Get as <-. injection Sub as <-. rewrite (selector_readback _ _ _ _ Put).
            destruct st; try reflexivity.
            destruct (selector_row_shape _ _ _ Read) as (l & r & ->).
            destruct (nonstructural _ _ Op) as [[Leaf _]|[_ ->]]; [|reflexivity].
            destruct w; try discriminate Leaf; reflexivity.
          - exact (written_child _ _ _ (b::suffix) _ _ _ ltac:(discriminate) Read Sub Put). }
        rewrite Again. exact (IH _ _ _ _ Op Get Sub _ Good).
      * rewrite (selector_sibling _ _ _ _ Put a); [exact Good|].
        intro Eq. apply step_same_iff in Eq. congruence.
Qed.

Lemma input_replacement : forall i G sigma K s p w k q N,
  checking i -> owed i -> led i G (sigma,Running (Write false p w k) K s) ->
  argument_slot i q -> root p = root q -> assign false (memory s) p w = Some N ->
  qualifies payload_node (fetch (memory s) q) = true ->
  qualifies payload_node (fetch N q) = true.
Proof.
  intros * Check Ow Run Slot Root Put Before.
  destruct (qualifies payload_node (fetch N q)) eqn:After; [reflexivity|].
  assert (Diff : ~ extends (memory s) N).
  { intro Ext. unfold assign in Put. destruct (lookup _ _) as [old|] eqn:Here; [|discriminate].
    unfold fetch in Before,After. rewrite <- Root, Here in Before.
    rewrite <- Root, (Ext _ _ Here) in After. congruence. }
  assert (Low : root p < next (placed i)) by (rewrite Root; exact (argument_clock _ _ Check Ow Slot)).
  destruct (older_replacement _ _ _ _ _ _ _ _ _ Check Ow Run Low Put Diff) as (old & Read & Op).
  unfold assign in Put. unfold fetch in Before,After,Read. rewrite <- Root in Before,After.
  destruct (lookup (root p) (memory s)) as [[g v]|] eqn:Here; [|discriminate Put].
  destruct (current p _); [|discriminate Put]. cbn [contents] in Put,Read.
  destruct (path_set _ _ _) as [u|] eqn:At; [|discriminate]. injection Put as <-.
  rewrite (lookup_update_same _ _ _ _ Here) in After.
  unfold current in Before,After. cbn [contents generation] in Before,After.
  destruct (match version q with Some h => Nat.eqb h g | None => true end); [|discriminate After].
  rewrite (payload_replacement _ _ _ _ _ Op Read At _ Before) in After. discriminate.
Qed.

Lemma transferred_node : forall i G sigma c K s q v, checking i -> owed i ->
  led i G (sigma,Running c K s) -> argument_slot i q ->
  (forall z, fetch (memory (placed i)) q = Some z -> payload_node z = true) ->
  fetch (memory s) q = Some v -> payload_node v = true.
Proof.
  intros * Check Ow Run Slot Initial Read.
  destruct (placement_cut _ _ _ Check Ow Run) as [Early|(H & tau & f & J & Start & Path)].
  - exact (Initial _ (fetch_extends _ _ _ _ Read (Early s eq_refl))).
  - destruct (payload_node v) eqn:End; [reflexivity|].
    assert (Good : qualifies payload_node (fetch (memory (placed i)) q) = true).
    { destruct (fetch (memory (placed i)) q) as [w|]; [exact (Initial _ eq_refl)|reflexivity]. }
    assert (Lost : qualifies payload_node (fetch (memory s) q) = false) by (now rewrite Read).
    destruct (first_loss _ (advances i) (holds_at q payload_node) _ _ Path Good Lost)
      as (u & y & Earlier & Before & Edge & After & _).
    pose proof (argument_clock _ _ Check Ow Slot) as Low.
    destruct (suffix_later _ _ _ Check Ow (followed_before _ _ _ _ _ Earlier) Start) as [Le Later].
    destruct (loss_edge _ _ _ _ _ Check Ow Le (Nat.lt_le_trans _ _ _ Low (O.later_bound _ _ Later))
      Low Edge Before After) as (G' & sigma' & p & r & k & K' & s' & N & -> & -> & Root & Put).
    exact (eq_trans (eq_sym After) (input_replacement _ _ _ _ _ _ _ _ _ _ Check Ow Le Slot Root Put Before)).
Qed.

Lemma slot_extends : forall i p suffix, argument_slot i p ->
  argument_slot i (Place (root p) (version p) (NativeCxxValue.path p ++ suffix)).
Proof.
  intros * Slot. eapply NativeUnrBufferSelected.projected_slot; [exact Slot|].
  split; [reflexivity|now exists suffix].
Qed.

Lemma payload_entry : forall i q v, checking i -> owed i -> argument_slot i q ->
  fetch (memory (placed i)) q = Some v -> payload_node v = true.
Proof.
  intros * Check Ow Slot Get.
  destruct (NativeUnrBufferFactPath.checked_slot true _ _ _ _ Check Ow Slot
    (original_placed _ _ Check Ow (argument_clock _ _ Check Ow Slot)) Get) as [Tree _].
  pose proof (Tree _ (O.nodes_self _)) as Good.
  destruct v; try reflexivity; contradiction.
Qed.

Theorem argument_payload : forall i G sigma c K s p v, checking i -> owed i ->
  led i G (sigma,Running c K s) -> argument_slot i p ->
  fetch (memory s) p = Some v -> payload v.
Proof.
  intros * Check Ow Run Slot Get route w Read.
  pose proof (slot_extends i p route Slot) as Target.
  refine (transferred_node _ _ _ _ _ _ _ _ Check Ow Run Target
    (fun z => payload_entry _ _ z Check Ow Target) _).
  unfold fetch in Get |- *. cbn [root NativeCxxValue.path].
  destruct (lookup _ _) as [cl|]; [|discriminate Get].
  unfold current in Get |- *. cbn [version].
  destruct (match version p with Some g => Nat.eqb g (generation cl) | None => true end);
    [|discriminate Get]. now rewrite path_get_app, Get.
Qed.

(* RClass only constructs an object from a braced list. Every successful
   conversion of a payload is therefore the original object. *)
Lemma payload_class : forall layout n c v w, payload v ->
  coerce layout n (RClass c) v = Some w -> payload w.
Proof.
  intros layout [|n] c v w Tree Convert; [discriminate Convert|].
  pose proof (Tree [] _ eq_refl) as Head.
  destruct v; try discriminate Head; try discriminate Convert.
  cbn [coerce has_type] in Convert. destruct (Pos.eqb _ _);
    [now injection Convert as <-|discriminate Convert].
Qed.

(* For the offending push, a location in the original arguments or
   the by-value installation is impossible, even after key evaluation. *)
Theorem map_operand : forall z i a, checking i -> owed i -> row_map z i a ->
  exists G sigma p j r k K s cl xs v fs f rest o t u rows,
    led i G (sigma,Running (Invoke j [RLoc p;r] k) K s) /\
    follows i (G,(sigma,Running (Invoke j [RLoc p;r] k) K s)) z /\
    object_place G p /\ root p = a /\
    (j = 96%positive \/ j = 97%positive) /\
    fetch (memory s) p = Some (VVec (RClass cl) xs) /\
    read_operand (memory s) r v /\
    coerce kernel_layout conversion_depth (RClass cl) v = Some (VObj cl fs) /\
    path_get (PField f :: rest) (VObj cl fs) = Some (VMap o t u rows) /\
    ~ payload v /\
    (r = RVal v \/ exists q, r = RLoc q /\ ~ O.whole q /\ ~ argument_slot i q).
Proof.
  intros * Check Ow Bad.
  destruct (row_map_source _ _ _ Bad) as
    (G & sigma & p & j & r & k & K & s & cl & xs & v & fs & f & rest & o & t & u & rows &
     Run & Walk & Object & Root & Push & Safe & Fetch & Input & Convert & Table & _).
  assert (No : ~ payload v).
  { intro Tree. pose proof (payload_class _ _ _ _ _ Tree Convert _ _ Table) as Impossible. discriminate. }
  exists G,sigma,p,j,r,k,K,s,cl,xs,v,fs,f,rest,o,t,u,rows.
  refine (conj Run (conj Walk (conj Object (conj Root (conj Push (conj Fetch
    (conj Input (conj Convert (conj Table (conj No _)))))))))).
  destruct r as [y|q|q]; [left; cbn [read_operand] in Input; now subst v|right|contradiction].
  exists q. split; [reflexivity|]. split; [exact Safe|].
  intro Slot. exact (No (argument_payload _ _ _ _ _ _ _ _ Check Ow Run Slot Input)).
Qed.

Section Push.
Context {refs : reference_policy} {track : route}.
Variable z : O.ghost * drawing.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation results := (permitted_value i a).
Local Abbreviation inside := (under z i a n).

Lemma input_load : forall p K q k, read_place i a q -> argument_slot i q ->
  (forall v, results v -> payload v -> inside p K (k v)) -> inside p K (Load q k).
Proof.
  intros * [Seen Plain] Slot Next. apply under_step;
    [intros r [-> Whole]; right; exact (Plain Whole)|intro; exact I|].
  intros * Try Away Step Grant. cbn [perform] in Step.
  destruct (fetch (memory s) q) as [v|] eqn:Get; [|injection Step as _ <-; apply no_stop].
  destruct Try as (Check & Ow & _ & _ & Run & Heap & _).
  pose proof (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap Seen Get) as Good.
  pose proof (argument_payload _ _ _ _ _ _ _ _ Check Ow Run Slot Get) as Tree.
  destruct v; injection Step as _ <-; first [apply no_stop|exact (Next _ Good Tree s G sigma Grant)].
Qed.

(* The actual marked library program copies a location before running
   the class conversion. Reuse its acquisition and exception proof. *)
Theorem push_payload : forall p K cl r k, NativeUnrBufferDistance.catches i a n K ->
  permitted_result i a r ->
  (match r with RVal v => payload v | RLoc q => argument_slot i q | RMove _ => False end) ->
  (forall v, results v -> payload v -> inside p K (k v)) ->
  inside p K (NativeUnrLibrary.into kernel_layout (RClass cl) r k).
Proof.
  intros * Catch Good Source Next.
  assert (Init : forall v, results v -> payload v ->
    inside p K (NativeUnrLibrary.initialize kernel_layout (RClass cl) v k)).
  { intros * V Tree. cbn [NativeUnrLibrary.initialize].
    destruct (coerce _ _ _ _) as [w|] eqn:Convert.
    - exact (Next w (permitted_conversion _ _ _ _ _ _ Convert V)
        (payload_class _ _ _ _ _ Tree Convert)).
    - apply under_safe, protect_fault. }
  destruct r as [v|q|q]; [exact (Init v Good Source)| |contradiction].
  apply input_load; [exact Good|exact Source|].
  intros v V Tree. apply copy_inside; [exact Catch|exact (Init v V Tree)].
Qed.
End Push.
