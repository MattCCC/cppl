(* Reduce the client checks to accesses that may really involve a
   buffer. In particular construction and destruction obtain their
   permissions from the prefix, not from a well-typed ambient heap. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeKernelProgram
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrPlatforms NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferCalls NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferInput NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings
  NativeUnrBufferStatements.
From CppL Require NativeUnrRun NativeUnrKernelMembers.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation begins := (mark_begins marks).
Local Abbreviation member_of := (mark_member marks).

Lemma new_borrow : forall base G j args k K s,
  history base G (Running (Invoke j args k) K s) -> begins j = true -> borrows G j args s.
Proof.
  intros base G j args k K s H B.
  destruct (no_reuse _ _ _ _ _ _ _ H B) as (p & -> & _ & Whole & [_ Lt] & Free).
  exists (fun _ _ => O.Shared), (fun _ => True), []. split; [|reflexivity].
  unfold O.ok_call. rewrite B. exists p. exact (conj eq_refl (conj Whole (conj Lt Free))).
Qed.

Lemma single_borrow : forall G j p s, member_of j = true -> root p < next s ->
  borrows G j [RLoc p] s.
Proof.
  intros G j p s M Lt.
  exists (fun _ _ => O.Shared), (fun _ => True), []. split; [|reflexivity].
  unfold O.ok_call. rewrite (member_not_new _ M), M.
  exists (RLoc p), []. split; [reflexivity|]. split; [|exact I].
  destruct (O.wholeb p) eqn:Whole.
  - left. exists p. split; [reflexivity|]. split; [apply O.wholeb_whole; exact Whole|].
    split; [exact Lt|intros []].
  - right. split; [cbn [O.cell_of]; rewrite Whole; reflexivity|].
    split; [exact Lt|]. intro W. rewrite (proj2 (O.wholeb_whole _) W) in Whole. discriminate.
Qed.

Lemma live_bound : forall base G p k K s, history base G (Running (Invoke 88 [RLoc p] k) K s) ->
  root p < next s.
Proof.
  intros base G p k K s [((Stack & Align & Bound & _) & fresh & (_ & End & _) & _) _].
  destruct (live_slot _ _ _ Align (End eq_refl _ eq_refl)) as [cl L].
  exact (Bound _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ L))).
Qed.

(* For calls with no other operands, only the receiver's name matters.
   The prefix already bounds caller cells, all held names and the slot
   of a destructor. *)
Definition argument_check base G j args s :=
  match args with
  | [RLoc p] => j <> 88%positive -> base <= root p -> ~ In (root p) (O.objects G) -> root p < next s
  | _ => borrows G j args s
  end.

Definition client_check base G x :=
  match x with
  | Running (Load p _) _ _ | Running (Peek p _) _ _ | Running (Write _ p _ _) _ _ =>
      base <= root p -> permitted G x
  | Running (Invoke j args _) _ s => member_of j = true -> argument_check base G j args s
  | _ => True
  end.

Lemma client_permits : forall base G x, history base G x -> client_check base G x -> permitted G x.
Proof.
  intros base G [c K s| |] H C; [|exact I|exact I].
  destruct (proj2 (proj2 H)) as [[Bad|Bad]|[Now Held]]; try discriminate Bad.
  cbn [clock_of] in Now, Held. destruct c; try exact I.
  - destruct (le_lt_dec base (root p)); [apply C; assumption|].
    split; [cbn [O.bound]; lia|]. intros _ I. specialize (Held _ I). lia.
  - destruct (le_lt_dec base (root p)); [apply C; assumption|].
    split; [cbn [O.bound]; lia|]. intros _ I. specialize (Held _ I). lia.
  - intros I. exact (C (proj1 (Held _ I)) I).
  - intros [B|M]; [exact (new_borrow _ _ _ _ _ _ _ H B)|].
    specialize (C M). destruct args as [|[v|p|p] [|a rest]]; try exact C.
    apply single_borrow; [exact M|]. destruct (Pos.eq_dec i 88) as [->|Other].
    + exact (live_bound _ _ _ _ _ _ H).
    + destruct (le_lt_dec base (root p)) as [Lo|Lo]; [|lia].
      destruct (in_dec Nat.eq_dec (root p) (O.objects G)) as [I|I];
        [exact (proj2 (Held _ I))|exact (C Other Lo I)].
Qed.

Definition client_sites := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> history (next (store_at i)) G (snd d) ->
  lambda_checked (snd d) /\ client_check (next (store_at i)) G (snd d).

Lemma checked_entry : forall G x, lambda_checked x -> permitted G x -> entry x.
Proof.
  intros G x L P.
  pose proof (body_checked _ (libraries_checked _ (source_checked eq_refl captured_functions _ L))) as Code.
  destruct x as [c K s| |]; try exact I. destruct c; cbn [entry]; try exact I.
  all: cbn [scoped_body] in Code.
  - split; [exact Code|]. intros M a R. exact (borrowed_before _ _ _ _ _ (P (or_intror M)) M R).
  - exact Code.
Qed.

Theorem prefix_at_clients : client_sites -> forall i G d,
  owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> history (next (store_at i)) G (snd d).
Proof.
  intros Sites i G d Ow Fit. apply history_prefix; [exact Ow|].
  intros H y Le Prefix. destruct (Sites i H y Ow Fit Le Prefix) as [L C].
  exact (checked_entry _ _ L (client_permits _ _ _ Prefix C)).
Qed.

Theorem clients_checked : client_sites -> use_sites.
Proof.
  intros Sites i G d Ow Fit Le.
  pose proof (prefix_at_clients Sites i G d Ow Fit Le) as Prefix.
  destruct (Sites i G d Ow Fit Le Prefix) as [L C].
  exact (conj L (client_permits _ _ _ Prefix C)).
Qed.

Lemma location_bound : forall G j p s, member_of j = true -> borrows G j [RLoc p] s ->
  root p < next s.
Proof.
  intros G j p s M (takes & good & lax & Call & _).
  unfold O.ok_call in Call. rewrite (member_not_new _ M), M in Call.
  destruct Call as (r & rs & E & Obj & _). injection E as <- <-.
  destruct Obj as [(q & E & _ & Lt & _)|[_ Arg]].
  - injection E as <-. exact Lt.
  - destruct (takes j 0).
    + exact (proj1 (proj2 Arg)).
    + exact (proj1 Arg).
    + exact (proj1 (proj1 Arg)).
    + exact (proj1 (proj1 Arg)).
Qed.

(* No extra obligations were introduced by checking a prefix before
   the next step. The two client contracts imply one another. *)
Theorem same_clients : client_sites <-> use_sites.
Proof.
  split; [apply clients_checked|].
  intros Sites i G d Ow Fit Le _. destruct (Sites i G d Ow Fit Le) as [L P].
  split; [exact L|]. destruct (snd d) as [c K s| |]; try exact I.
  destruct c; try exact I.
  - intro. exact P.
  - intro. exact P.
  - intro. exact P.
  - intro M. specialize (P (or_intror M)).
    destruct args as [|[v|p|p] [|a rest]]; try exact P.
    intros _ _ _. exact (location_bound _ _ _ _ M P).
Qed.

Theorem clients_stay : client_sites -> reserve_origin -> stays.
Proof. intro Sites. exact (stays_at_sites (clients_checked Sites)). Qed.

Theorem after_clients : client_sites -> reserve_origin -> m7 host.
Proof. intro Sites. exact (after_statements (clients_checked Sites)). Qed.
