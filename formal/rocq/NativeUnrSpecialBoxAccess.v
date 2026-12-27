(* The Box commands reached by the source of check. An abstract
   Box holds an object directly. In the member interpreter it owns
   the slot in which that object lives. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSyntax NativeCxxPlatform NativeCxxMachine
  NativeCxxSemantics NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelOpenObjects NativeUnrTarget
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames
  NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialCode NativeUnrSpecialCopy
  NativeUnrSpecialContext NativeUnrSpecialAcceptanceStorage.
From CppL Require NativeUnrLibrary NativeUnrMachine NativeUnrSource NativeUnrRun NativeCxxLogic.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module A := NativeUnrMachine.
Module L := NativeUnrLibrary.
Module R := NativeUnrRun.
Module Text := NativeUnrSource.
From CppL Require Import NativeTypeAdmission.
(* Encodings handed to check before its gap walk. In particular a null
   child and a present child whose node is valueless are distinct. *)
Lemma inline_open_type : forall T, inline (enc_any_type T).
Proof.
  induction T using raw_type_ind'; unfold enc_any_type; cbn [enc_any_type_node]; unfold VValueless; encoded_parts.
Qed.
Lemma inline_open_term : forall t, inline (enc_any_term t).
Proof.
  induction t using any_term_ind'; unfold enc_any_term; cbn [enc_any_term_node]; unfold VValueless;
    try match goal with D : raw_type |- _ => pose proof (inline_open_type D) end; encoded_parts.
Qed.

Definition optional_box (P : option any_prop) :=
  match P with Some Q => box (enc_any_prop Q) | None => empty_box end.
Local Abbreviation stored v := (represents v (fun _ => True)).
Lemma optional_stored : forall o,
  in_box (fun P => represents (enc_any_prop P) proposition) o -> stored (optional_box o).
Proof.
  intros [P|] H.
  - eapply boxed_represents; [exact I|exact H].
  - intro h. exists 0, h, empty_box. split; [apply enlarged_refl; reflexivity|]. split; [exact I|].
    intro. apply LEmpty.
Qed.

Theorem represented_open_prop : forall P, represents (enc_any_prop P) proposition.
Proof.
  induction P as [T a b | T B IH | A B IHA IHB | A B IHA IHB | A B IHA IHB | | T B IH |] using any_prop_ind';
    unfold enc_any_prop at 1; cbn [enc_any_prop_node].
  { apply inline_represents.
    + pose proof (inline_open_type T). pose proof (inline_open_term a). pose proof (inline_open_term b). encoded_parts.
    + eexists _, _. split; [reflexivity|]. intros z Eq. discriminate Eq. }
  5: { apply inline_represents; [encoded_parts|exact falsity_proposition]. }
  6: { apply node_represents; [discriminate|]. apply inline_represents; [apply inline_plain; exact I|exact I]. }
  all: apply node_represents; [discriminate|]; apply two_members; try discriminate.
  all: first [apply inline_represents; [apply inline_open_type|exact I]
            | exact (optional_stored _ IH) | exact (optional_stored _ IHA) | exact (optional_stored _ IHB)].
Qed.

(* Reduce the four ordinary entries once, retaining the operations
   of the library, as SpecialCode does on the other machine. *)
Local Ltac read_box x :=
  let t := eval lazy -[L.into L.call_method L.pointee L.truthy L.copy L.obtain L.part
    member Text.dereference Text.truth Text.arrow Text.call_member
    Text.library_method L.initialize L.with_cell L.make_unique kernel_layout] in x in exact t.
Local Ltac seen_box := intros; lazy -[L.into L.call_method L.pointee L.truthy L.copy L.obtain L.part
    member Text.dereference Text.truth Text.arrow Text.call_member
    Text.library_method L.initialize L.with_cell L.make_unique kernel_layout]; reflexivity.
Definition ordinary_get := ltac:(read_box (fun p => R.kernel_enter 18%positive [RLoc p])).
Lemma ordinary_get_source : forall p, R.kernel_enter 18%positive [RLoc p] = ordinary_get p.
Proof. seen_box. Qed.
Definition ordinary_star := ltac:(read_box (fun p => R.kernel_enter 15%positive [RLoc p])).
Lemma ordinary_star_source : forall p, R.kernel_enter 15%positive [RLoc p] = ordinary_star p.
Proof. seen_box. Qed.
Definition ordinary_arrow := ltac:(read_box (fun p => R.kernel_enter 16%positive [RLoc p])).
Lemma ordinary_arrow_source : forall p, R.kernel_enter 16%positive [RLoc p] = ordinary_arrow p.
Proof. seen_box. Qed.
Definition ordinary_test := ltac:(read_box (fun p => R.kernel_enter 17%positive [RLoc p])).
Lemma ordinary_test_source : forall p, R.kernel_enter 17%positive [RLoc p] = ordinary_test p.
Proof. seen_box. Qed.

Local Abbreviation runs_on E := (A.comes E R.kernel_enter R.kernel_open).

Definition seen (E : platform) s (m : L.prog rv) (r : ending rv) := forall k K,
  runs_on E (A.Running (m k) K s)
    match r with Normal x => A.Running (k x) K s | Thrown e => A.Unwound e K s end.
Definition referred (q : option place) :=
  match q with None => Thrown InvalidBoxFailure | Some a => Normal (RLoc a) end.
Definition pointed (q : option place) :=
  match q with None => Thrown InvalidBoxFailure | Some a => Normal (RVal (VPtr (Some a))) end.
Definition points_to (M : list (nat * cell)) (o : option value) (q : option place) :=
  match o,q with None,None => True | Some v,Some a => fetch M a = Some v | _,_ => False end.

Ltac next_step := eapply A.comes_step; [intros; reflexivity|].
Ltac next_with F :=
  eapply A.comes_step; [intro; cbn [A.step]; match goal with
    | |- Some (A.perform _ _ _ _ ?c _ _) = _ => let d := eval hnf in c in change c with d
    end; cbn [A.perform]; rewrite F; reflexivity|].

Ltac next_part p c At Ready :=
  let f := constr:(F_own) in
  eapply A.comes_step; [intro; cbn [A.step]; match goal with
    | |- Some (A.perform _ _ _ _ ?cmd _ _) = _ => let d := eval hnf in cmd in change cmd with d
    end; cbn [A.perform];
    change (root (member p f)) with (root p); rewrite At;
    change (current (member p f) c) with (current p c); rewrite Ready; reflexivity|].

Lemma source_get : forall E s p o c,
  fetch (memory s) p = Some (enc_box o) ->
  lookup (root p) (memory s) = Some c -> current p c = true ->
  let q := option_map (fun _ => extend (generation c) (member p F_own) POwn) o in
  points_to (memory s) o q /\
  seen E s (Text.call 18%positive [RLoc p]) (referred q).
Proof.
  intros E s p o c F At Ready q.
  pose proof (NativeCxxLogic.fetch_member _ _ F_own _ (VUniq o) F eq_refl) as U.
  split.
  - destruct o; [eapply NativeCxxLogic.fetch_extend; [exact At|exact U|reflexivity]|exact I].
  - intros k K. next_step. rewrite ordinary_get_source. next_with U.
    destruct o as [v|].
    + next_with U. next_with U.
      next_part p c At Ready.
      eapply A.comes_one. intros. reflexivity.
    + next_step. eapply A.comes_one. intros. reflexivity.
Qed.

Ltac finish_call Get :=
  match goal with
  | |- A.comes _ _ _ (A.Running ?c ?K _) _ =>
    let d := eval hnf in c in
    lazymatch d with
    | A.Invoke _ _ ?k => eapply A.comes_trans; [exact (Get k K)|]
    end
  end.

Definition ordinary_access E s p q :=
  seen E s (Text.call 18%positive [RLoc p]) (referred q) /\
  seen E s (Text.dereference (stars kernel_tables) (RLoc p)) (referred q) /\
  seen E s (Text.arrow (arrows kernel_tables) (RLoc p)) (referred q) /\
  seen E s (Text.call 16%positive [RLoc p]) (pointed q) /\
  seen E s (Text.call_member C_Box 17%positive (RLoc p) []) (Normal (RVal (VPtr q))).

Lemma source_reads : forall E s p o, fetch (memory s) p = Some (enc_box o) ->
  exists q, points_to (memory s) o q /\ ordinary_access E s p q.
Proof.
  intros E s p o F.
  destruct (lookup (root p) (memory s)) as [c|] eqn:At; [|unfold fetch in F; rewrite At in F; discriminate].
  assert (Ready : current p c = true).
  { unfold fetch in F. rewrite At in F. destruct (current p c); congruence. }
  destruct (source_get E s p o c F At Ready) as [L Get].
  set (q := option_map (fun _ : value => extend (generation c) (member p F_own) POwn) o) in *.
  exists q. split; [exact L|]. split; [exact Get|].
  assert (Arrow : seen E s (Text.call 16%positive [RLoc p]) (pointed q)).
  { intros k K. next_step. rewrite ordinary_arrow_source. next_with F.
    finish_call Get. destruct q; eapply A.comes_one; intros; reflexivity. }
  split.
  - intros k K. next_with F. next_step. rewrite ordinary_star_source. next_with F.
    finish_call Get. destruct q; eapply A.comes_one; intros; reflexivity.
  - split; [|split; [exact Arrow|]].
    + intros k K. next_with F. finish_call Arrow. destruct q; apply A.Arrived; exact I.
    + intros k K. next_with F. next_step. rewrite ordinary_test_source. next_step.
      pose proof (NativeCxxLogic.fetch_member _ _ F_own _ (VUniq o) F eq_refl) as U.
      next_with U. destruct o.
      * next_part p c At Ready. next_step. eapply A.comes_one. intros. reflexivity.
      * next_step. eapply A.comes_one. intros. reflexivity.
Qed.

(* The physical commands share one ownership map. A reference to the
   object inside the abstract owner corresponds to the slot with the
   same object in the separate block store. *)
Definition physical_access E h l (a : option place) :=
  let runs i r := twp E kernel_special (call false of_any i [HLoc l]) h
    (fun ns t x => ns = [] /\ t = h /\ x = r) in
  let loc := match a with None => Thrown InvalidBoxFailure | Some r => Normal (HLoc (Slot r)) end in
  runs 18%positive loc /\ runs 15%positive loc /\
  runs 16%positive (match a with None => Thrown InvalidBoxFailure
                   | Some r => Normal (HVal (VPtr (Some r))) end) /\
  runs 17%positive (Normal (HVal (VPtr a))).

Lemma physical_reads : forall E h l a, settled_at h l (box_of (option_map (fun r => VPtr (Some r)) a)) ->
  physical_access E h l a.
Proof.
  intros E h l a S. assert (H : held (option_map (fun r => VPtr (Some r)) a)).
  { destruct a; [right; eexists|left]; reflexivity. }
  pose proof (get_does E false of_any _ _ _ S H) as G.
  pose proof (star_does E false of_any _ _ _ S H) as D.
  pose proof (arrow_does E false of_any _ _ _ S H) as A.
  pose proof (get_if_does E false of_any _ _ _ S H) as N.
  destruct a; unfold physical_access; repeat split; apply member_called;
    first [reflexivity|exact G|exact D|exact A|exact N].
Qed.

Definition matching_access E s p o h l A points :=
  exists q a, ordinary_access E s p q /\ physical_access E h l a /\
  match o,q,a with
  | None,None,None => A = []
  | Some v,Some u,Some r =>
      exists y B, A = root r :: B /\ fetch (memory s) u = Some v /\
        settled_at h (Slot r) y /\ stands points (memory (blocks h)) v y B
  | _,_,_ => False
  end.

Theorem dispatch : forall E s p o h l w A points,
  fetch (memory s) p = Some (enc_box o) ->
  settled_at h l w -> stands points (memory (blocks h)) (enc_box o) w A ->
  matching_access E s p o h l A points.
Proof.
  intros E s p o h l w A points F S B.
  destruct (source_reads E s p o F) as (q & Link & Runs).
  destruct w as [| | |c fs| | | | | | | | | | | | | | | | |]; try contradiction.
  destruct o as [v|].
  - destruct B as (<- & _ & _ & a & g & y & Y & -> & -> & Get & St).
    destruct q as [q|]; [|contradiction].
    exists (Some q), (Some (at_cell a)). split; [exact Runs|]. split; [apply physical_reads; exact S|].
    exists y,Y. exact (conj eq_refl (conj Link (conj (settled_slot _ _ _ _ Get) St))).
  - destruct B as (<- & _ & -> & ->). destruct q as [q|]; [contradiction|].
    exists None, None. split; [exact Runs|]. split; [apply physical_reads; exact S|reflexivity].
Qed.

(* No assumptions on input shape, location or allocator. The receiver
   may be nested at any depth in the caller's store. Its physical
   representation is stored in a fresh automatic, with the original
   client clock and the entire previous block store intact. *)
Theorem open_box_access : forall o h, exists n t w,
  enlarged n h t /\ (numbered h -> numbered t) /\
  forall points, stands points (memory (blocks t)) (optional_box o) w (seq (next (blocks h)) n) /\
  forall E s p, fetch (memory s) p = Some (optional_box o) ->
    matching_access E s p (option_map enc_any_prop o) (pushed w t) (newest t) (seq (next (blocks h)) n) points.
Proof.
  intros o h. assert (S : stored (optional_box o)).
  { apply optional_stored. destruct o; [apply represented_open_prop|exact I]. }
  destruct (S h) as (n & t & w & G & _ & L).
  exists n,t,w. split; [exact G|]. split; [exact (numbered_enlarged _ _ _ G)|].
  intro points. pose proof (lies_stands _ _ _ _ _ (L points)) as B.
  split; [exact B|]. intros E s p F.
  eapply dispatch; [destruct o; exact F|apply settled_newest|destruct o; exact B].
Qed.
