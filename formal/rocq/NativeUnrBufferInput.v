(* The reserve in check_under takes its count from the caller's
   ArithmeticFacts. No size constraint on unrelated stack cells is needed.
   In particular the input may have a gap anywhere in its evidence. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxInteger NativeCxxSemantics NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation
  NativeKernelProgram NativeKernelOpenObjects NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelSourceDispatch
  NativeKernelOpenCaller KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferLogic NativeUnrBufferContracts
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint
  NativeUnrBufferStack.
From CppL Require NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition fits_elements (E : platform) t n :=
  (Z.of_nat n * object_size E t <= difference_max)%Z.

Lemma represented_sizes : forall E under v, representable E under v -> O.sized (fits_elements E) v.
Proof.
  intros E under. apply (value_parts (fun v => representable E under v -> O.sized (fits_elements E) v)).
  - intros c fs IH R. apply O.every_obj; [exact I|].
    induction IH as [|[f w] fs F H IH]; [constructor|].
    destruct R as [W R]. constructor; [exact (F W)|exact (IH R)].
  - intros t xs IH [B R]. apply O.every_vec; [exact B|]. clear B.
    induction IH as [|w xs F H IH]; [constructor|].
    destruct R as [W R]. constructor; [exact (F W)|exact (IH R)].
  - intros t w IH R x [<-|H]; [exact I|exact (IH R x H)].
  - intros t e g w IH R x [<-|H]; [exact I|exact (IH R x H)].
  - intros j w IH R x [<-|H]; [exact I|exact (IH R x H)].
  - intros w IH R x [<-|H]; [exact I|exact (IH R x H)].
  - intros o k w rs IH [_ R] x [<-|H]; [exact I|].
    induction IH as [|[a b] rs [A B] _ IH]; [contradiction|].
    destruct R as [Ra [Rb R]]. cbn [flat_map fst snd] in H.
    apply in_app_or in H as [H|H]; [|exact (IH R H)].
    apply in_app_or in H as [H|H]; [exact (A Ra x H)|exact (B Rb x H)].
  - intros xs [].
  - intros w [].
  - intros [k z|e z|s| | |t [v|]| | | |[v|]|o| |p|p|p f c|p i|c| | | |k];
      try exact I; intros _ x [<-|[]]; exact I.
Qed.

Definition evidence_of (i : invocation) :=
  match i with
  | Check c _ => Some (enc_evid (evidence c))
  | CheckGap c _ => Some (enc_any_evid (open_evidence c))
  | _ => None
  end.

Theorem evidence_sizes : forall i v, owed i -> evidence_of i = Some v ->
  O.sized (fits_elements (environment i)) v.
Proof.
  intros [c im|x|c im|x] v Ow Eq; try discriminate; injection Eq as <-.
  - destruct (caller_supplied c im (proj1 Ow)) as (_ & _ & _ & _ & _ & _ & _ & Ev & _).
    exact (represented_sizes _ _ _ (Forall_inv (native_representable _ _ _ _ Ev))).
  - destruct (open_caller_supplied c im (proj1 Ow)) as (_ & _ & _ & _ & _ & _ & _ & Ev & _).
    exact (represented_sizes _ _ _ (Forall_inv (native_representable _ _ _ _ Ev))).
Qed.

Lemma fact_part : In (RClass C_Proposition) (kernel_parts C_ArithmeticFact).
Proof.
  destruct fact_has_proposition as (f & p & F & P & H).
  change (Some C_ArithmeticFact = Some f) in F.
  change (Some C_Proposition = Some p) in P.
  injection F as <-. injection P as <-. exact H.
Qed.

Definition fact_count (i : invocation) (t : rty) (z : Z) :=
  t = RClass C_Proposition /\
  exists v xs, evidence_of i = Some v /\ In (VVec (RClass C_ArithmeticFact) xs) (O.nodes v) /\
    z = Z.of_nat (List.length xs).

Theorem reserve_room : forall i t z, owed i -> fact_count i t z ->
  roomy (environment i) t (convert (KU 64) z) = true.
Proof.
  intros i t z Ow [-> (v & xs & Ev & Node & ->)].
  pose proof (evidence_sizes _ _ Ow Ev _ Node) as Bound.
  change (fits_elements (environment i) (RClass C_ArithmeticFact) (List.length xs)) in Bound.
  rewrite (convert_size _ (fits_word _ _ _ Bound)).
  exact (roomy_by _ _ _ _ fact_part Bound).
Qed.

(* Only a data-flow obligation remains at the reserve site: the element
   type and the origin of its argument. Both are properties of the
   abstract caller, independent of capacity and of the allocator. *)
Definition reserve_origin := forall i sigma G p n k K s t xs z,
  owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) -> object_place G p ->
  fetch (memory s) p = Some (VVec t xs) -> asks_for s n z -> fact_count i t z.

Lemma reserve_number : forall i mk, Marks.mark_at marks i = Some mk ->
  Marks.mark_role mk = Marks.Method "reserve" -> i = 95%positive.
Proof.
  intros i mk Mk R. apply marked_in in Mk. unfold mark_table in Mk. cbn [In] in Mk.
  repeat (destruct Mk as [Mk|Mk]; [injection Mk as <- <- | ]); try contradiction; try discriminate; reflexivity.
Qed.

(* Accesses and calls are checked in the world of the current stack.
   The rest of the store need not satisfy a global typing hypothesis.
   In particular the caller of define may have irrelevant cells. *)
Definition borrows (G : O.ghost) (i : positive) (args : list rv) (s : state) :=
  exists takes good lax,
    O.ok_call (Marks.mark_begins marks) (Marks.mark_member marks) takes good
      (O.World (next s) (O.objects G) lax) i args /\
    (forall mk, Marks.mark_at marks i = Some mk ->
      Marks.mark_role mk = Marks.Method "push_back" -> takes i 1 = O.Shared).

Definition permitted (G : O.ghost) (x : config) :=
  match x with
  | Running (Load p _) _ s | Running (Peek p _) _ s =>
      O.ok_place (O.World (next s) (O.objects G) []) (O.grant G) p
  | Running (Write _ p _ _) _ _ => In (root p) (O.objects G) -> O.grant G = Some (root p)
  | Running (Invoke i args _) _ s =>
      Marks.mark_begins marks i = true \/ Marks.mark_member marks i = true -> borrows G i args s
  | _ => True
  end.

(* Project just what this host observes from a typing derivation. Modes
   lower on the stack, lax names and unrelated values are immaterial. *)
Lemma clean_permits : forall takes gives admits fine accepts yields good H G x,
  (forall j mk, Marks.mark_at marks j = Some mk ->
   Marks.mark_role mk = Marks.Method "push_back" -> takes j 1 = O.Shared) ->
  O.objects H = O.objects G -> O.grant H = O.grant G ->
  O.clean (Marks.mark_begins marks) (Marks.mark_member marks)
    takes gives admits fine accepts yields good H x -> permitted G x.
Proof.
  intros takes gives admits fine accepts yields good H G [c K s| |] Modes Ob Gr Cl;
    [|exact I|exact I]. destruct c; try exact I.
  - destruct Cl as [l T]. inversion T; subst.
    match goal with C : O.ok_cmd _ _ _ _ _ _ _ _ _ _ _ _ (Load _ _) |- _ =>
      pose proof (O.ok_load_place _ _ _ _ _ _ _ _ _ _ _ _ _ _ C) as Place end.
    unfold permitted, O.ok_place. cbn [O.bound O.held]. rewrite <- Ob, <- Gr.
    match goal with S : O.ok_store _ _ _ |- _ => rewrite (proj1 S) end. exact Place.
  - destruct Cl as [l T]. inversion T; subst.
    match goal with C : O.ok_cmd _ _ _ _ _ _ _ _ _ _ _ _ (Peek _ _) |- _ =>
      pose proof (O.ok_peek_place _ _ _ _ _ _ _ _ _ _ _ _ _ _ C) as Place end.
    unfold permitted, O.ok_place. cbn [O.bound O.held]. rewrite <- Ob, <- Gr.
    match goal with S : O.ok_store _ _ _ |- _ => rewrite (proj1 S) end. exact Place.
  - cbn [permitted]. rewrite <- Ob, <- Gr. intros I.
    destruct Cl as [l T]. inversion T; subst.
    match goal with C : O.ok_cmd _ _ _ _ _ _ _ _ _ _ _ _ (Write _ _ _ _) |- _ =>
      exact (O.ok_write_held _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C I) end.
  - intros _. destruct (O.clean_admits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cl) as [_ [l Call]].
    exists takes,good,l. split; [|exact (Modes i)].
    assert (Eq : next s = O.given H).
    { destruct Cl as [l' T]. inversion T; subst.
      - match goal with S : O.ok_store _ _ _ |- _ => exact (proj1 S) end.
      - cbn [O.bound] in *. congruence. }
    rewrite Eq, <- Ob. exact Call.
Qed.

Local Abbreviation begins := (Marks.mark_begins marks).
Local Abbreviation member_of := (Marks.mark_member marks).

Lemma member_not_new : forall j, member_of j = true -> begins j = false.
Proof.
  intros j. unfold Marks.mark_member, Marks.mark_begins. destruct (Marks.mark_at marks j);
    [apply negb_true_iff|discriminate].
Qed.

Lemma borrowed_before : forall G j args s a, borrows G j args s ->
  member_of j = true -> O.receiver args = Some a -> a < next s.
Proof.
  intros G j args s a (takes & good & lax & Call & _) Member R.
  unfold O.ok_call in Call. rewrite (member_not_new _ Member), Member in Call.
  destruct Call as (r & rest & -> & [(p & -> & W & B & _)|[No _]] & _).
  - cbn [O.receiver O.cell_of] in R. rewrite (proj2 (O.wholeb_whole p) W) in R.
    injection R as <-. exact B.
  - cbn [O.receiver] in R. congruence.
Qed.

Lemma push_argument : forall G j mk p r s, Marks.mark_at marks j = Some mk ->
  Marks.mark_role mk = Marks.Method "push_back" -> borrows G j [RLoc p;r] s ->
  match r with RMove _ => False | RLoc q => ~ object_place G q | RVal _ => True end.
Proof.
  intros G j mk p r s Mk Role (takes & good & lax & Call & Modes).
  destruct (marked_role _ _ Mk) as [B M]. rewrite Role in B,M.
  unfold O.ok_call in Call. rewrite B, M in Call. cbn [Marks.role_eqb negb] in Call.
  destruct Call as (x & rest & Eq & _ & Args). injection Eq as <- <-.
  destruct Args as [Arg _]. rewrite (Modes mk Mk Role) in Arg.
  destruct r; [exact I|intros [W Held]; exact (proj2 Arg W Held)|exact Arg].
Qed.

Lemma permitted_sane : forall G x, permitted G x -> ~ O.astray begins G x.
Proof.
  intros G x P Bad. destruct Bad as [p k K s [W [H N]]|p k K s [W [H N]]|b p v k K s H N|j args k K s B N].
  - exact (N (proj2 P W H)).
  - exact (N (proj2 P W H)).
  - exact (N (P H)).
  - destruct (P (or_introl B)) as (takes & good & lax & Call & _).
    unfold O.ok_call in Call. rewrite B in Call. destruct Call as (p & -> & W & _ & H).
    apply N. exists p. exact (conj eq_refl (conj W H)).
Qed.

Section Inspection.
Context {review : traversal} {watch : observation}.

Definition scoped_body (x : config) :=
  match x with
  | Running (Invoke j args k) K _ => scoped (Caller k :: K) closed (NativeUnrHost.entered captured j args)
  | Running (Apply f args k) K _ => scoped (Caller k :: K) closed (NativeUnrHost.opened captured f args)
  | _ => True
  end.

End Inspection.

Definition disciplines := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> scoped_body (snd d) /\ permitted G (snd d).

Lemma checked_entries : disciplines -> entries.
Proof.
  intros Rules i G d Ow Fit Le. destruct (Rules _ _ _ Ow Fit Le) as [Body Use].
  destruct (snd d) as [c K s| |]; try exact I. destruct c; try exact I; try exact Body.
  split; [exact Body|]. intros M a R. exact (borrowed_before _ _ _ _ _ (Use (or_intror M)) M R).
Qed.

Theorem obeys : disciplines -> reserve_origin -> forall i G d,
  owed i -> NativeUnrKernelMembers.fit (environment i) -> led i G d ->
  ~ wayward (environment i) G (snd d).
Proof.
  intros Rules Origin i G [sigma x] Ow Fit Le.
  pose proof (proj2 (Rules i G _ Ow Fit Le)) as P. cbn [snd] in P |- *.
  intros Bad. destruct Bad as [x Astray|j p k K s B N|j mk p q k K s Mk Role Obj|
    j mk p q k K s Mk Role Obj Arg|j mk p n k K s t xs z Mk Role Obj Vec Ask No].
  - exact (permitted_sane G x P Astray).
  - exact (N (receiver_fresh (checked_entries Rules) _ _ _ _ _ _ _ _ Ow Fit Le B)).
  - assert (M : member_of j = true) by (rewrite (proj2 (marked_role j mk Mk)), Role; reflexivity).
    exact (push_argument G j mk p (RMove q) s Mk Role (P (or_intror M))).
  - assert (M : member_of j = true) by (rewrite (proj2 (marked_role j mk Mk)), Role; reflexivity).
    exact (push_argument G j mk p (RLoc q) s Mk Role (P (or_intror M)) Arg).
  - pose proof (reserve_number _ _ Mk Role) as ->.
    pose proof (Origin _ _ _ _ _ _ _ _ _ _ _ Ow Fit Le Obj Vec Ask) as Source.
    rewrite (reserve_room i _ _ Ow Source) in No. discriminate.
Qed.

Theorem stays_from_inputs : disciplines -> reserve_origin -> stays.
Proof.
  intros Rules Origin i sigma pi d Ready Run (j & G & Ow & Fit & Le & Bad).
  exact (obeys Rules Origin j G d Ow Fit Le Bad).
Qed.

Theorem after_inputs : disciplines -> reserve_origin -> m7 host.
Proof.
  intros Rules Origin. exact (after_stack (checked_entries Rules) (stays_from_inputs Rules Origin)).
Qed.
