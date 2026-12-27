(* The special-member representation of a returned Acceptance. A Box in
   the syntax owns one block followed by the blocks it owns recursively.
   The encoding is independent of the platform and has no fit premise. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeCxxValue NativeCxxMachine NativeCxxHeap NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelTrees
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableNames
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialCopy NativeUnrSpecialContext.
From CppL Require NativeKernelCapabilityMembers NativeUnrTableClone.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module C := NativeKernelCapabilityMembers.

Lemma movable_type : forall T, movable (enc_ty T) = true.
Proof.
  intros T. destruct T; rewrite ?enc_ty_value, ?enc_ty_indexed, ?enc_ty_int, ?enc_ty_float; reflexivity.
Qed.
Lemma movable_term : forall t, movable (enc_of_term t) = true.
Proof.
  intros t. destruct t;
    rewrite ?enc_term_var, ?enc_term_lit, ?enc_term_call, ?enc_term_prim, ?enc_term_proj,
      ?enc_term_elem, ?enc_term_flit, ?enc_term_fprim;
    first [reflexivity|cbn [movable snd forallb]; rewrite movable_type; reflexivity].
Qed.
Theorem movable_proposition : forall P, movable (enc_of_prop P) = true.
Proof.
  intros P. destruct P;
    rewrite ?enc_prop_eq, ?enc_prop_all, ?enc_prop_imp, ?enc_prop_and, ?enc_prop_or, ?enc_prop_false, ?enc_prop_ex;
    first [reflexivity|cbn [movable snd forallb box]; rewrite ?movable_type, ?movable_term; reflexivity].
Qed.

Definition represents (v : value) (Q : value -> Prop) :=
  forall h, exists n t w, enlarged n h t /\ Q w /\
    forall points, lies points (memory (blocks t)) v w (seq (next (blocks h)) n).
Local Abbreviation ordinary v := (represents v (fun _ => True)).

Lemma inline_represents : forall v (Q : value -> Prop), inline v -> Q v -> represents v Q.
Proof.
  intros v Q H Good h. exists 0, h, v. split; [apply enlarged_refl; reflexivity|].
  split; [exact Good|]. intro. apply stands_lies, inline_stands, H.
Qed.
Lemma boxed_represents : forall v Q, is_object v -> represents v Q -> ordinary (box v).
Proof.
  intros v Q Obj Stored h. destruct (Stored (placed vacant h)) as (n & t & w & E & _ & L).
  destruct (housed_full h t n w E) as (u & _ & Grow & _ & _ & _ & _ & New & Rest).
  exists (S n), u, (box_at (next (blocks h))). split; [exact Grow|]. split; [exact I|].
  intro points. cbn [seq]. eapply LBox; [exact Obj|exact New|].
  eapply lies_frame; [|exact (L points)].
  intros a InA. apply Rest. apply in_seq in InA. lia.
Qed.

Lemma two_members : forall c f g x y, c <> C_Box -> c <> C_Acceptance -> c <> C_Context -> f <> g ->
  ordinary x -> ordinary y -> ordinary (VObj c [(f, x); (g, y)]).
Proof.
  intros c f g x y NB NA NC Ne X Y h.
  destruct (X h) as (n & s & u & E & _ & L).
  destruct (Y s) as (m & t & v & F & _ & R).
  exists (n + m), t, (VObj c [(f, u); (g, v)]). split; [eapply enlarged_trans; eassumption|].
  split; [exact I|]. intro points. apply LObject; [exact NB| |].
  - split; [repeat constructor; cbn; intuition congruence|]. split; contradiction.
  - rewrite seq_app, <- (proj1 E). constructor.
    + eapply lies_frame; [|exact (L points)].
      intros a InA. apply (enlarged_keeps m s t a F). apply in_seq in InA. rewrite (proj1 E). lia.
    + rewrite <- (app_nil_r (seq (next (blocks s)) m)). constructor; [exact (R points)|constructor].
Qed.
Definition node_value i v := VObj C_Proposition [(F_node, VAlt i v)].
Lemma node_represents : forall i x, i <> 5 -> ordinary x -> represents (node_value i x) proposition.
Proof.
  intros i x Ne Stored h. destruct (Stored h) as (n & t & y & E & _ & L).
  exists n, t, (node_value i y). split; [exact E|]. split.
  - exists i, y. split; [reflexivity|]. intros z Eq. rewrite enc_prop_false in Eq. injection Eq. intros. congruence.
  - intro points. apply LObject; [discriminate|ordinary_fields|].
    rewrite <- (app_nil_r (seq (next (blocks h)) n)). constructor; [apply LAlternative, L|constructor].
Qed.
Theorem represented_proposition : forall P, represents (enc_of_prop P) proposition.
Proof.
  induction P as [T a b|T P IH|T P IH|P X Q Y|P X Q Y|P X Q Y| ].
  { rewrite enc_prop_eq. apply inline_represents.
    + pose proof (inline_type T). pose proof (inline_term a). pose proof (inline_term b). encoded_parts.
    + eexists _, _. split; [reflexivity|]. intros z Eq. discriminate Eq. }
  6: { apply inline_represents; [rewrite enc_prop_false; encoded_parts|exact falsity_proposition]. }
  all: rewrite ?enc_prop_all, ?enc_prop_ex, ?enc_prop_imp, ?enc_prop_and, ?enc_prop_or;
       apply node_represents; [discriminate|]; apply two_members; try discriminate.
  all: first [apply inline_represents; [apply inline_type|exact I] | eapply boxed_represents; [exact I|eassumption]].
Qed.

Definition payload (P : prop) r b := C.acceptance_object (enc_of_prop P) r b.
Definition wrapped (wrapper : bool) v :=
  if wrapper then VExp (RClass C_Acceptance) (RClass C_Rejection) true v else v.

Lemma movable_payload : forall P r b wrapper, movable (wrapped wrapper (payload P r b)) = true.
Proof.
  intros P r b []; unfold wrapped, payload, C.acceptance_object; cbn [movable snd forallb];
    rewrite movable_proposition; reflexivity.
Qed.
Lemma represented_payload : forall points M P p r b A wrapper, proposition p ->
  lies points M (enc_of_prop P) p A ->
  lies points M (wrapped wrapper (payload P r b)) (wrapped wrapper (C.acceptance_object p r b)) A.
Proof.
  intros points M P p r b A wrapper Pr X.
  enough (H : lies points M (payload P r b) (C.acceptance_object p r b) A).
  { destruct wrapper; [apply LExpected|]; exact H. }
  apply LObject; [discriminate| |].
  - split; [distinct_names|]. split; [|discriminate]. intros _. exists p, r, b. exact (conj eq_refl Pr).
  - rewrite <- (app_nil_r A). constructor; [exact X|].
    do 2 (apply MMore with (B := []) (C := []); [apply LPlain; exact I|]). constructor.
Qed.

(* Fresh names are disjoint from the previous live storage, even if some
   earlier cells were dropped. *)
Lemma numbered_enlarged : forall n h t, enlarged n h t -> numbered h -> numbered t.
Proof.
  intros n h t (Nx & L & F & M) [Distinct Old]. unfold numbered. rewrite M, Nx. split.
  - rewrite map_app, F. apply NoDup_app; [apply NoDup_rev, seq_NoDup|exact Distinct|].
    intros a Fresh Used. rewrite <- in_rev, in_seq in Fresh.
    destruct (named_in _ _ Used) as [c Get]. specialize (Old _ _ Get). lia.
  - eapply NativeUnrTableClone.below_over; [exact Old|lia|].
    intros c InC. rewrite F, <- in_rev, in_seq in InC. lia.
Qed.

(* A single choice of blocks works for every interpretation of pointers,
   every revision, and either state of the validity bit. *)
Theorem acceptance_storage : forall P h, exists n t p,
  enlarged n h t /\ (numbered h -> numbered t) /\ proposition p /\
  forall points r b wrapper,
    stands points (memory (blocks t)) (wrapped wrapper (payload P r b))
      (wrapped wrapper (C.acceptance_object p r b)) (seq (next (blocks h)) n).
Proof.
  intros P h. destruct (represented_proposition P h) as (n & t & p & E & Pr & Rep).
  exists n, t, p. split; [exact E|]. split; [exact (numbered_enlarged _ _ _ E)|]. split; [exact Pr|].
  intros. apply lies_stands, represented_payload; [exact Pr|apply Rep].
Qed.
