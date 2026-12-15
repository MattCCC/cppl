(* Ordered Context::define admission and signature extension. This closes the
   context invariant at the typed value level, not C++ heap correspondence. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import Syntax Typing EvidenceReplay Linear NativeTypingExecution.
From CppL Require NativeBudget.
Import ListNotations.

Definition signature_extension (old new : nat -> option (list ty * ty)) : Prop :=
  forall d ps r, old d = Some (ps,r) -> new d = Some (ps,r).

Definition arguments_typed (S : nat -> option (list ty * ty)) (G : list ty) :=
  fix go (ps : list ty) (ts : list term) {struct ts} : bool :=
  match ps, ts with
  | [], [] => true
  | p :: ps', u :: ts' => teq (type_of S G u) p && go ps' ts'
  | _, _ => false
  end.

Lemma arguments_extension : forall ts,
  Forall (fun t => forall G T S S', signature_extension S S' ->
       type_of S G t = Some T -> type_of S' G t = Some T) ts ->
  forall ps G S S', signature_extension S S' ->
    arguments_typed S G ps ts = true -> arguments_typed S' G ps ts = true.
Proof.
  intros ts H. induction H as [|u us Hu Hus IH];
    intros [|p ps] G S S' X E; cbn [arguments_typed] in *; try discriminate; auto.
  apply andb_true_iff in E as [A B]. apply teq_true in A.
  apply andb_true_iff. split.
  - rewrite (Hu G p S S' X A). apply teq_some.
  - eapply IH; eauto.
Qed.

(* The typing judgment is monotone in existing definitions. In particular
   adding an ID that used to be absent cannot change an accepted type. *)
Ltac lift_typed_children E S S' G X :=
  repeat match type of E with
  | context [type_of S G ?u] =>
      let U := fresh "U" in let D := fresh "D" in
      destruct (type_of S G u) as [U|] eqn:D;
      [ let W := fresh "W" in
        assert (type_of S' G u = Some U) as W by
          (first [ solve [eauto] |
             match goal with
             | H : forall t, In t _ -> _ |- _ =>
                 eapply H; [simpl; tauto | exact X | exact D]
             end ]);
        rewrite W; clear W
      | cbn [teq is_int andb] in E; repeat rewrite andb_false_r in E;
        try discriminate E ]
  end;
  exact E.

Theorem accepted_type_extension : forall t G T S S',
  signature_extension S S' -> type_of S G t = Some T -> type_of S' G t = Some T.
Proof.
  induction t as [i|w s v|d ts IH|o w s ts IH|D i u IH|D u x IHu IHx|F b|o T0 ts IH]
    using term_ind'; intros G T S S' X E; cbn [type_of] in E |- *.
  - exact E.
  - exact E.
  - destruct (S d) as [[ps R]|] eqn:D; [|discriminate E].
    rewrite (X d ps R D).
    change ((if arguments_typed S G ps ts then Some R else None) = Some T) in E.
    change ((if arguments_typed S' G ps ts then Some R else None) = Some T).
    destruct (arguments_typed S G ps ts) eqn:A; [|discriminate E].
    rewrite (arguments_extension ts IH ps G S S' X A). exact E.
  - destruct (ty_ok (TInt w s)) eqn:OK; cbn [negb] in E |- *; [|discriminate E].
    rewrite Forall_forall in IH.
    destruct o; destruct ts as [|a [|b [|c [|z zs]]]];
      cbn beta iota zeta in E |- *; try discriminate E;
      lift_typed_children E S S' G X.
  - destruct D; cbn beta iota zeta in E |- *; try discriminate E;
      lift_typed_children E S S' G X.
  - destruct (ty_ok D) eqn:OK; cbn [andb] in E |- *; [|discriminate E].
    destruct (teq (type_of S G u) D) eqn:Q; [|discriminate E].
    apply teq_true in Q. rewrite (IHu G D S S' X Q), teq_some.
    destruct (type_of S G x) as [A|] eqn:A0; [|discriminate E].
    rewrite (IHx G A S S' X A0). exact E.
  - exact E.
  - rewrite Forall_forall in IH.
    destruct o, T0; destruct ts as [|a [|arg2 [|arg3 cs]]];
      cbn beta iota zeta in E |- *; try discriminate E;
      try match type of E with context [int_ok ?w] => destruct (int_ok w); [|discriminate E] end;
      lift_typed_children E S S' G X.
Qed.

Lemma teq_extension : forall S S' G t T,
  signature_extension S S' -> teq (type_of S G t) T = true ->
  teq (type_of S' G t) T = true.
Proof.
  intros S S' G t T X E. apply teq_true in E.
  rewrite (accepted_type_extension t G T S S' X E). apply teq_some.
Qed.

Theorem valid_extension : forall P S S' G,
  signature_extension S S' -> valid S G P = true -> valid S' G P = true.
Proof.
  induction P; intros S S' G X E; cbn [valid] in E |- *; try reflexivity;
    apply andb_true_iff in E as [A B]; apply andb_true_iff; split;
    eauto using teq_extension.
Qed.

(* Reuse the upstream M5/M6 definition type, lookup and admission. No local
   replay representation or second serialization path is needed. *)
Definition definition_id (d : replay_definition) : nat :=
  match d with ReplayDefinition key _ _ _ => key end.

Lemma lookup_id : forall ds id d,
  replay_lookup ds id = Some d -> definition_id d = id.
Proof.
  induction ds as [|[key ps R b] ds IH]; intros id d E; cbn [replay_lookup] in E.
  - discriminate.
  - destruct (Nat.eqb id key) eqn:K.
    + inversion E; subst d. cbn [definition_id]. symmetry. now apply Nat.eqb_eq in K.
    + eapply IH; exact E.
Qed.

Lemma lookup_absent : forall ds d,
  replay_lookup ds d = None <-> ~ In d (map definition_id ds).
Proof.
  induction ds as [|[key ps R b] ds IH]; intros d; cbn [replay_lookup map definition_id].
  - split; [intros _ H; inversion H|intros _; reflexivity].
  - destruct (Nat.eqb d key) eqn:K.
    + apply Nat.eqb_eq in K. subst d. split; [discriminate|]. intros H. exfalso. apply H. now left.
    + apply Nat.eqb_neq in K. rewrite IH. simpl. intuition congruence.
Qed.

Lemma lookup_append : forall d left right,
  replay_lookup (left ++ right) d =
  match replay_lookup left d with Some x => Some x | None => replay_lookup right d end.
Proof.
  intros d left. induction left as [|[key ps R b] left IH]; intros right; cbn [replay_lookup app].
  - reflexivity.
  - destruct (Nat.eqb d key); [reflexivity|apply IH].
Qed.

Theorem lookup_reverse_unique : forall ds d,
  NoDup (map definition_id ds) -> replay_lookup (rev ds) d = replay_lookup ds d.
Proof.
  induction ds as [|[key ps R b] ds IH]; intros d U; cbn [rev replay_lookup].
  - reflexivity.
  - cbn [map definition_id] in U. inversion U as [|? ? Fresh Rest]; subst.
    rewrite lookup_append, (IH d Rest).
    destruct (Nat.eqb d key) eqn:E.
    + apply Nat.eqb_eq in E. subst d. apply lookup_absent in Fresh. rewrite Fresh.
      cbn [replay_lookup]. rewrite Nat.eqb_refl. reflexivity.
    + destruct (replay_lookup ds d); [reflexivity|]. cbn [replay_lookup]. rewrite E. reflexivity.
Qed.

Lemma append_signature_extension : forall ds row,
  signature_extension (replay_sig ds) (replay_sig (ds ++ [row])).
Proof.
  intros ds row d ps r E. unfold replay_sig in *.
  rewrite lookup_append. destruct (replay_lookup ds d) as [[key qs R b]|]; [exact E|discriminate E].
Qed.

Lemma append_body_preserved : forall ds row d b,
  replay_body ds d = Some b -> replay_body (ds ++ [row]) d = Some b.
Proof.
  intros ds row d b E. unfold replay_body in *. rewrite lookup_append.
  destruct (replay_lookup ds d) as [[key ps R B]|]; [exact E|discriminate E].
Qed.

Lemma fresh_lookup_preserves : forall ds key ps R b d old,
  replay_lookup ds key = None -> replay_lookup ds d = Some old ->
  replay_lookup (ReplayDefinition key ps R b :: ds) d = Some old.
Proof.
  intros ds key ps R b d old Fresh Old. cbn [replay_lookup].
  destruct (Nat.eqb d key) eqn:E; [|exact Old].
  apply Nat.eqb_eq in E. subst d. congruence.
Qed.

Lemma fresh_signature_extension : forall ds key ps R b,
  replay_lookup ds key = None ->
  signature_extension (replay_sig ds) (replay_sig (ReplayDefinition key ps R b :: ds)).
Proof.
  intros ds key ps R b Fresh d qs T E. unfold replay_sig in *.
  destruct (replay_lookup ds d) as [[key' qs' T' b']|] eqn:L; [|discriminate E].
  rewrite (fresh_lookup_preserves ds key ps R b d _ Fresh L). exact E.
Qed.

(* Replay admission uses the bounded native typing judgment.  A successful
   inference must survive extension of the signature at the same fuel, not
   merely imply a successful unbounded logical type_of judgment. *)
Lemma native_children_extension : forall old new : term -> option ty,
  (forall t T, old t = Some T -> new t = Some T) ->
  forall ts As, infer_children old ts = Some As -> infer_children new ts = Some As.
Proof.
  intros old new H ts. induction ts as [|t ts IH]; intros As E;
    cbn [infer_children] in E |- *.
  - exact E.
  - destruct (old t) as [A|] eqn:D; [|discriminate E].
    destruct (infer_children old ts) as [Bs|] eqn:B; [|discriminate E].
    assert (infer_children new ts = Some Bs) as W by
      (apply IH; first [reflexivity | assumption]).
    rewrite (H _ _ D), W. exact E.
Qed.

Lemma native_infer_extension : forall fuel S S' locals t T,
  signature_extension S S' -> infer_native_type S locals fuel t = Some T ->
  infer_native_type S' locals fuel t = Some T.
Proof.
  induction fuel as [|k IH]; intros S S' locals t T X E; [discriminate E|].
  assert (Children : forall ts As,
      infer_children (infer_native_type S locals k) ts = Some As ->
      infer_children (infer_native_type S' locals k) ts = Some As).
  { eapply native_children_extension. intros u U H. eapply IH; eauto. }
  assert (Teq : forall u U, teq (infer_native_type S locals k u) U = true ->
      teq (infer_native_type S' locals k u) U = true).
  { intros u U H. apply teq_true in H.
    rewrite (IH S S' locals u U X H). apply teq_some. }
  destruct t as [i|w s v|d ts|o w s ts|D i u|D u x|F b|o U ts];
    cbn [infer_native_type] in E |- *.
  - exact E.
  - exact E.
  - destruct (S d) as [[ps R]|] eqn:D; [|discriminate E].
    rewrite (X d ps R D).
    destruct (Nat.eqb (length ps) (length ts)); [|discriminate E].
    destruct (infer_children (infer_native_type S locals k) ts) as [As|] eqn:A;
      [|discriminate E].
    rewrite (Children ts As A). exact E.
  - destruct (native_integer_guard o w s (length ts)); [|discriminate E].
    destruct (infer_children (infer_native_type S locals k) ts) as [As|] eqn:A;
      [|discriminate E].
    rewrite (Children ts As A). exact E.
  - destruct D as [w s|id obs|U n|F]; try discriminate E.
    destruct (native_type_supported (TValue id obs)); [|discriminate E].
    destruct (nth_error obs i) as [A|]; [|discriminate E].
    destruct (teq (infer_native_type S locals k u) (TValue id obs)) eqn:Q;
      [|discriminate E].
    rewrite (Teq _ _ Q). exact E.
  - destruct (native_element_domain D) eqn:OK;
      cbn [andb] in E |- *; [|discriminate E].
    destruct (teq (infer_native_type S locals k u) D) eqn:Q;
      [|discriminate E].
    rewrite (Teq _ _ Q).
    destruct (infer_native_type S locals k x) as [A|] eqn:A0; [|discriminate E].
    rewrite (IH S S' locals x A X A0). exact E.
  - exact E.
  - destruct (infer_children (infer_native_type S locals k) ts) as [As|] eqn:A;
      [|discriminate E].
    rewrite (Children ts As A). exact E.
Qed.

Lemma native_public_extension : forall S S' locals depth t T,
  signature_extension S S' -> infer_native_public S locals depth t = Some T ->
  infer_native_public S' locals depth t = Some T.
Proof.
  intros S S' locals depth t T X E. unfold infer_native_public in E |- *.
  destruct (Z.ltb (Z.of_nat depth) NativeBudget.uint32_max); [|discriminate E].
  eapply native_infer_extension; eauto.
Qed.

Lemma def_ok_extension : forall ds ds' row,
  signature_extension (replay_sig ds) (replay_sig ds') ->
  replay_def_ok ds row = true -> replay_def_ok ds' row = true.
Proof.
  intros ds ds' [key ps R b] X E. cbn [replay_def_ok] in *.
  apply andb_true_iff in E as [T B]. apply andb_true_iff. split; [exact T|].
  apply teq_true in B.
  rewrite (native_public_extension _ _ _ _ _ _ X B). apply teq_some.
Qed.

Theorem fresh_admission_preserves_valid : forall ds key ps R b,
  forallb (replay_def_ok ds) ds = true ->
  replay_lookup ds key = None -> replay_def_ok ds (ReplayDefinition key ps R b) = true ->
  forallb (replay_def_ok (ReplayDefinition key ps R b :: ds))
    (ReplayDefinition key ps R b :: ds) = true.
Proof.
  intros ds key ps R b Valid Fresh Good.
  pose proof (fresh_signature_extension ds key ps R b Fresh) as X.
  rewrite forallb_forall in Valid |- *. intros row [E|E].
  - subst row. eapply def_ok_extension; eauto.
  - eapply def_ok_extension; [exact X|apply Valid; exact E].
Qed.

(* The final recheck in the existing replay_admit is logically redundant for
   a well-typed prefix. Keep it as a defensive check in M5/M6. *)
Theorem replay_admit_shape : forall pending prior result,
  replay_admit prior pending = Some result -> result = rev pending ++ prior.
Proof.
  induction pending as [|[key ps R b] rest IH]; intros prior result E; cbn [replay_admit] in E.
  - destruct (forallb (replay_def_ok prior) prior); [|discriminate E].
    inversion E; reflexivity.
  - destruct (replay_lookup prior key); [discriminate E|].
    destruct (replay_def_ok prior (ReplayDefinition key ps R b)); [|discriminate E].
    rewrite (IH _ _ E). simpl. rewrite <- app_assoc. reflexivity.
Qed.

Theorem replay_admit_unique : forall pending prior result,
  NoDup (map definition_id prior) -> replay_admit prior pending = Some result ->
  NoDup (map definition_id result).
Proof.
  induction pending as [|[key ps R b] rest IH]; intros prior result U E; cbn [replay_admit] in E.
  - destruct (forallb (replay_def_ok prior) prior); [|discriminate E].
    inversion E; subst result; exact U.
  - destruct (replay_lookup prior key) eqn:L; [discriminate E|].
    destruct (replay_def_ok prior (ReplayDefinition key ps R b)); [|discriminate E].
    eapply IH; [|exact E]. cbn [map definition_id]. constructor; [now apply lookup_absent|exact U].
Qed.

(* Model the append order of the native vector, reusing the actual upstream
   replay_def_ok, rather than a second definition-type/typing implementation. *)
Definition context_define (ds : list replay_definition) (row : replay_definition) : option (list replay_definition) :=
  match replay_lookup ds (definition_id row) with
  | Some _ => None
  | None => if replay_def_ok ds row then Some (ds ++ [row]) else None
  end.

Lemma context_define_checked : forall ds row next,
  context_define ds row = Some next -> replay_def_ok ds row = true.
Proof.
  intros ds row next E. unfold context_define in E.
  destruct (replay_lookup ds (definition_id row)); [discriminate|].
  destruct (replay_def_ok ds row); [reflexivity|discriminate].
Qed.

Theorem context_define_success : forall ds key ps R b next,
  context_define ds (ReplayDefinition key ps R b) = Some next ->
  replay_lookup ds key = None /\ forallb ty_ok ps = true /\ ty_ok R = true /\
  type_of (replay_sig ds) (rev ps) b = Some R /\ next = ds ++ [ReplayDefinition key ps R b].
Proof.
  intros ds key ps R b next E. unfold context_define in E. cbn [definition_id] in E.
  destruct (replay_lookup ds key) eqn:L; [discriminate E|].
  destruct (replay_def_ok ds (ReplayDefinition key ps R b)) eqn:C; [|discriminate E].
  cbn [replay_def_ok] in C. repeat rewrite andb_true_iff in C.
  destruct C as [[[P T] Budget] B].
  apply teq_true in B.
  pose proof (infer_native_public_refines _ _ _ _ _ B) as [_ Typed].
  inversion E; subst next.
  repeat split; try assumption; try reflexivity.
  - rewrite forallb_forall in P |- *. intros p M.
    apply native_type_supported_sound. now apply P.
  - now apply native_type_supported_sound.
Qed.

Lemma nodup_snoc : forall (A : Type) (xs : list A) (a : A),
  NoDup xs -> ~ In a xs -> NoDup (xs ++ [a]).
Proof.
  intros A xs a U. induction U as [|x xs Fresh U IH]; intro N; cbn [app].
  - constructor; [simpl; tauto|constructor].
  - constructor.
    + intro E. apply in_app_or in E. destruct E as [E|E]; [contradiction|].
      simpl in E. destruct E as [E|E]; [|contradiction]. subst x. apply N. now left.
    + apply IH. intro E. apply N. now right.
Qed.

Theorem context_define_preserves : forall ds row next,
  forallb (replay_def_ok ds) ds = true -> NoDup (map definition_id ds) ->
  context_define ds row = Some next ->
  forallb (replay_def_ok next) next = true /\ NoDup (map definition_id next) /\
  signature_extension (replay_sig ds) (replay_sig next) /\
  (forall d b, replay_body ds d = Some b -> replay_body next d = Some b).
Proof.
  intros ds [key ps R b] next F U E.
  destruct (context_define_success ds key ps R b next E) as [L [P [T [B ->]]]].
  pose proof (append_signature_extension ds (ReplayDefinition key ps R b)) as X.
  split.
  - rewrite forallb_forall in F |- *. intros row H. apply in_app_or in H. destruct H as [H|H].
    + eapply def_ok_extension; [exact X|apply F; exact H].
    + simpl in H. destruct H as [H|H]; [|contradiction]. subst row.
      eapply def_ok_extension; [exact X|]. eapply context_define_checked. exact E.
  - split.
    + rewrite map_app. cbn [map definition_id]. apply nodup_snoc; [exact U|now apply lookup_absent].
    + split; [exact X|intros; eapply append_body_preserved; eauto].
Qed.

Corollary context_duplicate_refused : forall ds key ps R b old,
  replay_lookup ds key = Some old -> context_define ds (ReplayDefinition key ps R b) = None.
Proof. intros. unfold context_define. cbn [definition_id]. now rewrite H. Qed.

Corollary context_old_typing_preserved : forall ds row next t G T,
  context_define ds row = Some next -> type_of (replay_sig ds) G t = Some T ->
  type_of (replay_sig next) G t = Some T.
Proof.
  intros ds [key ps R b] next t G T E H.
  destruct (context_define_success ds key ps R b next E) as [_ [_ [_ [_ ->]]]].
  eapply accepted_type_extension; [apply append_signature_extension|exact H].
Qed.

(* Syntactic call dependencies. All eight term constructors are accounted for;
   a projection, an element, and every primitive can contain nested calls. *)
Fixpoint call_ids (t : term) : list nat :=
  match t with
  | Call d ts => d :: flat_map call_ids ts
  | Prim _ _ _ ts | FPrim _ _ ts => flat_map call_ids ts
  | Proj _ _ u => call_ids u
  | Elem _ u x => call_ids u ++ call_ids x
  | _ => []
  end.

Definition known_id (S : nat -> option (list ty * ty)) (d : nat) : bool :=
  match S d with Some _ => true | None => false end.
Definition known_calls S t := forallb (known_id S) (call_ids t).

Lemma known_calls_flatmap : forall S ts,
  Forall (fun t => known_calls S t = true) ts ->
  forallb (known_id S) (flat_map call_ids ts) = true.
Proof.
  intros S ts H. induction H as [|t ts K H IH]; cbn [flat_map].
  - reflexivity.
  - rewrite forallb_app. unfold known_calls in K. rewrite K, IH. reflexivity.
Qed.

Lemma typed_arguments_known : forall ts,
  Forall (fun t => forall G T S, type_of S G t = Some T -> known_calls S t = true) ts ->
  forall ps G S, arguments_typed S G ps ts = true ->
  Forall (fun t => known_calls S t = true) ts.
Proof.
  intros ts H. induction H as [|t ts Ht Hs IH]; intros [|p ps] G S E;
    cbn [arguments_typed] in E; try discriminate E.
  - constructor.
  - apply andb_true_iff in E as [A B]. apply teq_true in A.
    constructor; [eapply Ht; exact A|eapply IH; exact B].
Qed.

Ltac successful_children E S G :=
  repeat match type of E with
  | context [type_of S G ?u] =>
      let U := fresh "U" in let D := fresh "D" in
      destruct (type_of S G u) as [U|] eqn:D;
      cbn [teq is_int andb] in E;
      repeat rewrite andb_false_r in E; try discriminate E
  end.

Ltac known_primitive_children IH G :=
  apply known_calls_flatmap; apply Forall_forall;
  let u := fresh "child" in let M := fresh "Member" in
  intros u M; pose proof (IH u M) as K;
  cbn [In] in M;
  repeat (destruct M as [Eq|M]; [subst u; solve [eapply (K G); eassumption]|]);
  contradiction.

Theorem typed_term_calls_known : forall t G T S,
  type_of S G t = Some T -> known_calls S t = true.
Proof.
  induction t as [i|w s v|d ts IH|o w s ts IH|D i u IH|D u x IHu IHx|F b|o T0 ts IH]
    using term_ind'; intros G T S E; cbn [type_of] in E; unfold known_calls; cbn [call_ids forallb].
  - reflexivity.
  - reflexivity.
  - destruct (S d) as [[ps R]|] eqn:D; [|discriminate E].
    assert (K : known_id S d = true) by (unfold known_id; rewrite D; reflexivity).
    change ((known_id S d && forallb (known_id S) (flat_map call_ids ts)) = true).
    rewrite K. cbn [andb].
    change ((if arguments_typed S G ps ts then Some R else None) = Some T) in E.
    destruct (arguments_typed S G ps ts) eqn:A; [|discriminate E].
    apply known_calls_flatmap. eapply typed_arguments_known; eauto.
  - destruct (ty_ok (TInt w s)) eqn:OK; cbn [negb] in E; [|discriminate E].
    rewrite Forall_forall in IH.
    destruct o; destruct ts as [|a [|b [|c [|z zs]]]];
      cbn beta iota zeta in E; try discriminate E;
      successful_children E S G; known_primitive_children IH G.
  - destruct D; cbn beta iota zeta in E; try discriminate E;
      successful_children E S G;
      eapply IH; eassumption.
  - destruct (ty_ok D && teq (type_of S G u) D) eqn:B; [|discriminate E].
    apply andb_true_iff in B as [_ Q]. apply teq_true in Q.
    destruct (type_of S G x) eqn:A; [|discriminate E].
    rewrite forallb_app. apply andb_true_iff. split;
      [eapply IHu; eassumption|eapply IHx; eassumption].
  - reflexivity.
  - rewrite Forall_forall in IH.
    destruct o, T0; destruct ts as [|a [|arg2 [|arg3 cs]]];
      cbn beta iota zeta in E; try discriminate E;
      try match type of E with context [int_ok ?w] => destruct (int_ok w); [|discriminate E] end;
      successful_children E S G; known_primitive_children IH G.
Qed.

Theorem typed_call_resolved : forall t G T S d,
  type_of S G t = Some T -> In d (call_ids t) -> exists ps r, S d = Some (ps,r).
Proof.
  intros t G T S d E M.
  pose proof (typed_term_calls_known t G T S E) as K.
  unfold known_calls in K. rewrite forallb_forall in K. specialize (K d M).
  unfold known_id in K. destruct (S d) as [[ps r]|] eqn:D; [eauto|discriminate K].
Qed.

(* Every directly referenced definition was already available at admission. *)
Theorem context_define_only_previous_calls : forall ds key ps R b next callee,
  context_define ds (ReplayDefinition key ps R b) = Some next -> In callee (call_ids b) ->
  In callee (map definition_id ds) /\ callee <> key.
Proof.
  intros ds key ps R b next callee E M.
  destruct (context_define_success ds key ps R b next E) as [L [_ [_ [B _]]]].
  destruct (typed_call_resolved b (rev ps) R (replay_sig ds) callee B M) as [qs [T K]].
  unfold replay_sig in K.
  destruct (replay_lookup ds callee) as [[key' qs' T' body]|] eqn:D; [|discriminate K].
  pose proof (replay_lookup_in _ _ _ D) as Member.
  pose proof (lookup_id _ _ _ D) as Id. cbn [definition_id] in Id. subst key'.
  split.
  - apply in_map_iff. exists (ReplayDefinition callee qs' T' body). split; [reflexivity|exact Member].
  - intro Eq. subst callee. congruence.
Qed.

Corollary context_self_call_refused : forall ds key ps R b,
  In key (call_ids b) -> context_define ds (ReplayDefinition key ps R b) = None.
Proof.
  intros ds key ps R b M.
  destruct (context_define ds (ReplayDefinition key ps R b)) as [next|] eqn:E; [|reflexivity].
  destruct (context_define_only_previous_calls ds key ps R b next key E M) as [_ N].
  exfalso. now apply N.
Qed.

(* The actual replay consumes definitions in source order but stores them
   newest first. Show that every successful value-level native append
   sequence produces exactly that upstream replay context. *)
Lemma type_of_signature_equal : forall t G S S',
  (forall d, S d = S' d) -> type_of S G t = type_of S' G t.
Proof.
  intros t G S S' E.
  assert (F : signature_extension S S') by (intros d ps R H; rewrite <- E; exact H).
  assert (B : signature_extension S' S) by (intros d ps R H; rewrite E; exact H).
  destruct (type_of S G t) as [T|] eqn:K.
  - symmetry. eapply accepted_type_extension; eauto.
  - destruct (type_of S' G t) as [T|] eqn:L; [|reflexivity].
    pose proof (accepted_type_extension t G T S' S B L) as H. rewrite K in H. discriminate.
Qed.

Lemma native_public_signature_equal : forall t locals depth S S',
  (forall d, S d = S' d) ->
  infer_native_public S locals depth t = infer_native_public S' locals depth t.
Proof.
  intros t locals depth S S' E.
  assert (F : signature_extension S S') by (intros d ps R H; rewrite <- E; exact H).
  assert (B : signature_extension S' S) by (intros d ps R H; rewrite E; exact H).
  destruct (infer_native_public S locals depth t) as [T|] eqn:K.
  - symmetry. eapply native_public_extension; eauto.
  - destruct (infer_native_public S' locals depth t) as [T|] eqn:L; [|reflexivity].
    pose proof (native_public_extension S' S locals depth t T B L) as H.
    rewrite K in H. discriminate H.
Qed.

Lemma replay_sig_reverse_unique : forall ds,
  NoDup (map definition_id ds) -> forall d, replay_sig (rev ds) d = replay_sig ds d.
Proof.
  intros ds U d. unfold replay_sig. rewrite (lookup_reverse_unique ds d U). reflexivity.
Qed.

Lemma replay_def_ok_reverse_unique : forall ds row,
  NoDup (map definition_id ds) -> replay_def_ok (rev ds) row = replay_def_ok ds row.
Proof.
  intros ds [key ps R b] U. cbn [replay_def_ok].
  rewrite (native_public_signature_equal b ps 512 (replay_sig (rev ds)) (replay_sig ds)
    (replay_sig_reverse_unique ds U)). reflexivity.
Qed.

Lemma replay_final_reverse : forall ds,
  NoDup (map definition_id ds) -> forallb (replay_def_ok ds) ds = true ->
  forallb (replay_def_ok (rev ds)) (rev ds) = true.
Proof.
  intros ds U F. rewrite forallb_forall in F |- *. intros row M.
  rewrite (replay_def_ok_reverse_unique ds row U). apply F. now apply in_rev.
Qed.

Fixpoint native_admit_sequence (ds pending : list replay_definition) {struct pending}
    : option (list replay_definition) :=
  match pending with
  | [] => Some ds
  | row :: rest => match context_define ds row with
                   | Some next => native_admit_sequence next rest
                   | None => None end
  end.

Theorem native_admission_refines_replay : forall pending ds result,
  NoDup (map definition_id ds) -> forallb (replay_def_ok ds) ds = true ->
  native_admit_sequence ds pending = Some result ->
  replay_admit (rev ds) pending = Some (rev result).
Proof.
  induction pending as [|[key ps R b] pending IH]; intros ds result U F H.
  - cbn [native_admit_sequence] in H. inversion H; subst result.
    cbn [replay_admit]. rewrite (replay_final_reverse ds U F). reflexivity.
  - cbn [native_admit_sequence] in H.
    destruct (context_define ds (ReplayDefinition key ps R b)) as [next|] eqn:D;
      [|discriminate H].
    pose proof (context_define_preserves ds _ next F U D) as [F' [U' _]].
    pose proof (context_define_success ds key ps R b next D) as [L [P [T [B N]]]].
    cbn [replay_admit]. rewrite (lookup_reverse_unique ds key U), L.
    rewrite (replay_def_ok_reverse_unique ds (ReplayDefinition key ps R b) U).
    pose proof (context_define_checked _ _ _ D) as Good.
    rewrite Good. replace (ReplayDefinition key ps R b :: rev ds) with (rev next).
    + exact (IH next result U' F' H).
    + rewrite N, rev_app_distr. reflexivity.
Qed.

Corollary native_empty_admission_refines_replay : forall pending result,
  native_admit_sequence [] pending = Some result -> replay_admit [] pending = Some (rev result).
Proof.
  intros pending result H.
  change (replay_admit (rev []) pending = Some (rev result)).
  eapply native_admission_refines_replay; [constructor|reflexivity|exact H].
Qed.
