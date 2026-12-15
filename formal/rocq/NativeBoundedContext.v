(* Context::define, using the bounded typing traversal rather than the
   reference admission oracle.  The context is stored in native insertion
   order.  A successful sequence supplies the exact signature AND body
   tables of the checker; no independent logical Context is accepted.
   Allocation failures and concrete std::vector execution are not modeled
   by this normal-return evaluator. *)
From Stdlib Require Import List Bool Arith Lia ZArith Wf_nat.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize
  EvidenceReplay ReplayLimits NativeTypeAdmission NativeContextAdmission NativeTypingExecution NativeBudget
  KernelFuel NativeAcceptance NativeExecution NativeContainers NativeRecursiveLifetime NativeRecursiveValue
  NativeBoxSource NativeLayoutInjectivity.
From Stdlib Require String.
Import ListNotations.
Local Open Scope nat_scope.

(* Context::define uses a fresh default CoreLimits, independently of the
   caller's later check/normalize limits. *)
Definition definition_typing_depth : nat := 512.
Definition bounded_define (ds : list replay_definition) (row : replay_definition)
    : option (list replay_definition) :=
  match row with
  | ReplayDefinition key ps R b =>
    match replay_lookup ds key with
    | Some _ => None
    | None =>
      if (Z.of_nat key <=? uint32_max)%Z &&
         forallb native_type_supported ps && native_type_supported R then
        match infer_native_public (replay_sig ds) ps definition_typing_depth b with
        | Some T => if ty_eqb T R then Some (ds ++ [row]) else None
        | None => None
        end
      else None
    end
  end.

Lemma supported_parameters_sound : forall ps,
  forallb native_type_supported ps = true -> forallb ty_ok ps = true.
Proof.
  intros ps H. apply forallb_forall. intros T I.
  apply native_type_supported_sound. rewrite forallb_forall in H. now apply H.
Qed.
(* A successful native decode pays for the same depth and node count
   checked during replay. Derive the bound from the traversal itself. *)
Lemma decoded_replay_budget : forall depth n raw T k,
  decode_native_type depth n raw = Some (T,k) ->
  replay_type_shape depth T = true /\ k + replay_type_nodes depth T = n.
Proof.
  induction depth as [|depth IH]; intros [|n] raw T k E; try discriminate.
  destruct raw as [w s|name xs|extent es|f|]; cbn [decode_native_type] in E.
  - destruct s as [|[|s]]; cbn [decode_int_type pack_type] in E; try discriminate;
      destruct (int_ty_ok w _); inversion E; subst; cbn [replay_type_shape replay_type_nodes]; split; auto; lia.
  - destruct ((0 <? String.length name) && (String.length name <=? 4096) &&
      (length xs <=? 256)) eqn:B; [|discriminate].
    destruct (decode_type_vector (decode_native_type depth) n xs) as [[ts j]|] eqn:V; [|discriminate].
    inversion E; subst T j; clear E.
    assert (C : length ts = length xs /\ forallb (replay_type_shape depth) ts = true /\
      k + fold_right (fun U acc => replay_type_nodes depth U + acc) 0 ts = n).
    { clear B. revert ts n k V. induction xs as [|x xs Tail]; intros ts n k V; cbn [decode_type_vector] in V.
      - inversion V; subst. simpl. repeat split; lia.
      - destruct (decode_native_type depth n x) as [[U m]|] eqn:D; [|discriminate].
        destruct (decode_type_vector (decode_native_type depth) m xs) as [[us p]|] eqn:F; [|discriminate].
        inversion V; subst ts p. destruct (IH _ _ _ _ D) as [S N].
        destruct (Tail _ _ _ F) as [L [A M]]. cbn [length forallb fold_right]. rewrite S,A,L. repeat split; lia. }
    destruct C as [L [A N]]. cbn [replay_type_shape replay_type_nodes]. rewrite L,B,A. split; [reflexivity|lia].
  - destruct es as [|x [|y ys]]; try discriminate.
    destruct (0 <? extent)%Z; [|discriminate].
    destruct (decode_native_type depth n x) as [[U j]|] eqn:D; [|discriminate].
    inversion E; subst. destruct (IH _ _ _ _ D) as [S N].
    cbn [replay_type_shape replay_type_nodes]. split; [exact S|lia].
  - destruct f as [|[|f]]; inversion E; subst; cbn [replay_type_shape replay_type_nodes]; split; auto; lia.
  - discriminate.
Qed.

Lemma decoded_replay_check : forall depth n raw T,
  (exists k, decode_native_type depth n raw = Some (T,k)) ->
  replay_type_shape depth T && (replay_type_nodes depth T <=? n) = true.
Proof.
  intros depth n raw T [k D]. destruct (decoded_replay_budget _ _ _ _ _ D) as [S N].
  apply andb_true_iff. split; [exact S|]. apply Nat.leb_le. lia.
Qed.

Lemma supported_native_decode : forall T, native_type_supported T = true ->
  admit_native_type (encode_native_type T) = Some T.
Proof.
  intros T. unfold native_type_supported. generalize (admit_native_type (encode_native_type T)).
  intros [U|] E; [apply ty_eqb_eq in E; now subst U|discriminate].
Qed.

(* Do not expand the fixed 65-level traversal during conversion. *)
Local Opaque replay_type_shape replay_type_nodes decode_native_type.
Lemma supported_replay_budget : forall T, native_type_supported T = true -> replay_type_budget T = true.
Proof.
  intros T H. unfold replay_type_budget.
  exact (decoded_replay_check 65 4096 _ T
    (admitted_native_type_result _ T (supported_native_decode T H))).
Qed.

Lemma inferred_replay_shape : forall fuel sig locals t T,
  infer_native_type sig locals fuel t = Some T -> replay_term_shape fuel t = true.
Proof.
  induction fuel as [|k IH]; intros sig locals t T E; [discriminate|].
  assert (Children : forall ts As, infer_children (infer_native_type sig locals k) ts = Some As ->
      forallb (replay_term_shape k) ts = true).
  { induction ts as [|u us Tail]; intros As C; [reflexivity|]. cbn [infer_children] in C.
    destruct (infer_native_type sig locals k u) as [U|] eqn:D; [|discriminate].
    destruct (infer_children (infer_native_type sig locals k) us) as [rest|] eqn:F; [|discriminate].
    cbn [forallb]. rewrite (IH _ _ _ _ D). apply Tail with rest. reflexivity. }
  destruct t as [i|w s v|d ts|o w s ts|D i u|D u x|F b|o U ts];
    cbn [infer_native_type replay_term_shape] in *; try reflexivity.
  - destruct (sig d) as [[ps R]|]; [|discriminate].
    destruct (length ps =? length ts); [|discriminate].
    destruct (infer_children _ ts) eqn:C; [eapply Children; exact C|discriminate].
  - destruct (native_integer_guard o w s (length ts)); [|discriminate].
    destruct (infer_children _ ts) eqn:C; [eapply Children; exact C|discriminate].
  - destruct D; try discriminate. destruct (native_type_supported _) eqn:S; [|discriminate].
    destruct (nth_error _ i); [|discriminate]. destruct (teq _ _) eqn:Q; [|discriminate].
    apply teq_true in Q. rewrite (supported_replay_budget _ S). eapply IH; exact Q.
  - destruct (native_element_domain D && teq _ _) eqn:B; [|discriminate].
    apply andb_true_iff in B as [S Q]. apply teq_true in Q.
    assert (OK : native_type_supported D = true).
    { destruct D; cbn [native_element_domain] in S; try discriminate; exact S. }
    destruct (infer_native_type sig locals k x) eqn:X; [|discriminate].
    rewrite (supported_replay_budget _ OK), (IH _ _ _ _ Q), (IH _ _ _ _ X). reflexivity.
  - destruct (infer_children _ ts) eqn:C; [|discriminate].
    destruct (native_type_supported U) eqn:S; [|discriminate].
    rewrite (supported_replay_budget _ S). eapply Children; exact C.
Qed.

Theorem bounded_define_refines : forall ds row next,
  bounded_define ds row = Some next -> context_define ds row = Some next.
Proof.
  intros ds [key ps R b] next E. cbn [bounded_define] in E.
  destruct (replay_lookup ds key) eqn:L; [discriminate|].
  destruct ((Z.of_nat key <=? uint32_max)%Z && forallb native_type_supported ps && native_type_supported R) eqn:S;
    [|discriminate].
  apply andb_true_iff in S as [S RT]. apply andb_true_iff in S as [_ PS].
  destruct (infer_native_public (replay_sig ds) ps definition_typing_depth b) as [T|] eqn:B;
    [|discriminate].
  destruct (ty_eqb T R) eqn:Q; [|discriminate].
  apply ty_eqb_eq in Q. subst T.
  assert (Shape : replay_term_budget b = true).
  { unfold infer_native_public in B. destruct (Z.of_nat definition_typing_depth <? uint32_max)%Z;
      [eapply inferred_replay_shape; exact B|discriminate]. }
  unfold context_define. cbn [definition_id]. rewrite L. unfold replay_def_ok.
  unfold definition_typing_depth in B. rewrite PS, RT, Shape, B, teq_some. exact E.
Qed.
Theorem bounded_define_previous_only : forall ds key ps R b next callee,
  bounded_define ds (ReplayDefinition key ps R b) = Some next ->
  In callee (call_ids b) -> In callee (map definition_id ds) /\ callee <> key.
Proof.
  intros. eapply context_define_only_previous_calls; [eapply bounded_define_refines; eauto|eauto].
Qed.

Fixpoint bounded_admit (ds pending : list replay_definition) {struct pending}
    : option (list replay_definition) :=
  match pending with
  | [] => Some ds
  | row :: rest => match bounded_define ds row with
    | Some next => bounded_admit next rest | None => None end
  end.
Theorem bounded_admit_refines : forall pending ds result,
  bounded_admit ds pending = Some result -> native_admit_sequence ds pending = Some result.
Proof.
  induction pending as [|row pending IH]; intros ds result E; cbn [bounded_admit] in E.
  - exact E.
  - destruct (bounded_define ds row) as [next|] eqn:D; [|discriminate].
    cbn [native_admit_sequence]. rewrite (bounded_define_refines ds row next D).
    eapply IH; exact E.
Qed.
Theorem bounded_admit_replay : forall pending result,
  bounded_admit [] pending = Some result -> replay_admit [] pending = Some (rev result).
Proof.
  intros. apply native_empty_admission_refines_replay. eapply bounded_admit_refines; eauto.
Qed.
Theorem bounded_admit_valid : forall pending result,
  bounded_admit [] pending = Some result -> forallb (replay_def_ok (rev result)) (rev result) = true.
Proof.
  intros pending result E. eapply replay_admit_valid. eapply bounded_admit_replay; eauto.
Qed.

Theorem bounded_admit_exact_order : forall pending ds result,
  bounded_admit ds pending = Some result -> result = ds ++ pending.
Proof.
  induction pending as [|[key ps R b] pending IH]; intros ds result E; cbn [bounded_admit] in E.
  - inversion E; subst. now rewrite app_nil_r.
  - destruct (bounded_define ds (ReplayDefinition key ps R b)) as [next|] eqn:D; [|discriminate].
    apply bounded_define_refines in D.
    destruct (context_define_success ds key ps R b next D) as [_ [_ [_ [_ ->]]]].
    rewrite (IH _ _ E), <- app_assoc. reflexivity.
Qed.
Theorem bounded_admit_unique : forall pending ds result,
  NoDup (map definition_id ds) -> bounded_admit ds pending = Some result ->
  NoDup (map definition_id result).
Proof.
  induction pending as [|[key ps R b] pending IH]; intros ds result U E; cbn [bounded_admit] in E.
  - inversion E; subst. exact U.
  - destruct (bounded_define ds (ReplayDefinition key ps R b)) as [next|] eqn:D; [|discriminate].
    apply bounded_define_refines in D.
    destruct (context_define_success ds key ps R b next D) as [L [_ [_ [_ ->]]]].
    eapply IH; [|exact E]. rewrite map_app. apply nodup_snoc; [exact U|].
    cbn [definition_id]. now apply lookup_absent.
Qed.
Lemma replay_body_reverse_unique : forall ds d,
  NoDup (map definition_id ds) -> replay_body (rev ds) d = replay_body ds d.
Proof.
  intros ds d H. unfold replay_body. now rewrite (lookup_reverse_unique ds d H).
Qed.

(* A ranking function for the native ordered definition vector. An absent
   identifier has rank length ds; a present one has its first position.
   No assumption about numeric order of externally supplied DefIds. *)
Fixpoint admission_rank (ds : list replay_definition) (id : nat) : nat :=
  match ds with
  | [] => 0
  | row :: rest => if Nat.eqb id (definition_id row) then 0 else S (admission_rank rest id)
  end.
Lemma admission_rank_absent : forall ds id,
  ~ In id (map definition_id ds) -> admission_rank ds id = length ds.
Proof.
  induction ds as [|row ds IH]; intros id H; cbn [admission_rank length map] in *; [reflexivity|].
  destruct (Nat.eqb id (definition_id row)) eqn:E.
  - apply Nat.eqb_eq in E. exfalso. apply H. now left.
  - f_equal. apply IH. intro I. apply H. now right.
Qed.
Lemma admission_rank_present : forall ds id,
  In id (map definition_id ds) -> admission_rank ds id < length ds.
Proof.
  induction ds as [|row ds IH]; intros id H; cbn [admission_rank length map] in *; [contradiction|].
  destruct (Nat.eqb id (definition_id row)) eqn:E; [lia|].
  apply Nat.eqb_neq in E. destruct H as [H|H]; [congruence|].
  specialize (IH id H). lia.
Qed.
Lemma admission_rank_snoc_present : forall ds row id,
  In id (map definition_id ds) -> admission_rank (ds ++ [row]) id = admission_rank ds id.
Proof.
  induction ds as [|r ds IH]; intros row id H; cbn [admission_rank app map] in *; [contradiction|].
  destruct (Nat.eqb id (definition_id r)) eqn:E; [reflexivity|].
  apply Nat.eqb_neq in E. destruct H as [H|H]; [congruence|].
  f_equal. now apply IH.
Qed.
Lemma admission_rank_snoc_fresh : forall ds row,
  ~ In (definition_id row) (map definition_id ds) ->
  admission_rank (ds ++ [row]) (definition_id row) = length ds.
Proof.
  induction ds as [|r ds IH]; intros row H; cbn [admission_rank app length map] in *.
  - now rewrite Nat.eqb_refl.
  - destruct (Nat.eqb (definition_id row) (definition_id r)) eqn:E.
    + apply Nat.eqb_eq in E. exfalso. apply H. now left.
    + f_equal. apply IH. intro I. apply H. now right.
Qed.
Definition row_body (row : replay_definition) : term :=
  match row with ReplayDefinition _ _ _ b => b end.
Definition ordered_dependencies (ds : list replay_definition) : Prop :=
  forall row, In row ds -> forall callee, In callee (call_ids (row_body row)) ->
    In callee (map definition_id ds) /\ admission_rank ds callee < admission_rank ds (definition_id row).

Theorem bounded_define_ordered : forall ds row next,
  ordered_dependencies ds -> bounded_define ds row = Some next -> ordered_dependencies next.
Proof.
  intros ds [key ps R b] next Ordered E.
  pose proof (bounded_define_refines _ _ _ E) as D.
  destruct (context_define_success ds key ps R b next D) as [Fresh [_ [_ [_ N]]]].
  subst next. intros row Member callee Called.
  apply in_app_or in Member. destruct Member as [Old|New].
  - destruct (Ordered row Old callee Called) as [Present Rank].
    split.
    + rewrite map_app. apply in_or_app. now left.
    + rewrite (admission_rank_snoc_present ds _ callee Present).
      rewrite (admission_rank_snoc_present ds _ (definition_id row)) by (apply in_map; exact Old).
      exact Rank.
  - cbn [In] in New. destruct New as [<-|New]; [|contradiction].
    cbn [row_body definition_id] in Called |- *.
    destruct (bounded_define_previous_only ds key ps R b _ callee E Called) as [Present _].
    split.
    + rewrite map_app. apply in_or_app. now left.
    + rewrite (admission_rank_snoc_present ds _ callee Present).
      change (admission_rank ds callee < admission_rank (ds ++ [ReplayDefinition key ps R b]) (definition_id (ReplayDefinition key ps R b))).
      rewrite admission_rank_snoc_fresh.
      * now apply admission_rank_present.
      * cbn [definition_id]. now apply lookup_absent.
Qed.
Theorem bounded_admit_ordered : forall pending ds result,
  ordered_dependencies ds -> bounded_admit ds pending = Some result -> ordered_dependencies result.
Proof.
  induction pending as [|row pending IH]; intros ds result O E; cbn [bounded_admit] in E.
  - inversion E; subst. exact O.
  - destruct (bounded_define ds row) as [next|] eqn:D; [|discriminate].
    eapply IH; [eapply bounded_define_ordered; eauto|exact E].
Qed.
Definition direct_dependency ds callee caller : Prop :=
  exists row, In row ds /\ definition_id row = caller /\ In callee (call_ids (row_body row)).
Theorem direct_dependency_decreases : forall ds,
  ordered_dependencies ds -> forall callee caller,
  direct_dependency ds callee caller -> admission_rank ds callee < admission_rank ds caller.
Proof.
  intros ds O callee caller [row [M [<- C]]]. exact (proj2 (O row M callee C)).
Qed.
Theorem ordered_dependencies_well_founded : forall ds,
  ordered_dependencies ds -> well_founded (direct_dependency ds).
Proof.
  intros ds O. apply (well_founded_lt_compat nat (admission_rank ds)).
  now apply direct_dependency_decreases.
Qed.
Corollary bounded_admit_well_founded : forall pending ds,
  bounded_admit [] pending = Some ds -> well_founded (direct_dependency ds).
Proof.
  intros pending ds E. apply ordered_dependencies_well_founded.
  apply (bounded_admit_ordered pending [] ds); [intros row H; inversion H|exact E].
Qed.

(* Derive the logical context from admitted rows, not from externally
   supplied signature/body functions. The interpretation M is the normal
   semantic hypothesis of soundness, not a C++ execution axiom. *)
Definition admitted_context ds (H : forallb (replay_def_ok ds) ds = true) : context :=
  {| c_sig := replay_sig ds; c_body := replay_body ds;
     c_sig_ok := replay_signature_ok ds H;
     c_body_typed := replay_body_typed ds H |}.
Definition checked_context_from_rows ds : option context :=
  match Bool.bool_dec (forallb (replay_def_ok (rev ds)) (rev ds)) true with
  | left H => Some (admitted_context (rev ds) H)
  | right _ => None
  end.
Definition bounded_context (pending : list replay_definition) : option context :=
  match bounded_admit [] pending with
  | Some ds => checked_context_from_rows ds
  | None => None
  end.
Theorem bounded_context_exact : forall pending C,
  bounded_context pending = Some C ->
  exists ds, bounded_admit [] pending = Some ds /\
    (forall d, c_sig C d = replay_sig (rev ds) d) /\
    (forall d, c_body C d = replay_body (rev ds) d) /\
    well_founded (direct_dependency ds).
Proof.
  intros pending C E. unfold bounded_context, checked_context_from_rows in E.
  destruct (bounded_admit [] pending) as [ds|] eqn:D; [|discriminate].
  destruct (Bool.bool_dec (forallb (replay_def_ok (rev ds)) (rev ds)) true) as [H|H]; [|discriminate].
  inversion E; subst C. exists ds. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. eapply bounded_admit_well_founded; eauto.
Qed.
Theorem bounded_context_exists : forall pending ds,
  bounded_admit [] pending = Some ds -> exists C, bounded_context pending = Some C.
Proof.
  intros pending ds E. unfold bounded_context, checked_context_from_rows. rewrite E.
  destruct (Bool.bool_dec (forallb (replay_def_ok (rev ds)) (rev ds)) true) as [H|H].
  - eexists; reflexivity.
  - exfalso. apply H. eapply bounded_admit_valid; eauto.
Qed.

(* Integrate admission with the existing owned public entry point. This
   still models represented native values, not the C++ interpreter. *)
Definition admitted_owned_check pending depth degree limit l m facts pol fuel budget h goal evidence P e : acceptance_result :=
  match bounded_context pending with
  | Some C => owned_kernel_check C depth degree limit l m facts pol fuel budget h goal evidence P e
  | None => Some (Returned h None)
  end.
Theorem admitted_owned_check_refines : forall pending depth degree limit l m facts pol fuel budget h goal evidence P e after copy,
  (0 <= limit <= uint64_max)%Z -> recursive_heap_wf h ->
  admitted_owned_check pending depth degree limit l m facts pol fuel budget h goal evidence P e = Some (Returned after (Some copy)) ->
  exists C, bounded_context pending = Some C /\
    kernel_check_at_normal C (S depth) l check_certificate P e = true /\
    read_live_tree after copy = Some (prop_layout P).
Proof.
  intros pending depth degree limit l m facts pol fuel budget h goal evidence P e after copy L W E.
  unfold admitted_owned_check in E. destruct (bounded_context pending) as [C|] eqn:D; [|discriminate].
  exists C. split; [reflexivity|].
  destruct (owned_kernel_refines C depth degree limit l m facts pol fuel budget h goal evidence P e after copy L W E)
    as [K [_ [R _]]]. auto.
Qed.
Theorem admitted_owned_check_sound : forall pending C (M : model C) depth degree limit l m facts pol fuel budget h goal evidence P e after copy,
  bounded_context pending = Some C -> (0 <= limit <= uint64_max)%Z -> recursive_heap_wf h ->
  admitted_owned_check pending depth degree limit l m facts pol fuel budget h goal evidence P e = Some (Returned after (Some copy)) ->
  forall accepted, read_live_tree after copy = Some (prop_layout accepted) ->
    accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros pending C M depth degree limit l m facts pol fuel budget h goal evidence P e after copy D L W E accepted A.
  unfold admitted_owned_check in E. rewrite D in E.
  eapply owned_kernel_sound; eauto.
Qed.

Definition context_i8 := TInt 8 true.
Definition context_base_row := ReplayDefinition 42 [] context_i8 (Lit 8 true 0%Z).
Definition context_call_row := ReplayDefinition 3 [] context_i8 (Call 42 []).
Example bounded_context_nonmonotone_ids : bounded_admit [] [context_base_row;context_call_row] = Some [context_base_row;context_call_row].
Proof. vm_compute. reflexivity. Qed.
Example bounded_context_forward_refused : bounded_admit [] [context_call_row;context_base_row] = None.
Proof. vm_compute. reflexivity. Qed.
Example bounded_context_duplicate_refused : bounded_admit [] [context_base_row;context_base_row] = None.
Proof. vm_compute. reflexivity. Qed.
Theorem bounded_context_id_overflow_refused : forall key ps R b,
  (uint32_max < Z.of_nat key)%Z -> bounded_define [] (ReplayDefinition key ps R b) = None.
Proof. intros key ps R b H. cbn [bounded_define replay_lookup].
  assert (E : (Z.of_nat key <=? uint32_max)%Z = false) by (apply Z.leb_gt; exact H).
  rewrite E. reflexivity. Qed.
Example bounded_context_unused_malformed_type_refused : bounded_define []
  (ReplayDefinition 42 [TValue String.EmptyString []] context_i8 (Lit 8 true 0%Z)) = None.
Proof. vm_compute. reflexivity. Qed.

Theorem bounded_context_native_tables : forall pending C,
  bounded_context pending = Some C ->
  (forall d, c_sig C d = replay_sig pending d) /\
  (forall d, c_body C d = replay_body pending d) /\
  NoDup (map definition_id pending) /\ well_founded (direct_dependency pending).
Proof.
  intros pending C E. destruct (bounded_context_exact _ _ E) as [ds [D [Sig [Body WF]]]].
  pose proof (bounded_admit_unique pending [] ds ltac:(constructor) D) as U.
  pose proof (bounded_admit_exact_order pending [] ds D) as Order. cbn in Order. subst ds.
  split.
  - intro d. rewrite Sig. now apply replay_sig_reverse_unique.
  - split.
    + intro d. rewrite Body. now apply replay_body_reverse_unique.
    + auto.
Qed.

(* The final result is never created when admission failed. *)
Theorem rejected_context_no_acceptance : forall pending depth degree limit l m facts pol fuel budget h goal evidence P e,
  bounded_context pending = None ->
  admitted_owned_check pending depth degree limit l m facts pol fuel budget h goal evidence P e = Some (Returned h None).
Proof. intros. unfold admitted_owned_check. now rewrite H. Qed.

Example bounded_context_rejects_unknown_call :
  bounded_define [] context_call_row = None.
Proof. vm_compute. reflexivity. Qed.
Example bounded_context_rejects_self_call :
  bounded_define [] (ReplayDefinition 42 [] context_i8 (Call 42 [])) = None.
Proof. vm_compute. reflexivity. Qed.

(* The actual Context owns a vector of definitions. Reuse the existing
   vector state (capacity, epoch, element stamps); successful validation alone
   does not commit a new definition until the push returns normally. *)
Definition context_vector := vector_state replay_definition.
Definition vector_context_define (row : replay_definition) capacity failure
    : computation context_vector bool := fun v =>
  match bounded_define (vector_values v) row with
  | None => Returned v false
  | Some _ => bind (vector_push row capacity failure) (fun _ => pure true) v
  end.
Theorem vector_context_commit : forall row capacity failure v w,
  vector_wf v -> vector_context_define row capacity failure v = Returned w true ->
  vector_wf w /\ bounded_define (vector_values v) row = Some (vector_values w).
Proof.
  intros [key ps R b] capacity failure v w W E.
  unfold vector_context_define in E.
  destruct (bounded_define (vector_values v) (ReplayDefinition key ps R b)) as [next|] eqn:D;
    [|discriminate]. unfold bind, pure in E.
  destruct (vector_push (ReplayDefinition key ps R b) capacity failure v) as [v' u|v' ex| |] eqn:P;
    try discriminate. destruct u. inversion E; subst v'.
  split; [eapply vector_push_wf; eauto|].
  pose proof (bounded_define_refines _ _ _ D) as A.
  destruct (context_define_success _ _ _ _ _ _ A) as [_ [_ [_ [_ N]]]].
  rewrite (vector_push_values _ _ _ _ _ _ P), <- N. reflexivity.
Qed.
Theorem vector_context_reject_unchanged : forall row capacity failure v w,
  vector_context_define row capacity failure v = Returned w false -> w = v.
Proof.
  intros row capacity failure v w E. unfold vector_context_define in E.
  destruct (bounded_define (vector_values v) row); [|congruence].
  unfold bind, pure in E. destruct (vector_push row capacity failure v); try discriminate.
Qed.
Theorem vector_context_exception_unchanged : forall row capacity failure v w ex,
  vector_context_define row capacity failure v = Raised w ex -> w = v.
Proof.
  intros row capacity failure v w ex E. unfold vector_context_define in E.
  destruct (bounded_define (vector_values v) row); [|discriminate].
  unfold bind, pure in E. destruct (vector_push row capacity failure v) as [v' a|v' e| |] eqn:P;
    try discriminate. inversion E; subst. symmetry. eapply vector_push_exception_unchanged; eauto.
Qed.
Theorem lookup_at_admission_rank : forall ds id,
  nth_error ds (admission_rank ds id) = replay_lookup ds id.
Proof.
  induction ds as [|[key ps R b] ds IH]; intro id; cbn [admission_rank definition_id replay_lookup].
  - reflexivity.
  - destruct (Nat.eqb id key); [reflexivity|apply IH].
Qed.
Definition vector_context_lookup (v : context_vector) (id : nat) : option vector_reference :=
  vector_borrow v (admission_rank (vector_values v) id).
Theorem vector_context_lookup_exact : forall v id row,
  replay_lookup (vector_values v) id = Some row ->
  exists r, vector_context_lookup v id = Some r /\ vector_read_reference r v = Returned v row.
Proof.
  intros v id row E. unfold vector_context_lookup.
  pose proof (lookup_at_admission_rank (vector_values v) id) as N. rewrite E in N.
  unfold vector_values at 1 in N. rewrite nth_error_map in N.
  destruct (nth_error (vector_entries v) (admission_rank (vector_values v) id)) as [[stamp x]|] eqn:D;
    [|discriminate]. cbn in N. inversion N; subst x.
  unfold vector_borrow. rewrite D. eexists. split; [reflexivity|].
  eapply borrowed_vector_reference_reads; [unfold vector_borrow; rewrite D; reflexivity|exact D].
Qed.
Theorem vector_context_lookup_absent : forall v id,
  replay_lookup (vector_values v) id = None -> vector_context_lookup v id = None.
Proof.
  intros v id E. unfold vector_context_lookup, vector_borrow.
  pose proof (lookup_at_admission_rank (vector_values v) id) as N. rewrite E in N.
  unfold vector_values at 1 in N. rewrite nth_error_map in N.
  destruct (nth_error (vector_entries v) (admission_rank (vector_values v) id)) as [[stamp x]|];
    [discriminate|reflexivity].
Qed.
Corollary vector_context_reallocation_invalid : forall row capacity failure v w id r,
  vector_context_lookup v id = Some r -> vector_context_define row capacity failure v = Returned w true ->
  vector_epoch v <> vector_epoch w -> vector_read_reference r w = Undefined.
Proof.
  intros row capacity failure v w id r B _ E. unfold vector_context_lookup in B.
  eapply vector_reference_reallocation_invalid; eauto.
Qed.

(* Each call can make a different allocation/capacity choice. A refusal
   stops the sequence; exceptions propagate and are not normal refusals. *)
Definition context_allocation_policy := replay_definition -> context_vector -> nat * option exception_kind.
Fixpoint vector_context_admit (policy : context_allocation_policy) (pending : list replay_definition)
  : computation context_vector bool := fun v =>
  match pending with
  | [] => Returned v true
  | row :: rest => let '(capacity, failure) := policy row v in
      bind (vector_context_define row capacity failure)
        (fun accepted => if accepted then vector_context_admit policy rest else pure false) v
  end.
Theorem vector_context_admit_refines : forall pending policy v w,
  vector_wf v -> vector_context_admit policy pending v = Returned w true ->
  vector_wf w /\ bounded_admit (vector_values v) pending = Some (vector_values w).
Proof.
  induction pending as [|row pending IH]; intros policy v w W E; cbn [vector_context_admit] in E.
  - inversion E; subst. split; [exact W|reflexivity].
  - destruct (policy row v) as [capacity failure]. unfold bind in E.
    destruct (vector_context_define row capacity failure v) as [next accepted|next ex| |] eqn:D;
      try discriminate. destruct accepted; [|discriminate].
    destruct (vector_context_commit _ _ _ _ _ W D) as [W' B].
    destruct (IH policy next w W' E) as [W'' A]. split; [exact W''|].
    cbn [bounded_admit]. rewrite B. exact A.
Qed.
Corollary vector_context_admit_from_empty : forall identity pending policy w,
  vector_context_admit policy pending (vector_empty identity) = Returned w true ->
  vector_wf w /\ vector_values w = pending /\
  NoDup (map definition_id (vector_values w)) /\
  well_founded (direct_dependency (vector_values w)).
Proof.
  intros identity pending policy w E.
  destruct (vector_context_admit_refines pending policy _ w (vector_empty_wf _ identity) E) as [W B].
  change (bounded_admit [] pending = Some (vector_values w)) in B.
  pose proof (bounded_admit_exact_order _ _ _ B) as A. cbn in A.
  split; [exact W|]. split; [exact A|]. split.
  - apply (bounded_admit_unique pending [] _); [constructor|exact B].
  - eapply bounded_admit_well_founded; eauto.
Qed.
Example vector_context_failed_growth_keeps_empty :
  vector_context_define context_base_row 1 (Some AllocationFailure) (vector_empty 0) =
    Raised (vector_empty 0) AllocationFailure.
Proof. vm_compute. reflexivity. Qed.

(* Run the vector admission before the public checker. The conversion from
   the committed vector to the proof-level Context is shared with the
   bounded admission above; there is no second admission implementation.
   Context storage and caller payload storage remain abstract separate states. *)
Definition vector_admitted_owned_check identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e
    : acceptance_result :=
  match vector_context_admit policy pending (vector_empty identity) with
  | Returned v true => match checked_context_from_rows (vector_values v) with
    | Some C => owned_kernel_check C depth degree limit l m facts pol fuel budget h goal evidence P e
    | None => Some (Returned h None) end
  | Returned _ false => Some (Returned h None)
  | Raised _ ex => Some (Raised h ex)
  | Undefined => Some Undefined
  | Terminated => Some Terminated
  end.
Theorem vector_admitted_owned_check_agrees : forall identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e v,
  vector_context_admit policy pending (vector_empty identity) = Returned v true ->
  vector_admitted_owned_check identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e =
  admitted_owned_check pending depth degree limit l m facts pol fuel budget h goal evidence P e.
Proof.
  intros identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e v E.
  unfold vector_admitted_owned_check, admitted_owned_check, bounded_context. rewrite E.
  destruct (vector_context_admit_refines pending policy _ v (vector_empty_wf _ identity) E) as [_ B].
  change (bounded_admit [] pending = Some (vector_values v)) in B. now rewrite B.
Qed.
Theorem vector_admitted_owned_check_success : forall identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e after copy,
  vector_admitted_owned_check identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e = Some (Returned after (Some copy)) ->
  exists v, vector_context_admit policy pending (vector_empty identity) = Returned v true.
Proof.
  intros identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e after copy E.
  unfold vector_admitted_owned_check in E.
  destruct (vector_context_admit policy pending (vector_empty identity)) as [v b|v ex| |] eqn:D;
    try discriminate. destruct b; [|discriminate]. eexists; reflexivity.
Qed.
Theorem vector_admitted_owned_check_refines : forall identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e after copy,
  (0 <= limit <= uint64_max)%Z -> recursive_heap_wf h ->
  vector_admitted_owned_check identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e = Some (Returned after (Some copy)) ->
  exists C, bounded_context pending = Some C /\
    kernel_check_at_normal C (S depth) l check_certificate P e = true /\
    (forall d, c_sig C d = replay_sig pending d) /\
    (forall d, c_body C d = replay_body pending d) /\
    well_founded (direct_dependency pending) /\ read_live_tree after copy = Some (prop_layout P).
Proof.
  intros identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e after copy L W E.
  pose proof (vector_admitted_owned_check_success identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e after copy E) as [v V].
  rewrite (vector_admitted_owned_check_agrees identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e v V) in E.
  destruct (admitted_owned_check_refines pending depth degree limit l m facts pol fuel budget h goal evidence P e after copy L W E) as [C [D [K R]]].
  destruct (bounded_context_native_tables _ _ D) as [Sig [Body [_ WF]]].
  exists C. exact (conj D (conj K (conj Sig (conj Body (conj WF R))))).
Qed.
Theorem vector_admitted_owned_check_sound : forall identity policy pending C (M : model C) depth degree limit l m facts pol fuel budget h goal evidence P e after copy,
  bounded_context pending = Some C -> (0 <= limit <= uint64_max)%Z -> recursive_heap_wf h ->
  vector_admitted_owned_check identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e = Some (Returned after (Some copy)) ->
  forall accepted, read_live_tree after copy = Some (prop_layout accepted) ->
    accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros identity policy pending C M depth degree limit l m facts pol fuel budget h goal evidence P e after copy D L W E accepted A.
  pose proof (vector_admitted_owned_check_success identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e after copy E) as [v V].
  rewrite (vector_admitted_owned_check_agrees identity policy pending depth degree limit l m facts pol fuel budget h goal evidence P e v V) in E.
  eapply admitted_owned_check_sound; eauto.
Qed.
