(* RFC 0040. A family binds its indices in order, then its carrier.
   The final actual is the value whose membership is being stated.
   Earlier actuals stay outside all binders still to be instantiated. *)
From Stdlib Require Import List Arith Lia ZArith.
From CppL Require Import Syntax Typing Semantics Linear Certificate.
From CppL Require Import EvidenceReplay OrderedModel.
Import ListNotations.

Fixpoint specialize_family (args : list term) (P : prop) :=
  match args with
  | [] => P
  | a :: rest => specialize_family rest (pinst a (length rest) P)
  end.

(* Partial application deliberately retains self, so the first index
   crosses one more binder than the remaining index count. *)
Fixpoint specialize_indices (args : list term) (P : prop) :=
  match args with
  | [] => P
  | a :: rest => specialize_indices rest (pinst a (S (length rest)) P)
  end.

Theorem apply_then_member : forall args self P,
  pinst self 0 (specialize_indices args P) = specialize_family (args ++ [self]) P.
Proof.
  induction args as [|a rest IH]; intros self P; [reflexivity|].
  cbn [specialize_indices app specialize_family].
  rewrite length_app. cbn [length]. rewrite Nat.add_1_r. apply IH.
Qed.

Theorem family_formation : forall sig,
  (forall d ps R, sig d = Some (ps,R) -> ty_ok R = true) ->
  forall G args binders,
  Forall2 (fun a U => type_of sig G a = Some U) args binders ->
  forall P, valid sig G (specialize_family args P) = valid sig (rev binders ++ G) P.
Proof.
  intros sig S G args binders A. induction A as [|a U args bs T A IH]; intros P.
  - reflexivity.
  - cbn [specialize_family rev]. rewrite IH, <- app_assoc. cbn [app].
    assert (length args = length (rev bs)) as L.
    { rewrite length_rev. clear IH. induction A; simpl; congruence. }
    rewrite L. apply valid_pinst with (sig := sig); assumption.
Qed.

Theorem family_meaning : forall Abs (I : interp Abs) args rho P,
  holds Abs I rho (specialize_family args P) <->
  holds Abs I (rev (map (eval Abs I rho) args) ++ rho) P.
Proof.
  intros Abs I args rho. induction args as [|a rest IH]; intros P; [reflexivity|].
  cbn [specialize_family map rev]. rewrite IH, <- app_assoc. cbn [app].
  rewrite holds_pinst by (rewrite length_app, length_rev, length_map; lia).
  set (xs := rev (map (eval Abs I rho) rest)).
  assert (length rest = length xs) as L by (unfold xs; rewrite length_rev, length_map; reflexivity).
  rewrite L, firstn_app, skipn_app, firstn_all, skipn_all, Nat.sub_diag.
  cbn. rewrite app_nil_r. tauto.
Qed.

Theorem family_acceptance : forall C (M : model C) args P e,
  kernel_check C (specialize_family args P) e = true ->
  holds (m_carrier C M) (m_interp C M)
    (rev (map (eval _ (m_interp C M) []) args)) P.
Proof.
  intros C M args P e A. apply (kernel_sound C M) in A.
  apply family_meaning in A. rewrite app_nil_r in A. exact A.
Qed.

(* The emitted calls take the original arguments, the predecessor and
   the result at that predecessor. Relate the row equations to primitive
   recursion for any carrier and interpretation. *)
Section Recursion.
Local Open Scope nat_scope.
Variable Abs : Type.
Variable I : interp Abs.
Variable args : list (val Abs).
Variable step : nat.
Variable row : nat -> nat.

Fixpoint iterate_rank (n : nat) : val Abs :=
  match n with
  | 0 => i_call Abs I (row 0) args
  | S k => i_call Abs I step (args ++ [VZ (Z.of_nat k); iterate_rank k])
  end.

Definition successor_body (xs : list term) k :=
  Call step (xs ++ [Lit 0 true (Z.of_nat k); Call (row k) xs]).

Theorem structural_recursion : forall n xs,
  map (eval Abs I (rev args)) xs = args ->
  (forall k, k < n -> i_call Abs I (row (S k)) args =
    eval Abs I (rev args) (successor_body xs k)) ->
  i_call Abs I (row n) args = iterate_rank n.
Proof.
  induction n as [|n IH]; intros xs X H; [reflexivity|].
  rewrite H by lia. unfold successor_body. cbn [eval iterate_rank].
  rewrite map_app. cbn [map eval]. rewrite X.
  rewrite (IH xs X) by (intros k K; apply H; lia). reflexivity.
Qed.
End Recursion.

(* Admission and lookup supply the row equations used above. This result
   also applies when the base and step refer to earlier definitions. *)
Theorem admitted_iteration : forall C (M : model C) ps R args xs step row n,
  Forall2 (dom _ (m_interp C M)) ps args ->
  map (eval _ (m_interp C M) (rev args)) xs = args ->
  (forall k, (k < n)%nat ->
     c_sig C (row (S k)) = Some (ps,R) /\
     c_body C (row (S k)) = Some (successor_body step row xs k)) ->
  i_call _ (m_interp C M) (row n) args =
    iterate_rank _ (m_interp C M) args step row n.
Proof.
  intros C M ps R args xs step row n Typed X Rows.
  apply (structural_recursion _ _ _ _ _ n xs X).
  intros k K. destruct (Rows k K) as [Sig Body].
  exact (m_call_body C M _ _ _ _ args Sig Body Typed).
Qed.

(* The emitter passes parameter count - 1 through zero to each call.
   The semantic recursion below reads the original equation bodies
   directly. It does not invoke any of the generated definitions. *)
Definition parameter_terms n := rev (map Var (seq 0 n)).

Lemma parameter_values : forall Abs (I : interp Abs) args,
  map (eval Abs I (rev args)) (parameter_terms (length args)) = args.
Proof.
  intros Abs I args.
  assert (forall (vs : list (val Abs)) prefix,
    map (eval Abs I (prefix ++ vs)) (map Var (seq (length prefix) (length vs))) = vs) as All.
  { induction vs as [|x vs IH]; intros prefix; [reflexivity|].
    cbn [map seq length eval]. rewrite app_nth2 by lia. rewrite Nat.sub_diag. cbn [nth].
    f_equal. specialize (IH (prefix ++ [x])).
    rewrite length_app, <- app_assoc in IH. cbn [app length] in IH.
    rewrite Nat.add_1_r in IH. exact IH. }
  unfold parameter_terms. rewrite map_rev.
  specialize (All (rev args) []). rewrite length_rev in All. cbn [app length] in All.
  rewrite All. apply rev_involutive.
Qed.

Fixpoint by_rank Abs (I : interp Abs) args base step (n : nat) : val Abs :=
  match n with
  | O => eval Abs I (rev args) base
  | S k => eval Abs I (by_rank Abs I args base step k :: VZ (Z.of_nat k) :: rev args) step
  end.

Theorem expanded_equations : forall C (M : model C) ps R args base step first n,
  Forall2 (dom _ (m_interp C M)) ps args ->
  c_sig C first = Some (ps ++ [TInt 0 true; R], R) ->
  c_body C first = Some step ->
  (forall k, (k <= n)%nat -> c_sig C (S first + k)%nat = Some (ps, R)) ->
  c_body C (S first) = Some base ->
  (forall k, (k < n)%nat -> c_body C (S first + S k)%nat =
    Some (successor_body first (fun j => (S first + j)%nat) (parameter_terms (length ps)) k)) ->
  i_call _ (m_interp C M) (S first + n)%nat args = by_rank _ (m_interp C M) args base step n.
Proof.
  intros C M ps R args base step first n A Sg B Rows Zero Steps.
  assert (length ps = length args) as L by (clear Sg B Rows Zero Steps; induction A; simpl; congruence).
  induction n as [|n IH].
  - rewrite Nat.add_0_r. cbn [by_rank].
    specialize (Rows O (Nat.le_refl O)). rewrite Nat.add_0_r in Rows.
    exact (m_call_body C M _ _ _ _ args Rows Zero A).
  - rewrite (m_call_body C M _ _ _ _ args (Rows (S n) (Nat.le_refl _)) (Steps n (Nat.lt_succ_diag_r n)) A).
    unfold successor_body. cbn [eval]. rewrite map_app. cbn [map eval]. rewrite L, parameter_values.
    assert (dom _ (m_interp C M) R (i_call _ (m_interp C M) (S first + n)%nat args)) as D.
    { exact (m_call_ok C M _ _ _ _ (Rows n (Nat.le_succ_diag_r _)) A). }
    rewrite (m_call_body C M _ _ _ _ _ Sg B).
    + rewrite rev_app_distr. cbn [rev app by_rank].
      rewrite IH; [reflexivity|intros; apply Rows; lia|intros; apply Steps; lia].
    + apply Forall2_app; [exact A|]. constructor.
      * exists (Z.of_nat n). split; [reflexivity|exact I].
      * constructor; [exact D|constructor].
Qed.

(* Build the actual step, zero and successor entries in admission order.
   The checker stores the reverse list, with the most recent row first. *)
Section Emitter.
Local Open Scope nat_scope.
Variable first : nat.
Variable ps : list ty.
Variable R : ty.
Variable base step : term.

Definition rank_body (k : nat) :=
  match k with
  | O => base
  | S j => successor_body first (fun i => S first + i) (parameter_terms (length ps)) j
  end.

Fixpoint emit_rank (n : nat) : list replay_definition :=
  match n with
  | O => [ReplayDefinition first (ps ++ [TInt 0 true; R]) R step;
          ReplayDefinition (S first) ps R base]
  | S k => emit_rank k ++ [ReplayDefinition (S first + S k) ps R (rank_body (S k))]
  end.

Theorem emitted_lookup : forall n prefix,
  let ds := rev (emit_rank n) ++ prefix in
  replay_lookup ds first = Some (ReplayDefinition first (ps ++ [TInt 0 true; R]) R step) /\
  forall k, k <= n -> replay_lookup ds (S first + k) =
    Some (ReplayDefinition (S first + k) ps R (rank_body k)).
Proof.
  induction n as [|n IH]; intros prefix; cbv zeta.
  - split.
    + cbn [emit_rank rev app replay_lookup].
      destruct (Nat.eqb_spec first (S first)) as [E|E]; [lia|]. now rewrite Nat.eqb_refl.
    + intros k K. assert (k = 0) by lia. subst k. rewrite Nat.add_0_r.
      cbn [emit_rank rev app replay_lookup]. now rewrite Nat.eqb_refl.
  - cbn [emit_rank]. rewrite rev_app_distr. cbn [rev app replay_lookup].
    destruct (IH prefix) as [A B]. split.
    + destruct (Nat.eqb_spec first (S first + S n)) as [E|E]; [lia|]. exact A.
    + intros k K. destruct (Nat.eqb_spec (S first + k) (S first + S n)) as [E|E].
      * assert (k = S n) by lia. now subst k.
      * apply B. lia.
Qed.

Theorem emitted_iteration : forall n prefix ds
    (A : replay_admit [] (prefix ++ emit_rank n) = Some ds)
    (M : model (admitted_context _ _ A)) args,
  Forall2 (dom _ (m_interp _ M)) ps args ->
  i_call _ (m_interp _ M) (S first + n) args =
    by_rank _ (m_interp _ M) args base step n.
Proof.
  intros n prefix ds A M args Typed.
  pose proof (replay_admit_order _ _ _ A) as E.
  rewrite rev_app_distr, app_nil_r in E.
  destruct (emitted_lookup n (rev prefix)) as [Step Rows].
  rewrite <- E in Step, Rows.
  apply (expanded_equations _ M ps R args base step first n Typed);
    cbn [admitted_context c_sig c_body]; unfold replay_sig, replay_body.
  - now rewrite Step.
  - now rewrite Step.
  - intros k K. now rewrite (Rows k K).
  - specialize (Rows O (Nat.le_0_l n)). rewrite Nat.add_0_r in Rows. now rewrite Rows.
  - intros k K. now rewrite (Rows (S k) K).
Qed.
End Emitter.
