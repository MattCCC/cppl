(* A checking procedure for node proofs (docs/SPEC.md MEM-021, MEM-022), and
   its soundness with respect to the judgment.

   check_rule computes, from a node's input context and resources, the
   function's contents table and logical variable types, the certificate's
   chunk index (np_chunk) and the operation, what the node owes and the
   outcome of each edge kind, or refuses. check_rule_sound: what it accepts
   is derivable in the judgment (ResourceJudgment.rule), so every soundness
   theorem stated over the judgment applies to it. It covers every operation
   whose rule is ResourceJudgment.rule: all but Call, Return and Unwind, which
   are derived against summaries (ResourceCheckCall.v), and Store and
   ReadStored, whose rules are of a stored leaf (ResourceCheckStored.v).

   Each branch names the function of resource/src/check_rules.cpp it states
   (Rules::apply). The provenance of a pointer is the first fact for it
   (find_prov, check_state.cpp provenance_of); the chunk is the
   certificate's (np_chunk, Rules::taken), checked to be of the pointer's
   region and, where the access needs it, generation (Rules::through); a
   release's authority and extent are the first of the pointer's region.
   Whether the owed propositions follow from the context is the discharge
   check (ResourceCheckProgram.v), not part of this procedure. *)

From Stdlib Require Import ZArith List Bool Lia String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceValid ResourceStep ResourceRename
  ResourceJudgment.

Local Open Scope nat_scope.

Definition find_prov (R : rstate) (p : pvar) : option provenance := find (fun f => Nat.eqb (pv_ptr f) p) (rs_provs R).

Lemma find_prov_for : forall R p f, find_prov R p = Some f -> prov_for R p f.
Proof.
  intros R p f H. unfold find_prov in H. apply find_some in H as [Hin Heq].
  split; [exact Hin|]. apply Nat.eqb_eq. exact Heq.
Qed.

Definition through_b (R : rstate) (k : nat) (f : provenance) (same_gen : bool) : option chunk :=
  match nth_error (rs_chunks R) k with
  | Some c =>
      if Nat.eqb (fp_region (ch_fp c)) (pv_region f) && (negb same_gen || Nat.eqb (fp_gen (ch_fp c)) (pv_gen f))
      then Some c else None
  | None => None
  end.

Lemma through_b_through : forall R k f g c, through_b R k f g = Some c -> through R k f g c.
Proof.
  intros R k f g c H. unfold through_b in H. destruct (nth_error (rs_chunks R) k) as [c0|] eqn:E; [|discriminate H].
  destruct (Nat.eqb (fp_region (ch_fp c0)) (pv_region f) && (negb g || Nat.eqb (fp_gen (ch_fp c0)) (pv_gen f)))
    eqn:B; [|discriminate H].
  injection H as <-. apply andb_true_iff in B as [B1 B2].
  split; [exact E|split; [apply Nat.eqb_eq; exact B1|]].
  intros ->. cbn in B2. apply Nat.eqb_eq. exact B2.
Qed.

Definition unnamed_b (tbl : list (version * lvar)) (x : lvar) : bool := negb (existsb (fun e => Nat.eqb (snd e) x) tbl).

Lemma unnamed_b_unnamed : forall tbl x, unnamed_b tbl x = true -> unnamed tbl x.
Proof.
  intros tbl x H w. unfold unnamed_b in H. apply negb_true_iff in H.
  induction tbl as [|[w0 c] rest IH]; cbn [contents_of]; [discriminate|].
  cbn [existsb snd] in H. apply orb_false_iff in H as [H1 H2].
  destruct (Nat.eqb w0 w); [|exact (IH H2)].
  intros E. injection E as <-. rewrite Nat.eqb_refl in H1. discriminate H1.
Qed.

Definition held_not_named (tbl : list (version * lvar)) (R : rstate) (t : lvar) : bool :=
  forallb (fun ch => match contents_of tbl (ch_version ch) with Some y => negb (Nat.eqb y t) | None => true end)
    (held_chunks R).

Lemma held_not_named_ok : forall tbl R t, held_not_named tbl R t = true ->
  forall ch, In ch (held_chunks R) -> contents_of tbl (ch_version ch) <> Some t.
Proof.
  intros tbl R t H ch Hin E. unfold held_not_named in H. rewrite forallb_forall in H.
  specialize (H ch Hin). cbv beta in H. rewrite E, Nat.eqb_refl in H. discriminate H.
Qed.

Definition is_initialized (st : ostate) : bool := match st with Initialized => true | _ => false end.
Definition not_absent (st : ostate) : bool := match st with Absent => false | _ => true end.
Definition is_absent (st : ostate) : bool := match st with Absent => true | _ => false end.

Lemma is_whole_ok : forall f, is_whole f = true -> f = whole.
Proof.
  intros [num e] H. unfold is_whole in H. cbn [fnum fexp] in H. apply andb_true_iff in H as [H1 H2].
  apply Z.eqb_eq in H1. apply Nat.eqb_eq in H2. subst. reflexivity.
Qed.

Lemma not_absent_ok : forall st, not_absent st = true -> st <> Absent.
Proof. intros st H E. subst. discriminate H. Qed.

Lemma is_initialized_ok : forall st, is_initialized st = true -> st = Initialized.
Proof. intros [| |] H; [discriminate H|discriminate H|reflexivity]. Qed.

Lemma is_absent_ok : forall st, is_absent st = true -> st = Absent.
Proof. intros [| |] H; [reflexivity|discriminate H|discriminate H]. Qed.

Lemma neqb_ok : forall a b, negb (Nat.eqb a b) = true -> a <> b.
Proof. intros a b H E. subst. rewrite Nat.eqb_refl in H. discriminate H. Qed.

Lemma rform_eqb_ok : forall a b, rform_eqb a b = true -> a = b.
Proof. intros [] [] H; cbn in H; first [reflexivity|discriminate H]. Qed.

(* overwrite_pointer's refusal: no guarded resource of p is held. *)
Definition unguarded_b (R : rstate) (p : pvar) : bool := forallb (fun g => negb (Nat.eqb (gd_ptr g) p)) (rs_guarded R).

Lemma unguarded_b_ok : forall R p, unguarded_b R p = true -> unguarded R p.
Proof.
  intros R p H g Hg. unfold unguarded_b in H. rewrite forallb_forall in H. exact (neqb_ok _ _ (H g Hg)).
Qed.

(* check_state.cpp state_mentions of a region: nowhere. *)
Definition region_free_b (R : rstate) (r : region) : bool :=
  forallb (fun c => negb (Nat.eqb (fp_region (ch_fp c)) r)) (rs_chunks R) &&
  forallb (fun t => negb (Nat.eqb (rl_region t) r)) (rs_releases R) &&
  forallb (fun g => negb (Nat.eqb (pv_region (gd_prov g)) r) &&
                    forallb (fun c => negb (Nat.eqb (fp_region (ch_fp c)) r)) (gd_chunks g) &&
                    forallb (fun t => negb (Nat.eqb (rl_region t) r)) (gd_releases g) &&
                    forallb (fun x => negb (Nat.eqb (ex_region x) r)) (gd_extents g)) (rs_guarded R) &&
  forallb (fun p => negb (Nat.eqb (pv_region p) r)) (rs_provs R) &&
  forallb (fun x => negb (Nat.eqb (ex_region x) r)) (rs_extents R).

Lemma region_free_b_ok : forall R r, region_free_b R r = true -> region_free R r.
Proof.
  intros R r H. unfold region_free_b in H. rewrite !andb_true_iff in H.
  destruct H as [[[[H1 H2] H3] H4] H5]. rewrite forallb_forall in H1, H2, H3, H4, H5.
  split; [|split; [|split; [|split]]].
  - intros c Hc. exact (neqb_ok _ _ (H1 c Hc)).
  - intros t Ht. exact (neqb_ok _ _ (H2 t Ht)).
  - intros g Hg. specialize (H3 g Hg). rewrite !andb_true_iff in H3. destruct H3 as [[[G1 G2] G3] G4].
    rewrite forallb_forall in G2, G3, G4.
    split; [exact (neqb_ok _ _ G1)|]. split; [|split].
    + intros c Hc. exact (neqb_ok _ _ (G2 c Hc)).
    + intros t Ht. exact (neqb_ok _ _ (G3 t Ht)).
    + intros x Hx. exact (neqb_ok _ _ (G4 x Hx)).
  - intros p Hp. exact (neqb_ok _ _ (H4 p Hp)).
  - intros x Hx. exact (neqb_ok _ _ (H5 x Hx)).
Qed.

(* The index of the first item p accepts (std::find_if). *)
Fixpoint find_index {A : Type} (p : A -> bool) (l : list A) : option nat :=
  match l with
  | [] => None
  | x :: rest => if p x then Some 0 else option_map S (find_index p rest)
  end.

Lemma find_index_some : forall (A : Type) (p : A -> bool) l j, find_index p l = Some j ->
  exists x, nth_error l j = Some x /\ p x = true.
Proof.
  intros A p l. induction l as [|x rest IH]; intros j H; cbn in H; [discriminate H|].
  destruct (p x) eqn:Px.
  - injection H as <-. exists x. split; [reflexivity|exact Px].
  - destruct (find_index p rest) as [j0|] eqn:E; cbn in H; [|discriminate H]. injection H as <-.
    exact (IH j0 eq_refl).
Qed.

(* The access an operation makes through pointer p: its provenance fact and
   the certificate's chunk, of the pointer's region and, where same_gen is
   set, generation (Rules::designated, Rules::through). *)
Definition access_g (R : rstate) (kc : option nat) (p : pvar) (same_gen : bool) : option (nat * provenance * chunk) :=
  match find_prov R p, kc with
  | Some f, Some k => match through_b R k f same_gen with Some c => Some (k, f, c) | None => None end
  | _, _ => None
  end.

Definition access (R : rstate) (kc : option nat) (p : pvar) : option (nat * provenance * chunk) := access_g R kc p true.

Lemma access_g_ok : forall R kc p g k f c, access_g R kc p g = Some (k, f, c) -> prov_for R p f /\ through R k f g c.
Proof.
  intros R kc p g k f c H. unfold access_g in H.
  destruct (find_prov R p) as [f0|] eqn:Ef; [|discriminate H]. destruct kc as [k0|]; [|discriminate H].
  destruct (through_b R k0 f0 g) as [c0|] eqn:Ec; [|discriminate H]. injection H as <- <- <-.
  split; [exact (find_prov_for _ _ _ Ef)|exact (through_b_through _ _ _ _ _ Ec)].
Qed.

Lemma access_ok : forall R kc p k f c, access R kc p = Some (k, f, c) -> prov_for R p f /\ through R k f true c.
Proof. intros R kc p k f c H. exact (access_g_ok R kc p true k f c H). Qed.

(* The type of the equality a read adds (check_contents.cpp read_contents):
   that of the variable read, where the variable naming the version read has
   the same; none, and no equality, where the two differ. *)
Definition read_type (tbl : list (version * lvar)) (tys : list ty) (t : lvar) (v : version) : option ty :=
  match contents_of tbl v with
  | Some x0 =>
      match nth_error tys t, nth_error tys x0 with
      | Some T, Some T0 => if ty_eqb T T0 then Some T else None
      | _, _ => None
      end
  | None => None
  end.

Definition check_rule (tbl : list (version * lvar)) (tys : list ty) (G : list prop) (R : rstate) (kc : option nat)
    (op : operation) : option (list (option prop) * list (edge_kind * node_state)) :=
  match op with
  (* apply(const Assign&) *)
  | OAssign t v s =>
      match nth_error tys t with
      | Some T =>
          if negb (Nat.eqb t s) && negb (state_mentions R s) && negb (context_mentions G s) &&
             negb (term_mentions s v) && unnamed_b tbl s && held_not_named tbl R t
          then Some ([], [(ENormal, nstate (rename_context [(t, s)] G ++ [PEq T (Var t) (rename_term [(t, s)] v)])
                                          (rename_state [(t, s)] R))])
          else None
      | None => None
      end
  (* apply(const Branch&) *)
  | OBranch c => Some ([], [(ETrue, nstate (G ++ [c]) R); (EFalse, nstate (G ++ [PImp c PFalse]) R)])
  (* apply(const TestNull&) *)
  | OTestNull p => Some ([], [(ENotNull, nstate G (open_guarded R p)); (ENull, nstate G (close_guarded R p))])
  (* apply(const Require&) *)
  | ORequire P => Some ([Some P], [(ENormal, nstate (G ++ [P]) R)])
  (* apply(const Terminate&) *)
  | OTerminate => Some ([], [])
  (* apply(const Read&) *)
  | ORead t sv p n v =>
      match access R kc p with
      | Some (k, f, c) =>
          if Nat.leb 1 n && is_initialized (ch_state c) && negb (Nat.eqb t sv) && negb (state_mentions R sv) &&
             negb (context_mentions G sv) && unnamed_b tbl t && unnamed_b tbl sv
          then Some (owe_access c f n,
                     [(ENormal, nstate (rename_context [(t, sv)] G ++
                                          read_fact tbl (read_type tbl tys t (ch_version c)) t (ch_version c) n)
                                       (rename_state [(t, sv)] R))])
          else None
      | None => None
      end
  (* apply(const Write&) *)
  | OWrite p n v =>
      match access R kc p with
      | Some (k, f, c) =>
          if Nat.leb 1 n && is_whole (ch_perm c) && not_absent (ch_state c) &&
             match contents_of tbl v with Some _ => Nat.eqb n 1 | None => true end
          then Some (owe_access c f n ++ named_owes tbl v c f n,
                     [(ENormal, nstate G (replace_taken R k (restate c (written c f n) v)))])
          else None
      | None => None
      end
  (* apply(const End&) *)
  | OEnd p n v =>
      match access R kc p with
      | Some (k, f, c) =>
          if Nat.leb 1 n && is_whole (ch_perm c) && not_absent (ch_state c)
          then Some ([owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n);
                      owe_at_most (span f n) (pv_hi f)],
                     [(ENormal, nstate G (replace_taken R k (ended c v)))])
          else None
      | None => None
      end
  (* apply(const Offset&) *)
  | OOffset res p i =>
      match access R kc p with
      | Some (k, f, c) =>
          if forallb (fun g => negb (Nat.eqb (gd_ptr g) res)) (rs_guarded R)
          then Some ([owe_below (fp_lo (ch_fp c)) (fp_hi (ch_fp c)); owe_at_most (pv_lo f) (moved f i);
                      owe_at_most (moved f i) (pv_hi f)],
                     [(ENormal, nstate G (add_prov (overwrite R res) (offset_prov res f i)))])
          else None
      | None => None
      end
  (* apply(const Acquire&): the region mentioned nowhere, the result not
     guarding anything; the normal edge acquires, the exceptional one leaves
     the state as it was. *)
  | OAcquire res r st fm d n s mn =>
      if region_free_b R r && unguarded_b R res
      then Some ([owe_at_most (integer 0) n],
                 [(ENormal, nstate G (acquired R res r st fm d n s mn)); (EExceptional, nstate G R)])
      else None
  (* apply(const Begin&) *)
  | OBegin res p n s est v =>
      match access_g R kc p false with
      | Some (k, f, c) =>
          if Nat.leb 1 n && is_whole (ch_perm c) && is_absent (ch_state c) && unguarded_b R res &&
             match est, contents_of tbl v with Initialized, Some _ => Nat.eqb n 1 | _, _ => true end
          then Some ([owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n)],
                     [(ENormal, nstate G (add_prov (overwrite (replace_taken R k (restate c est v)) res)
                                                   (begin_prov res f c n s)))])
          else None
      | None => None
      end
  (* apply(const ReadPointer&) *)
  | OReadPointer t p v =>
      match access R kc p with
      | Some (k, f, c) =>
          if is_initialized (ch_state c) && unguarded_b R t
          then Some (owe_access c f 1, [(ENormal, nstate G (overwrite R t))])
          else None
      | None => None
      end
  (* apply(const Release&): the first authority and the first extent of the
     pointer's region. *)
  | ORelease p fm d =>
      match access_g R kc p false with
      | Some (k, f, c) =>
          match find_index (fun t => Nat.eqb (rl_region t) (pv_region f)) (rs_releases R),
                find (fun x => Nat.eqb (ex_region x) (pv_region f)) (rs_extents R) with
          | Some j, Some x =>
              match nth_error (rs_releases R) j with
              | Some tk =>
                  if is_whole (ch_perm c) && is_absent (ch_state c) && Nat.eqb (rl_region tk) (pv_region f) &&
                     rform_eqb (rl_form tk) fm && String.eqb (rl_dealloc tk) d && negb (rform_eqb fm Unspecified)
                  then Some ([owe_equal (pv_off f) (integer 0); owe_equal (fp_lo (ch_fp c)) (integer 0);
                              owe_equal (fp_hi (ch_fp c)) (ex_leaves x)],
                             [(ENormal, nstate G (released R k j))])
                  else None
              | None => None
              end
          | _, _ => None
          end
      | None => None
      end
  (* apply(const Launder&) *)
  | OLaunder res p n s =>
      match access_g R kc p false with
      | Some (k, f, c) =>
          if Nat.leb 1 n && not_absent (ch_state c) && unguarded_b R res
          then Some ([owe_at_most (fp_lo (ch_fp c)) (pv_off f); owe_at_most (span f n) (fp_hi (ch_fp c))],
                     [(ENormal, nstate G (add_prov (overwrite R res) (begin_prov res f c n s)))])
          else None
      | None => None
      end
  (* apply(const Member&) *)
  | OMember res p lofs n s =>
      match access R kc p with
      | Some (k, f, c) =>
          if Nat.leb (lofs + n) (pv_stride f) && unguarded_b R res
          then Some ([owe_below (fp_lo (ch_fp c)) (fp_hi (ch_fp c));
                      owe_at_most (plus (pv_off f) (integer (Z.of_nat (pv_stride f)))) (pv_hi f)],
                     [(ENormal, nstate G (add_prov (overwrite R res) (member_prov res f lofs n s)))])
          else None
      | None => None
      end
  (* apply(const Copy&) *)
  | OCopy res src =>
      if Nat.eqb res src then Some ([], [(ENormal, nstate G R)])
      else if unguarded_b R res then Some ([], [(ENormal, nstate G (copied R res src))])
      else None
  (* apply(const Null&) *)
  | ONull res =>
      if unguarded_b R res then Some ([], [(ENormal, nstate G (add_null (overwrite R res) res))]) else None
  (* apply(const Assume&), with check_contents.cpp name_contents over the
     granted state; the boundary itself is the trust assumption. *)
  | OAssume granted boundary =>
      if forallb (fun ch => match contents_of tbl (ch_version ch) with None => true | Some _ => false end)
           (held_chunks granted)
      then Some ([], [(ENormal, nstate G (rs_union R granted))])
      else None
  | OCall _ _ _ _ _ _ | OReturn _ _ | OUnwind => None
  (* Store and ReadStored are not rules of this judgment: they are checked by
     ResourceCheckStored.check_stored_rule against ResourceStored.stored_rule. *)
  | OStore _ _ _ _ | OReadStored _ _ _ _ _ => None
  end.

(* MEM-021/MEM-022: what the procedure accepts is a derivation of the rule. *)
Theorem check_rule_sound : forall tbl tys G R kc op ow outs, check_rule tbl tys G R kc op = Some (ow, outs) ->
  rule tbl G R op ow outs.
Proof.
  intros tbl tys G R kc op ow outs H.
  destruct op as [t v s|c|p|res r st fm d n s mn|res p n s est v|t sv p n v|t p v|p n v|p n v|p fm d|res p n s
                 |res p i|res p o n s|res src|res|k args ptrs rs svs prs|granted boundary|ts qs| | |P
                 |p lf src v|t p lf r v];
    cbn [check_rule] in H; try discriminate H.
  - (* Assign *)
    destruct (nth_error tys t) as [T|]; [|discriminate H]. cbv beta iota in H.
    destruct (negb (Nat.eqb t s) && negb (state_mentions R s) && negb (context_mentions G s) &&
              negb (term_mentions s v) && unnamed_b tbl s && held_not_named tbl R t) eqn:B; [|discriminate H].
    injection H as <- <-. rewrite !andb_true_iff in B. destruct B as [[[[[B1 B2] B3] B4] B5] B6].
    apply negb_true_iff in B1, B2, B3, B4. apply Nat.eqb_neq in B1.
    exact (RAssign tbl G R t v s T B1 B2 B3 B4 (unnamed_b_unnamed _ _ B5) (held_not_named_ok _ _ _ B6)).
  - (* Branch *) injection H as <- <-. apply RBranch.
  - (* TestNull *) injection H as <- <-. apply RTestNull.
  - (* Acquire *)
    destruct (region_free_b R r && unguarded_b R res) eqn:B; [|discriminate H].
    injection H as <- <-. apply andb_true_iff in B as [B1 B2].
    exact (RAcquire tbl G R res r st fm d n s mn (region_free_b_ok _ _ B1) (unguarded_b_ok _ _ B2)).
  - (* Begin *)
    destruct (access_g R kc p false) as [[[k f] c]|] eqn:A; [|discriminate H].
    destruct (access_g_ok _ _ _ _ _ _ _ A) as [Pf Th]. cbv beta iota in H.
    destruct (Nat.leb 1 n && is_whole (ch_perm c) && is_absent (ch_state c) && unguarded_b R res &&
              match est, contents_of tbl v with Initialized, Some _ => Nat.eqb n 1 | _, _ => true end) eqn:B;
      [|discriminate H].
    injection H as <- <-. rewrite !andb_true_iff in B. destruct B as [[[[B1 B2] B3] B4] B5].
    apply Nat.leb_le in B1.
    refine (RBegin tbl G R res p n s est v k f c Pf Th B1 (is_whole_ok _ B2) (is_absent_ok _ B3)
              (unguarded_b_ok _ _ B4) _).
    intros x0 He Hc. rewrite He, Hc in B5. apply Nat.eqb_eq. exact B5.
  - (* Read *)
    destruct (access R kc p) as [[[k f] c]|] eqn:A; [|discriminate H]. destruct (access_ok _ _ _ _ _ _ A) as [Pf Th].
    cbv beta iota in H.
    destruct (Nat.leb 1 n && is_initialized (ch_state c) && negb (Nat.eqb t sv) && negb (state_mentions R sv) &&
              negb (context_mentions G sv) && unnamed_b tbl t && unnamed_b tbl sv) eqn:B; [|discriminate H].
    injection H as <- <-. rewrite !andb_true_iff in B. destruct B as [[[[[[B1 B2] B3] B4] B5] B6] B7].
    apply negb_true_iff in B3, B4, B5. apply Nat.eqb_neq in B3. apply Nat.leb_le in B1.
    exact (RRead tbl G R t sv p n v k f c (read_type tbl tys t (ch_version c)) Pf Th B1 (is_initialized_ok _ B2)
             B3 B4 B5 (unnamed_b_unnamed _ _ B6) (unnamed_b_unnamed _ _ B7)).
  - (* ReadPointer *)
    destruct (access R kc p) as [[[k f] c]|] eqn:A; [|discriminate H]. destruct (access_ok _ _ _ _ _ _ A) as [Pf Th].
    cbv beta iota in H.
    destruct (is_initialized (ch_state c) && unguarded_b R t) eqn:B; [|discriminate H].
    injection H as <- <-. apply andb_true_iff in B as [B1 B2].
    exact (RReadPointer tbl G R t p v k f c Pf Th (is_initialized_ok _ B1) (unguarded_b_ok _ _ B2)).
  - (* Write *)
    destruct (access R kc p) as [[[k f] c]|] eqn:A; [|discriminate H]. destruct (access_ok _ _ _ _ _ _ A) as [Pf Th].
    cbv beta iota in H.
    destruct (Nat.leb 1 n && is_whole (ch_perm c) && not_absent (ch_state c) &&
              match contents_of tbl v with Some _ => Nat.eqb n 1 | None => true end) eqn:B; [|discriminate H].
    injection H as <- <-. rewrite !andb_true_iff in B. destruct B as [[[B1 B2] B3] B4]. apply Nat.leb_le in B1.
    refine (RWrite tbl G R p n v k f c Pf Th B1 (is_whole_ok _ B2) (not_absent_ok _ B3) _).
    intros x0 Hx. rewrite Hx in B4. apply Nat.eqb_eq. exact B4.
  - (* End *)
    destruct (access R kc p) as [[[k f] c]|] eqn:A; [|discriminate H]. destruct (access_ok _ _ _ _ _ _ A) as [Pf Th].
    cbv beta iota in H.
    destruct (Nat.leb 1 n && is_whole (ch_perm c) && not_absent (ch_state c)) eqn:B; [|discriminate H].
    injection H as <- <-. rewrite !andb_true_iff in B. destruct B as [[B1 B2] B3]. apply Nat.leb_le in B1.
    exact (REnd tbl G R p n v k f c Pf Th B1 (is_whole_ok _ B2) (not_absent_ok _ B3)).
  - (* Release *)
    destruct (access_g R kc p false) as [[[k f] c]|] eqn:A; [|discriminate H].
    destruct (access_g_ok _ _ _ _ _ _ _ A) as [Pf Th]. cbv beta iota in H.
    destruct (find_index (fun t => Nat.eqb (rl_region t) (pv_region f)) (rs_releases R)) as [j|] eqn:Ej;
      [|discriminate H].
    destruct (find (fun x => Nat.eqb (ex_region x) (pv_region f)) (rs_extents R)) as [x|] eqn:Ex; [|discriminate H].
    cbv beta iota in H.
    destruct (nth_error (rs_releases R) j) as [tk|] eqn:Etk; [|discriminate H].
    cbv beta iota in H.
    destruct (is_whole (ch_perm c) && is_absent (ch_state c) && Nat.eqb (rl_region tk) (pv_region f) &&
              rform_eqb (rl_form tk) fm && String.eqb (rl_dealloc tk) d && negb (rform_eqb fm Unspecified)) eqn:B;
      [|discriminate H].
    injection H as <- <-. rewrite !andb_true_iff in B. destruct B as [[[[[B1 B2] B3] B4] B5] B6].
    apply find_some in Ex as [Hx Rx]. apply Nat.eqb_eq in Rx, B3. apply String.eqb_eq in B5.
    refine (RRelease tbl G R p fm d k j f c tk x Pf Th (is_whole_ok _ B1) (is_absent_ok _ B2) Etk B3
              (rform_eqb_ok _ _ B4) B5 _ Hx Rx).
    intros E. rewrite E in B6. discriminate B6.
  - (* Launder *)
    destruct (access_g R kc p false) as [[[k f] c]|] eqn:A; [|discriminate H].
    destruct (access_g_ok _ _ _ _ _ _ _ A) as [Pf Th]. cbv beta iota in H.
    destruct (Nat.leb 1 n && not_absent (ch_state c) && unguarded_b R res) eqn:B; [|discriminate H].
    injection H as <- <-. rewrite !andb_true_iff in B. destruct B as [[B1 B2] B3]. apply Nat.leb_le in B1.
    exact (RLaunder tbl G R res p n s k f c Pf Th B1 (not_absent_ok _ B2) (unguarded_b_ok _ _ B3)).
  - (* Offset *)
    destruct (access R kc p) as [[[k f] c]|] eqn:A; [|discriminate H]. destruct (access_ok _ _ _ _ _ _ A) as [Pf Th].
    cbv beta iota in H.
    destruct (forallb (fun g => negb (Nat.eqb (gd_ptr g) res)) (rs_guarded R)) eqn:B; [|discriminate H].
    injection H as <- <-. exact (ROffset tbl G R res p i k f c Pf Th (unguarded_b_ok _ _ B)).
  - (* Member *)
    destruct (access R kc p) as [[[k f] c]|] eqn:A; [|discriminate H]. destruct (access_ok _ _ _ _ _ _ A) as [Pf Th].
    cbv beta iota in H.
    destruct (Nat.leb (o + n) (pv_stride f) && unguarded_b R res) eqn:B; [|discriminate H].
    injection H as <- <-. apply andb_true_iff in B as [B1 B2]. apply Nat.leb_le in B1.
    exact (RMember tbl G R res p o n s k f c Pf Th B1 (unguarded_b_ok _ _ B2)).
  - (* Copy *)
    destruct (Nat.eqb res src) eqn:E.
    + apply Nat.eqb_eq in E. subst src. injection H as <- <-. apply RCopySame.
    + destruct (unguarded_b R res) eqn:B; [|discriminate H]. injection H as <- <-.
      apply Nat.eqb_neq in E. exact (RCopy tbl G R res src E (unguarded_b_ok _ _ B)).
  - (* Null *)
    destruct (unguarded_b R res) eqn:B; [|discriminate H]. injection H as <- <-.
    exact (RNull tbl G R res (unguarded_b_ok _ _ B)).
  - (* Assume *)
    destruct (forallb (fun ch => match contents_of tbl (ch_version ch) with None => true | Some _ => false end)
                (held_chunks granted)) eqn:B; [|discriminate H].
    injection H as <- <-. apply RAssume. intros ch Hch. rewrite forallb_forall in B. specialize (B ch Hch).
    destruct (contents_of tbl (ch_version ch)); [discriminate B|reflexivity].
  - (* Terminate *) injection H as <- <-. apply RTerminate.
  - (* Require *) injection H as <- <-. apply RRequire.
Qed.
