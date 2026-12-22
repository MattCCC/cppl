(* The executable check of the stored-pointer rules (docs/SPEC.md MEM-070,
   MEM-071; resource/src/check_stored.cpp), and its correspondence with the
   relations of ResourceStored.

   check_stored_rule decides Store and ReadStored; check_stored_ghost decides
   Close, Weaken and Unhold. Each returns what the rule owes and the state it
   leaves, or nothing where the C++ checker refuses. What they accept is an
   instance of ResourceStored.stored_rule or stored_ghost_rule, whose
   soundness ResourceStored states (stored_rule_sound, stored_ghost_sound), or
   of owned_rule or owned_ghost_rule (a closed leaf that owns storage read, a
   leaf closed over storage). For those two the correspondence below is all
   there is: no soundness theorem of the development covers them yet.

   The certificate's index (proof.chunk) names the chunk Store takes and the
   stored leaf ReadStored reads; Close, Weaken and Unhold name their leaf, and
   Close the chunk and the authority it moves, in the step itself.

   These are checks of one rule on one state. They are not part of
   ResourceCheckProgram.check_program, which refuses every certificate that
   has one of the five constructors, so no theorem about a checked program
   rests on them.

   Not decided here, as in ResourceCheck: that identifiers are in the
   function's scope, that the target is assignable, that a version or a
   region is new to the function, that the state's stored leaves are well
   formed (stored_in_scope) and the node's edges. The C++ checker refuses on
   each, so on one state and one operation it accepts no more than these
   functions do, and where both accept they owe the same propositions and
   leave the same state. *)

From Stdlib Require Import ZArith List Bool Lia String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceCheck ResourceCheckState ResourceStored.

Local Open Scope nat_scope.

Ltac split_if H B := lazymatch type of H with (if ?b then _ else _) = _ => destruct b eqn:B; [|discriminate H] end.

(* The list around its item k. *)
Fixpoint split_at {A : Type} (k : nat) (l : list A) : option (list A * A * list A) :=
  match l with
  | [] => None
  | x :: rest =>
      match k with
      | 0 => Some ([], x, rest)
      | S k' =>
          match split_at k' rest with
          | Some (pre, y, post) => Some (x :: pre, y, post)
          | None => None
          end
      end
  end.

Lemma split_at_ok : forall (A : Type) k (l : list A) pre x post,
  split_at k l = Some (pre, x, post) -> l = pre ++ x :: post /\ List.length pre = k.
Proof.
  intros A k. induction k as [|k IH]; intros l pre x post H; destruct l as [|y rest]; cbn [split_at] in H;
    try discriminate H.
  - injection H as <- <- <-. split; reflexivity.
  - destruct (split_at k rest) as [[[pre0 y0] post0]|] eqn:E; [|discriminate H]. cbv beta iota in H.
    injection H as <- <- <-. destruct (IH rest pre0 y0 post0 E) as [E1 E2]. subst rest k.
    split; reflexivity.
Qed.

(* No variable names the contents of version v. *)
Definition unversioned (tbl : list (version * lvar)) (v : version) : bool :=
  match contents_of tbl v with Some _ => false | None => true end.

Lemma unversioned_ok : forall tbl v, unversioned tbl v = true -> contents_of tbl v = None.
Proof. intros tbl v H. unfold unversioned in H. destruct (contents_of tbl v); [discriminate H|reflexivity]. Qed.

(* overwrite_pointer's second refusal: no stored leaf is open with p. *)
Definition unopened_b (R : rstate) (p : pvar) : bool :=
  forallb (fun s => match sd_opened s with Some q => negb (Nat.eqb q p) | None => true end) (rs_stored R).

Lemma unopened_b_ok : forall R p, unopened_b R p = true -> unopened R p.
Proof.
  intros R p H s Hs E. unfold unopened_b in H. rewrite forallb_forall in H. specialize (H s Hs).
  cbv beta in H. rewrite E in H. cbv beta iota in H. rewrite Nat.eqb_refl in H. discriminate H.
Qed.

(* state_mentions of a region, for the stored leaves. *)
Definition stored_free_b (R : rstate) (r : region) : bool :=
  forallb (fun s => negb (Nat.eqb (fp_region (ch_fp (sd_holder s))) r)) (rs_stored R).

Lemma stored_free_b_ok : forall R r, stored_free_b R r = true -> stored_free R r.
Proof.
  intros R r H s Hs. unfold stored_free_b in H. rewrite forallb_forall in H. exact (neqb_ok _ _ (H s Hs)).
Qed.

(* open_owned: the storage a closed leaf owns opens in a region mentioned
   nowhere, at a version no variable names. *)
Definition read_owning (tbl : list (version * lvar)) (G : list prop) (R : rstate) (t : pvar) (r : region)
    (v : version) (f : provenance) (lf : nat) (pre : list stored) (s : stored) (post : list stored)
    (maybe : bool) : option (list (option prop) * list (edge_kind * node_state)) :=
  match sd_owns s with
  | Some o =>
      if region_free_b R r && stored_free_b R r && unversioned tbl v
      then Some (read_owes f s lf,
                 [(ENormal, nstate G (with_stored (opened_owned R t r o v maybe)
                                        (pre ++ opened_leaf s t :: post)))])
      else None
  | None => None
  end.

Lemma read_owning_ok : forall tbl G R t p lf r v f pre s post maybe ow outs,
  read_owning tbl G R t r v f lf pre s post maybe = Some (ow, outs) ->
  prov_for R p f -> rs_stored R = pre ++ s :: post ->
  fp_region (ch_fp (sd_holder s)) = pv_region f -> fp_gen (ch_fp (sd_holder s)) = pv_gen f ->
  lf < pv_stride f -> sd_opened s = None -> sd_nullness s = (if maybe then SMaybeNull else SNotNull) ->
  unguarded R t -> unopened R t ->
  owned_rule tbl G R (OReadStored t p lf r v) ow outs.
Proof.
  intros tbl G R t p lf r v f pre s post maybe ow outs H Hf Es Reg Gen Lf Eo En U Un. unfold read_owning in H.
  destruct (sd_owns s) as [o|] eqn:Ho; [|discriminate H]. cbv beta iota in H.
  split_if H B. cbv beta iota in H. injection H as <- <-.
  rewrite !andb_true_iff in B. destruct B as [[B1 B2] B3].
  exact (ORRead tbl G R t p lf r v f s o pre post maybe Hf Es Reg Gen Lf Eo Ho En U Un
           (region_free_b_ok _ _ B1) (stored_free_b_ok _ _ B2) (unversioned_ok _ _ B3)).
Qed.

Definition check_stored_rule (tbl : list (version * lvar)) (G : list prop) (R : rstate) (kc : option nat)
    (op : operation) : option (list (option prop) * list (edge_kind * node_state)) :=
  match op with
  (* apply(const Store&) *)
  | OStore p lf src v =>
      match access R kc p with
      | Some (k, f, c) =>
          if is_whole (ch_perm c) && not_absent (ch_state c) && unversioned tbl v &&
             Nat.leb (S lf) (pv_stride f)
          then Some ([owe_at_most (plus (pv_off f) (integer (Z.of_nat (pv_stride f)))) (pv_hi f);
                      owe_equal (fp_lo (ch_fp c)) (member_base f lf);
                      owe_equal (fp_hi (ch_fp c)) (plus (member_base f lf) (integer 1))],
                     [(ENormal, nstate G (with_stored (drop_chunk R k) (rs_stored R ++ [held_leaf c v src])))])
          else None
      | None => None
      end
  (* apply(const ReadStored&) *)
  | OReadStored t p lf r v =>
      match find_prov R p with
      | Some f =>
          match kc with
          | Some k =>
              match split_at k (rs_stored R) with
              | Some (pre, s, post) =>
                  if Nat.eqb (fp_region (ch_fp (sd_holder s))) (pv_region f) &&
                     Nat.eqb (fp_gen (ch_fp (sd_holder s))) (pv_gen f) && Nat.leb (S lf) (pv_stride f)
                  then
                    match sd_opened s with
                    | Some q =>
                        if Nat.eqb q t then Some (read_owes f s lf, [(ENormal, nstate G R)])
                        else if unguarded_b R t && unopened_b R t
                             then Some (read_owes f s lf, [(ENormal, nstate G (copied R t q))])
                             else None
                    | None =>
                        if unguarded_b R t && unopened_b R t then
                          match sd_nullness s with
                          | SNotNull => read_owning tbl G R t r v f lf pre s post false
                          | SNull =>
                              Some (read_owes f s lf, [(ENormal, nstate G (add_null (overwrite R t) t))])
                          | SMaybeNull => read_owning tbl G R t r v f lf pre s post true
                          end
                        else None
                    end
                  else None
              | None => None
              end
          | None => None
          end
      | None => None
      end
  | _ => None
  end.

Theorem check_stored_rule_sound : forall tbl G R kc op ow outs,
  check_stored_rule tbl G R kc op = Some (ow, outs) ->
  stored_rule tbl G R op ow outs \/ owned_rule tbl G R op ow outs.
Proof.
  intros tbl G R kc op ow outs H.
  destruct op as [t v s|c|p|res r st fm d n s mn|res p n s est v|t sv p n v|t p v|p n v|p n v|p fm d|res p n s
                 |res p i|res p o n s|res src|res|k args ptrs rs svs prs|granted boundary|ts qs| | |P
                 |p lf src v|t p lf r v];
    cbn [check_stored_rule] in H; try discriminate H.
  - (* Store *)
    destruct (access R kc p) as [[[k f] c]|] eqn:Ea; [|discriminate H]. cbv beta iota in H.
    split_if H B. cbv beta iota in H. injection H as <- <-. left.
    rewrite !andb_true_iff in B. destruct B as [[[B1 B2] B3] B4]. apply Nat.leb_le in B4.
    destruct (access_ok R kc p k f c Ea) as [Hf Ht].
    exact (SRStore tbl G R p lf src v k f c Hf Ht (is_whole_ok _ B1) (not_absent_ok _ B2)
             (unversioned_ok _ _ B3) B4).
  - (* ReadStored *)
    destruct (find_prov R p) as [f|] eqn:Ef; [|discriminate H]. cbv beta iota in H.
    destruct kc as [k|]; [|discriminate H]. cbv beta iota in H.
    destruct (split_at k (rs_stored R)) as [[[pre s] post]|] eqn:Es; [|discriminate H]. cbv beta iota in H.
    apply split_at_ok in Es as [Es _].
    split_if H B. cbv beta iota in H.
    rewrite !andb_true_iff in B. destruct B as [[B1 B2] B3]. apply Nat.eqb_eq in B1, B2. apply Nat.leb_le in B3.
    pose proof (find_prov_for _ _ _ Ef) as Hf.
    assert (Hin : In s (rs_stored R)) by (rewrite Es; apply in_or_app; right; left; reflexivity).
    assert (Hr : reads_leaf R p lf f s)
      by (split; [exact Hf|split; [exact Hin|split; [exact B1|split; [exact B2|exact B3]]]]).
    destruct (sd_opened s) as [q|] eqn:Eo; cbv beta iota in H.
    + destruct (Nat.eqb q t) eqn:Eq; cbv beta iota in H.
      * injection H as <- <-. apply Nat.eqb_eq in Eq. subst q. left.
        exact (SRReadSame tbl G R t p lf r v f s Hr Eo).
      * split_if H B. cbv beta iota in H. injection H as <- <-. apply andb_true_iff in B as [U Un].
        apply Nat.eqb_neq in Eq. left.
        exact (SRReadOpen tbl G R t p lf r v f s q Hr Eo Eq (unguarded_b_ok _ _ U) (unopened_b_ok _ _ Un)).
    + split_if H B. cbv beta iota in H. apply andb_true_iff in B as [U Un].
      apply unguarded_b_ok in U. apply unopened_b_ok in Un.
      destruct (sd_nullness s) eqn:En; cbv beta iota in H.
      * right. exact (read_owning_ok tbl G R t p lf r v f pre s post false ow outs H Hf Es B1 B2 B3 Eo En U Un).
      * injection H as <- <-. left. exact (SRReadNull tbl G R t p lf r v f s Hr Eo En U Un).
      * right. exact (read_owning_ok tbl G R t p lf r v f pre s post true ow outs H Hf Es B1 B2 B3 Eo En U Un).
Qed.

(* ------------------------------------------------------------------------ *)
(* The ghost steps.                                                          *)

(* Weaken: the leaf owns and is not already of unknown nullness. *)
Definition weakenable (s : stored) : bool :=
  match sd_owns s with
  | Some _ => match sd_nullness s with SMaybeNull => false | _ => true end
  | None => false
  end.

Lemma weakenable_ok : forall s, weakenable s = true ->
  (exists o, sd_owns s = Some o) /\ sd_nullness s <> SMaybeNull.
Proof.
  intros s H. unfold weakenable in H. destruct (sd_owns s) as [o|] eqn:Ho; [|discriminate H].
  cbv beta iota in H. split; [exists o; first [reflexivity|exact Ho]|]. intros E. rewrite E in H. discriminate H.
Qed.

(* Unhold: the leaf owns nothing, or holds the null pointer. *)
Definition releasable (s : stored) : bool :=
  match sd_owns s with
  | Some _ => match sd_nullness s with SNull => true | _ => false end
  | None => true
  end.

Lemma releasable_ok : forall s, releasable s = true -> sd_owns s = None \/ sd_nullness s = SNull.
Proof.
  intros s H. unfold releasable in H. destruct (sd_owns s) as [o|] eqn:Ho; [|left; first [reflexivity|exact Ho]].
  cbv beta iota in H. right. destruct (sd_nullness s); [discriminate H|reflexivity|discriminate H].
Qed.

(* The chunk's state is at least the state the leaf is to own. *)
Definition state_covers (need got : ostate) : bool :=
  match need with
  | Absent => true
  | Indeterminate => not_absent got
  | Initialized => is_initialized got
  end.

Lemma state_covers_ok : forall need got, state_covers need got = true -> at_least need got.
Proof.
  intros need got H. destruct need; cbn [state_covers] in H; cbn [at_least].
  - exact Logic.I.
  - exact (not_absent_ok _ H).
  - exact (is_initialized_ok _ H).
Qed.

(* close_owned: the pointer designates the start of a whole dynamic block
   whose chunk and authority the step names. *)
Definition close_owned (R : rstate) (pre : list stored) (s : stored) (post : list stored) (q : pvar)
    (kc kt : nat) (o : ownership) : option (list (option prop) * rstate) :=
  match find_prov R q with
  | Some f =>
      match through_b R kc f true with
      | Some c =>
          match nth_error (rs_releases R) kt with
          | Some tk =>
              match find (fun x => Nat.eqb (ex_region x) (pv_region f)) (rs_extents R) with
              | Some x =>
                  if is_whole (ch_perm c) && not_absent (ch_state c) && state_covers (ow_state o) (ch_state c) &&
                     Nat.eqb (rl_region tk) (pv_region f) && rform_eqb (rl_form tk) (ow_form o) &&
                     String.eqb (rl_dealloc tk) (ow_dealloc o) && Nat.eqb (pv_stride f) (ow_stride o) &&
                     storage_eqb (ex_storage x) Dynamic &&
                     region_free_b (closed_over R kc kt (pv_region f)) (pv_region f) &&
                     stored_free_b R (pv_region f)
                  then Some ([owe_equal (pv_off f) (integer 0); owe_equal (pv_lo f) (integer 0);
                              owe_equal (pv_hi f) (integer (Z.of_nat (ow_leaves o)));
                              owe_equal (fp_lo (ch_fp c)) (integer 0);
                              owe_equal (fp_hi (ch_fp c)) (integer (Z.of_nat (ow_leaves o)));
                              owe_equal (ex_leaves x) (integer (Z.of_nat (ow_leaves o)))],
                             with_stored (closed_over R kc kt (pv_region f))
                               (pre ++ closed_leaf s SNotNull o :: post))
                  else None
              | None => None
              end
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Lemma close_owned_ok : forall R pre s post q kc kt o ow R',
  close_owned R pre s post q kc kt o = Some (ow, R') ->
  rs_stored R = pre ++ s :: post -> sd_opened s = Some q -> ownership_wf o = true -> unguarded R q ->
  owned_ghost_rule R (GClose (List.length pre) (Some kc) (Some kt) o) ow R'.
Proof.
  intros R pre s post q kc kt o ow R' H Es Eo Wf U. unfold close_owned in H.
  destruct (find_prov R q) as [f|] eqn:Ef; [|discriminate H]. cbv beta iota in H.
  destruct (through_b R kc f true) as [c|] eqn:Ec; [|discriminate H]. cbv beta iota in H.
  destruct (nth_error (rs_releases R) kt) as [tk|] eqn:Et; [|discriminate H]. cbv beta iota in H.
  destruct (find (fun x => Nat.eqb (ex_region x) (pv_region f)) (rs_extents R)) as [x|] eqn:Ex;
    [|discriminate H].
  cbv beta iota in H. split_if H B. cbv beta iota in H. injection H as <- <-.
  rewrite !andb_true_iff in B. destruct B as [[[[[[[[[B1 B2] B3] B4] B5] B6] B7] B8] B9] B10].
  apply find_some in Ex as [Hx Rx]. cbv beta in Rx. apply Nat.eqb_eq in Rx, B4, B7. apply rform_eqb_ok in B5.
  apply String.eqb_eq in B6.
  exact (OGClose R pre s post q o kc kt f c tk x Es Eo Wf U (find_prov_for _ _ _ Ef)
           (through_b_through _ _ _ _ _ Ec) (is_whole_ok _ B1) (not_absent_ok _ B2) (state_covers_ok _ _ B3)
           Et B4 B5 B6 B7 Hx Rx (storage_eqb_eq _ _ B8) (region_free_b_ok _ _ B9) (stored_free_b_ok _ _ B10)).
Qed.

Definition check_stored_ghost (tbl : list (version * lvar)) (R : rstate) (g : ghost)
    : option (list (option prop) * rstate) :=
  match g with
  (* apply(const Close&) *)
  | GClose k oc ot o =>
      match split_at k (rs_stored R) with
      | Some (pre, s, post) =>
          match sd_opened s with
          | Some q =>
              if ownership_wf o && unguarded_b R q then
                if existsb (Nat.eqb q) (rs_null R) then
                  match oc with
                  | None =>
                      match ot with
                      | None => Some ([], with_stored R (pre ++ closed_leaf s SNull o :: post))
                      | Some _ => None
                      end
                  | Some _ => None
                  end
                else
                  match oc with
                  | Some kc =>
                      match ot with
                      | Some kt => close_owned R pre s post q kc kt o
                      | None => None
                      end
                  | None => None
                  end
              else None
          | None => None
          end
      | None => None
      end
  (* apply(const Weaken&) *)
  | GWeaken k =>
      match split_at k (rs_stored R) with
      | Some (pre, s, post) =>
          if weakenable s then Some ([], with_stored R (pre ++ weakened s :: post)) else None
      | None => None
      end
  (* apply(const Unhold&) *)
  | GUnhold k =>
      match split_at k (rs_stored R) with
      | Some (pre, s, post) =>
          if releasable s && unversioned tbl (ch_version (sd_holder s))
          then Some ([], with_chunks (with_stored R (pre ++ post)) (rs_chunks R ++ [sd_holder s]))
          else None
      | None => None
      end
  | _ => None
  end.

Theorem check_stored_ghost_sound : forall tbl R g ow R', check_stored_ghost tbl R g = Some (ow, R') ->
  stored_ghost_rule tbl R g ow R' \/ owned_ghost_rule R g ow R'.
Proof.
  intros tbl R g ow R' H.
  destruct g as [k m|i j v|k|i j|k|k|j|j|k v|k oc ot o|k|k]; cbn [check_stored_ghost] in H; try discriminate H.
  - (* Close *)
    destruct (split_at k (rs_stored R)) as [[[pre s] post]|] eqn:Es; [|discriminate H]. cbv beta iota in H.
    apply split_at_ok in Es as [Es <-].
    destruct (sd_opened s) as [q|] eqn:Eo; [|discriminate H]. cbv beta iota in H.
    split_if H B. cbv beta iota in H. apply andb_true_iff in B as [B1 B2]. apply unguarded_b_ok in B2.
    destruct (existsb (Nat.eqb q) (rs_null R)) eqn:En; cbv beta iota in H.
    + destruct oc as [kc|]; [discriminate H|]. destruct ot as [kt|]; [discriminate H|].
      cbv beta iota in H. injection H as <- <-. left.
      apply existsb_exists in En as (q0 & Hq & Eq). apply Nat.eqb_eq in Eq. subst q0.
      exact (SGCloseNull tbl R pre s post q o Es Eo B1 B2 Hq).
    + destruct oc as [kc|]; [|discriminate H]. destruct ot as [kt|]; [|discriminate H].
      cbv beta iota in H. right. exact (close_owned_ok R pre s post q kc kt o ow R' H Es Eo B1 B2).
  - (* Weaken *)
    destruct (split_at k (rs_stored R)) as [[[pre s] post]|] eqn:Es; [|discriminate H]. cbv beta iota in H.
    apply split_at_ok in Es as [Es <-].
    split_if H B. cbv beta iota in H. injection H as <- <-. left.
    destruct (weakenable_ok s B) as [[o Ho] Nm].
    exact (SGWeaken tbl R pre s post o Es Ho Nm).
  - (* Unhold *)
    destruct (split_at k (rs_stored R)) as [[[pre s] post]|] eqn:Es; [|discriminate H]. cbv beta iota in H.
    apply split_at_ok in Es as [Es <-].
    split_if H B. cbv beta iota in H. injection H as <- <-. left.
    apply andb_true_iff in B as [B1 B2].
    exact (SGUnhold tbl R pre s post Es (releasable_ok s B1) (unversioned_ok _ _ B2)).
Qed.
