(* Stored pointers: a pointer value kept in a leaf of storage, with the
   storage it owns (docs/SPEC.md MEM-070, MEM-071; RFC 0031;
   resource/src/check_stored.cpp).

   A stored leaf is a linear atom of the resource state (Resource.stored):
   the holder chunk, taken out of the chunks the state may read or write
   through; the pointer variable it is open with, or none; and, closed, what
   it owns. This module gives the atoms their meaning in a runtime state
   (stored_ok, valid_s) and the rules of the operations and ghost steps that
   make, read, close, weaken and give up a stored leaf, as relations and with
   their soundness for that meaning.

   The meaning (holds_ptr, leaf_holds):
   - the holder is a whole, initialized, non-empty chunk held by nobody else,
     whose first leaf holds the code (ResourceModel.penc) of one pointer
     value;
   - open with q, that value is q's (initialized value identity);
   - closed and not known non-null, the value may be the null pointer;
   - closed and not known null, the value may be the pointer to the start of
     a live dynamic block of the size, stride and state the leaf owns, and
     the block's whole chunk and its release authority are held with the
     leaf, by nobody else (ownership transfer, release authority, absence of
     duplicate ownership).

   Proved here, for the rules of stored_rule and stored_ghost_rule: Store,
   ReadStored of an open leaf (into its opener and into another pointer),
   ReadStored of a closed null leaf, Close of a null pointer, Weaken and
   Unhold (stored_rule_sound, stored_ghost_sound, stored_ghost_contents),
   arrival at a state with the same stored leaves (stored_arrive), and the
   lifting of any transition of the base calculus that keeps the holders, the
   openers, the shape of memory and the frame's values (stored_lift).

   Stated here and proved in ResourceStoredOwned: ReadStored of a closed leaf
   that owns storage (owned_rule) and Close over storage (owned_ghost_rule).
   ResourceCheckStored checks the instances of all of them. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceAccessSound ResourceContents.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* The states the rules build.                                               *)

Definition with_stored (R : rstate) (ss : list stored) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := rs_guarded R;
     rs_provs := rs_provs R; rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := ss |}.

(* What Store leaves: the chunk taken, initialized at the stored version,
   open with the source and owning nothing. *)
Definition held_leaf (c : chunk) (v : version) (src : pvar) : stored :=
  {| sd_holder := restate c Initialized v; sd_opened := Some src; sd_nullness := SNull; sd_owns := None |}.

Definition opened_leaf (s : stored) (t : pvar) : stored :=
  {| sd_holder := sd_holder s; sd_opened := Some t; sd_nullness := SNull; sd_owns := None |}.

Definition closed_leaf (s : stored) (n : nullness) (o : ownership) : stored :=
  {| sd_holder := sd_holder s; sd_opened := None; sd_nullness := n; sd_owns := Some o |}.

Definition weakened (s : stored) : stored :=
  {| sd_holder := sd_holder s; sd_opened := sd_opened s; sd_nullness := SMaybeNull; sd_owns := sd_owns s |}.

(* No stored leaf is open with p (overwrite_pointer's second refusal). *)
Definition unopened (R : rstate) (p : pvar) : Prop := forall s, In s (rs_stored R) -> sd_opened s <> Some p.

(* No stored leaf's holder is of region r (state_mentions, for the stored
   leaves). *)
Definition stored_free (R : rstate) (r : region) : Prop :=
  forall s, In s (rs_stored R) -> fp_region (ch_fp (sd_holder s)) <> r.

(* ownership_well_formed. *)
Definition dynamic_form (f : rform) : bool :=
  match f with
  | DeleteScalar | DeleteArray | OperatorDelete | Free | Custom => true
  | ScopeEnd | Unspecified => false
  end.

Definition ownership_wf (o : ownership) : bool :=
  Nat.leb 1%nat (ow_leaves o) && Nat.leb 1%nat (ow_stride o) &&
  Nat.eqb (Nat.modulo (ow_leaves o) (ow_stride o)) 0%nat &&
  negb (ostate_eqb (ow_state o) Absent) && dynamic_form (ow_form o) &&
  Bool.eqb (rform_eqb (ow_form o) Custom) (negb (String.eqb (ow_dealloc o) ""%string)).

(* What a closed leaf's storage opens as (open_owned): the whole block in a
   region mentioned nowhere, at generation 0, with its owned authority. *)
Definition own_prov (t : pvar) (r : region) (o : ownership) : provenance :=
  {| pv_ptr := t; pv_region := r; pv_gen := 0%nat; pv_off := integer 0; pv_lo := integer 0;
     pv_hi := integer (Z.of_nat (ow_leaves o)); pv_stride := ow_stride o |}.

Definition own_chunk (r : region) (o : ownership) (v : version) : chunk :=
  {| ch_fp := {| fp_region := r; fp_gen := 0%nat; fp_lo := integer 0; fp_hi := integer (Z.of_nat (ow_leaves o)) |};
     ch_perm := whole; ch_state := ow_state o; ch_version := v |}.

Definition own_token (r : region) (o : ownership) : release :=
  {| rl_region := r; rl_form := ow_form o; rl_dealloc := ow_dealloc o; rl_owned := true |}.

Definition own_extent (r : region) (o : ownership) : extent :=
  {| ex_region := r; ex_leaves := integer (Z.of_nat (ow_leaves o)); ex_storage := Dynamic |}.

Definition opened_owned (R : rstate) (t : pvar) (r : region) (o : ownership) (v : version) (maybe : bool)
    : rstate :=
  let R0 := overwrite R t in
  if maybe then
    {| rs_chunks := rs_chunks R0; rs_releases := rs_releases R0;
       rs_guarded := rs_guarded R0 ++
         [{| gd_ptr := t; gd_prov := own_prov t r o; gd_chunks := [own_chunk r o v];
             gd_releases := [own_token r o]; gd_extents := [own_extent r o] |}];
       rs_provs := rs_provs R0; rs_extents := rs_extents R0; rs_null := rs_null R0;
       rs_stored := rs_stored R0 |}
  else
    {| rs_chunks := rs_chunks R0 ++ [own_chunk r o v]; rs_releases := rs_releases R0 ++ [own_token r o];
       rs_guarded := rs_guarded R0; rs_provs := rs_provs R0 ++ [own_prov t r o];
       rs_extents := rs_extents R0 ++ [own_extent r o]; rs_null := rs_null R0;
       rs_stored := rs_stored R0 |}.

(* What Close over storage leaves of the state (close_owned): the chunk and
   the authority taken, every provenance fact and extent of the region gone. *)
Definition closed_over (R : rstate) (kc kt : nat) (r : region) : rstate :=
  {| rs_chunks := remove_at kc (rs_chunks R); rs_releases := remove_at kt (rs_releases R);
     rs_guarded := rs_guarded R;
     rs_provs := filter (fun f => negb (Nat.eqb (pv_region f) r)) (rs_provs R);
     rs_extents := filter (fun x => negb (Nat.eqb (ex_region x) r)) (rs_extents R);
     rs_null := rs_null R; rs_stored := rs_stored R |}.

(* ------------------------------------------------------------------------ *)
(* The rules (check_stored.cpp).                                             *)

(* A read through p of leaf lf of the element p designates finds the stored
   leaf s: s's holder is of the region and generation of p's provenance. *)
Definition reads_leaf (R : rstate) (p : pvar) (lf : nat) (f : provenance) (s : stored) : Prop :=
  prov_for R p f /\ In s (rs_stored R) /\ fp_region (ch_fp (sd_holder s)) = pv_region f /\
  fp_gen (ch_fp (sd_holder s)) = pv_gen f /\ (lf < pv_stride f)%nat.

(* member_leaf, then the holder at the leaf read. *)
Definition read_owes (f : provenance) (s : stored) (lf : nat) : list (option prop) :=
  [owe_at_most (plus (pv_off f) (integer (Z.of_nat (pv_stride f)))) (pv_hi f);
   owe_equal (fp_lo (ch_fp (sd_holder s))) (member_base f lf)].

Inductive stored_rule (tbl : list (version * lvar)) (G : list prop) (R : rstate)
    : operation -> list (option prop) -> list (edge_kind * node_state) -> Prop :=
(* Store: the chunk taken is exactly the leaf stored to, held whole and
   live; it becomes a stored leaf open with the source (MEM-070). *)
| SRStore : forall p lf src v k f c,
    prov_for R p f -> through R k f true c -> ch_perm c = whole -> ch_state c <> Absent ->
    contents_of tbl v = None -> (lf < pv_stride f)%nat ->
    stored_rule tbl G R (OStore p lf src v)
      [owe_at_most (plus (pv_off f) (integer (Z.of_nat (pv_stride f)))) (pv_hi f);
       owe_equal (fp_lo (ch_fp c)) (member_base f lf);
       owe_equal (fp_hi (ch_fp c)) (plus (member_base f lf) (integer 1))]
      [(ENormal, nstate G (with_stored (drop_chunk R k) (rs_stored R ++ [held_leaf c v src])))]
(* ReadStored of a leaf open with the target: nothing changes. *)
| SRReadSame : forall t p lf r v f s,
    reads_leaf R p lf f s -> sd_opened s = Some t ->
    stored_rule tbl G R (OReadStored t p lf r v) (read_owes f s lf) [(ENormal, nstate G R)]
(* ReadStored of a leaf open with another pointer: the target gets that
   pointer's facts, and no resource moves. *)
| SRReadOpen : forall t p lf r v f s q,
    reads_leaf R p lf f s -> sd_opened s = Some q -> q <> t -> unguarded R t -> unopened R t ->
    stored_rule tbl G R (OReadStored t p lf r v) (read_owes f s lf) [(ENormal, nstate G (copied R t q))]
(* ReadStored of a closed leaf that holds the null pointer. *)
| SRReadNull : forall t p lf r v f s,
    reads_leaf R p lf f s -> sd_opened s = None -> sd_nullness s = SNull -> unguarded R t -> unopened R t ->
    stored_rule tbl G R (OReadStored t p lf r v) (read_owes f s lf)
      [(ENormal, nstate G (add_null (overwrite R t) t))].

Inductive stored_ghost_rule (tbl : list (version * lvar)) (R : rstate)
    : ghost -> list (option prop) -> rstate -> Prop :=
(* Weaken: a leaf that owns is no longer known null or known non-null. *)
| SGWeaken : forall pre s post o,
    rs_stored R = pre ++ s :: post -> sd_owns s = Some o -> sd_nullness s <> SMaybeNull ->
    stored_ghost_rule tbl R (GWeaken (List.length pre)) [] (with_stored R (pre ++ weakened s :: post))
(* Unhold: a leaf that owns nothing, or holds the null pointer, gives its
   holder back as a plain chunk. *)
| SGUnhold : forall pre s post,
    rs_stored R = pre ++ s :: post -> (sd_owns s = None \/ sd_nullness s = SNull) ->
    contents_of tbl (ch_version (sd_holder s)) = None ->
    stored_ghost_rule tbl R (GUnhold (List.length pre)) []
      (with_chunks (with_stored R (pre ++ post)) (rs_chunks R ++ [sd_holder s]))
(* Close of a leaf open with a pointer known null: it owns nothing. *)
| SGCloseNull : forall pre s post q o,
    rs_stored R = pre ++ s :: post -> sd_opened s = Some q -> ownership_wf o = true ->
    unguarded R q -> In q (rs_null R) ->
    stored_ghost_rule tbl R (GClose (List.length pre) None None o) []
      (with_stored R (pre ++ closed_leaf s SNull o :: post)).

(* ReadStored of a closed leaf that owns storage (open_owned): the storage
   opens in a region mentioned nowhere, with its owned authority, guarded by
   the target where the leaf may hold the null pointer (MEM-071). *)
Inductive owned_rule (tbl : list (version * lvar)) (G : list prop) (R : rstate)
    : operation -> list (option prop) -> list (edge_kind * node_state) -> Prop :=
| ORRead : forall t p lf r v f s o pre post (maybe : bool),
    prov_for R p f -> rs_stored R = pre ++ s :: post ->
    fp_region (ch_fp (sd_holder s)) = pv_region f -> fp_gen (ch_fp (sd_holder s)) = pv_gen f ->
    (lf < pv_stride f)%nat -> sd_opened s = None -> sd_owns s = Some o ->
    sd_nullness s = (if maybe then SMaybeNull else SNotNull) ->
    unguarded R t -> unopened R t -> region_free R r -> stored_free R r -> contents_of tbl v = None ->
    owned_rule tbl G R (OReadStored t p lf r v) (read_owes f s lf)
      [(ENormal, nstate G (with_stored (opened_owned R t r o v maybe) (pre ++ opened_leaf s t :: post)))].

(* Close over storage (close_owned): the pointer designates the start of a
   whole dynamic block; the block's chunk and authority move into the leaf
   and every fact of its region goes (MEM-071). *)
Inductive owned_ghost_rule (R : rstate) : ghost -> list (option prop) -> rstate -> Prop :=
| OGClose : forall pre s post q o kc kt f c tk x,
    rs_stored R = pre ++ s :: post -> sd_opened s = Some q -> ownership_wf o = true -> unguarded R q ->
    prov_for R q f -> through R kc f true c -> ch_perm c = whole -> ch_state c <> Absent ->
    at_least (ow_state o) (ch_state c) ->
    nth_error (rs_releases R) kt = Some tk -> rl_region tk = pv_region f -> rl_form tk = ow_form o ->
    rl_dealloc tk = ow_dealloc o -> pv_stride f = ow_stride o ->
    In x (rs_extents R) -> ex_region x = pv_region f -> ex_storage x = Dynamic ->
    region_free (closed_over R kc kt (pv_region f)) (pv_region f) -> stored_free R (pv_region f) ->
    owned_ghost_rule R (GClose (List.length pre) (Some kc) (Some kt) o)
      [owe_equal (pv_off f) (integer 0); owe_equal (pv_lo f) (integer 0);
       owe_equal (pv_hi f) (integer (Z.of_nat (ow_leaves o)));
       owe_equal (fp_lo (ch_fp c)) (integer 0); owe_equal (fp_hi (ch_fp c)) (integer (Z.of_nat (ow_leaves o)));
       owe_equal (ex_leaves x) (integer (Z.of_nat (ow_leaves o)))]
      (with_stored (closed_over R kc kt (pv_region f)) (pre ++ closed_leaf s SNotNull o :: post)).

(* ------------------------------------------------------------------------ *)
(* What a stored leaf means in a runtime state.                              *)

(* The storage an owning pointer's leaf holds with it. *)
Definition owned_chunk (b g : nat) (o : ownership) : cchunk :=
  {| cc_block := b; cc_gen := g; cc_lo := 0; cc_hi := Z.of_nat (ow_leaves o); cc_perm := whole;
     cc_state := ow_state o |}.

Definition owned_token (b : nat) (o : ownership) : ctoken :=
  {| ct_block := b; ct_form := ow_form o; ct_dealloc := ow_dealloc o |}.

Definition owned_ptr (b g : nat) (o : ownership) : pval :=
  PAddr b g 0 0 (Z.of_nat (ow_leaves o)) (ow_stride o).

(* The pointer value v a stored leaf holds, with the chunks hc and the
   authorities ht held with it. *)
Definition holds_ptr (M : machine) (s : stored) (v : pval) (hc : list cchunk) (ht : list ctoken) : Prop :=
  match sd_opened s with
  | Some q => v = mc_ptr M q /\ hc = [] /\ ht = []
  | None =>
      (sd_nullness s <> SNotNull /\ v = PNull /\ hc = [] /\ ht = []) \/
      (sd_nullness s <> SNull /\ exists o b g a, sd_owns s = Some o /\ mc_mem M b = Some a /\
         al_size a = Z.of_nat (ow_leaves o) /\ al_storage a = Dynamic /\
         v = owned_ptr b g o /\ hc = [owned_chunk b g o] /\ ht = [owned_token b o])
  end.

(* The holder: whole, initialized, not empty, its first leaf holding v's
   code. *)
Definition leaf_holds (mem : nat -> option allocation) (c : cchunk) (v : pval) : Prop :=
  cc_perm c = whole /\ cc_state c = Initialized /\ cc_lo c < cc_hi c /\
  exists a, mem (cc_block c) = Some a /\ lf_value (al_leaf a (cc_lo c)) = penc v.

(* The frame of a state that holds stored leaves: their holders and what
   they own, then the caller's. *)
Definition sframe (cs : list cchunk) (ts : list ctoken) (F : frame) : frame :=
  {| fr_chunks := cs ++ fr_chunks F; fr_tokens := ts ++ fr_tokens F |}.

Lemma holds_ptr_keep : forall M M' s v hc ht,
  holds_ptr M s v hc ht -> (forall q, sd_opened s = Some q -> mc_ptr M' q = mc_ptr M q) ->
  mem_keeps (mc_mem M) (mc_mem M') -> holds_ptr M' s v hc ht.
Proof.
  intros M M' s v hc ht H Hq Hm. unfold holds_ptr in *. destruct (sd_opened s) as [q|].
  - destruct H as (-> & -> & ->). split; [exact (eq_sym (Hq q eq_refl))|split; reflexivity].
  - destruct H as [H|(Nn & o & b & g & a & Ho & Hb & Sz & Stg & -> & -> & ->)]; [left; exact H|].
    right. split; [exact Nn|]. destruct (Hm b a Hb) as (a' & Hb' & Sz' & Stg' & _).
    exists o, b, g, a'. split; [exact Ho|]. split; [exact Hb'|]. split; [rewrite Sz'; exact Sz|].
    split; [rewrite Stg'; exact Stg|]. split; [reflexivity|split; reflexivity].
Qed.

(* Weakening forgets which of the two a closed leaf holds; an open leaf's
   nullness means nothing. *)
Lemma holds_ptr_weaken : forall M s v hc ht, holds_ptr M s v hc ht -> holds_ptr M (weakened s) v hc ht.
Proof.
  intros M s v hc ht H. unfold holds_ptr in *. cbn [weakened sd_opened sd_nullness sd_owns].
  destruct (sd_opened s) as [q|]; [exact H|].
  destruct H as [(Nn & H)|(Nn & H)].
  - left. split; [discriminate|exact H].
  - right. split; [discriminate|exact H].
Qed.

Lemma frame_keeps_sub : forall (F G : frame) mem mem',
  (forall c, In c (fr_chunks F) -> In c (fr_chunks G)) -> frame_keeps G mem mem' -> frame_keeps F mem mem'.
Proof. intros F G mem mem' Sub H c Hc. apply H. apply Sub. exact Hc. Qed.

Lemma in_perm_head : forall (A : Type) (x : A) l, In x l -> exists l', Permutation l (x :: l').
Proof.
  intros A x l. induction l as [|y l IH]; intros H; [destruct H|].
  destruct H as [->|H].
  - exists l. apply Permutation_refl.
  - destruct (IH H) as (l' & P). exists (y :: l').
    eapply perm_trans; [apply perm_skip; exact P|]. apply perm_swap.
Qed.

Section Stored.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* The stored leaves ss hold their pointers, with the chunks cs (their
   holders and the storage they own) and the authorities ts. *)
Fixpoint stored_ok (iota : rinterp) (rho : list (val Abs)) (M : machine) (ss : list stored)
    (cs : list cchunk) (ts : list ctoken) : Prop :=
  match ss with
  | [] => cs = [] /\ ts = []
  | s :: rest =>
      exists v hc ht cs' ts',
        leaf_holds (mc_mem M) (ichunk I iota rho (sd_holder s)) v /\ holds_ptr M s v hc ht /\
        stored_ok iota rho M rest cs' ts' /\
        cs = ichunk I iota rho (sd_holder s) :: hc ++ cs' /\ ts = ht ++ ts'
  end.

(* Validity of a state that holds stored leaves (MEM-015 with MEM-070 and
   MEM-071): the base state is valid with the stored leaves' holders and
   storage, and the caller's frame, held elsewhere. *)
Definition valid_s (iota : rinterp) (rho : list (val Abs)) (M : machine) (R : rstate) (F : frame) : Prop :=
  exists cs ts, stored_ok iota rho M (rs_stored R) cs ts /\ valid_in I iota rho M R (sframe cs ts F).

(* ------------------------------------------------------------------------ *)
(* The stored leaves as a list.                                              *)

Lemma stored_ok_app : forall iota rho M l1 l2 cs1 ts1 cs2 ts2,
  stored_ok iota rho M l1 cs1 ts1 -> stored_ok iota rho M l2 cs2 ts2 ->
  stored_ok iota rho M (l1 ++ l2) (cs1 ++ cs2) (ts1 ++ ts2).
Proof.
  intros iota rho M l1. induction l1 as [|s l1 IH]; intros l2 cs1 ts1 cs2 ts2 H1 H2.
  - cbn [stored_ok] in H1. destruct H1 as [-> ->]. exact H2.
  - cbn [stored_ok] in H1. destruct H1 as (v & hc & ht & cs' & ts' & Ha & Hp & Hs & -> & ->).
    cbn [app stored_ok]. exists v, hc, ht, (cs' ++ cs2), (ts' ++ ts2).
    split; [exact Ha|]. split; [exact Hp|]. split; [exact (IH l2 cs' ts' cs2 ts2 Hs H2)|].
    split; [cbn [app]; rewrite <- app_assoc; reflexivity|rewrite <- app_assoc; reflexivity].
Qed.

Lemma stored_ok_split : forall iota rho M l1 l2 cs ts,
  stored_ok iota rho M (l1 ++ l2) cs ts ->
  exists cs1 ts1 cs2 ts2, stored_ok iota rho M l1 cs1 ts1 /\ stored_ok iota rho M l2 cs2 ts2 /\
    cs = cs1 ++ cs2 /\ ts = ts1 ++ ts2.
Proof.
  intros iota rho M l1. induction l1 as [|s l1 IH]; intros l2 cs ts H.
  - exists [], [], cs, ts. split; [cbn [stored_ok]; split; reflexivity|].
    split; [exact H|]. split; reflexivity.
  - cbn [app stored_ok] in H. destruct H as (v & hc & ht & cs' & ts' & Ha & Hp & Hs & -> & ->).
    destruct (IH l2 cs' ts' Hs) as (cs1 & ts1 & cs2 & ts2 & H1 & H2 & -> & ->).
    exists (ichunk I iota rho (sd_holder s) :: hc ++ cs1), (ht ++ ts1), cs2, ts2.
    split.
    + cbn [stored_ok]. exists v, hc, ht, cs1, ts1.
      split; [exact Ha|]. split; [exact Hp|]. split; [exact H1|]. split; reflexivity.
    + split; [exact H2|].
      split; [cbn [app]; rewrite <- app_assoc; reflexivity|rewrite <- app_assoc; reflexivity].
Qed.

(* One stored leaf of the list: its holder is among the chunks, with what it
   owns. *)
Lemma stored_ok_in : forall iota rho M ss cs ts s, stored_ok iota rho M ss cs ts -> In s ss ->
  In (ichunk I iota rho (sd_holder s)) cs /\
  exists v hc ht, leaf_holds (mc_mem M) (ichunk I iota rho (sd_holder s)) v /\ holds_ptr M s v hc ht /\
    (forall c, In c hc -> In c cs) /\ (forall t, In t ht -> In t ts).
Proof.
  intros iota rho M ss. induction ss as [|x ss IH]; intros cs ts s H Hin; [destruct Hin|].
  cbn [stored_ok] in H. destruct H as (v & hc & ht & cs' & ts' & Ha & Hp & Hs & -> & ->).
  destruct Hin as [<-|Hin].
  - split; [left; reflexivity|]. exists v, hc, ht. split; [exact Ha|]. split; [exact Hp|]. split.
    + intros y Hy. right. apply in_or_app. left. exact Hy.
    + intros y Hy. apply in_or_app. left. exact Hy.
  - destruct (IH cs' ts' s Hs Hin) as (Hc & v' & hc' & ht' & Ha' & Hp' & Ic & It).
    split; [right; apply in_or_app; right; exact Hc|].
    exists v', hc', ht'. split; [exact Ha'|]. split; [exact Hp'|]. split.
    + intros y Hy. right. apply in_or_app. right. exact (Ic y Hy).
    + intros y Hy. apply in_or_app. right. exact (It y Hy).
Qed.

(* The stored leaves in another order hold the same chunks and authorities. *)
Lemma stored_ok_perm : forall iota rho M ss ss', Permutation ss ss' ->
  forall cs ts, stored_ok iota rho M ss cs ts ->
  exists cs' ts', stored_ok iota rho M ss' cs' ts' /\ Permutation cs cs' /\ Permutation ts ts'.
Proof.
  intros iota rho M ss ss' P. induction P as [|x l l' P IH|x y l|l l' l'' P1 IH1 P2 IH2]; intros cs ts H.
  - exists cs, ts. split; [exact H|split; apply Permutation_refl].
  - cbn [stored_ok] in H. destruct H as (v & hc & ht & cs0 & ts0 & Ha & Hp & Hs & -> & ->).
    destruct (IH cs0 ts0 Hs) as (cs1 & ts1 & Hs1 & Pc & Pt).
    exists (ichunk I iota rho (sd_holder x) :: hc ++ cs1), (ht ++ ts1). split.
    + cbn [stored_ok]. exists v, hc, ht, cs1, ts1.
      split; [exact Ha|]. split; [exact Hp|]. split; [exact Hs1|split; reflexivity].
    + split; [apply perm_skip; apply Permutation_app_head; exact Pc|apply Permutation_app_head; exact Pt].
  - cbn [stored_ok] in H. destruct H as (v & hc & ht & cs0 & ts0 & Ha & Hp & Hs & -> & ->).
    destruct Hs as (v' & hc' & ht' & cs1 & ts1 & Ha' & Hp' & Hs' & -> & ->).
    exists (ichunk I iota rho (sd_holder x) :: hc' ++ (ichunk I iota rho (sd_holder y) :: hc ++ cs1)),
      (ht' ++ (ht ++ ts1)).
    split.
    + cbn [stored_ok]. exists v', hc', ht', (ichunk I iota rho (sd_holder y) :: hc ++ cs1), (ht ++ ts1).
      split; [exact Ha'|]. split; [exact Hp'|]. split; [|split; reflexivity].
      exists v, hc, ht, cs1, ts1. split; [exact Ha|]. split; [exact Hp|]. split; [exact Hs'|split; reflexivity].
    + split.
      * apply (Permutation_app_swap_app (ichunk I iota rho (sd_holder y) :: hc)
                 (ichunk I iota rho (sd_holder x) :: hc') cs1).
      * apply Permutation_app_swap_app.
  - destruct (IH1 cs ts H) as (cs1 & ts1 & H1 & Pc1 & Pt1).
    destruct (IH2 cs1 ts1 H1) as (cs2 & ts2 & H2 & Pc2 & Pt2).
    exists cs2, ts2. split; [exact H2|].
    split; [eapply perm_trans; [exact Pc1|exact Pc2]|eapply perm_trans; [exact Pt1|exact Pt2]].
Qed.

(* A transition keeps the stored leaves where it keeps their holders, the
   pointers they are open with, the shape of memory and their values. *)
Lemma stored_ok_keep : forall iota rho M iota' rho' M' ss cs ts,
  stored_ok iota rho M ss cs ts ->
  (forall s, In s ss -> ichunk I iota' rho' (sd_holder s) = ichunk I iota rho (sd_holder s)) ->
  (forall s q, In s ss -> sd_opened s = Some q -> mc_ptr M' q = mc_ptr M q) ->
  mem_keeps (mc_mem M) (mc_mem M') ->
  (forall c, In c cs -> cc_state c = Initialized -> forall i, cc_lo c <= i < cc_hi c ->
     forall a, mc_mem M (cc_block c) = Some a ->
     exists a', mc_mem M' (cc_block c) = Some a' /\ lf_value (al_leaf a' i) = lf_value (al_leaf a i)) ->
  stored_ok iota' rho' M' ss cs ts.
Proof.
  intros iota rho M iota' rho' M' ss. induction ss as [|s ss IH]; intros cs ts H Hh Hq Hm Hk.
  - exact H.
  - cbn [stored_ok] in H |- *. destruct H as (v & hc & ht & cs' & ts' & Ha & Hp & Hs & -> & ->).
    exists v, hc, ht, cs', ts'.
    rewrite (Hh s (or_introl eq_refl)).
    split.
    + destruct Ha as (W & St & Ne & a & Hb & Hv).
      destruct (Hk (ichunk I iota rho (sd_holder s)) (or_introl eq_refl) St
                  (cc_lo (ichunk I iota rho (sd_holder s))) ltac:(lia) a Hb) as (a' & Hb' & Hv').
      split; [exact W|]. split; [exact St|]. split; [exact Ne|]. exists a'. split; [exact Hb'|].
      rewrite Hv'. exact Hv.
    + split.
      * apply (holds_ptr_keep M M' s v hc ht Hp); [|exact Hm].
        intros q Eq. exact (Hq s q (or_introl eq_refl) Eq).
      * split; [|split; reflexivity].
        apply (IH cs' ts' Hs).
        -- intros s' Hs'. exact (Hh s' (or_intror Hs')).
        -- intros s' q Hs' Eq. exact (Hq s' q (or_intror Hs') Eq).
        -- exact Hm.
        -- intros c Hc St i Hi a Ha0. apply (Hk c); [right; apply in_or_app; right; exact Hc|exact St|exact Hi|exact Ha0].
Qed.

(* ------------------------------------------------------------------------ *)
(* Validity under a rearranged frame and a rearranged state.                 *)

Lemma valid_in_frame : forall iota rho M R F F',
  Permutation (fr_chunks F) (fr_chunks F') -> Permutation (fr_tokens F) (fr_tokens F') ->
  valid_in I iota rho M R F -> valid_in I iota rho M R F'.
Proof.
  intros iota rho M R F F' Pc Pt [V Fs]. split; [|exact Fs].
  refine (cvalid_perm _ _ _ _ _ _ _ V).
  - apply Permutation_app_head. exact Pc.
  - apply Permutation_app_head. exact Pt.
Qed.

(* Validity reads every component of a state but its stored leaves. *)
Lemma valid_in_fields : forall iota rho M R R' F,
  rs_chunks R' = rs_chunks R -> rs_releases R' = rs_releases R -> rs_guarded R' = rs_guarded R ->
  rs_provs R' = rs_provs R -> rs_extents R' = rs_extents R -> rs_null R' = rs_null R ->
  valid_in I iota rho M R F -> valid_in I iota rho M R' F.
Proof.
  intros iota rho M R R' F Ec Er Eg Ep Ex En V.
  unfold valid_in, eff_chunks, eff_tokens, facts_hold in *. rewrite Ec, Er, Eg, Ep, Ex, En. exact V.
Qed.

Lemma contents_fields : forall tbl iota rho M R R',
  rs_chunks R' = rs_chunks R -> rs_guarded R' = rs_guarded R ->
  contents_ok I tbl iota rho M R -> contents_ok I tbl iota rho M R'.
Proof. intros tbl iota rho M R R' Ec Eg Cn. unfold contents_ok in *. rewrite Ec, Eg. exact Cn. Qed.

(* The last chunk of a state, held elsewhere instead. *)
Lemma valid_in_hide_last : forall iota rho M R F cs0 c,
  valid_in I iota rho M (with_chunks R (cs0 ++ [c])) F ->
  valid_in I iota rho M (with_chunks R cs0)
    {| fr_chunks := ichunk I iota rho c :: fr_chunks F; fr_tokens := fr_tokens F |}.
Proof.
  intros iota rho M R F cs0 c [V Fs]. split; [|exact Fs].
  cbn [fr_chunks fr_tokens].
  change (eff_tokens iota M (with_chunks R cs0)) with (eff_tokens iota M (with_chunks R (cs0 ++ [c]))).
  refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) V).
  unfold eff_chunks. cbn [with_chunks rs_chunks rs_guarded].
  rewrite !map_app, <- !app_assoc. cbn [map app].
  apply Permutation_app_head. apply Permutation_middle.
Qed.

Lemma eff_push : forall iota rho M R c,
  Permutation (eff_chunks I iota rho M (with_chunks R (rs_chunks R ++ [c])))
              (ichunk I iota rho c :: eff_chunks I iota rho M R).
Proof.
  intros iota rho M R c. unfold eff_chunks. cbn [with_chunks rs_chunks rs_guarded].
  rewrite <- app_assoc, !map_app. cbn [map app].
  apply Permutation_sym. apply Permutation_middle.
Qed.

(* A chunk held elsewhere, held by the state instead. *)
Lemma valid_in_unhide : forall iota rho M R F c,
  valid_in I iota rho M R {| fr_chunks := ichunk I iota rho c :: fr_chunks F; fr_tokens := fr_tokens F |} ->
  valid_in I iota rho M (with_chunks R (rs_chunks R ++ [c])) F.
Proof.
  intros iota rho M R F c [V Fs]. split; [|exact Fs].
  cbn [fr_chunks fr_tokens] in V.
  change (eff_tokens iota M (with_chunks R (rs_chunks R ++ [c]))) with (eff_tokens iota M R).
  refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) V).
  apply Permutation_sym.
  eapply perm_trans; [apply Permutation_app_tail; apply eff_push|].
  cbn [app]. apply Permutation_middle.
Qed.

(* Copy's state, for any value the source has (ResourceLocalSound.copy_sound_k). *)
Lemma valid_in_copied : forall iota rho M R F res src, unguarded R res -> valid_in I iota rho M R F ->
  valid_in I iota rho (set_ptr M res (mc_ptr M src)) (copied R res src) F.
Proof.
  intros iota rho M R F res src U V.
  pose proof (valid_in_overwrite I iota rho M R F res (mc_ptr M src) U V) as [Vc (FP & FX & FN & FG)].
  pose proof V as [_ (FP0 & _ & FN0 & _)].
  split; [exact Vc|].
  unfold facts_hold, copied. cbn [rs_provs rs_extents rs_null rs_guarded].
  split; [|split; [exact FX|split; [|exact FG]]].
  - apply Forall_app. split; [exact FP|]. apply Forall_forall. intros g Hg.
    apply in_map_iff in Hg as (f & <- & Hf). apply filter_In in Hf as [Hf E]. apply Nat.eqb_eq in E.
    rewrite Forall_forall in FP0. destruct (FP0 f Hf) as [Ptr Bd].
    unfold prov_holds, retarget. cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride].
    rewrite set_ptr_same. rewrite E in Ptr. exact (conj Ptr Bd).
  - apply Forall_app. split; [exact FN|].
    destruct (existsb (Nat.eqb src) (rs_null R)) eqn:En; [|constructor].
    constructor; [|constructor]. apply existsb_exists in En as (q & Hq & Eq). apply Nat.eqb_eq in Eq. subst q.
    rewrite Forall_forall in FN0. unfold null_holds in *. rewrite set_ptr_same. exact (FN0 src Hq).
Qed.

(* ------------------------------------------------------------------------ *)
(* What the invariant establishes.                                           *)

(* Stored-leaf exclusivity: no chunk the state holds, and none the caller
   holds, covers the leaf a stored pointer is kept in. *)
Theorem stored_leaf_exclusive : forall iota rho M R F s c,
  valid_s iota rho M R F -> In s (rs_stored R) ->
  In c (eff_chunks I iota rho M R ++ fr_chunks F) ->
  coversb c (cc_block (ichunk I iota rho (sd_holder s))) (cc_lo (ichunk I iota rho (sd_holder s))) = false.
Proof.
  intros iota rho M R F s c (cs & ts & So & V) Hin Hc.
  destruct (stored_ok_in iota rho M _ cs ts s So Hin) as (Hh & v & hc & ht & Ha & _).
  destruct Ha as (W & _ & Ne & _).
  destruct (in_perm_head _ _ cs Hh) as (cs' & Pc).
  destruct V as [Vc _]. cbn [sframe fr_chunks fr_tokens] in Vc.
  assert (X : cvalid (mc_mem M)
                (ichunk I iota rho (sd_holder s) :: eff_chunks I iota rho M R ++ cs' ++ fr_chunks F)
                (eff_tokens iota M R ++ ts ++ fr_tokens F)).
  { refine (cvalid_perm _ _ _ _ _ _ (Permutation_refl _) Vc).
    eapply perm_trans; [apply Permutation_app_head; apply Permutation_app_tail; exact Pc|].
    cbn [app]. apply Permutation_sym. apply Permutation_middle. }
  destruct X as (C & L & _).
  apply (whole_exclusive (ichunk I iota rho (sd_holder s)) (eff_chunks I iota rho M R ++ cs' ++ fr_chunks F));
    [exact (chunks_perms_ok _ _ (Forall_inv_tail C))|apply L|exact W| |].
  - apply coversb_true. split; [reflexivity|lia].
  - apply in_app_or in Hc as [Hc|Hc]; apply in_or_app; [left; exact Hc|right; apply in_or_app; right; exact Hc].
Qed.

(* Absence of duplicate ownership: the authorities stored leaves own, the
   state's and the caller's are of pairwise distinct blocks. *)
Theorem stored_authority_once : forall iota rho M R F, valid_s iota rho M R F ->
  exists cs ts, stored_ok iota rho M (rs_stored R) cs ts /\
    NoDup (map ct_block (eff_tokens iota M R ++ ts ++ fr_tokens F)).
Proof.
  intros iota rho M R F (cs & ts & So & [(_ & _ & _ & N) _]). exists cs, ts. split; [exact So|exact N].
Qed.

(* Ownership and release authority: a closed leaf known non-null holds the
   pointer to the start of a block whose whole chunk is valid in the state
   the leaf owns, and whose authority is of the form and deallocator it
   owns. *)
Theorem stored_owned_live : forall iota rho M R F s o,
  valid_s iota rho M R F -> In s (rs_stored R) -> sd_opened s = None -> sd_nullness s = SNotNull ->
  sd_owns s = Some o ->
  exists b g, leaf_holds (mc_mem M) (ichunk I iota rho (sd_holder s)) (owned_ptr b g o) /\
    chunk_ok (mc_mem M) (owned_chunk b g o) /\ token_ok (mc_mem M) (owned_token b o).
Proof.
  intros iota rho M R F s o (cs & ts & So & V) Hin Eo En Ho.
  destruct (stored_ok_in iota rho M _ cs ts s So Hin) as (_ & v & hc & ht & Ha & Hp & Ic & It).
  unfold holds_ptr in Hp. rewrite Eo in Hp.
  destruct Hp as [(Nn & _)|(_ & o' & b & g & a & Ho' & Hb & Sz & Stg & -> & -> & ->)]; [exfalso; exact (Nn En)|].
  rewrite Ho in Ho'. injection Ho' as <-.
  exists b, g. split; [exact Ha|].
  destruct V as [(C & _ & T & _) _]. rewrite Forall_forall in C, T.
  split.
  - apply C. apply in_or_app. right. cbn [sframe fr_chunks]. apply in_or_app. left. apply Ic. left. reflexivity.
  - apply T. apply in_or_app. right. cbn [sframe fr_tokens]. apply in_or_app. left. apply It. left. reflexivity.
Qed.

(* A transition of the base calculus that keeps the holders, the openers,
   the shape of memory and the values of what is held elsewhere keeps the
   stored leaves' invariant. *)
Theorem stored_lift : forall iota rho M R F iota' rho' M' R' cs ts,
  stored_ok iota rho M (rs_stored R) cs ts -> rs_stored R' = rs_stored R ->
  (forall s, In s (rs_stored R) -> ichunk I iota' rho' (sd_holder s) = ichunk I iota rho (sd_holder s)) ->
  (forall s q, In s (rs_stored R) -> sd_opened s = Some q -> mc_ptr M' q = mc_ptr M q) ->
  mem_keeps (mc_mem M) (mc_mem M') ->
  frame_keeps (sframe cs ts F) (mc_mem M) (mc_mem M') ->
  valid_in I iota' rho' M' R' (sframe cs ts F) ->
  valid_s iota' rho' M' R' F.
Proof.
  intros iota rho M R F iota' rho' M' R' cs ts So Es Hh Hq Hm Hk V.
  exists cs, ts. split; [|exact V]. rewrite Es.
  apply (stored_ok_keep iota rho M iota' rho' M' (rs_stored R) cs ts So Hh Hq Hm).
  intros c Hc St i Hi a Ha.
  assert (In0 : In c (fr_chunks (sframe cs ts F))) by (cbn [sframe fr_chunks]; apply in_or_app; left; exact Hc).
  exact (Hk c In0 St i Hi a Ha).
Qed.

(* Arrival (MEM-018): the same linear atoms, the stored leaves among them,
   and no fact the edge does not establish. *)
Theorem stored_arrive : forall iota rho M A B F,
  same_linear A B -> facts_within B A -> Permutation (rs_stored A) (rs_stored B) ->
  valid_s iota rho M A F -> valid_s iota rho M B F.
Proof.
  intros iota rho M A B F S W P (cs & ts & So & V).
  destruct (stored_ok_perm iota rho M _ _ P cs ts So) as (cs' & ts' & So' & Pc & Pt).
  exists cs', ts'. split; [exact So'|].
  apply (valid_in_arrive I iota rho M A B _ S W).
  refine (valid_in_frame iota rho M A _ _ _ _ V).
  - cbn [sframe fr_chunks]. apply Permutation_app_tail. exact Pc.
  - cbn [sframe fr_tokens]. apply Permutation_app_tail. exact Pt.
Qed.

(* ------------------------------------------------------------------------ *)
(* Soundness of a rule over states that hold stored leaves (MEM-016).        *)

Definition stored_sound (tbl : list (version * lvar)) (keep : region -> Prop) (G : list prop) (R : rstate)
    (op : operation) (ow : list (option prop)) (outs : list (edge_kind * node_state)) : Prop :=
  forall iota rho M F,
    machine_ok M -> valid_s iota rho M R F -> contents_ok I tbl iota rho M R -> sat I rho G ->
    owed_all I rho ow ->
    defined I call_defined rho M op /\
    forall e rho' M', step I call_step rho M op e rho' M' ->
      mem_keeps (mc_mem M) (mc_mem M') /\ frame_keeps F (mc_mem M) (mc_mem M') /\
      exists s, out_for outs e = Some s /\ sat I rho' (ns_context s) /\ machine_ok M' /\
        exists iota', (forall r, keep r -> iota' r = iota r) /\ valid_s iota' rho' M' (ns_resources s) F /\
          contents_ok I tbl iota' rho' M' (ns_resources s).

Lemma step_store_inv : forall rho M p lf src v e rho' M', step I call_step rho M (OStore p lf src v) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists b g off lo hi sp a, mc_ptr M p = PAddr b g off lo hi sp /\
    mc_mem M b = Some a /\
    M' = update_mem M b (write_leaves a (off + Z.of_nat lf) (off + Z.of_nat lf + 1) Initialized
                                      (fun _ => penc (mc_ptr M src))).
Proof.
  intros rho M p lf src v e rho' M' S. inversion S; subst. split; [reflexivity|]. split; [reflexivity|].
  do 7 eexists. split; [eassumption|split; [eassumption|reflexivity]].
Qed.

Lemma step_read_stored_inv : forall rho M t p lf r v e rho' M',
  step I call_step rho M (OReadStored t p lf r v) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists x, read_stored M p lf x /\ M' = set_ptr M t x.
Proof.
  intros rho M t p lf r v e rho' M' S. inversion S; subst. split; [reflexivity|]. split; [reflexivity|].
  eexists. split; [eassumption|reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* Store (MEM-070).                                                          *)

Theorem store_sound : forall tbl G R p lf src v k f c,
  prov_for R p f -> through R k f true c -> ch_perm c = whole -> ch_state c <> Absent ->
  (lf < pv_stride f)%nat ->
  stored_sound tbl (fun _ => True) G R (OStore p lf src v)
    [owe_at_most (plus (pv_off f) (integer (Z.of_nat (pv_stride f)))) (pv_hi f);
     owe_equal (fp_lo (ch_fp c)) (member_base f lf);
     owe_equal (fp_hi (ch_fp c)) (plus (member_base f lf) (integer 1))]
    [(ENormal, nstate G (with_stored (drop_chunk R k) (rs_stored R ++ [held_leaf c v src])))].
Proof.
  intros tbl G R p lf src v k f c Hf Ht W St Lf iota rho M F Ok (cs & ts & So & V) Cn SG OW.
  destruct (owed_3 I rho _ _ _ OW) as [O1 [O2 O3]].
  apply owe_at_most_value in O1. apply owe_equal_value in O2, O3.
  unfold member_base in O2, O3. rewrite value_plus', value_integer' in O1, O2.
  rewrite value_plus', (value_plus' I rho (pv_off f)), !value_integer' in O3.
  destruct (access_view I iota rho M R _ p f k c true V Hf Ht) as (Ptr & Bd & a & Ha & L0 & L1 & L2 & Live & Lv).
  destruct Ht as (Hk & Reg & Gen). specialize (Gen eq_refl).
  split.
  - destruct (Lv (value Abs I rho (pv_off f) + Z.of_nat lf) ltac:(lia)) as [Lg Ls].
    exists (fst (iota (pv_region f))), (snd (iota (pv_region f)) + pv_gen f)%nat, (value Abs I rho (pv_off f)),
      (value Abs I rho (pv_lo f)), (value Abs I rho (pv_hi f)), (pv_stride f), a.
    split; [exact Ptr|]. split; [exact Ha|]. split; [apply Live; lia|]. split; [lia|]. split; [lia|].
    split; [exact Lf|]. split; [lia|]. split; [lia|].
    split; [rewrite Lg, Gen; reflexivity|exact (at_least_live _ _ St Ls)].
  - intros e rho' M' S.
    apply step_store_inv in S as (-> & -> & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & P0 & A0 & ->).
    rewrite Ptr in P0. injection P0 as E1 E2 E3 E4 E5 E6. subst b0 g0 off0 lo0 hi0 sp0.
    rewrite Ha in A0. injection A0 as <-.
    assert (Ha' : mc_mem M (fst (iota (fp_region (ch_fp c)))) = Some a) by (rewrite Reg; exact Ha).
    assert (Eb : fst (iota (fp_region (ch_fp c))) = fst (iota (pv_region f))) by (rewrite Reg; reflexivity).
    assert (Lo : value Abs I rho (fp_lo (ch_fp c)) <= value Abs I rho (pv_off f) + Z.of_nat lf) by lia.
    assert (Hi : value Abs I rho (pv_off f) + Z.of_nat lf + 1 <= value Abs I rho (fp_hi (ch_fp c))) by lia.
    assert (FK : frame_keeps (sframe cs ts F) (mc_mem M)
              (set_block (mc_mem M) (fst (iota (pv_region f)))
                 (write_leaves a (value Abs I rho (pv_off f) + Z.of_nat lf)
                    (value Abs I rho (pv_off f) + Z.of_nat lf + 1) Initialized
                    (fun _ => penc (mc_ptr M src))))).
    { apply (whole_frame I iota rho M R (sframe cs ts F) k c _ a (value Abs I rho (pv_off f) + Z.of_nat lf)
               (value Abs I rho (pv_off f) + Z.of_nat lf + 1) _ V Hk W Eb Ha Lo Hi).
      intros i Hi0. apply write_leaves_out. exact Hi0. }
    assert (V1 : valid_in I iota rho
              (update_mem M (fst (iota (pv_region f)))
                 (write_leaves a (value Abs I rho (pv_off f) + Z.of_nat lf)
                    (value Abs I rho (pv_off f) + Z.of_nat lf + 1) Initialized
                    (fun _ => penc (mc_ptr M src))))
              (replace_taken R k (restate c Initialized v)) (sframe cs ts F)).
    { refine (valid_replace_whole I iota rho M R (sframe cs ts F) k c (restate c Initialized v) _ a _ _ _
                V Hk Ha _ W eq_refl _ _ _ eq_refl eq_refl _).
      - unfold ichunk. cbn [cc_block]. rewrite Reg. reflexivity.
      - unfold ichunk. cbn [cc_lo]. exact Lo.
      - unfold ichunk. cbn [cc_hi]. exact Hi.
      - unfold ichunk. cbn [cc_block restate ch_fp]. rewrite Reg. reflexivity.
      - intros i Hi0. unfold ichunk in Hi0. cbn [cc_lo cc_hi] in Hi0. destruct (Lv i Hi0) as [Lg Ls].
        unfold leaf_ok, ichunk. cbn [al_leaf set_leaves cc_gen cc_state restate ch_fp ch_state].
        rewrite Reg. destruct (in_range _ _ i) eqn:Rg; cbn [lf_gen lf_state].
        + split; [exact Lg|apply at_least_initialized].
        + exfalso.
          assert (Ir : in_range (value Abs I rho (pv_off f) + Z.of_nat lf)
                         (value Abs I rho (pv_off f) + Z.of_nat lf + 1) i = true)
            by (apply in_range_true; lia).
          rewrite Ir in Rg. discriminate Rg. }
    pose proof (valid_in_hide_last iota rho _ R (sframe cs ts F) (remove_at k (rs_chunks R))
                  (restate c Initialized v) V1) as V2.
    split; [unfold update_mem, with_mem, write_leaves; cbn [mc_mem]; apply mem_keeps_set_leaves; exact Ha|].
    split.
    { apply (frame_keeps_sub F (sframe cs ts F)); [|exact FK].
      intros c0 Hc0. cbn [sframe fr_chunks]. apply in_or_app. right. exact Hc0. }
    eexists. split; [reflexivity|]. split; [exact SG|].
    split; [exact (machine_ok_update M _ a _ Ok Ha)|]. exists iota. split; [intros ? ?; reflexivity|].
    cbn [ns_resources nstate]. split.
    + exists (cs ++ [ichunk I iota rho (restate c Initialized v)]), (ts ++ []). split.
      * cbn [with_stored rs_stored]. apply stored_ok_app.
        -- apply (stored_ok_keep iota rho M iota rho _ (rs_stored R) cs ts So).
           ++ intros; reflexivity.
           ++ intros; reflexivity.
           ++ unfold update_mem, with_mem, write_leaves; cbn [mc_mem]; apply mem_keeps_set_leaves; exact Ha.
           ++ intros c0 Hc0 S0 i Hi0 a0 Ha0.
              assert (In0 : In c0 (fr_chunks (sframe cs ts F)))
                by (cbn [sframe fr_chunks]; apply in_or_app; left; exact Hc0).
              exact (FK c0 In0 S0 i Hi0 a0 Ha0).
        -- cbn [stored_ok]. exists (mc_ptr M src), [], [], [], [].
           split.
           ++ unfold leaf_holds, held_leaf, ichunk.
              cbn [sd_holder restate ch_fp ch_perm ch_state cc_perm cc_state cc_lo cc_hi cc_block].
              split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
              eexists. split.
              ** unfold update_mem, with_mem. cbn [mc_mem]. rewrite Reg. apply set_block_same.
              ** unfold write_leaves, set_leaves. cbn [al_leaf].
                 assert (Ir : in_range (value Abs I rho (pv_off f) + Z.of_nat lf)
                                (value Abs I rho (pv_off f) + Z.of_nat lf + 1)
                                (value Abs I rho (fp_lo (ch_fp c))) = true)
                   by (apply in_range_true; lia).
                 rewrite Ir. reflexivity.
           ++ split.
              ** unfold holds_ptr, held_leaf. cbn [sd_opened]. split; [reflexivity|split; reflexivity].
              ** split; [split; reflexivity|split; reflexivity].
      * apply (valid_in_fields iota rho _ (with_chunks R (remove_at k (rs_chunks R)))
                 (with_stored (drop_chunk R k) (rs_stored R ++ [held_leaf c v src])) _
                 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        refine (valid_in_frame iota rho _ _ _ _ _ _ V2).
        -- cbn [sframe fr_chunks fr_tokens]. rewrite <- app_assoc. cbn [app]. apply Permutation_middle.
        -- cbn [sframe fr_chunks fr_tokens]. rewrite app_nil_r. apply Permutation_refl.
    + intros ch c0 Hin Sc Nm i Ii.
      change (In ch (remove_at k (rs_chunks R) ++ open_chunks M (rs_guarded R))) in Hin.
      rewrite <- Reg.
      exact (contents_rest I tbl iota rho M R (sframe cs ts F) k c
               (value Abs I rho (pv_off f) + Z.of_nat lf) (value Abs I rho (pv_off f) + Z.of_nat lf + 1)
               (fun _ => penc (mc_ptr M src)) Initialized c0 ch i V Cn Hk W Lo Hi Hin Sc Nm Ii a Ha').
Qed.

(* ------------------------------------------------------------------------ *)
(* ReadStored (MEM-070): pointer provenance and initialized value identity.  *)

(* A read through p's provenance of the leaf a stored leaf's holder starts
   at is defined, and gives the pointer the leaf holds. *)
Lemma stored_view : forall iota rho M R F cs ts p f s lf,
  stored_ok iota rho M (rs_stored R) cs ts -> valid_in I iota rho M R (sframe cs ts F) ->
  prov_for R p f -> In s (rs_stored R) ->
  fp_region (ch_fp (sd_holder s)) = pv_region f -> fp_gen (ch_fp (sd_holder s)) = pv_gen f ->
  (lf < pv_stride f)%nat ->
  value Abs I rho (pv_off f) + Z.of_nat (pv_stride f) <= value Abs I rho (pv_hi f) ->
  value Abs I rho (fp_lo (ch_fp (sd_holder s))) = value Abs I rho (pv_off f) + Z.of_nat lf ->
  member_leaf_ok M p lf (fun st => st = Initialized) /\
  exists v hc ht, holds_ptr M s v hc ht /\ forall x, read_stored M p lf x -> x = v.
Proof.
  intros iota rho M R F cs ts p f s lf So V Hf Hin Reg Gen Lf O1 O2.
  destruct (prov_of I iota rho M R _ p f V Hf) as [Ptr Bd].
  destruct (stored_ok_in iota rho M _ cs ts s So Hin) as (Hc & v & hc & ht & Ha & Hp & _).
  destruct V as [(C & _) _]. rewrite Forall_forall in C.
  assert (Hin' : In (ichunk I iota rho (sd_holder s))
                    (eff_chunks I iota rho M R ++ fr_chunks (sframe cs ts F))).
  { apply in_or_app. right. cbn [sframe fr_chunks]. apply in_or_app. left. exact Hc. }
  destruct (C _ Hin') as (a & Hb & L0 & L1 & L2 & Live & _ & Lv).
  destruct Ha as (W & St & Ne & a0 & Hb0 & Hv).
  rewrite Hb in Hb0. injection Hb0 as <-.
  unfold ichunk in Hb, L0, L1, L2, Live, Lv, St, Ne, Hv.
  cbn [cc_block cc_lo cc_hi cc_state] in Hb, L0, L1, L2, Live, Lv, St, Ne, Hv.
  rewrite Reg in Hb.
  destruct (Lv (value Abs I rho (pv_off f) + Z.of_nat lf) ltac:(lia)) as [Lg Ls].
  cbn [cc_gen cc_state] in Lg, Ls. rewrite Reg, Gen in Lg. rewrite St in Ls. cbn [at_least] in Ls.
  split.
  - exists (fst (iota (pv_region f))), (snd (iota (pv_region f)) + pv_gen f)%nat, (value Abs I rho (pv_off f)),
      (value Abs I rho (pv_lo f)), (value Abs I rho (pv_hi f)), (pv_stride f), a.
    split; [exact Ptr|]. split; [exact Hb|]. split; [apply Live; exact Ne|]. split; [lia|]. split; [lia|].
    split; [exact Lf|]. split; [lia|]. split; [lia|]. split; [exact Lg|exact Ls].
  - exists v, hc, ht. split; [exact Hp|]. intros x Hx.
    apply (Hx _ _ _ _ _ _ a v Ptr Hb). rewrite O2 in Hv. exact Hv.
Qed.

Lemma read_stored_pre : forall R t p lf r v f s iota rho M F cs ts,
  reads_leaf R p lf f s -> stored_ok iota rho M (rs_stored R) cs ts ->
  valid_in I iota rho M R (sframe cs ts F) -> owed_all I rho (read_owes f s lf) ->
  defined I call_defined rho M (OReadStored t p lf r v) /\
  exists x0 hc ht, holds_ptr M s x0 hc ht /\
    forall e rho' M', step I call_step rho M (OReadStored t p lf r v) e rho' M' ->
      e = ENormal /\ rho' = rho /\ M' = set_ptr M t x0.
Proof.
  intros R t p lf r v f s iota rho M F cs ts (Hf & Hin & Reg & Gen & Lf) So V OW.
  unfold read_owes in OW. destruct (owed_2 I rho _ _ OW) as [O1 O2].
  apply owe_at_most_value in O1. apply owe_equal_value in O2.
  unfold member_base in O2. rewrite value_plus', value_integer' in O1, O2.
  destruct (stored_view iota rho M R F cs ts p f s lf So V Hf Hin Reg Gen Lf O1 O2)
    as (Def & x0 & hc & ht & Hp & Rd).
  split; [exact Def|]. exists x0, hc, ht. split; [exact Hp|].
  intros e rho' M' S. apply step_read_stored_inv in S as (-> & -> & x & Hx & ->).
  rewrite (Rd x Hx). split; [reflexivity|split; reflexivity].
Qed.

Theorem read_same_sound : forall tbl G R t p lf r v f s,
  reads_leaf R p lf f s -> sd_opened s = Some t ->
  stored_sound tbl (fun _ => True) G R (OReadStored t p lf r v) (read_owes f s lf) [(ENormal, nstate G R)].
Proof.
  intros tbl G R t p lf r v f s Hr Eo iota rho M F Ok (cs & ts & So & V) Cn SG OW.
  destruct (read_stored_pre R t p lf r v f s iota rho M F cs ts Hr So V OW) as (Def & x0 & hc & ht & Hp & St).
  split; [exact Def|]. intros e rho' M' S. destruct (St e rho' M' S) as (-> & -> & ->).
  unfold holds_ptr in Hp. rewrite Eo in Hp. destruct Hp as (-> & _).
  assert (Hq : forall q, mc_ptr (set_ptr M t (mc_ptr M t)) q = mc_ptr M q).
  { intros q. destruct (Nat.eq_dec q t) as [->|E]; [apply set_ptr_same|apply set_ptr_other; exact E]. }
  split; [apply mem_keeps_refl|]. split; [apply frame_keeps_refl|].
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  exists iota. split; [intros ? ?; reflexivity|]. cbn [ns_resources nstate]. split.
  - exists cs, ts. split.
    + apply (stored_ok_keep iota rho M iota rho _ (rs_stored R) cs ts So).
      * intros; reflexivity.
      * intros s' q' _ _. apply Hq.
      * apply mem_keeps_refl.
      * intros c _ _ i _ a Ha. exists a. split; [exact Ha|reflexivity].
    + exact (valid_in_mem I iota rho M _ R _ Hq (mem_keeps_refl _) (proj1 V) V).
  - apply (contents_ptr I tbl iota rho M _ R R Cn); [reflexivity|reflexivity| |reflexivity].
    apply Forall_forall. intros g _. apply Hq.
Qed.

Theorem read_open_sound : forall tbl G R t p lf r v f s q,
  reads_leaf R p lf f s -> sd_opened s = Some q -> unguarded R t -> unopened R t ->
  stored_sound tbl (fun _ => True) G R (OReadStored t p lf r v) (read_owes f s lf)
    [(ENormal, nstate G (copied R t q))].
Proof.
  intros tbl G R t p lf r v f s q Hr Eo U Un iota rho M F Ok (cs & ts & So & V) Cn SG OW.
  destruct (read_stored_pre R t p lf r v f s iota rho M F cs ts Hr So V OW) as (Def & x0 & hc & ht & Hp & St).
  split; [exact Def|]. intros e rho' M' S. destruct (St e rho' M' S) as (-> & -> & ->).
  unfold holds_ptr in Hp. rewrite Eo in Hp. destruct Hp as (-> & _).
  split; [apply mem_keeps_refl|]. split; [apply frame_keeps_refl|].
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  exists iota. split; [intros ? ?; reflexivity|]. cbn [ns_resources nstate]. split.
  - exists cs, ts. split.
    + change (rs_stored (copied R t q)) with (rs_stored R).
      apply (stored_ok_keep iota rho M iota rho _ (rs_stored R) cs ts So).
      * intros; reflexivity.
      * intros s' q' Hs' Eq'. apply set_ptr_other. intros ->. exact (Un s' Hs' Eq').
      * apply mem_keeps_refl.
      * intros c _ _ i _ a Ha. exists a. split; [exact Ha|reflexivity].
    + exact (valid_in_copied iota rho M R _ t q U V).
  - apply (contents_ptr I tbl iota rho M _ R (copied R t q) Cn); [reflexivity|reflexivity| |reflexivity].
    apply Forall_forall. intros g Hg. apply set_ptr_other. exact (U g Hg).
Qed.

Theorem read_null_sound : forall tbl G R t p lf r v f s,
  reads_leaf R p lf f s -> sd_opened s = None -> sd_nullness s = SNull -> unguarded R t -> unopened R t ->
  stored_sound tbl (fun _ => True) G R (OReadStored t p lf r v) (read_owes f s lf)
    [(ENormal, nstate G (add_null (overwrite R t) t))].
Proof.
  intros tbl G R t p lf r v f s Hr Ec En U Un iota rho M F Ok (cs & ts & So & V) Cn SG OW.
  destruct (read_stored_pre R t p lf r v f s iota rho M F cs ts Hr So V OW) as (Def & x0 & hc & ht & Hp & St).
  split; [exact Def|]. intros e rho' M' S. destruct (St e rho' M' S) as (-> & -> & ->).
  unfold holds_ptr in Hp. rewrite Ec in Hp.
  destruct Hp as [(_ & -> & _)|(Nn & _)]; [|exfalso; exact (Nn En)].
  split; [apply mem_keeps_refl|]. split; [apply frame_keeps_refl|].
  eexists. split; [reflexivity|]. split; [exact SG|]. split; [exact (machine_ok_set_ptr M _ _ Ok)|].
  exists iota. split; [intros ? ?; reflexivity|]. cbn [ns_resources nstate]. split.
  - exists cs, ts. split.
    + change (rs_stored (add_null (overwrite R t) t)) with (rs_stored R).
      apply (stored_ok_keep iota rho M iota rho _ (rs_stored R) cs ts So).
      * intros; reflexivity.
      * intros s' q' Hs' Eq'. apply set_ptr_other. intros ->. exact (Un s' Hs' Eq').
      * apply mem_keeps_refl.
      * intros c _ _ i _ a Ha. exists a. split; [exact Ha|reflexivity].
    + apply valid_in_add_null; [exact (valid_in_overwrite I iota rho M R _ t PNull U V)|].
      unfold null_holds. apply set_ptr_same.
  - apply (contents_ptr I tbl iota rho M _ R (add_null (overwrite R t) t) Cn);
      [reflexivity|reflexivity| |reflexivity].
    apply Forall_forall. intros g Hg. apply set_ptr_other. exact (U g Hg).
Qed.

Theorem stored_rule_sound : forall tbl G R op ow outs, stored_rule tbl G R op ow outs ->
  stored_sound tbl (fun _ => True) G R op ow outs.
Proof.
  intros tbl G R op ow outs H.
  destruct H as [p lf src v k f c Hf Ht W St Nm Lf|t p lf r v f s Hr Eo|t p lf r v f s q Hr Eo Ne U Un
                |t p lf r v f s Hr Ec En U Un].
  - exact (store_sound tbl G R p lf src v k f c Hf Ht W St Lf).
  - exact (read_same_sound tbl G R t p lf r v f s Hr Eo).
  - exact (read_open_sound tbl G R t p lf r v f s q Hr Eo U Un).
  - exact (read_null_sound tbl G R t p lf r v f s Hr Ec En U Un).
Qed.

(* ------------------------------------------------------------------------ *)
(* The ghost steps (MEM-018, MEM-071).                                       *)

Theorem weaken_sound : forall R pre s post,
  rs_stored R = pre ++ s :: post ->
  forall iota rho M F, valid_s iota rho M R F -> owed_all I rho [] ->
    valid_s iota rho M (with_stored R (pre ++ weakened s :: post)) F.
Proof.
  intros R pre s post E iota rho M F (cs & ts & So & V) _.
  rewrite E in So.
  destruct (stored_ok_split iota rho M pre (s :: post) cs ts So) as (cs1 & ts1 & cs2 & ts2 & S1 & S2 & -> & ->).
  cbn [stored_ok] in S2. destruct S2 as (v & hc & ht & cs3 & ts3 & Ha & Hp & S3 & -> & ->).
  exists (cs1 ++ (ichunk I iota rho (sd_holder s) :: hc ++ cs3)), (ts1 ++ (ht ++ ts3)). split.
  - cbn [with_stored rs_stored].
    apply (stored_ok_app iota rho M pre (weakened s :: post) cs1 ts1 _ _ S1).
    cbn [stored_ok]. exists v, hc, ht, cs3, ts3.
    split; [exact Ha|]. split; [exact (holds_ptr_weaken M s v hc ht Hp)|]. split; [exact S3|].
    split; reflexivity.
  - apply (valid_in_fields iota rho M R (with_stored R (pre ++ weakened s :: post)) _
             eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    exact V.
Qed.

(* Permission conservation: the holder returns to the state exactly once. *)
Theorem unhold_sound : forall R pre s post,
  rs_stored R = pre ++ s :: post -> (sd_owns s = None \/ sd_nullness s = SNull) ->
  forall iota rho M F, valid_s iota rho M R F -> owed_all I rho [] ->
    valid_s iota rho M (with_chunks (with_stored R (pre ++ post)) (rs_chunks R ++ [sd_holder s])) F.
Proof.
  intros R pre s post E Al iota rho M F (cs & ts & So & V) _.
  rewrite E in So.
  destruct (stored_ok_split iota rho M pre (s :: post) cs ts So) as (cs1 & ts1 & cs2 & ts2 & S1 & S2 & -> & ->).
  cbn [stored_ok] in S2. destruct S2 as (v & hc & ht & cs3 & ts3 & Ha & Hp & S3 & -> & ->).
  assert (Hn : hc = [] /\ ht = []).
  { unfold holds_ptr in Hp. destruct (sd_opened s) as [q|].
    - exact (proj2 Hp).
    - destruct Hp as [(_ & _ & H)|(Nn & o & b & g & a & Ho & _)]; [exact H|].
      destruct Al as [A|A]; [rewrite A in Ho; discriminate Ho|exfalso; exact (Nn A)]. }
  destruct Hn as [-> ->].
  exists (cs1 ++ cs3), (ts1 ++ ts3). split.
  - cbn [with_chunks with_stored rs_stored]. exact (stored_ok_app iota rho M pre post cs1 ts1 cs3 ts3 S1 S3).
  - apply (valid_in_fields iota rho M (with_chunks R (rs_chunks R ++ [sd_holder s]))
             (with_chunks (with_stored R (pre ++ post)) (rs_chunks R ++ [sd_holder s])) _
             eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    apply valid_in_unhide.
    refine (valid_in_frame iota rho M R _ _ _ _ V).
    + cbn [sframe fr_chunks fr_tokens app]. rewrite <- !app_assoc. cbn [app].
      apply Permutation_sym. apply Permutation_middle.
    + cbn [sframe fr_chunks fr_tokens app]. apply Permutation_refl.
Qed.

(* Nullability: a leaf open with a pointer known null closes holding the
   null pointer, and owns nothing. *)
Theorem close_null_sound : forall R pre s post q o,
  rs_stored R = pre ++ s :: post -> sd_opened s = Some q -> In q (rs_null R) ->
  forall iota rho M F, valid_s iota rho M R F -> owed_all I rho [] ->
    valid_s iota rho M (with_stored R (pre ++ closed_leaf s SNull o :: post)) F.
Proof.
  intros R pre s post q o E Eo Hq iota rho M F (cs & ts & So & V) _.
  rewrite E in So.
  destruct (stored_ok_split iota rho M pre (s :: post) cs ts So) as (cs1 & ts1 & cs2 & ts2 & S1 & S2 & -> & ->).
  cbn [stored_ok] in S2. destruct S2 as (v & hc & ht & cs3 & ts3 & Ha & Hp & S3 & -> & ->).
  unfold holds_ptr in Hp. rewrite Eo in Hp. destruct Hp as (-> & -> & ->).
  pose proof V as [_ (_ & _ & FN & _)]. rewrite Forall_forall in FN. pose proof (FN q Hq) as Nq.
  unfold null_holds in Nq.
  exists (cs1 ++ (ichunk I iota rho (sd_holder s) :: [] ++ cs3)), (ts1 ++ ([] ++ ts3)). split.
  - cbn [with_stored rs_stored].
    apply (stored_ok_app iota rho M pre (closed_leaf s SNull o :: post) cs1 ts1 _ _ S1).
    cbn [stored_ok]. exists (mc_ptr M q), [], [], cs3, ts3.
    split; [exact Ha|]. split.
    + unfold holds_ptr. cbn [closed_leaf sd_opened sd_nullness]. left.
      split; [discriminate|]. split; [exact Nq|split; reflexivity].
    + split; [exact S3|split; reflexivity].
  - apply (valid_in_fields iota rho M R (with_stored R (pre ++ closed_leaf s SNull o :: post)) _
             eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    exact V.
Qed.

Theorem stored_ghost_sound : forall tbl R g ow R', stored_ghost_rule tbl R g ow R' ->
  forall iota rho M F, valid_s iota rho M R F -> owed_all I rho ow -> valid_s iota rho M R' F.
Proof.
  intros tbl R g ow R' H.
  destruct H as [pre s post o E Ho Nm|pre s post E Al Un|pre s post q o E Eo Wf U Hq].
  - exact (weaken_sound R pre s post E).
  - exact (unhold_sound R pre s post E Al).
  - exact (close_null_sound R pre s post q o E Eo Hq).
Qed.

(* MEM-062 across the stored leaves' ghost steps: the holder Unhold gives
   back is at a version no variable names. *)
Theorem stored_ghost_contents : forall tbl R g ow R', stored_ghost_rule tbl R g ow R' ->
  forall iota rho M, contents_ok I tbl iota rho M R -> contents_ok I tbl iota rho M R'.
Proof.
  intros tbl R g ow R' H iota rho M Cn.
  destruct H as [pre s post o E Ho Nm|pre s post E Al Un|pre s post q o E Eo Wf U Hq].
  - exact (contents_fields tbl iota rho M R (with_stored R (pre ++ weakened s :: post)) eq_refl eq_refl Cn).
  - intros ch c0 Hin Sc Nmd.
    change (In ch ((rs_chunks R ++ [sd_holder s]) ++ open_chunks M (rs_guarded R))) in Hin.
    apply in_app_or in Hin as [Hin|Hin].
    + apply in_app_or in Hin as [Hin|Hin].
      * apply (Cn ch c0); [apply in_or_app; left; exact Hin|exact Sc|exact Nmd].
      * destruct Hin as [<-|[]]. rewrite Un in Nmd. discriminate Nmd.
    + apply (Cn ch c0); [apply in_or_app; right; exact Hin|exact Sc|exact Nmd].
  - exact (contents_fields tbl iota rho M R (with_stored R (pre ++ closed_leaf s SNull o :: post))
             eq_refl eq_refl Cn).
Qed.

End Stored.
