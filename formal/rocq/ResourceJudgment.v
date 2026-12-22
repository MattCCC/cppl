(* The rule judgment  Gamma ; R |- op : { e -> (Gamma_e ; R_e) }  of the
   resource calculus, per operation, with the propositions each rule owes
   (docs/SPEC.md MEM-011 to MEM-020; resource/src/check_rules.cpp and
   check_steps.cpp), and what it means for a rule to be sound (MEM-016).

   Each rule is stated as the checker applies it. Where the checker picks one
   of several candidates (the first provenance of a pointer, the first
   authority of a region), the rule here takes any of them, so its soundness
   covers the checker's choice. Premises that only keep the derivation inside
   the function's scope, the contract's parameters or the version bookkeeping
   (versions carry no runtime meaning, see NOTES) are not needed for memory
   safety and are left out; a rule with fewer premises proven sound is the
   stronger statement. Begin and End require at least one leaf, the sound form
   of the rule (NOTES: RULE DEFECT).

   A logical side condition is a kernel proposition that the rule owes; its
   truth in the runtime state is a hypothesis of the rule's soundness, and the
   certificate discharges it from the context or by evidence. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename.

Open Scope Z_scope.

Definition nstate (G : list prop) (R : rstate) : node_state := {| ns_context := G; ns_resources := R |}.

Definition edge_kind_eqb (a b : edge_kind) : bool :=
  match a, b with
  | ENormal, ENormal | EExceptional, EExceptional | ETrue, ETrue | EFalse, EFalse
  | ENotNull, ENotNull | ENull, ENull => true
  | _, _ => false
  end.

Lemma edge_kind_eqb_eq : forall a b, edge_kind_eqb a b = true <-> a = b.
Proof. intros [] []; cbn; split; intros H; try reflexivity; discriminate. Qed.

(* The state a rule leaves on the first outcome of an edge's kind. *)
Fixpoint out_for (outs : list (edge_kind * node_state)) (e : edge_kind) : option node_state :=
  match outs with
  | [] => None
  | (k, s) :: rest => if edge_kind_eqb k e then Some s else out_for rest e
  end.

(* ------------------------------------------------------------------------ *)
(* State operations the rules perform.                                       *)

Definition with_chunks (R : rstate) (cs : list chunk) : rstate :=
  {| rs_chunks := cs; rs_releases := rs_releases R; rs_guarded := rs_guarded R;
     rs_provs := rs_provs R; rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := rs_stored R |}.

(* without_taken, then the replacement pushed. *)
Definition replace_taken (R : rstate) (k : nat) (c : chunk) : rstate :=
  with_chunks R (remove_at k (rs_chunks R) ++ [c]).

Definition add_prov (R : rstate) (f : provenance) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := rs_guarded R;
     rs_provs := rs_provs R ++ [f]; rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := rs_stored R |}.

Definition add_null (R : rstate) (p : pvar) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := rs_guarded R;
     rs_provs := rs_provs R; rs_extents := rs_extents R; rs_null := rs_null R ++ [p];
     rs_stored := rs_stored R |}.

(* The provenance fact of a pointer (designated). *)
Definition prov_for (R : rstate) (p : pvar) (f : provenance) : Prop := In f (rs_provs R) /\ pv_ptr f = p.

(* The chunk an access goes through: of the pointer's region, and of its
   generation where same_gen is set (through). *)
Definition through (R : rstate) (k : nat) (f : provenance) (same_gen : bool) (c : chunk) : Prop :=
  nth_error (rs_chunks R) k = Some c /\ fp_region (ch_fp c) = pv_region f /\
  (same_gen = true -> fp_gen (ch_fp c) = pv_gen f).

Definition span (f : provenance) (n : nat) : term := plus (pv_off f) (integer (Z.of_nat n)).

(* owe_access: the leaves inside the chunk and inside the array object. *)
Definition owe_access (c : chunk) (f : provenance) (n : nat) : list (option prop) :=
  [owe_at_most (fp_lo (ch_fp c)) (pv_off f); owe_at_most (span f n) (fp_hi (ch_fp c));
   owe_at_most (span f n) (pv_hi f)].

Definition restate (c : chunk) (st : ostate) (v : version) : chunk :=
  {| ch_fp := ch_fp c; ch_perm := whole; ch_state := st; ch_version := v |}.

Definition end_fp (fp : footprint) : footprint :=
  {| fp_region := fp_region fp; fp_gen := S (fp_gen fp); fp_lo := fp_lo fp; fp_hi := fp_hi fp |}.

Definition ended (c : chunk) (v : version) : chunk :=
  {| ch_fp := end_fp (ch_fp c); ch_perm := whole; ch_state := Absent; ch_version := v |}.

(* A write that covers the chunk exactly initializes all of it. *)
Definition exact (c : chunk) (f : provenance) (n : nat) : bool :=
  term_eqb (fp_lo (ch_fp c)) (pv_off f) && term_eqb (fp_hi (ch_fp c)) (span f n).

Definition written (c : chunk) (f : provenance) (n : nat) : ostate :=
  match ch_state c with
  | Initialized => Initialized
  | _ => if exact c f n then Initialized else Indeterminate
  end.

(* The provenance Begin and Launder give their result. *)
Definition begin_prov (res : pvar) (f : provenance) (c : chunk) (n s : nat) : provenance :=
  {| pv_ptr := res; pv_region := pv_region f; pv_gen := fp_gen (ch_fp c); pv_off := pv_off f;
     pv_lo := pv_off f; pv_hi := span f n; pv_stride := s |}.

Definition moved (f : provenance) (i : term) : term :=
  plus (pv_off f) (times i (integer (Z.of_nat (pv_stride f)))).

Definition offset_prov (res : pvar) (f : provenance) (i : term) : provenance :=
  {| pv_ptr := res; pv_region := pv_region f; pv_gen := pv_gen f; pv_off := moved f i;
     pv_lo := pv_lo f; pv_hi := pv_hi f; pv_stride := pv_stride f |}.

Definition member_base (f : provenance) (lofs : nat) : term := plus (pv_off f) (integer (Z.of_nat lofs)).

Definition member_prov (res : pvar) (f : provenance) (lofs n s : nat) : provenance :=
  {| pv_ptr := res; pv_region := pv_region f; pv_gen := pv_gen f; pv_off := member_base f lofs;
     pv_lo := member_base f lofs; pv_hi := plus (member_base f lofs) (integer (Z.of_nat n)); pv_stride := s |}.

Definition retarget (res : pvar) (f : provenance) : provenance :=
  {| pv_ptr := res; pv_region := pv_region f; pv_gen := pv_gen f; pv_off := pv_off f;
     pv_lo := pv_lo f; pv_hi := pv_hi f; pv_stride := pv_stride f |}.

(* Copy into another pointer: its facts erased, the source's copied. *)
Definition copied (R : rstate) (res src : pvar) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := rs_guarded R;
     rs_provs := rs_provs (overwrite R res) ++
                 map (retarget res) (filter (fun f => Nat.eqb (pv_ptr f) src) (rs_provs R));
     rs_extents := rs_extents R;
     rs_null := rs_null (overwrite R res) ++ (if existsb (Nat.eqb src) (rs_null R) then [res] else []);
     rs_stored := rs_stored R |}.

(* Release: the chunk and the authority consumed. *)
Definition released (R : rstate) (k j : nat) : rstate :=
  {| rs_chunks := remove_at k (rs_chunks R); rs_releases := remove_at j (rs_releases R);
     rs_guarded := rs_guarded R; rs_provs := rs_provs R; rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := rs_stored R |}.

(* Acquire: a fresh region of n leaves at generation 0, held whole and absent,
   with its authority, extent and the result's provenance; guarded by the
   result where the acquisition may return null. *)
Definition acq_prov (res : pvar) (r : region) (n : term) (s : nat) : provenance :=
  {| pv_ptr := res; pv_region := r; pv_gen := 0%nat; pv_off := integer 0; pv_lo := integer 0; pv_hi := n;
     pv_stride := s |}.

Definition acq_chunk (r : region) (n : term) : chunk :=
  {| ch_fp := {| fp_region := r; fp_gen := 0%nat; fp_lo := integer 0; fp_hi := n |};
     ch_perm := whole; ch_state := Absent; ch_version := 0%nat |}.

Definition acq_token (r : region) (f : rform) (d : string) : release :=
  {| rl_region := r; rl_form := f; rl_dealloc := d; rl_owned := false |}.

Definition acq_extent (r : region) (n : term) (st : storage) : extent :=
  {| ex_region := r; ex_leaves := n; ex_storage := st |}.

Definition acquired (R : rstate) (res : pvar) (r : region) (st : storage) (f : rform) (d : string)
    (n : term) (s : nat) (mn : bool) : rstate :=
  let R0 := overwrite R res in
  if mn then
    {| rs_chunks := rs_chunks R0; rs_releases := rs_releases R0;
       rs_guarded := rs_guarded R0 ++
         [{| gd_ptr := res; gd_prov := acq_prov res r n s; gd_chunks := [acq_chunk r n];
             gd_releases := [acq_token r f d]; gd_extents := [acq_extent r n st] |}];
       rs_provs := rs_provs R0; rs_extents := rs_extents R0; rs_null := rs_null R0;
       rs_stored := rs_stored R0 |}
  else
    {| rs_chunks := rs_chunks R0 ++ [acq_chunk r n]; rs_releases := rs_releases R0 ++ [acq_token r f d];
       rs_guarded := rs_guarded R0; rs_provs := rs_provs R0 ++ [acq_prov res r n s];
       rs_extents := rs_extents R0 ++ [acq_extent r n st]; rs_null := rs_null R0;
       rs_stored := rs_stored R0 |}.

(* TestNull: the guarded resources of p, opened where p is not null and
   dropped with a null fact where it is. *)
Definition of_ptr (p : pvar) (g : guarded) : bool := Nat.eqb (gd_ptr g) p.

Definition open_guarded (R : rstate) (p : pvar) : rstate :=
  let mine := filter (of_ptr p) (rs_guarded R) in
  {| rs_chunks := rs_chunks R ++ flat_map gd_chunks mine;
     rs_releases := rs_releases R ++ flat_map gd_releases mine;
     rs_guarded := filter (fun g => negb (of_ptr p g)) (rs_guarded R);
     rs_provs := rs_provs R ++ map gd_prov mine;
     rs_extents := rs_extents R ++ flat_map gd_extents mine;
     rs_null := rs_null R; rs_stored := rs_stored R |}.

Definition close_guarded (R : rstate) (p : pvar) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R;
     rs_guarded := filter (fun g => negb (of_ptr p g)) (rs_guarded R);
     rs_provs := rs_provs R; rs_extents := rs_extents R;
     rs_null := if existsb (Nat.eqb p) (rs_null R) then rs_null R else rs_null R ++ [p];
     rs_stored := rs_stored R |}.

(* ------------------------------------------------------------------------ *)
(* The contents of a version (MEM-062): what the rules check and derive of   *)
(* the function's table (check_contents.cpp, check_joins.cpp).               *)

(* The chunks a state holds, those of its guarded resources included
   (holds_version of check_state.cpp). *)
Definition held_chunks (R : rstate) : list chunk := rs_chunks R ++ flat_map gd_chunks (rs_guarded R).

(* A variable that names no version's contents (names_contents is false). *)
Definition unnamed (tbl : list (version * lvar)) (x : lvar) : Prop := forall w, contents_of tbl w <> Some x.

(* The equality a read of n leaves through a chunk at version v adds to the
   context (read_contents): the result is the variable naming v, where one
   leaf is read and the checker finds the two of one type (ot = Some T, T
   that type; ot = None where it does not). *)
Definition read_fact (tbl : list (version * lvar)) (ot : option ty) (t : lvar) (v : version) (n : nat) : list prop :=
  match contents_of tbl v with
  | Some x0 => match ot with Some T => if Nat.eqb n 1 then [PEq T (Var t) (Var x0)] else [] | None => [] end
  | None => []
  end.

(* What a write at a version a variable names owes besides its access: the
   chunk is exactly the leaves written. *)
Definition named_owes (tbl : list (version * lvar)) (v : version) (c : chunk) (f : provenance) (n : nat) :
    list (option prop) :=
  match contents_of tbl v with
  | Some _ => [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n)]
  | None => []
  end.

(* ------------------------------------------------------------------------ *)
(* The rules of the operations other than Call, Return and Unwind, which are *)
(* derived against summaries (ResourceCall.v), with the function's contents  *)
(* table tbl (MEM-062). With the empty table every contents premise holds    *)
(* and nothing is added: the rules of lane 5.                                *)

Inductive rule (tbl : list (version * lvar)) (G : list prop) (R : rstate) : operation -> list (option prop) ->
    list (edge_kind * node_state) -> Prop :=
| RAssign : forall t v s T,
    t <> s -> state_mentions R s = false -> context_mentions G s = false -> term_mentions s v = false ->
    unnamed tbl s -> (forall ch, In ch (held_chunks R) -> contents_of tbl (ch_version ch) <> Some t) ->
    rule tbl G R (OAssign t v s) []
      [(ENormal, nstate (rename_context [(t, s)] G ++ [PEq T (Var t) (rename_term [(t, s)] v)])
                        (rename_state [(t, s)] R))]
| RBranch : forall c,
    rule tbl G R (OBranch c) [] [(ETrue, nstate (G ++ [c]) R); (EFalse, nstate (G ++ [PImp c PFalse]) R)]
| RTestNull : forall p,
    rule tbl G R (OTestNull p) [] [(ENotNull, nstate G (open_guarded R p)); (ENull, nstate G (close_guarded R p))]
| RAcquire : forall res r st f d n s mn,
    region_free R r -> unguarded R res ->
    rule tbl G R (OAcquire res r st f d n s mn) [owe_at_most (integer 0) n]
      [(ENormal, nstate G (acquired R res r st f d n s mn)); (EExceptional, nstate G R)]
| RBegin : forall res p n s est v k f c,
    prov_for R p f -> through R k f false c -> (1 <= n)%nat ->
    ch_perm c = whole -> ch_state c = Absent -> unguarded R res ->
    (forall x0, est = Initialized -> contents_of tbl v = Some x0 -> n = 1%nat) ->
    rule tbl G R (OBegin res p n s est v)
      [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n)]
      [(ENormal, nstate G (add_prov (overwrite (replace_taken R k (restate c est v)) res)
                                    (begin_prov res f c n s)))]
| RRead : forall t sv p n v k f c ot,
    prov_for R p f -> through R k f true c -> (1 <= n)%nat -> ch_state c = Initialized ->
    t <> sv -> state_mentions R sv = false -> context_mentions G sv = false ->
    unnamed tbl t -> unnamed tbl sv ->
    rule tbl G R (ORead t sv p n v) (owe_access c f n)
      [(ENormal, nstate (rename_context [(t, sv)] G ++ read_fact tbl ot t (ch_version c) n)
                        (rename_state [(t, sv)] R))]
| RReadPointer : forall t p v k f c,
    prov_for R p f -> through R k f true c -> ch_state c = Initialized -> unguarded R t ->
    rule tbl G R (OReadPointer t p v) (owe_access c f 1) [(ENormal, nstate G (overwrite R t))]
| RWrite : forall p n v k f c,
    prov_for R p f -> through R k f true c -> (1 <= n)%nat -> ch_perm c = whole -> ch_state c <> Absent ->
    (forall x0, contents_of tbl v = Some x0 -> n = 1%nat) ->
    rule tbl G R (OWrite p n v) (owe_access c f n ++ named_owes tbl v c f n)
      [(ENormal, nstate G (replace_taken R k (restate c (written c f n) v)))]
| REnd : forall p n v k f c,
    prov_for R p f -> through R k f true c -> (1 <= n)%nat -> ch_perm c = whole -> ch_state c <> Absent ->
    rule tbl G R (OEnd p n v)
      [owe_equal (fp_lo (ch_fp c)) (pv_off f); owe_equal (fp_hi (ch_fp c)) (span f n);
       owe_at_most (span f n) (pv_hi f)]
      [(ENormal, nstate G (replace_taken R k (ended c v)))]
| RRelease : forall p fm d k j f c tk x,
    prov_for R p f -> through R k f false c -> ch_perm c = whole -> ch_state c = Absent ->
    nth_error (rs_releases R) j = Some tk -> rl_region tk = pv_region f -> rl_form tk = fm ->
    rl_dealloc tk = d -> fm <> Unspecified -> In x (rs_extents R) -> ex_region x = pv_region f ->
    rule tbl G R (ORelease p fm d)
      [owe_equal (pv_off f) (integer 0); owe_equal (fp_lo (ch_fp c)) (integer 0);
       owe_equal (fp_hi (ch_fp c)) (ex_leaves x)]
      [(ENormal, nstate G (released R k j))]
| RLaunder : forall res p n s k f c,
    prov_for R p f -> through R k f false c -> (1 <= n)%nat -> ch_state c <> Absent -> unguarded R res ->
    rule tbl G R (OLaunder res p n s)
      [owe_at_most (fp_lo (ch_fp c)) (pv_off f); owe_at_most (span f n) (fp_hi (ch_fp c))]
      [(ENormal, nstate G (add_prov (overwrite R res) (begin_prov res f c n s)))]
| ROffset : forall res p i k f c,
    prov_for R p f -> through R k f true c -> unguarded R res ->
    rule tbl G R (OOffset res p i)
      [owe_below (fp_lo (ch_fp c)) (fp_hi (ch_fp c)); owe_at_most (pv_lo f) (moved f i);
       owe_at_most (moved f i) (pv_hi f)]
      [(ENormal, nstate G (add_prov (overwrite R res) (offset_prov res f i)))]
| RMember : forall res p lofs n s k f c,
    prov_for R p f -> through R k f true c -> (lofs + n <= pv_stride f)%nat -> unguarded R res ->
    rule tbl G R (OMember res p lofs n s)
      [owe_below (fp_lo (ch_fp c)) (fp_hi (ch_fp c));
       owe_at_most (plus (pv_off f) (integer (Z.of_nat (pv_stride f)))) (pv_hi f)]
      [(ENormal, nstate G (add_prov (overwrite R res) (member_prov res f lofs n s)))]
| RCopySame : forall p, rule tbl G R (OCopy p p) [] [(ENormal, nstate G R)]
| RCopy : forall res src, res <> src -> unguarded R res ->
    rule tbl G R (OCopy res src) [] [(ENormal, nstate G (copied R res src))]
| RNull : forall res, unguarded R res ->
    rule tbl G R (ONull res) [] [(ENormal, nstate G (add_null (overwrite R res) res))]
| RAssume : forall granted boundary,
    (forall ch, In ch (held_chunks granted) -> contents_of tbl (ch_version ch) = None) ->
    rule tbl G R (OAssume granted boundary) [] [(ENormal, nstate G (rs_union R granted))]
| RTerminate : rule tbl G R OTerminate [] []
(* check_rules.cpp apply(Require): it owes its proposition, which joins the
   context; the resources are unchanged. *)
| RRequire : forall P, rule tbl G R (ORequire P) [Some P] [(ENormal, nstate (G ++ [P]) R)].

(* ------------------------------------------------------------------------ *)
(* Ghost steps (MEM-018) with what they owe.                                 *)

Definition with_perm (c : chunk) (p : frac) : chunk :=
  {| ch_fp := ch_fp c; ch_perm := p; ch_state := ch_state c; ch_version := ch_version c |}.

Definition with_state (c : chunk) (s : ostate) : chunk :=
  {| ch_fp := ch_fp c; ch_perm := ch_perm c; ch_state := s; ch_version := ch_version c |}.

Definition with_version (c : chunk) (v : version) : chunk :=
  {| ch_fp := ch_fp c; ch_perm := ch_perm c; ch_state := ch_state c; ch_version := v |}.

Definition with_bounds (c : chunk) (lo hi : term) (v : version) : chunk :=
  {| ch_fp := {| fp_region := fp_region (ch_fp c); fp_gen := fp_gen (ch_fp c); fp_lo := lo; fp_hi := hi |};
     ch_perm := ch_perm c; ch_state := ch_state c; ch_version := v |}.

(* erase_two: the later index first. *)
Definition erase_two {A : Type} (i j : nat) (xs : list A) : list A :=
  remove_at (Nat.min i j) (remove_at (Nat.max i j) xs).

Definition with_releases (R : rstate) (ts : list release) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := ts; rs_guarded := rs_guarded R;
     rs_provs := rs_provs R; rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := rs_stored R |}.

Definition with_guarded (R : rstate) (gs : list guarded) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := gs;
     rs_provs := rs_provs R; rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := rs_stored R |}.

(* What a revision to version v owes (check_steps.cpp apply(Revise),
   check_joins.cpp revised_contents): nothing where no variable names v; where
   one does, the chunk's own version is named and the two variables are equal. *)
Definition revise_ok (tbl : list (version * lvar)) (c : chunk) (v : version) (ow : list (option prop)) : Prop :=
  (contents_of tbl v = None /\ ow = []) \/
  exists xj xa T, contents_of tbl v = Some xj /\ contents_of tbl (ch_version c) = Some xa /\
    ow = [Some (PEq T (Var xj) (Var xa))].

Inductive ghost_rule (tbl : list (version * lvar)) (R : rstate) : ghost -> list (option prop) -> rstate -> Prop :=
| GRSplitRange : forall k m c,
    nth_error (rs_chunks R) k = Some c ->
    ghost_rule tbl R (GSplitRange k m) [owe_at_most (fp_lo (ch_fp c)) m; owe_at_most m (fp_hi (ch_fp c))]
      (with_chunks R (remove_at k (rs_chunks R) ++
                      [with_bounds c (fp_lo (ch_fp c)) m (ch_version c);
                       with_bounds c m (fp_hi (ch_fp c)) (ch_version c)]))
(* The joined chunk keeps the version the two share, or takes one no variable
   names (check_steps.cpp apply(JoinRange), join_version). *)
| GRJoinRange : forall i j v c1 c2 v',
    i <> j -> nth_error (rs_chunks R) i = Some c1 -> nth_error (rs_chunks R) j = Some c2 ->
    fp_region (ch_fp c1) = fp_region (ch_fp c2) -> fp_gen (ch_fp c1) = fp_gen (ch_fp c2) ->
    fp_hi (ch_fp c1) = fp_lo (ch_fp c2) -> ch_perm c1 = ch_perm c2 -> ch_state c1 = ch_state c2 ->
    contents_of tbl v' = None \/ (ch_version c1 = v' /\ ch_version c2 = v') ->
    ghost_rule tbl R (GJoinRange i j v) []
      (with_chunks R (erase_two i j (rs_chunks R) ++ [with_bounds c1 (fp_lo (ch_fp c1)) (fp_hi (ch_fp c2)) v']))
| GRSplitPerm : forall k c h,
    nth_error (rs_chunks R) k = Some c -> frac_half (ch_perm c) = Some h ->
    ghost_rule tbl R (GSplitPerm k) [] (with_chunks R (remove_at k (rs_chunks R) ++ [with_perm c h; with_perm c h]))
| GRJoinPerm : forall i j c1 c2 t,
    i <> j -> nth_error (rs_chunks R) i = Some c1 -> nth_error (rs_chunks R) j = Some c2 ->
    ch_fp c1 = ch_fp c2 -> ch_state c1 = ch_state c2 -> frac_sum (ch_perm c1) (ch_perm c2) = Some t ->
    ghost_rule tbl R (GJoinPerm i j) [] (with_chunks R (erase_two i j (rs_chunks R) ++ [with_perm c1 t]))
| GRForget : forall k c,
    nth_error (rs_chunks R) k = Some c -> ch_state c = Initialized ->
    ghost_rule tbl R (GForget k) [] (with_chunks R (remove_at k (rs_chunks R) ++ [with_state c Indeterminate]))
| GRDropChunk : forall k c,
    nth_error (rs_chunks R) k = Some c -> ghost_rule tbl R (GDropChunk k) [] (with_chunks R (remove_at k (rs_chunks R)))
| GRDropRelease : forall j t,
    nth_error (rs_releases R) j = Some t ->
    ghost_rule tbl R (GDropRelease j) [] (with_releases R (remove_at j (rs_releases R)))
| GRDropGuarded : forall j g,
    nth_error (rs_guarded R) j = Some g ->
    ghost_rule tbl R (GDropGuarded j) [] (with_guarded R (remove_at j (rs_guarded R)))
| GRRevise : forall k c v ow,
    nth_error (rs_chunks R) k = Some c -> revise_ok tbl c v ow ->
    ghost_rule tbl R (GRevise k v) ow (with_chunks R (remove_at k (rs_chunks R) ++ [with_version c v]))
(* An indeterminate chunk of no leaf holds no object to read and is as well
   initialized: it owes that its range is empty (check_steps.cpp
   apply(Forget); MEM-018, MEM-061). *)
| GRForgetEmpty : forall k c,
    nth_error (rs_chunks R) k = Some c -> ch_state c = Indeterminate ->
    ghost_rule tbl R (GForget k) [owe_at_most (fp_hi (ch_fp c)) (fp_lo (ch_fp c))]
      (with_chunks R (remove_at k (rs_chunks R) ++ [with_state c Initialized])).

(* A sequence of ghost steps, what they owe together. *)
Inductive ghost_rules (tbl : list (version * lvar)) : rstate -> list ghost -> list (option prop) -> rstate -> Prop :=
| GRNil : forall R, ghost_rules tbl R [] [] R
| GRCons : forall R s ss o os R1 R2,
    ghost_rule tbl R s o R1 -> ghost_rules tbl R1 ss os R2 -> ghost_rules tbl R (s :: ss) (o ++ os) R2.

(* ------------------------------------------------------------------------ *)
(* Soundness of a rule (MEM-016): from a runtime state where the state with  *)
(* the frame is valid, the context holds and what the rule owes holds, the  *)
(* operation is memory-defined, and every transition, by each edge kind,    *)
(* reaches a runtime state where the edge's outcome holds with the same      *)
(* frame.                                                                    *)

Section Sound.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Definition owed_all (rho : list (val Abs)) (ow : list (option prop)) : Prop := Forall (owed_holds Abs I rho) ow.

Definition rule_sound (G : list prop) (R : rstate) (op : operation) (ow : list (option prop))
    (outs : list (edge_kind * node_state)) : Prop :=
  forall iota rho M F,
    machine_ok M -> valid_in I iota rho M R F -> sat I rho G -> owed_all rho ow ->
    defined I call_defined rho M op /\
    forall e rho' M', step I call_step rho M op e rho' M' ->
      exists s, out_for outs e = Some s /\ sat I rho' (ns_context s) /\ machine_ok M' /\
        exists iota', valid_in I iota' rho' M' (ns_resources s) F.

(* The same, keeping the interpretation of the regions `keep` selects: what a
   checked function's exit needs of its contract's regions (ResourceProgram.v).
   rule_sound_in also states that every block keeps its size, storage and
   form, which a callee's summary promises (ResourceCall.meets). *)
Definition rule_sound_k (keep : region -> Prop) (G : list prop) (R : rstate) (op : operation)
    (ow : list (option prop)) (outs : list (edge_kind * node_state)) : Prop :=
  forall iota rho M F,
    machine_ok M -> valid_in I iota rho M R F -> sat I rho G -> owed_all rho ow ->
    defined I call_defined rho M op /\
    forall e rho' M', step I call_step rho M op e rho' M' ->
      exists s, out_for outs e = Some s /\ sat I rho' (ns_context s) /\ machine_ok M' /\
        exists iota', (forall r, keep r -> iota' r = iota r) /\ valid_in I iota' rho' M' (ns_resources s) F.

Definition rule_sound_in (keep : region -> Prop) (G : list prop) (R : rstate) (op : operation)
    (ow : list (option prop)) (outs : list (edge_kind * node_state)) : Prop :=
  forall iota rho M F,
    machine_ok M -> valid_in I iota rho M R F -> sat I rho G -> owed_all rho ow ->
    defined I call_defined rho M op /\
    forall e rho' M', step I call_step rho M op e rho' M' ->
      mem_keeps (mc_mem M) (mc_mem M') /\
      exists s, out_for outs e = Some s /\ sat I rho' (ns_context s) /\ machine_ok M' /\
        exists iota', (forall r, keep r -> iota' r = iota r) /\ valid_in I iota' rho' M' (ns_resources s) F.

(* The contents of a version (MEM-062): every initialized chunk at a named
   version, held or guarded and open, holds the variable's value at each leaf
   it covers. *)
Definition contents_ok (tbl : list (version * lvar)) (iota : rinterp) (rho : list (val Abs)) (M : machine)
    (R : rstate) : Prop :=
  forall ch c, In ch (rs_chunks R ++ open_chunks M (rs_guarded R)) -> ch_state ch = Initialized ->
    contents_of tbl (ch_version ch) = Some c ->
    forall i, value Abs I rho (fp_lo (ch_fp ch)) <= i < value Abs I rho (fp_hi (ch_fp ch)) ->
    exists a, mc_mem M (fst (iota (fp_region (ch_fp ch)))) = Some a /\
      VZ (lf_value (al_leaf a i)) = nth c rho dflt.

(* Soundness of a rule with the function's contents table tbl: from a valid
   state whose named contents hold, every transition whose named stores are
   the lowering's (stores_named) keeps every block's size, storage and form
   and the leaf values of the frame's initialized chunks, and reaches an
   outcome valid with the same frame whose named contents hold. *)
Definition rule_sound_c (tbl : list (version * lvar)) (keep : region -> Prop) (G : list prop) (R : rstate)
    (op : operation) (ow : list (option prop)) (outs : list (edge_kind * node_state)) : Prop :=
  forall iota rho M F,
    machine_ok M -> valid_in I iota rho M R F -> contents_ok tbl iota rho M R -> sat I rho G -> owed_all rho ow ->
    defined I call_defined rho M op /\
    forall e rho' M', step I call_step rho M op e rho' M' -> stores_named tbl rho M op M' ->
      mem_keeps (mc_mem M) (mc_mem M') /\ frame_keeps F (mc_mem M) (mc_mem M') /\
      exists s, out_for outs e = Some s /\ sat I rho' (ns_context s) /\ machine_ok M' /\
        exists iota', (forall r, keep r -> iota' r = iota r) /\ valid_in I iota' rho' M' (ns_resources s) F /\
          contents_ok tbl iota' rho' M' (ns_resources s).

Lemma rule_sound_c_mono : forall tbl (keep keep' : region -> Prop) G R op ow outs, (forall r, keep' r -> keep r) ->
  rule_sound_c tbl keep G R op ow outs -> rule_sound_c tbl keep' G R op ow outs.
Proof.
  intros tbl keep keep' G R op ow outs Sub H iota rho M F Ok V Cn SG OW. destruct (H iota rho M F Ok V Cn SG OW) as [D N].
  split; [exact D|]. intros e rho' M' St Sn. destruct (N e rho' M' St Sn) as (K & Fk & s & Hs & S1 & O1 & iota' & Kp & V1 & C1).
  split; [exact K|]. split; [exact Fk|]. exists s. split; [exact Hs|]. split; [exact S1|]. split; [exact O1|].
  exists iota'. split; [intros r Hr; exact (Kp r (Sub r Hr))|split; [exact V1|exact C1]].
Qed.

Lemma rule_sound_k_sound : forall keep G R op ow outs, rule_sound_k keep G R op ow outs -> rule_sound G R op ow outs.
Proof.
  intros keep G R op ow outs H iota rho M F Ok V SG OW. destruct (H iota rho M F Ok V SG OW) as [D N].
  split; [exact D|]. intros e rho' M' St. destruct (N e rho' M' St) as (s & Hs & S1 & O1 & iota' & _ & V1).
  exists s. split; [exact Hs|]. split; [exact S1|]. split; [exact O1|]. exists iota'. exact V1.
Qed.

Lemma rule_sound_in_sound : forall keep G R op ow outs, rule_sound_in keep G R op ow outs -> rule_sound G R op ow outs.
Proof.
  intros keep G R op ow outs H iota rho M F Ok V SG OW. destruct (H iota rho M F Ok V SG OW) as [D N].
  split; [exact D|]. intros e rho' M' St. destruct (N e rho' M' St) as (_ & s & Hs & S1 & O1 & iota' & _ & V1).
  exists s. split; [exact Hs|]. split; [exact S1|]. split; [exact O1|]. exists iota'. exact V1.
Qed.

Lemma rule_sound_in_mono : forall (keep keep' : region -> Prop) G R op ow outs, (forall r, keep' r -> keep r) ->
  rule_sound_in keep G R op ow outs -> rule_sound_in keep' G R op ow outs.
Proof.
  intros keep keep' G R op ow outs Sub H iota rho M F Ok V SG OW. destruct (H iota rho M F Ok V SG OW) as [D N].
  split; [exact D|]. intros e rho' M' St. destruct (N e rho' M' St) as (K & s & Hs & S1 & O1 & iota' & Kp & V1).
  split; [exact K|]. exists s. split; [exact Hs|]. split; [exact S1|]. split; [exact O1|].
  exists iota'. split; [intros r Hr; exact (Kp r (Sub r Hr))|exact V1].
Qed.

(* Every step but a call keeps each block's size, storage and form. *)
Definition is_call (op : operation) : Prop := match op with OCall _ _ _ _ _ _ => True | _ => False end.

Lemma step_keeps : forall rho M op e rho' M', machine_ok M -> ~ is_call op ->
  step I call_step rho M op e rho' M' -> mem_keeps (mc_mem M) (mc_mem M').
Proof.
  intros rho M op e rho' M' Ok Nc St. revert Ok Nc.
  destruct St; intros Ok Nc; cbn [is_call] in Nc;
    first [ exfalso; exact (Nc Logic.I)
          | unfold update_mem, write_leaves, end_leaves; cbn [mc_mem set_ptr with_mem];
            first [ apply mem_keeps_refl
                  | apply mem_keeps_fresh; apply Ok; lia
                  | apply mem_keeps_set_leaves; assumption
                  | apply mem_keeps_kill; assumption ] ].
Qed.

Lemma rule_sound_k_mono : forall (keep keep' : region -> Prop) G R op ow outs, (forall r, keep' r -> keep r) ->
  rule_sound_k keep G R op ow outs -> rule_sound_k keep' G R op ow outs.
Proof.
  intros keep keep' G R op ow outs Sub H iota rho M F Ok V SG OW. destruct (H iota rho M F Ok V SG OW) as [D N].
  split; [exact D|]. intros e rho' M' St. destruct (N e rho' M' St) as (s & Hs & S1 & O1 & iota' & Kp & V1).
  exists s. split; [exact Hs|]. split; [exact S1|]. split; [exact O1|].
  exists iota'. split; [intros r Hr; exact (Kp r (Sub r Hr))|exact V1].
Qed.

Lemma rule_sound_k_in : forall keep G R op ow outs, ~ is_call op ->
  rule_sound_k keep G R op ow outs -> rule_sound_in keep G R op ow outs.
Proof.
  intros keep G R op ow outs Nc H iota rho M F Ok V SG OW. destruct (H iota rho M F Ok V SG OW) as [D N].
  split; [exact D|]. intros e rho' M' St. split; [exact (step_keeps rho M op e rho' M' Ok Nc St)|].
  exact (N e rho' M' St).
Qed.

End Sound.
