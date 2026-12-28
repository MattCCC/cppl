(* The existing linear translation invariant determines the contents of
   both ordered tables. Recover the division count from their real rows
   and the variable vector, including after a nonempty prefix. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableStored NativeUnrTableMachine NativeUnrTableTree
  NativeUnrTableLogic NativeUnrTableAgreement NativeUnrTableSites NativeUnrTablePickedHost
  NativeUnrTableProjection NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments
  NativeUnrTableDepth NativeUnrTableRegistrationFlow NativeUnrTableRegistrationPhysical
  NativeUnrTableRegistrationNext NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathRepeat NativeUnrTablePathBorrow NativeUnrTablePathCoverage.
From CppL Require Linear Syntax NativeCxxLogic NativeKernelLinear NativeKernelTrees
  NativeKernelLinearValues NativeKernelLinearValueModel NativeKernelLinearSystemMain
  NativeUnrBufferEndpoint NativeUnrBufferHost.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

Lemma accounted_rows : forall St vt t v d,
  accounted St -> rows vt = map var_row v -> var_table v St ->
  rows t = map division_row d -> division_table d St -> covered vt t.
Proof.
  intros * [_ Names] Vars [_ V] Divs [_ D] row Member.
  rewrite Divs in Member. apply in_map_iff in Member as ([[w s] u] & <- & Seen).
  destruct (Names w s u (proj1 (D _ _ _) Seen)) as [Empty|(x & y & ix & -> & Found)];
    [discriminate|].
  apply (proj2 (V _ _ _ _)) in Found.
  unfold division_names_for. rewrite Vars. apply in_map_iff.
  exists (enc_typed w s (Syntax.Prim Syntax.OQuot w s [x;y])).
  split; [reflexivity|]. apply in_map_iff.
  exists (var_row (w,s,Syntax.Prim Syntax.OQuot w s [x;y],ix)).
  split; [reflexivity|now apply in_map].
Qed.

Theorem builder_accounts : forall M a ds L G budget St vt t,
  NativeKernelLinear.builder_at M a ds L G budget St -> accounted St ->
  fetch M (vars a) = Some (map_value T_variables (rows vt)) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows t)) ->
  lookup_keys vt /\ covered vt t /\ registered a t M 0.
Proof.
  intros * Builder Good Vars Divs.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & v & x & d & r & Look & (_ & V & _ & D & _ & _ & Fit & _) & _).
  assert (Names : rows vt = map var_row v).
  { unfold fetch in Vars. change (root (vars a)) with a in Vars. rewrite Look in Vars.
    change (Some (map_value T_variables (map var_row v)) =
            Some (map_value T_variables (rows vt))) in Vars.
    injection Vars as Eq. exact (eq_sym Eq). }
  assert (Known : rows t = map division_row d).
  { pose proof (map_fetch _ _ _ _ _
      (divisions_map _ _ _ _ _ _ _ _ _ _ _ _ _ 0 Look)) as Old.
    cbn [memory] in Old. rewrite Divs in Old. now injection Old. }
  split.
  { exists (map key_of v). split; [rewrite Names; apply NativeKernelLinearValues.var_rows_keys|].
    exact (NativeKernelLinearValues.var_keys_fit _ _ _ _ Fit). }
  pose proof (accounted_rows _ _ _ _ _ Good Names V Known D) as All.
  split; [exact All|].
  destruct (builder_variables _ _ _ _ _ _ _ _ Builder Vars)
    as (xs & keys & fields & _ & Sys & _ & _ & _ & Count & Bound).
  destruct (matching_names _ _ All) as (names & Listed & Size).
  pose proof (division_capacity _ _ _ _ _ _ _ _ _ Builder Divs Listed) as Capacity.
  exists xs. split; [eapply NativeCxxLogic.fetch_member; [exact Sys|reflexivity]|].
  split; [lia|]. change (Z.of_nat (List.length xs) <= 2 ^ 63 - 1)%Z. lia.
Qed.

(* Physical headers suffice at an arbitrary completed Builder state.
   Neither a caller-supplied generation nor a guessed list of keys is
   needed to open the two sites. *)
Theorem active_tables : forall i origin plan history sigma own h cmd K M n
    a D m slot gen vt cq gq t A B method j ds L G budget St,
  let start := (sigma,Running cmd K (State M n)) in
  through_call i origin (table_reply i plan) history start ->
  client_at i (at_host i sigma own h cmd K) start ->
  NativeKernelLinear.builder_at M a ds L G budget St -> accounted St ->
  variable_link a M D m slot gen vt ->
  table_in (memory B) cq gq t -> NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows t)) ->
  lookup_keys vt /\ covered vt t /\
  exists dt g, carrying i origin plan history sigma own h cmd K M n
    a 0 D m slot gen vt cq gq t dt g A B method j.
Proof.
  intros * Run At Builder Good Variables Table Low Read.
  destruct (builder_accounts _ _ _ _ _ _ _ _ _ Builder Good (proj2 (proj2 Variables)) Read)
    as (Keys & Cover & Count).
  split; [exact Keys|]. split; [exact Cover|].
  destruct (builder_divisions _ _ _ _ _ _ _ n Builder) as (g & dt & _ & Fit & Map).
  pose proof (map_fetch _ _ _ _ _ Map) as Divs. cbn [memory] in Divs.
  rewrite Read in Divs. injection Divs as Rows.
  exists dt,g. split; [exact Run|]. split; [exact At|]. split; [|exact (conj Count Variables)].
  split; [exact Table|]. split; [exact Low|]. split; [exact Rows|]. split; [exact Fit|].
  split; [|apply divisions_owner]. rewrite <- Rows in Map.
  pose proof (projected_view i sigma (fun _ => cmd) K own h M n (Normal (RVal VUnit)) At) as View.
  destruct At as (_ & (_ & _ & _ & Tags) & _).
  exact (projected_map _ _ _ _ _ _ _ Map View
    (separate_map _ _ _ _ _ _ _ Tags Map (divisions_owner a))).
Qed.

(* At this point the actual locals parameter is a span. The public
   contracts before parameter initialization also permit a vector. *)
Theorem builder_ready : forall i sigma own h k ret K M c pc pl ps goal facts kind current
    q first count ds L G,
  let run := declaring_builder pc pl ps goal facts kind current k ret in
  let start := (sigma,Running run K (State M c)) in
  let initial := at_host i sigma own h run K in
  client_at i initial start ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelInterface.limits_at M (RLoc pl) L -> NativeKernelInterface.locals_at M (RLoc ps) G ->
  fetch M ps = Some (VSpan q first count) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S c))) in
  let after := memory (born v (State M a)) in
  let call := builder_live pc pl ps goal facts k ret (at_cell a) in
  let frames := Automatic a :: K in
  let area := first_site a in
  let nodes := blocks (placed (table_object Leaf)
    (placed (table_object Leaf) (header_storage (S a)))) in
  NativeKernelLinear.builder_at after a ds L G fuel_bound Linear.empty /\
  exists es entry, host_walk initial es (at_host i sigma own entry call frames) /\
    forall plan, carrying i start plan es sigma own entry call frames after (S a)
      a 0 (memory nodes) (next nodes) 1 0 Leaf
      (slot area) 0 Leaf [] 0 (local_store area) (node_store area) (call_number area) (claim_number area).
Proof.
  intros * Client [Ctx [rev Context]] [Lim Limits] (Size & Types & Shown) Span
    v a after call frames area nodes.
  cbn [NativeCxxLogic.gives] in Context, Limits.
  destruct Shown as [[t Vec]|(p & offset & ty & before & tail & Reading & Len & Back)].
  { cbn [NativeCxxLogic.gives] in Vec. rewrite Span in Vec. discriminate. }
  cbn [NativeCxxLogic.gives] in Reading. rewrite Span, length_map, length_rev in Reading.
  injection Reading as <- <- Count.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  assert (Pc : root pc < a) by
    (pose proof (NativeCxxLogic.fetch_root _ _ _ _ Context Low); unfold a; lia).
  assert (Pl : root pl < a) by
    (pose proof (NativeCxxLogic.fetch_root _ _ _ _ Limits Low); unfold a; lia).
  assert (Pq : root q < a) by
    (pose proof (NativeCxxLogic.fetch_root _ _ _ _ Back Low); unfold a; lia).
  split.
  { unfold after, v, empty_builder. cbn [born memory next]. rewrite Count.
    eapply (NativeKernelLinearSystemMain.builder_at_new _ _ 0 pc pl q first ty before tail ds L G rev);
      [cbn [lookup]; rewrite Nat.eqb_refl; reflexivity|exact Pc| |exact Ctx|exact Pl| |exact Lim|
       exact Pq|exact Len| |exact Size|exact Types].
    all: rewrite NativeCxxLogic.fetch_there by lia; assumption. }
  destruct (counted_birth i sigma own h k ret K M c pc pl ps goal facts kind current q first count
    _ _ Client Context Span Limits) as (es & entry & Walk & Through & At & Link & Credit).
  exists es,entry. split; [exact Walk|]. intros plan.
  split; [exact (Through _)|]. split; [exact At|]. split; [exact Link|]. split; [exact Credit|].
  destruct (divisions_header (header_storage (S a)) (NativeCxxLogic.below_nil 0)) as [_ Bound].
  destruct (divisions_header _ Bound) as [Table Below].
  split; [exact Table|]. split; [exact Below|].
  unfold after,fetch. change (root (vars a)) with a.
  cbn [born memory next lookup]. now rewrite Nat.eqb_refl.
Qed.

Definition factor_slot p := NativeCxxValue.member p NativeKernelLinear.F_factors.

(* Both the single fast path (at zero) and the monomial loop supply
   this element projection. It is an interior borrow even at index zero. *)
Lemma projected_factors : forall M p w s poly index op x y coefficient,
  let u := Syntax.Prim op w s [x;y] in
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some ([u],coefficient) ->
  fetch M p = Some (NativeKernelLinear.enc_monomial ([u],coefficient)) ->
  NativeKernelTrees.term_fits x /\ NativeKernelTrees.term_fits y /\
  fetch M (factor_slot p) = Some (single_factor u) /\ NativeCxxValue.path (factor_slot p) <> [].
Proof.
  intros * (_ & _ & Fits & _) At Read.
  destruct (every_nth _ _ _ _ _ Fits At) as (_ & Terms & _).
  cbn [fst every NativeKernelTrees.term_fits] in Terms.
  destruct Terms as ((_ & _ & X & Y & _) & _).
  split; [exact X|]. split; [exact Y|]. split.
  - eapply NativeCxxLogic.fetch_member; [exact Read|reflexivity].
  - unfold factor_slot, NativeCxxValue.member. cbn [NativeCxxValue.path].
    destruct (NativeCxxValue.path p); discriminate.
Qed.

(* Consume the invariant of Builder::value at the actual monomial.
   A call from the first monomial uses gathered_none. Any completed
   prefix supplied by the loop gives the same result. *)
Theorem monomial_registration : forall i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t A B method j ty p w s op x y ds L G budget St poly index coefficient
    prior ts terms,
  let u := Syntax.Prim op w s [x;y] in
  let cmd := borrow_call a ty (factor_slot p) k in
  let start := (sigma,Running cmd K (State M n)) in
  owed i -> through_call i origin (table_reply i plan) history start ->
  client_at i (at_host i sigma own h cmd K) start ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  accounted prior ->
  NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s (fst poly) index St ts terms ->
  variable_link a M D m slot gen vt ->
  table_in (memory B) cq gq t -> NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows t)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some ([u],coefficient) ->
  fetch M p = Some (NativeKernelLinear.enc_monomial ([u],coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  (exists dt g, carrying i origin plan history sigma own h cmd K M n
    a 0 D m slot gen vt cq gq t dt g A B method j) /\
  follows i origin a m slot gen vt cq gq t /\
  borrowed_progress i origin a D m slot gen vt cq gq t w s u.
Proof.
  intros * Ow Run At Builder Before ((l & Steps) & _) Vars Table Low Read Ty Away
    Fit Position Mono Far OK Ops.
  pose proof (accounted_each _ _ _ _ l w s _ _ _ _ (Steps l (le_n l)) Before) as After.
  destruct (active_tables i origin plan history sigma own h cmd K M n
    a D m slot gen vt cq gq t A B method j ds L G budget St
    Run At Builder After Vars Table Low Read) as (_ & Names & dt & g & Current).
  destruct (projected_factors _ _ _ _ _ _ _ _ _ _ Fit Position Mono) as (X & Y & Input & Path).
  split; [now exists dt,g|].
  exact (borrowed_registration i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty (factor_slot p) w s op x y ds L G budget St
    Ow Names Current Builder Ty Away Input Far Path OK X Y Ops).
Qed.
