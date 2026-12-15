(* Final-overrider selection over the class/subobject-specific candidate set.
   The candidate inventory must be complete for the linked program, including
   the construction/destruction phase. No virtual call is resolved by name
   alone, by numeric address alone, or by an unchecked caller-provided winner. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeCallMachine NativeSubobjectAccess RefinementComputation.
Import ListNotations.
Local Open Scope nat_scope.

Module DispatchExecution.
Import CallMachineRefinement.
Record override_edge := OverrideEdge { overriding : nat; overridden : nat }.
Definition direct_override (edges : list override_edge) a b :=
  existsb (fun e => (overriding e =? a) && (overridden e =? b)) edges.
Inductive override_path (edges : list override_edge) : nat -> nat -> Prop :=
| Direct : forall e, In e edges -> override_path edges (overriding e) (overridden e)
| Through : forall a b c, override_path edges a b -> override_path edges b c -> override_path edges a c.
Lemma direct_override_sound : forall edges a b,
  direct_override edges a b = true -> override_path edges a b.
Proof.
  intros edges a b E. unfold direct_override in E.
  apply existsb_exists in E as [e [I M]]. apply andb_true_iff in M as [A B].
  apply Nat.eqb_eq in A,B. subst a b. now apply Direct.
Qed.
Fixpoint reaches_override (fuel : nat) (edges : list override_edge) a b : bool :=
  match fuel with
  | O => false
  | S k => direct_override edges a b ||
      existsb (fun e => (overriding e =? a) && reaches_override k edges (overridden e) b) edges
  end.
Theorem reaches_override_sound : forall fuel edges a b,
  reaches_override fuel edges a b = true -> override_path edges a b.
Proof.
  induction fuel as [|k IH]; intros edges a b E; [discriminate|].
  cbn [reaches_override] in E. apply orb_true_iff in E as [D|R].
  - now apply direct_override_sound.
  - apply existsb_exists in R as [e [I E]]. apply andb_true_iff in E as [A B].
    apply Nat.eqb_eq in A. subst a. eapply Through; [now apply Direct|eapply IH; exact B].
Qed.
Definition overrides edges := reaches_override (length edges) edges.
Definition acyclic (edges : list override_edge) :=
  forallb (fun e => negb (overrides edges (overridden e) (overriding e)) &&
                    negb (Nat.eqb (overriding e) (overridden e))) edges.
(* A candidate is a specific overriding declaration together with its actual
   receiver subobject and executable definition. Repeated declaration IDs
   are refused; repeated base subobjects have distinct identities upstream. *)
Record method_candidate := Candidate {
  declaration : nat;
  implementation : nat;
  receiver_subobject : nat;
  receiver_type : nat;
  receiver_offset : nat
}.
Fixpoint unique_declarations (cs : list method_candidate) :=
  match cs with
  | [] => true
  | c::rest => negb (existsb (fun d => declaration c =? declaration d) rest) && unique_declarations rest
  end.
Definition dominates edges c d :=
  (declaration c =? declaration d) || overrides edges (declaration c) (declaration d).
Definition winner edges candidates c := forallb (dominates edges c) candidates.
Definition select_overrider edges candidates : option method_candidate :=
  if acyclic edges && unique_declarations candidates then
    match filter (winner edges candidates) candidates with [c] => Some c | _ => None end
  else None.
Theorem selected_candidate : forall edges candidates c,
  select_overrider edges candidates = Some c -> In c candidates /\
  acyclic edges = true /\ unique_declarations candidates = true /\
  forall d, In d candidates -> declaration c = declaration d \/
                              override_path edges (declaration c) (declaration d).
Proof.
  intros edges candidates c E. unfold select_overrider in E.
  destruct (acyclic edges && unique_declarations candidates) eqn:V; [|discriminate].
  apply andb_true_iff in V as [A U].
  destruct (filter (winner edges candidates) candidates) as [|x [|y ys]] eqn:F; try discriminate.
  inversion E; subst x. assert (I : In c (filter (winner edges candidates) candidates)) by (rewrite F; simpl; auto).
  apply filter_In in I as [I W]. unfold winner in W. rewrite forallb_forall in W.
  repeat split; try assumption. intros d D. specialize (W d D). unfold dominates in W.
  apply orb_true_iff in W as [Eq|O].
  - left. now apply Nat.eqb_eq.
  - right. unfold overrides in O. eapply reaches_override_sound; exact O.
Qed.
Theorem selected_unique_winner : forall edges candidates c d,
  select_overrider edges candidates = Some c -> In d candidates -> winner edges candidates d = true -> d = c.
Proof.
  intros edges candidates c d E I W. unfold select_overrider in E.
  destruct (acyclic edges && unique_declarations candidates); [|discriminate].
  destruct (filter (winner edges candidates) candidates) as [|x [|y ys]] eqn:F; try discriminate.
  inversion E; subst x. assert (J : In d (filter (winner edges candidates) candidates)).
  { apply filter_In; auto. } rewrite F in J. simpl in J. destruct J as [J|[]]. congruence.
Qed.
Theorem no_candidates_refused : forall edges, select_overrider edges [] = None.
Proof. intros. unfold select_overrider. destruct (acyclic edges && unique_declarations []); reflexivity. Qed.
Theorem multiple_winners_refused : forall edges candidates c d,
  In c candidates -> In d candidates -> c <> d -> winner edges candidates c = true -> winner edges candidates d = true ->
  select_overrider edges candidates = None.
Proof.
  intros edges candidates c d C D N W V. destruct (select_overrider edges candidates) as [x|] eqn:E; [|reflexivity].
  exfalso. apply N. pose proof (selected_unique_winner _ _ _ _ E C W).
  pose proof (selected_unique_winner _ _ _ _ E D V). congruence.
Qed.

Inductive lifetime_phase := FullyConstructed | Constructing (active_class : nat) | Destroying (active_class : nat).
Definition phase_eq_dec : forall a b : lifetime_phase, {a=b}+{a<>b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Record dispatch_key := Key {
  dynamic_type : nat;
  static_subobject : nat;
  virtual_method : nat;
  phase : lifetime_phase
}.
Definition key_eq_dec : forall a b : dispatch_key, {a=b}+{a<>b}.
Proof. decide equality; try apply Nat.eq_dec; apply phase_eq_dec. Defined.
Record dispatch_row := Row { key : dispatch_key; candidates : list method_candidate }.
Definition row_matches k r := if key_eq_dec k (key r) then true else false.
Definition select_row (rows : list dispatch_row) k :=
  match filter (row_matches k) rows with [r] => Some r | _ => None end.
Lemma row_exact : forall rows k r,
  select_row rows k = Some r -> In r rows /\ key r = k.
Proof.
  intros rows k r E. unfold select_row in E.
  destruct (filter (row_matches k) rows) as [|x [|y ys]] eqn:F; try discriminate.
  inversion E; subst x. assert (I : In r (filter (row_matches k) rows)) by (rewrite F; simpl; auto).
  apply filter_In in I as [I M]. unfold row_matches in M. destruct (key_eq_dec k (key r)); [auto|discriminate].
Qed.
Definition resolve edges rows k :=
  match select_row rows k with Some r => select_overrider edges (candidates r) | None => None end.
Definition coverage edges rows (expected : list dispatch_key) :=
  (if list_eq_dec key_eq_dec (map key rows) expected then true else false) &&
  forallb (fun k => match resolve edges rows k with Some _ => true | None => false end) expected.
Theorem coverage_complete : forall edges rows expected k,
  coverage edges rows expected = true -> In k expected -> exists c, resolve edges rows k = Some c.
Proof.
  intros edges rows expected k E I. unfold coverage in E. apply andb_true_iff in E as [_ V].
  rewrite forallb_forall in V. specialize (V k I). destruct (resolve edges rows k) eqn:R; [eauto|discriminate].
Qed.
Theorem coverage_inventory_exact : forall edges rows expected,
  coverage edges rows expected = true -> map key rows = expected.
Proof.
  intros edges rows expected E. unfold coverage in E. apply andb_true_iff in E as [K _].
  destruct (list_eq_dec key_eq_dec (map key rows) expected); [assumption|discriminate].
Qed.
Theorem resolve_exact : forall edges rows k c,
  resolve edges rows k = Some c -> exists r, In r rows /\ key r = k /\ In c (candidates r) /\
    forall d, In d (candidates r) -> declaration c = declaration d \/
                      override_path edges (declaration c) (declaration d).
Proof.
  intros edges rows k c E. unfold resolve in E. destruct (select_row rows k) as [r|] eqn:R; [|discriminate].
  apply row_exact in R as [I K]. apply selected_candidate in E as [C [_ [_ W]]]. exists r. auto.
Qed.

(* The runtime receiver must carry the allocation identity as well as the
   static base identity. Numeric addresses may be reused after destruction;
   provenance tokens in the existing heap are never interchangeable. *)
Record receiver := Receiver { token : nat; base_identity : nat; base_offset : nat; base_type : nat }.
Definition adjusted_receiver (r : receiver) (c : method_candidate) :=
  Receiver (token r) (receiver_subobject c) (receiver_offset c) (receiver_type c).
Definition receiver_in_bounds (l : object_layout) (r : receiver) := base_offset r <? object_bytes l.
Definition prepare {A} (edges : list override_edge) (rows : list dispatch_row)
    (receiver_inventory : nat -> receiver -> bool) (current_phase : nat -> lifetime_phase)
    (method : nat) (r : receiver) (s : laid_memory A) : option (method_candidate * receiver) :=
  match laid_layout s (token r), cells (laid_heap s) (token r) with
  | Some l, Some _ =>
    if object_initialized l && receiver_in_bounds l r && receiver_inventory (object_type l) r then
      match resolve edges rows (Key (object_type l) (base_identity r) method (current_phase (token r))) with
      | Some c => let adjusted := adjusted_receiver r c in
          if receiver_in_bounds l adjusted && receiver_inventory (object_type l) adjusted
          then Some (c, adjusted) else None
      | None => None end else None
  | _, _ => None end.
Theorem prepare_exact : forall A edges rows inventory current_phase method r (s : laid_memory A) c adjusted,
  prepare edges rows inventory current_phase method r s = Some (c, adjusted) ->
  exists l x, laid_layout s (token r) = Some l /\ cells (laid_heap s) (token r) = Some x /\
    inventory (object_type l) r = true /\ inventory (object_type l) adjusted = true /\
    resolve edges rows (Key (object_type l) (base_identity r) method (current_phase (token r))) = Some c /\
    adjusted = adjusted_receiver r c /\ token adjusted = token r.
Proof.
  intros A edges rows inventory current_phase method r s c adjusted E. unfold prepare in E.
  destruct (laid_layout s (token r)) as [l|] eqn:L; [|discriminate].
  destruct (cells (laid_heap s) (token r)) as [x|] eqn:X; [|discriminate].
  destruct (object_initialized l && receiver_in_bounds l r && inventory (object_type l) r) eqn:B; [|discriminate].
  destruct (resolve edges rows (Key (object_type l) (base_identity r) method (current_phase (token r)))) as [d|] eqn:R; [|discriminate].
  destruct (receiver_in_bounds l (adjusted_receiver r d) && inventory (object_type l) (adjusted_receiver r d)) eqn:G; [|discriminate].
  apply andb_true_iff in B as [_ I]. apply andb_true_iff in G as [_ J].
  inversion E; subst c adjusted. exists l,x. repeat split; assumption || reflexivity.
Qed.
Theorem dead_receiver_refused : forall A edges rows inventory current_phase method r (s : laid_memory A) slot,
  owns (laid_heap s) slot (token r) ->
  prepare edges rows inventory current_phase method r (laid_drop s slot) = None.
Proof.
  intros. unfold prepare, laid_drop. cbn [laid_layout]. unfold owns in H. rewrite H, update_same. reflexivity.
Qed.
(* Connect to the existing call machine. Argument binding, execution and
   unwinding remain the responsibility of that machine's enter/advance
   operations. An unresolved call is never translated into an arbitrary ID. *)
Definition invoke {A Arg Frame K Result} edges rows inventory current_phase method r
    (arguments : receiver -> Arg) (s : laid_memory A) (k : K) :
    signal nat Arg Frame K (laid_memory A) Result :=
  match prepare edges rows inventory current_phase method r s with
  | Some (c, adjusted) => CallInvoke s (implementation c) (arguments adjusted) k
  | None => CallDone Undefined end.
Theorem invoke_resolves : forall A Arg Frame K Result edges rows inventory current_phase method r
    (arguments : receiver -> Arg) (s : laid_memory A) (k : K) f arg,
  @invoke A Arg Frame K Result edges rows inventory current_phase method r arguments s k = CallInvoke s f arg k ->
  exists c adjusted, prepare edges rows inventory current_phase method r s = Some (c,adjusted) /\
    f = implementation c /\ arg = arguments adjusted.
Proof.
  intros. unfold invoke in H. destruct (prepare edges rows inventory current_phase method r s) as [[c a]|] eqn:E; [|discriminate].
  inversion H; subst. exists c,a. auto.
Qed.
End DispatchExecution.
