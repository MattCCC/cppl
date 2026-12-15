(* Closed indirect-call lowering for the existing scalar machine. The selector
   is an ordinal in a finite, independently supplied target inventory, not a
   conversion of a C++ machine pointer to an integer. The frontend must prove
   that the actual function designator is represented by that ordinal. Null,
   unknown, out-of-range and ill-typed designators cannot select a target. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeStatementSimulation NativeCallMachine
  NativeArithmeticExecution NativeScalarCallExecution NativeScalarCallSafety.
Import ListNotations ArithmeticExecution CallMachineRefinement ScalarCallExecution.
Local Open Scope nat_scope.

Module IndirectCalls.
Record site := Site {
  site_owner : nat;
  site_pc : nat;
  selector : expression;
  targets : list nat
}.
Definition inventory := list site.
Definition at_site fid ip s := (site_owner s =? fid) && (site_pc s =? ip).
Definition matches (sites : inventory) fid ip := filter (at_site fid ip) sites.
(* None denotes ambiguous metadata, Some None denotes a direct instruction. *)
Definition lookup sites fid ip : option (option site) :=
  match matches sites fid ip with
  | [] => Some None | [s] => Some (Some s) | _ => None end.
Lemma at_site_exact : forall fid ip s,
  at_site fid ip s = true <-> site_owner s = fid /\ site_pc s = ip.
Proof. intros. unfold at_site. now rewrite andb_true_iff, !Nat.eqb_eq. Qed.
Lemma lookup_exact : forall sites fid ip s,
  lookup sites fid ip = Some (Some s) ->
  In s sites /\ site_owner s = fid /\ site_pc s = ip /\
  forall other, In other sites -> site_owner other = fid -> site_pc other = ip -> other = s.
Proof.
  intros sites fid ip s E. unfold lookup in E.
  destruct (matches sites fid ip) as [|a [|b rest]] eqn:M; try discriminate.
  inversion E; subst a. unfold matches in M.
  assert (H : In s (filter (at_site fid ip) sites)) by (rewrite M; simpl; auto).
  apply filter_In in H as [I A]. apply at_site_exact in A as [F P].
  repeat split; try assumption. intros other O F' P'.
  assert (J : In other (filter (at_site fid ip) sites)).
  { apply filter_In. split; [exact O|apply at_site_exact; auto]. }
  rewrite M in J. simpl in J. destruct J as [J|[]]. congruence.
Qed.
Lemma lookup_direct_exact : forall sites fid ip,
  lookup sites fid ip = Some None <->
  forall s, In s sites -> ~ (site_owner s = fid /\ site_pc s = ip).
Proof.
  intros sites fid ip. unfold lookup, matches.
  destruct (filter (at_site fid ip) sites) as [|a [|b rest]] eqn:M.
  - split; [|reflexivity]. intros _ s I A. apply at_site_exact in A.
    assert (J : In s (filter (at_site fid ip) sites)) by (apply filter_In; auto).
    rewrite M in J. contradiction.
  - split; [discriminate|]. intro H.
    assert (J : In a (filter (at_site fid ip) sites)) by (rewrite M; simpl; auto).
    apply filter_In in J as [I A]. apply at_site_exact in A. exfalso. exact (H a I A).
  - split; [discriminate|]. intro H.
    assert (J : In a (filter (at_site fid ip) sites)) by (rewrite M; simpl; auto).
    apply filter_In in J as [I A]. apply at_site_exact in A. exfalso. exact (H a I A).
Qed.
Fixpoint distinct_targets (xs : list nat) : bool :=
  match xs with [] => true | x::rest => negb (existsb (Nat.eqb x) rest) && distinct_targets rest end.
Lemma distinct_targets_exact : forall xs, distinct_targets xs = true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; intro E; [constructor|].
  cbn [distinct_targets] in E. apply andb_true_iff in E as [N T].
  apply negb_true_iff in N. constructor; [|now apply IH]. intro I.
  assert (B : existsb (Nat.eqb x) xs = true).
  { apply existsb_exists. exists x. split; [exact I|apply Nat.eqb_refl]. }
  congruence.
Qed.
Fixpoint types_equal (xs ys : list integer_type) : bool :=
  match xs,ys with [] , [] => true | x::xs,y::ys => same_type x y && types_equal xs ys | _,_ => false end.
Lemma types_equal_exact : forall xs ys, types_equal xs ys = true <-> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys]; cbn [types_equal];
    try (split; intro H; discriminate); [split; reflexivity|].
  rewrite andb_true_iff, same_type_exact, IH. split.
  - intros [-> ->]. reflexivity.
  - intro E. inversion E. auto.
Qed.
Definition compatible (base candidate : function_body) :=
  types_equal (parameter_types base) (parameter_types candidate) &&
  same_type (result_type base) (result_type candidate).
Lemma compatible_exact : forall base candidate,
  compatible base candidate = true <-> parameter_types base = parameter_types candidate /\
  result_type base = result_type candidate.
Proof. intros. unfold compatible. now rewrite andb_true_iff, types_equal_exact, same_type_exact. Qed.
Definition valid_target p base fid :=
  match nth_error p fid with Some candidate => compatible base candidate | None => false end.
Definition site_valid p s :=
  match nth_error p (site_owner s) with
  | Some f => match nth_error (code f) (site_pc s) with
      | Some (Invoke base args dst next handler) =>
          match nth_error p base with
          | Some g => expression_valid f (selector s) &&
              negb (Nat.eqb (length (targets s)) 0) && distinct_targets (targets s) &&
              forallb (valid_target p g) (targets s)
          | None => false end
      | _ => false end
  | None => false end.
Definition unique_site sites s := Nat.eqb (length (matches sites (site_owner s) (site_pc s))) 1.
Definition linked_valid p sites := program_valid p && forallb (fun s => site_valid p s && unique_site sites s) sites.
Theorem linked_program_valid : forall p sites, linked_valid p sites = true -> program_valid p = true.
Proof. intros p sites H. unfold linked_valid in H. now apply andb_true_iff in H as [H _]. Qed.
Theorem linked_site_valid : forall p sites s,
  linked_valid p sites = true -> In s sites -> site_valid p s = true /\ unique_site sites s = true.
Proof.
  intros p sites s E I. unfold linked_valid in E. apply andb_true_iff in E as [_ E].
  rewrite forallb_forall in E. specialize (E s I). now apply andb_true_iff in E.
Qed.
Theorem linked_site_lookup : forall p sites s,
  linked_valid p sites = true -> In s sites -> lookup sites (site_owner s) (site_pc s) = Some (Some s).
Proof.
  intros p sites s V I. destruct (linked_site_valid p sites s V I) as [_ U].
  unfold unique_site in U. apply Nat.eqb_eq in U.
  assert (J : In s (matches sites (site_owner s) (site_pc s))).
  { unfold matches. apply filter_In. split; [exact I|apply at_site_exact; auto]. }
  unfold lookup. destruct (matches sites (site_owner s) (site_pc s)) as [|a [|b rest]];
    simpl in U; try discriminate. simpl in J. destruct J as [->|[]]. reflexivity.
Qed.
Theorem linked_lookup_unambiguous : forall p sites fid ip,
  linked_valid p sites = true -> lookup sites fid ip <> None.
Proof.
  intros p sites fid ip V E. unfold lookup in E.
  destruct (matches sites fid ip) as [|a [|b rest]] eqn:M; try discriminate.
  assert (J : In a (matches sites fid ip)) by (rewrite M; simpl; auto).
  unfold matches in J. apply filter_In in J as [I A].
  apply at_site_exact in A as [F P].
  pose proof (linked_site_lookup p sites a V I) as L. rewrite F,P in L.
  unfold lookup in L. rewrite M in L. discriminate.
Qed.
Theorem site_valid_exact : forall p s,
  site_valid p s = true ->
  exists f base args dst next handler g,
    nth_error p (site_owner s) = Some f /\
    nth_error (code f) (site_pc s) = Some (Invoke base args dst next handler) /\
    nth_error p base = Some g /\ expression_valid f (selector s) = true /\
    targets s <> [] /\ NoDup (targets s) /\
    forall fid, In fid (targets s) -> exists candidate, nth_error p fid = Some candidate /\
      parameter_types candidate = parameter_types g /\ result_type candidate = result_type g.
Proof.
  intros p s V. unfold site_valid in V.
  destruct (nth_error p (site_owner s)) as [f|] eqn:F; [|discriminate].
  destruct (nth_error (code f) (site_pc s)) as [ins|] eqn:I; [|discriminate].
  destruct ins as [dst e next|e yes no|e next| |next|base args dst next handler|e|ex]; try discriminate.
  destruct (nth_error p base) as [g|] eqn:G; [|discriminate].
  repeat rewrite andb_true_iff in V. destruct V as [[[Expr Nonempty] Distinct] All].
  exists f,base,args,dst,next,handler,g. repeat split; try assumption.
  - intro E. rewrite E in Nonempty. discriminate.
  - now apply distinct_targets_exact.
  - intros fid J. rewrite forallb_forall in All. specialize (All fid J).
    unfold valid_target in All. destruct (nth_error p fid) as [candidate|] eqn:C; [|discriminate].
    apply compatible_exact in All as [P R]. exists candidate. auto.
Qed.
(* Evaluated selectors are checked before converting mathematical integers
   to natural indices. A negative value must not alias target zero. *)
Definition resolve s fr : option nat :=
  match evaluate (environment_of (locals fr)) (selector s) with
  | Some v => if (0 <=? integer v)%Z then nth_error (targets s) (Z.to_nat (integer v)) else None
  | None => None end.
Theorem resolve_exact : forall s fr fid,
  resolve s fr = Some fid -> exists v,
    evaluate (environment_of (locals fr)) (selector s) = Some v /\
    (0 <= integer v)%Z /\ nth_error (targets s) (Z.to_nat (integer v)) = Some fid /\ In fid (targets s).
Proof.
  intros s fr fid E. unfold resolve in E.
  destruct (evaluate (environment_of (locals fr)) (selector s)) as [v|] eqn:V; [|discriminate].
  destruct (0 <=? integer v)%Z eqn:N; [|discriminate]. apply Z.leb_le in N.
  exists v. repeat split; try assumption. eapply nth_error_In; eauto.
Qed.
Theorem resolve_negative_refused : forall s fr v,
  evaluate (environment_of (locals fr)) (selector s) = Some v -> (integer v < 0)%Z -> resolve s fr = None.
Proof.
  intros s fr v E N. unfold resolve. rewrite E.
  assert (B : (0 <=? integer v)%Z = false) by (apply Z.leb_gt; lia). now rewrite B.
Qed.
Theorem resolve_outside_refused : forall s fr v,
  evaluate (environment_of (locals fr)) (selector s) = Some v ->
  length (targets s) <= Z.to_nat (integer v) -> resolve s fr = None.
Proof.
  intros s fr v E B. unfold resolve. rewrite E. destruct (0 <=? integer v)%Z; [now apply nth_error_None|reflexivity].
Qed.
Theorem resolved_signature : forall p s fr fid,
  site_valid p s = true -> resolve s fr = Some fid ->
  exists f base args dst next handler g candidate,
    nth_error p (site_owner s) = Some f /\
    nth_error (code f) (site_pc s) = Some (Invoke base args dst next handler) /\
    nth_error p base = Some g /\ nth_error p fid = Some candidate /\
    parameter_types candidate = parameter_types g /\ result_type candidate = result_type g.
Proof.
  intros p s fr fid V R. apply resolve_exact in R as [v [_ [_ [_ J]]]].
  destruct (site_valid_exact p s V) as [f [base [args [dst [next [handler [g [F [I [G [_ [_ [_ All]]]]]]]]]]]]].
  destruct (All fid J) as [candidate [C [P T]]]. exists f,base,args,dst,next,handler,g,candidate.
  repeat split; assumption.
Qed.
(* Reuse the scalar machine's argument evaluation and continuation creation.
   Only the callee identity changes; it is selected before entering a frame. *)
Definition advance_indirect p sites fr u : call_signal :=
  match lookup sites (owner fr) (pc fr) with
  | Some None => ScalarCallExecution.advance p fr u
  | Some (Some s) =>
      if site_valid p s then
        match resolve s fr, ScalarCallExecution.advance p fr u with
        | Some fid, CallInvoke t _ args k => CallInvoke t fid args k
        | _, _ => CallDone Undefined end
      else CallDone Undefined
  | None => CallDone Undefined end.
Definition execute_step p sites := step (enter p) (advance_indirect p sites) (resume p) (unwind p).
Definition run p sites fid args o := linked_valid p sites = true /\
  reaches (execute_step p sites) (initial_frame p fid args) (Complete o).
Theorem direct_unchanged : forall p sites fr u,
  lookup sites (owner fr) (pc fr) = Some None -> advance_indirect p sites fr u = ScalarCallExecution.advance p fr u.
Proof. intros. unfold advance_indirect. now rewrite H. Qed.
Theorem annotated_never_local : forall p sites fr u t next s,
  lookup sites (owner fr) (pc fr) = Some (Some s) -> advance_indirect p sites fr u <> CallLocal t next.
Proof.
  intros p sites fr u t next s L. unfold advance_indirect. rewrite L.
  destruct (site_valid p s); [|discriminate]. destruct (resolve s fr); destruct (ScalarCallExecution.advance p fr u); discriminate.
Qed.
Theorem indirect_invocation_exact : forall p sites fr u t fid args k s,
  lookup sites (owner fr) (pc fr) = Some (Some s) ->
  advance_indirect p sites fr u = CallInvoke t fid args k ->
  site_valid p s = true /\ resolve s fr = Some fid /\
  exists base, ScalarCallExecution.advance p fr u = CallInvoke t base args k.
Proof.
  intros p sites fr u t fid args k s L E. unfold advance_indirect in E. rewrite L in E.
  destruct (site_valid p s) eqn:V; [|discriminate].
  destruct (resolve s fr) as [chosen|] eqn:R; [|discriminate].
  destruct (ScalarCallExecution.advance p fr u) as [v next|v base actual kont|o] eqn:A; try discriminate.
  inversion E; subst. split; [first [exact V|reflexivity]|]. split; [first [exact R|reflexivity]|]. exists base. first [exact A|reflexivity].
Qed.
Theorem local_step_wf : forall p sites fr u t next,
  linked_valid p sites = true -> ScalarCallSafety.frame_wf p fr ->
  advance_indirect p sites fr u = CallLocal t next -> ScalarCallSafety.frame_wf p next.
Proof.
  intros p sites fr u t next V W E.
  destruct (lookup sites (owner fr) (pc fr)) as [[s|]|] eqn:L.
  - exfalso. eapply annotated_never_local; eauto.
  - rewrite (direct_unchanged _ _ _ _ L) in E. eapply ScalarCallSafety.local_step_wf; eauto using linked_program_valid.
  - unfold advance_indirect in E. rewrite L in E. discriminate.
Qed.
Theorem invoke_step_closed : forall p sites fr u t fid args k,
  linked_valid p sites = true -> ScalarCallSafety.frame_wf p fr ->
  advance_indirect p sites fr u = CallInvoke t fid args k ->
  ScalarCallSafety.continuation_wf p k /\ exists candidate, nth_error p fid = Some candidate.
Proof.
  intros p sites fr u t fid args k V W E.
  pose proof (linked_program_valid p sites V) as P.
  destruct (lookup sites (owner fr) (pc fr)) as [[s|]|] eqn:L.
  - destruct (indirect_invocation_exact _ _ _ _ _ _ _ _ _ L E) as [SV [R [base A]]].
    destruct (ScalarCallSafety.invoke_step_wf _ _ _ _ _ _ _ P W A) as [K _]. split; [exact K|].
    destruct (resolved_signature _ _ _ _ SV R) as [f [b [es [dst [next [h [g [candidate [_ [_ [_ [C _]]]]]]]]]]]].
    exists candidate. exact C.
  - rewrite (direct_unchanged _ _ _ _ L) in E. eapply ScalarCallSafety.invoke_step_wf; eauto.
  - unfold advance_indirect in E. rewrite L in E. discriminate.
Qed.
Theorem run_unique : forall p sites fid args a b,
  run p sites fid args a -> run p sites fid args b -> a = b.
Proof.
  intros p sites fid args a b [_ A] [_ B]. unfold execute_step in *.
  eapply terminal_outcome_unique; eauto.
Qed.
(* Bind all sites and their exact ordered targets to an independently obtained
   inventory. This detects omitted and substituted annotations. Equality of
   these identities with actual Clang designators remains a separate proof. *)
Definition site_inventory := list ((nat * nat) * list nat)%type.
Definition inventory_of (sites : inventory) : site_inventory :=
  map (fun s => ((site_owner s, site_pc s), targets s)) sites.
Definition row_eq_dec : forall (a b : ((nat * nat) * list nat)%type), {a = b} + {a <> b}.
Proof.
  intros [[a b] ts] [[c d] us].
  destruct (Nat.eq_dec a c) as [->|N]; [|right; congruence].
  destruct (Nat.eq_dec b d) as [->|N]; [|right; congruence].
  destruct (list_eq_dec Nat.eq_dec ts us) as [->|N]; [left; reflexivity|right; congruence].
Defined.
Definition inventory_matches (expected : site_inventory) sites :=
  if list_eq_dec row_eq_dec expected (inventory_of sites) then true else false.
Lemma inventory_matches_exact : forall expected sites,
  inventory_matches expected sites = true <-> expected = inventory_of sites.
Proof.
  intros expected sites. unfold inventory_matches.
  destruct (list_eq_dec row_eq_dec expected (inventory_of sites));
    split; intros; try assumption; try reflexivity; try discriminate; contradiction.
Qed.
Definition bound_valid p expected sites := linked_valid p sites && inventory_matches expected sites.
Theorem bound_valid_exact : forall p expected sites,
  bound_valid p expected sites = true <-> linked_valid p sites = true /\ expected = inventory_of sites.
Proof. intros. unfold bound_valid. now rewrite andb_true_iff, inventory_matches_exact. Qed.
Theorem inventory_omission_refused : forall p expected sites fid ip ts,
  In ((fid,ip),ts) expected ->
  (forall s, In s sites -> site_owner s <> fid \/ site_pc s <> ip \/ targets s <> ts) ->
  bound_valid p expected sites = false.
Proof.
  intros p expected sites fid ip ts I Missing. destruct (bound_valid p expected sites) eqn:B; [|reflexivity].
  apply bound_valid_exact in B as [_ E]. rewrite E in I. unfold inventory_of in I.
  apply in_map_iff in I as [s [R J]]. inversion R; subst.
  destruct (Missing s J) as [N|[N|N]]; contradiction.
Qed.
Definition bound_run p expected sites fid args o := bound_valid p expected sites = true /\
  reaches (execute_step p sites) (initial_frame p fid args) (Complete o).
Theorem bound_run_refines : forall p expected sites fid args o,
  bound_run p expected sites fid args o -> run p sites fid args o /\ expected = inventory_of sites.
Proof.
  intros p expected sites fid args o [B R]. apply bound_valid_exact in B as [V I].
  split; [split; assumption|exact I].
Qed.
End IndirectCalls.
