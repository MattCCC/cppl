(* A call on a subobject in its own cell. A version guards entry.
   The kernel sees its private field by the source name at the same
   root and path. Only that field acquires a new name on growth. *)
From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeKernelProgram NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelProjectionApart NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine
  NativeUnrContexts NativeUnrContextPlace NativeUnrLocation.
From CppL Require NativeCxxFrames NativeCxxHeapLogic NativeKernelDefine
  NativeKernelDefinitionRefinement NativeUnrSpecialStores NativeUnrSpecialEffects.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition local_place p := Place (root p) None (path p).
Definition local_argument M p f arg :=
  match arg with
  | RLoc q => RLoc (carried M p f (local_place p) F_definitions q)
  | _ => arg
  end.

Definition in_cell x g f N :=
  Extension (host x) (host_low_byte_first x) (host_depth x) (State N (next (store_before x)))
    (context_cell x) (context_path x) (context_definitions x) (context_revision x)
    (given_id x) (given_name x) (given_parameters x) (given_result x) (given_body x)
    (local_argument (memory (store_before x)) (reached_by x g) f (definition_argument x)).

Definition stamp M a := option_map generation (lookup a M).

Lemma same_stamp : forall M N p w, assign false M p w = Some N ->
  forall a, stamp N a = stamp M a.
Proof.
  intros M N p w A a. unfold assign in A.
  destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c); [|discriminate].
  destruct (path_set _ _ _) as [v|]; [|discriminate]. injection A as <-.
  unfold stamp. rewrite (NativeCxxFrames.lookup_update _ _ _ _ _ L).
  destruct (Nat.eqb_spec a (root p)) as [->|]; [now rewrite L|reflexivity].
Qed.

Lemma checked : forall M p v, fetch M p = Some v ->
  fetch M (local_place p) = Some v /\
  forall w, assign false M p w = assign false M (local_place p) w.
Proof.
  intros M p v F. unfold fetch, assign in *. cbn [local_place current root version path].
  destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c) eqn:C in F; [|discriminate].
  rewrite C. exact (conj F (fun _ => eq_refl)).
Qed.

(* The argument can be a const reference into the vector itself. A
   Definition, including one with a gap, cannot contain the Context. *)
Lemma projected_read : forall M N p f v q w,
  fetch M p = Some v -> kept_under v = Some f ->
  assign false M p (under F_definitions v) = Some N ->
  fetch M q = Some w -> even false w = true ->
  fetch N (carried M p f (local_place p) F_definitions q) = Some w.
Proof.
  intros M N p f v q w F K A R Even.
  destruct (part_of_it p q) as [(r & E & P)|Out].
  - pose proof (path_read _ _ _ _ _ _ F R E P) as Read.
    destruct r as [|st r].
    + cbn [path_get] in Read. injection Read as <-.
      destruct (kept_shape _ _ K) as (_ & t & xs & s & ->). discriminate Even.
    + pose proof (proj1 (checked _ _ _ (written_place _ _ _ _ _ F (context_no_pair _ _ K) A))) as New.
      pose proof (same_stamp _ _ _ _ A (root p)) as S. unfold stamp in S.
      destruct (lookup (root p) M) as [c|] eqn:L; [|unfold fetch in F; rewrite L in F; discriminate].
      destruct (lookup (root p) N) as [d|] eqn:J; [|discriminate].
      injection S as G.
      rewrite (carried_inside M p f (local_place p) F_definitions q _ _ c R E P L), <- G,
        (fetch_extended N (local_place p) d _ _ J New).
      exact (renamed_reads _ _ _ _ _ _ K (kept_first _ _ K) Read).
  - rewrite (carried_apart _ _ _ _ _ _ Out), (apart_reads_as_before _ _ _ _ _ A); [exact R|].
    intros E. split; [exact (Out E)|]. intros rest P.
    pose proof (path_read _ _ _ _ _ _ R F (eq_sym E) P) as Read.
    pose proof (even_path _ _ _ _ Read Even) as No.
    destruct (kept_shape _ _ K) as (_ & t & xs & s & ->). discriminate No.
Qed.

Lemma projected_argument : forall s p v f N w r,
  fetch (memory s) p = Some v -> kept_under v = Some f ->
  assign false (memory s) p (under F_definitions v) = Some N ->
  argument_is s w r -> even false w = true -> (forall q, r = RMove q -> apart q p) ->
  argument_is (State N (next s)) w (local_argument (memory s) p f r).
Proof.
  intros s p v f N w [u|q|q] F K A Arg Even Outside.
  - specialize (Arg 0). cbn [argument_is read ret] in Arg. injection Arg as ->. intros d. reflexivity.
  - pose proof (argument_reads _ _ _ (or_introl Arg)) as R.
    refine (argument_loads s w q _ Arg (State N (next s)) _). rewrite R. exact (projected_read _ _ _ _ _ _ _ F K A R Even).
  - refine (argument_loads s w q _ Arg (State N (next s)) _). exact (apart_reads_as_before _ _ _ _ _ A (Outside q eq_refl)).
Qed.

Lemma in_cell_ready : forall x g f N, lendable x g f -> f <> F_revision ->
  assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N ->
  extendable (in_cell x g f N).
Proof.
  intros x g f N (B & F & Ad & Arg & Ap & H) Name A.
  split; [exact (NativeCxxHeapLogic.below_assign _ _ _ _ _ B A)|].
  split; [exact (proj1 (checked _ _ _ (written_place _ _ _ _ _ F (context_differs x f) A)))|].
  split; [exact Ad|]. split.
  - exact (projected_argument _ _ _ _ _ _ _ F (context_named _ _ Name) A Arg (given_even x) Ap).
  - split; [|exact H]. cbn [in_cell definition_argument local_argument].
    destruct (definition_argument x); try exact Ap; intros q E; discriminate.
Qed.

(* Commuting the private field name with a move preserves both
   writes even if the two places have the same root. *)
Lemma separate_move : forall M N T p q v w u,
  fetch M p = Some v -> fetch M q = Some w -> apart q p ->
  assign false M p u = Some N -> assign false N q VMoved = Some T ->
  exists L, assign false M q VMoved = Some L /\ assign false L p u = Some T.
Proof.
  intros M N T p q v w u F R Ap A Move.
  assert (B : NativeUnrSpecialStores.beside (local_place p) (local_place q)).
  { destruct (Nat.eq_dec (root q) (root p)) as [E|Ne]; [right|left; exact (not_eq_sym Ne)].
    cbn [local_place path]. destruct (divergent (path p) (path q)) eqn:D; [reflexivity|].
    destruct (Ap E) as [Out In]. destruct (one_within _ _ D) as [[r P]|[r P]];
      [exact (False_rect _ (Out r P))|exact (False_rect _ (In r P))]. }
  pose proof R as R'. rewrite <- (apart_reads_as_before _ _ _ _ _ A Ap) in R'.
  rewrite (proj2 (checked _ _ _ F)), NativeUnrSpecialStores.assign_rewritten in A.
  rewrite (proj2 (checked _ _ _ R')), NativeUnrSpecialStores.assign_rewritten in Move.
  destruct (NativeUnrSpecialStores.rewritten_swap 0 0 (local_place p) (local_place q) _ _ _ _ _ eq_refl eq_refl B A Move)
    as (L & First & Last).
  exists L. rewrite (proj2 (checked _ _ _ R)), NativeUnrSpecialStores.assign_rewritten. split; [exact First|].
  assert (Moved : assign false M q VMoved = Some L).
  { now rewrite (proj2 (checked _ _ _ R)), NativeUnrSpecialStores.assign_rewritten. }
  assert (Read : fetch L p = Some v).
  { rewrite (apart_reads_as_before _ _ _ _ _ Moved); [exact F|].
    intro E. destruct (Ap (eq_sym E)) as [X Y]. exact (conj Y X). }
  now rewrite (proj2 (checked _ _ _ Read)), NativeUnrSpecialStores.assign_rewritten.
Qed.

Lemma parameter : forall x g f N T, lendable x g f ->
  assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N ->
  handed_over (in_cell x g f N) T ->
  exists L, handed_over x L /\
    assign false L (reached_by x g) (context_before x) = Some T /\
    stamp (memory (store_before x)) (context_cell x) = stamp L (context_cell x).
Proof.
  intros x g f N T (_ & F & _ & Arg & Ap & _) A Pass.
  unfold handed_over in *. cbn [in_cell definition_argument local_argument store_before memory] in Pass.
  destruct (definition_argument x) as [w|q|q]; cbn [local_argument] in Pass.
  1,2: subst T; exists (memory (store_before x)); exact (conj eq_refl (conj A eq_refl)).
  destruct (separate_move _ _ _ _ _ _ _ _ F (argument_reads _ _ _ (or_intror Arg)) (Ap q eq_refl) A Pass)
    as (L & Move & SetAt).
  exists L. exact (conj Move (conj SetAt (eq_sym (same_stamp _ _ _ _ Move _)))).
Qed.

(* Use the entire resulting heap. Only the enclosing generation and
   the private name of the vector belong to the caller's view. *)
Definition write_field M p u N :=
  match stamp M (root p), lookup (root p) N with
  | Some j, Some c =>
      match path_set (path p) u (contents c) with
      | Some w => Some (update (root p) (Cell j w) N)
      | None => None
      end
  | _, _ => None
  end.

Definition expose_field M p h N :=
  match fetch N (local_place p) with
  | Some v => write_field M p (under h v) N
  | None => None
  end.

Lemma exposed : forall M L N p v,
  stamp M (root p) = stamp L (root p) -> assign false L p v = Some N ->
  forall u, write_field M p u N = assign false L p u.
Proof.
  intros M L N p v S A u. unfold write_field. rewrite S. unfold stamp, assign in *.
  destruct (lookup (root p) L) as [[j x]|] eqn:Read; [|discriminate].
  destruct (current p (Cell j x)); [|discriminate]. cbn [generation contents] in *.
  destruct (path_set _ _ _) as [y|] eqn:SetAt; [|discriminate]. injection A as <-.
  rewrite (NativeCxxFrames.update_same _ _ _ _ Read). cbn [option_map generation contents].
  rewrite (NativeUnrSpecialStores.path_set_again _ _ _ _ _ SetAt).
  destruct (path_set (path p) u x); [|reflexivity].
  now rewrite NativeCxxFrames.update_update.
Qed.

Lemma same_write : forall M p v, fetch M p = Some v -> assign false M p v = Some M.
Proof.
  intros M p v Read. unfold assign, fetch in *.
  destruct (lookup (root p) M) as [[j x]|] eqn:L; [|discriminate].
  destruct (current p (Cell j x)); [|discriminate].
  cbn [contents generation] in *. rewrite (NativeUnrSpecialEffects.path_set_same _ _ _ Read), (NativeCxxFrames.update_self _ _ _ L).
  reflexivity.
Qed.

Lemma after_growth : forall M N p j v k w t,
  lookup (root p) N = Some (Cell j v) -> path_set (path p) t v = Some w ->
  forall u, write_field M p u (update (root p) (Cell k w) N) = write_field M p u N.
Proof.
  intros M N p j v k w t L SetAt u. unfold write_field.
  rewrite (NativeCxxFrames.update_same _ _ _ _ L), L. cbn [contents].
  rewrite (NativeUnrSpecialStores.path_set_again _ _ _ _ _ SetAt).
  destruct (stamp M (root p)), (path_set (path p) u v); try reflexivity. now rewrite NativeCxxFrames.update_update.
Qed.

Definition finish_at M p h t (k : state -> outcome state rv) :=
  match expose_field M p h (memory t) with
  | Some N => k (State N (next t))
  | None => Undefined
  end.

Definition resume beyond M p f (o : outcome state rv) :=
  match o with
  | Returned t r =>
      let h := match r with RVal (VExp _ _ true _) => renewed beyond f | _ => f end in
      finish_at M p h t (fun s => Returned s r)
  | Raised t e => finish_at M p f t (fun s => Raised s e)
  | Undefined => Undefined
  | Terminated => Terminated
  end.

Definition define_at beyond (call : positive -> list rv -> exec rv) p arg : exec rv :=
  fun d s =>
    let M := memory s in
    match fetch M p with
    | Some v =>
      match kept_under v, assign false M p (under F_definitions v) with
      | Some f, Some N =>
        option_map (resume beyond M p f)
          (call define_point [RLoc (local_place p); local_argument M p f arg] d (State N (next s)))
      | _, _ => Some Undefined
      end
    | None => Some Undefined
    end.

Theorem expired_receiver : forall beyond call p arg d s,
  fetch (memory s) p = None -> define_at beyond call p arg d s = Some Undefined.
Proof. intros. unfold define_at. now rewrite H. Qed.

Definition run_at beyond x g :=
  define_at beyond (kernel (host x)) (reached_by x g) (definition_argument x)
    (host_depth x) (store_before x).

Lemma entered : forall beyond x g f, lendable x g f -> f <> F_revision ->
  exists N,
    assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N /\
    extendable (in_cell x g f N) /\
    run_at beyond x g = option_map (resume beyond (memory (store_before x)) (reached_by x g) f)
      (run_define (in_cell x g f N)).
Proof.
  intros beyond x g f H Name. pose proof (proj1 (proj2 H)) as F.
  destruct (NativeKernelDefine.assign_some false _ _ _ (context_before x) F (context_differs x f)) as [c A].
  eexists. split; [exact A|]. split; [exact (in_cell_ready _ _ _ _ H Name A)|].
  unfold run_at, define_at. rewrite F, (context_named _ _ Name).
  change (under F_definitions (under f (context_before x))) with (context_before x).
  now rewrite A.
Qed.

Lemma resume_refines : forall beyond x g f N o, lendable x g f ->
  assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N ->
  extends_well (in_cell x g f N) (Some o) ->
  extends_in_place beyond x g f
    (Some (resume beyond (memory (store_before x)) (reached_by x g) f o)).
Proof.
  intros beyond x g f N o H A Well. set (M := memory (store_before x)). set (p := reached_by x g).
  assert (Unchanged : forall T, handed_over (in_cell x g f N) T ->
    fetch T (context_place (in_cell x g f N)) = Some (context_before (in_cell x g f N)) ->
    exists L, handed_over x L /\ expose_field M p f T = Some L /\
      fetch L p = Some (under f (context_before x))).
  { intros T Pass Read. destruct (parameter _ _ _ _ _ H A Pass) as (L & Move & At & S).
    pose proof (proj1 (handed_memory _ _ _ _ H Move)) as F.
    exists L. split; [exact Move|]. split; [|exact F].
    change (fetch T (local_place p) = Some (context_before x)) in Read.
    unfold expose_field. rewrite Read, (exposed M L T p _ S At). exact (same_write _ _ _ F). }
  destruct o as [t r|t e| |]; try contradiction Well.
  - destruct Well as (Le & T & Pass & [(d & token & j & v & k & w & -> & D & Ok & Lk & Write & Mem & Read & Lo)
      |(e & -> & Mem & Read)]).
    + destruct (parameter _ _ _ _ _ H A Pass) as (L & Move & At & S).
      pose proof (proj1 (handed_memory _ _ _ _ H Move)) as F.
      set (new := enc_context (context_definitions x ++ [d]) (Some token)).
      set (extended := under (renewed beyond f) new).
      destruct (NativeKernelDefine.assign_some false L p _ extended F (context_differs x f)) as [c SetAt].
      assert (Expose : expose_field M p (renewed beyond f) (memory t) = Some (update (root p) c L)).
      { change (fetch (memory t) (local_place p) = Some new) in Read.
        unfold expose_field. rewrite Read, Mem.
        rewrite (after_growth M T p j v k w new Lk Write), (exposed M L T p _ S At). exact SetAt. }
      unfold resume, finish_at. cbn zeta. fold M p. rewrite Expose. split; [exact Le|].
      exists L. split; [exact Move|]. left. exists d, token. cbn zeta.
      split; [reflexivity|]. split; [exact D|]. split; [exact Ok|].
      split; [exact SetAt|]. exact (conj (written_place _ _ _ _ _ F (context_differs x f) SetAt) Lo).
    + subst T. destruct (Unchanged _ Pass Read) as (L & Move & Expose & F).
      unfold resume, finish_at. cbn zeta. fold M p. rewrite Expose. split; [exact Le|].
      exists L. split; [exact Move|]. right. exists e. exact (conj eq_refl (conj eq_refl F)).
  - destruct Well as (Sf & Fo & Le & Pass & Read).
    destruct (Unchanged _ Pass Read) as (L & Move & Expose & F).
    unfold resume, finish_at. cbn zeta. fold M p. rewrite Expose. exact (conj Sf (conj Fo (conj Le (conj Move F)))).
Qed.

Theorem define_refines : forall beyond x g f, lendable x g f -> f <> F_revision ->
  extends_in_place beyond x g f (run_at beyond x g).
Proof.
  intros beyond x g f H Name. destruct (entered beyond _ _ _ H Name) as (N & A & Ready & ->).
  pose proof (NativeKernelDefinitionRefinement.source_definition_refinement _ Ready) as W.
  destruct (run_define _) as [o|]; [exact (resume_refines _ _ _ _ _ _ H A W)|exact I].
Qed.

Theorem define_terminates : forall beyond x g f, lendable x g f -> f <> F_revision ->
  exists d, forall more, define_at beyond (kernel (host x)) (reached_by x g) (definition_argument x)
    (d + more) (store_before x) <> None.
Proof.
  intros beyond x g f H Name. destruct (entered beyond _ _ _ H Name) as (N & A & Ready & _).
  destruct (NativeKernelDefinitionRefinement.source_definition_terminates _ Ready) as [d Ends].
  exists d. intros more. unfold define_at. rewrite (proj1 (proj2 H)), (context_named _ _ Name).
  change (under F_definitions (under f (context_before x))) with (context_before x).
  rewrite A. destruct (kernel _ _ _ _ _) as [o|] eqn:Eval; [discriminate|exact (False_rect _ (Ends more Eval))].
Qed.

Corollary versioned_commit : forall x g f t, lendable x (Some g) f -> f <> F_revision ->
  run_at kernel_beyond x (Some g) =
    Some (Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit))) ->
  committed kernel_beyond x (Some g) f t.
Proof.
  intros x g f t H Name Run.
  pose proof (define_refines kernel_beyond _ _ _ H Name) as Post. rewrite Run in Post.
  apply (commit_in_place _ _ _ _ _ kernel_beyond_past H); [|exact Post].
  unfold is_loan, is_lent. rewrite (context_named _ _ Name). apply orb_true_r.
Qed.
