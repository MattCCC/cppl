(* The caller on either side of an arbitrary M7 host. The state and
   arguments delivered by the machine are exactly the ones at the inner
   entry. Both paths out execute restoration and retire the automatic
   object before the caller resumes. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxOperands
  NativeCxxRepresentation NativeKernelArgumentOwners NativeKernelRepresentation NativeKernelProgram
  NativeKernelEncoding KernelEntry NativeObligations NativeSourceOctets
  NativeKernelLent NativeKernelLentPlaces NativeKernelLentCalls NativeKernelLentDefine NativeKernelLentCheck
  NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrHost NativeUnrClosed NativeUnrAdequacy NativeUnrLent
  NativeUnrLentMachine NativeUnrContextPlace.
From CppL Require NativeCxxFrames.
Import ListNotations.
Local Open Scope nat_scope.

Section Boundary.
Variable beyond : sym.
Variable s : state.
Variable p : place.
Variable f : sym.
Variable v : value.
Let a := next s.
Let back := restore beyond p f v (at_cell a).
Definition stack K := Destructor (back (fun _ => Cleaned)) :: Automatic a :: K.
Definition finish k r := Leave (back (fun g => Remember (fun M =>
  Leave (k (through (carried M (at_cell a) F_definitions p g) r))))).

Definition resume_at E enter open o out :=
  forall k K, match o, out with
  | Returned t r, Returned u w => comes E enter open
      (Running (finish k r) (stack K) t) (Running (k w) K u)
  | Raised t e, Raised u x => comes E enter open
      (Unwound e (stack K) t) (Unwound x K u)
  | _, _ => False
  end.

Lemma settle_runs : forall E enter open d o out,
  settled beyond s p f v d (Some o) = Some out ->
  (match o, out with Returned _ _, Returned _ _ | Raised _ _, Raised _ _ => True | _, _ => False end) ->
  resume_at E enter open o out.
Proof.
  intros E enter open d [t r|t e| |] out Done Good k K; try (destruct out; contradiction Good).
  all: unfold settled, chain in Done; fold a in Done;
    pose proof (NativeUnrLentMachine.restored E enter open d beyond p f v (at_cell a) t) as Step;
    destruct (gives_back beyond p f v (at_cell a) d t) as [(u & g & Eval)|Eval];
    rewrite Eval in Done, Step; cbn [ended raise] in Done;
    try solve [injection Done as <-; contradiction Good];
    destruct (release a u) as [z|] eqn:End; injection Done as <-; try contradiction Good.
  - eapply comes_step; [intros pick; reflexivity|].
    eapply comes_trans; [exact (Step (fun name => Remember (fun M =>
      Leave (k (through (carried M (at_cell a) F_definitions p name) r)))) _)|].
    eapply comes_step; [intros pick; reflexivity|].
    eapply comes_one. intros pick. cbn [step perform]. rewrite End. reflexivity.
  - eapply comes_step; [intros pick; reflexivity|].
    eapply comes_trans; [exact (Step (fun _ => Cleaned) _)|].
    eapply comes_step; [intros pick; reflexivity|].
    eapply comes_one. intros pick. cbn [step unwind]. rewrite End. reflexivity.
Qed.
End Boundary.

Lemma delivered : forall beyond x g f, lendable x g f -> is_loan x g f ->
  let p := reached_by x g in let s := store_before x in let v := under f (context_before x) in
  let i := Define (loan x g f) in
  forall enter open k K, comes (host x) enter open
    (Running (at_caller beyond define_point [RLoc p; definition_argument x] k) K s)
    (Running (Invoke (symbol i) (arguments i) (finish beyond s p f v k))
      (stack beyond s p f v K) (store_at i)).
Proof.
  intros beyond x g f (B & F & _ & Arg & _) L p s v i enter open k K.
  assert (Loans : loans (memory s) [RLoc p; definition_argument x] = [(p,v)]).
  { change (let rest := loans (memory s) [definition_argument x] in
      match fetch (memory s) p with
      | Some u => if is_lent p u && negb (existsb (fun l => place_same p (fst l)) rest)
          then (p,u) :: rest else rest
      | None => rest end = [(p,v)]).
    unfold is_loan in L. fold p s v in F, L, Arg.
    rewrite (none_lent _ _ _ [] Arg eq_refl), F, L. reflexivity. }
  eapply comes_step.
  - intros pick. cbn [step perform at_caller Remember]. rewrite Loans. reflexivity.
  - cbn [lending_all]. unfold lending.
    pose proof (context_named x f (lent_named _ _ _ L)) as Name. fold v in Name. rewrite Name.
    eapply comes_step; [intros pick; reflexivity|]. eapply comes_step; [intros pick; reflexivity|].
    eapply comes_one. intros pick.
    pose proof (proj1 (loan_itself _ _ f _ B F)) as Eq.
    unfold for_loan in Eq. fold p s v in Eq. cbn [step perform Remember lending_all map].
    change (born (under F_definitions v) s) with (with_loan s v).
    rewrite Eq. reflexivity.
Qed.

Definition caller_boundary H st beyond x g f :=
  let p := reached_by x g in let s := store_before x in let v := under f (context_before x) in
  let i := Define (loan x g f) in
  (forall enter open k K, comes (host x) enter open
    (Running (at_caller beyond define_point [RLoc p; definition_argument x] k) K s)
    (Running (Invoke (symbol i) (arguments i) (finish beyond s p f v k)) (stack beyond s p f v K) (store_at i))) /\
  completes H i st /\
  forall es u o, NativeUnrTarget.path H st es u -> observe_exit H u = Some o ->
    exists out, (forall enter open, resume_at beyond s p f v (host x) enter open o out) /\
      extends_in_place beyond x g f (Some out) /\
      (forall t, out = Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)) ->
        committed beyond x g f t) /\
      match out with Raised _ e => caused (host x) es e | _ => True end.

Theorem host_boundary : forall H, universal_native_refinement H ->
  forall st beyond x g f, past_names kernel_names beyond -> lendable x g f -> is_loan x g f ->
  start H source_octets define_point st -> observe_arguments H st = Some (Define (loan x g f)) ->
  caller_boundary H st beyond x g f.
Proof.
  intros H Ref st beyond x g f Past Ready Loan Start Args.
  destruct (proj2 (Ref _ (or_intror eq_refl)) _ Start) as (i & Read & _ & _ & Done).
  rewrite Args in Read. injection Read as <-.
  split; [exact (delivered _ _ _ _ Ready Loan)|]. split; [exact Done|].
  intros es u o Path Exit. destruct (proj2 Done _ _ Path) as [_ Post]. rewrite Exit in Post.
  destruct Post as [_ [Cause Well]].
  destruct (return_to_place beyond _ _ _ o Ready Well) as (out & Settled & Same & End).
  exists out. split.
  - intros enter open. eapply settle_runs; [exact Settled|]. destruct o, out; try contradiction; exact I.
  - split; [exact End|]. split.
    + intros t ->. exact (commit_in_place _ _ _ _ _ Past Ready Loan End).
    + destruct o, out; try contradiction; try exact I. now subst.
Qed.

Theorem source_boundary : forall x g f owners,
  lendable x g f -> is_loan x g f ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  of_the_context x (definition_argument x) \/ exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  had (context_before x) -> forall sigma,
  let st := before_call (Define (loan x g f)) sigma in
  start source_host source_octets define_point st /\ caller_boundary source_host st kernel_beyond x g f.
Proof.
  intros x g f owners Ready Loan N A H sigma st.
  pose proof (loan_begins x g f owners Ready Loan N A H sigma) as Start.
  split; [exact Start|]. exact (host_boundary source_host (proj1 kernel_refined) st kernel_beyond
    x g f kernel_beyond_past Ready Loan Start eq_refl).
Qed.

(* Why a direct structural store in the original machine cannot
   implement the versioned call. Even successful growth invalidates
   the receiver of the very next write. *)
Theorem raw_growth_ends_receiver : forall E enter open M p g f w N,
  version p = Some g -> assign true M (member p f) w = Some N ->
  fetch N p = None /\
  forall token n k K, leads E enter open
    (fun es => es = [ChangeCell true (member p f) w; Fault Access])
    (Running (Write true (member p f) w
      (Write false (member p F_revision) (VShared (Some token)) k)) K (State M n))
    (Stopped Undefined).
Proof.
  intros E enter open M [a gen q] g f w N V SetAt. cbn [version] in V. subst gen.
  pose proof SetAt as First.
  unfold assign in SetAt. cbn [member root] in SetAt.
  destruct (lookup a M) as [[j obj]|] eqn:CellAt; [|discriminate].
  cbn [current member generation version contents NativeCxxValue.path] in SetAt.
  destruct (Nat.eqb_spec g j) as [->|Ne]; [|discriminate].
  destruct (path_set _ _ _) as [new|] eqn:WriteAt; [|discriminate].
  injection SetAt as <-.
  pose proof (NativeCxxFrames.update_same _ (Cell (S j) new) _ _ CellAt) as After.
  assert (Expired : Nat.eqb j (S j) = false) by (apply Nat.eqb_neq; lia).
  split.
  - unfold fetch. cbn [root]. rewrite After. cbn [current version generation]. now rewrite Expired.
  - intros token n k K. eapply leads_next.
    + intros pick. cbn [step perform memory]. rewrite First. reflexivity.
    + eapply leads_one; [|reflexivity]. intros pick. cbn [step perform memory]. unfold assign.
      cbn [member root]. rewrite After. cbn [current member version generation]. now rewrite Expired.
Qed.
