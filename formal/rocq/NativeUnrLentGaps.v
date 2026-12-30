(* A gap in a goal, evidence or Definition must be refused even if the
   Context is reached through a versioned place. Use the same caller and
   the same error priorities as for a separate Context. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxLogic NativeKernelProgram NativeKernelEncoding
  Syntax Semantics KernelEntry
  NativeKernelObjects NativeKernelInterface NativeKernelDefine NativeKernelDefinitionRefinement
  NativeObligations NativeKernelOpenObjects NativeKernelOpenDefinition NativeKernelOpenRefusal
  NativeKernelOpenDefinitionRefusal NativeKernelGuardEntry NativeKernelGuardDefineEntry
  NativeKernelLent NativeKernelLentCalls NativeKernelLentDefine NativeKernelLentPlaces NativeKernelLentCheck
  NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrLentMachine.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma loan_named : forall p f ds r,
  is_lent p (under f (enc_context ds r)) = true ->
  kept_under (under f (enc_context ds r)) = Some f.
Proof.
  intros p f ds r L. apply (kept_renamed (enc_context ds r) F_definitions f eq_refl).
  intros ->. unfold is_lent, enc_context, under, kept_under in L. rewrite !Pos.eqb_refl in L. discriminate L.
Qed.
Lemma loan_added : forall s v, below (next s) (memory s) ->
  below (next (with_loan s v)) (memory (with_loan s v)).
Proof.
  intros s v B a c L. cbn [with_loan memory next lookup] in *.
  destruct (Nat.eqb_spec a (next s)) as [->|N]; [lia|]. specialize (B a c L). lia.
Qed.

(* The same loan protects the Context in a whole call and on the
   refusal path. Const references may be bound to either value category. *)
Lemma prepare_check : forall s p f ds r a b c d P e L,
  (a = RLoc p \/ a = RMove p) -> below (next s) (memory s) ->
  fetch (memory s) p = Some (under f (enc_context ds r)) ->
  is_lent p (under f (enc_context ds r)) = true ->
  argument_is s P b -> argument_is s e c -> argument_is s (enc_limits L) d ->
  kept_under P = None -> kept_under e = None ->
  (forall q, P <> VPtr (Some q)) -> (forall q, e <> VPtr (Some q)) ->
  let v := under f (enc_context ds r) in
  let given := for_loan s p f v in
  loans (memory s) [a;b;c;d] = [(p,v)] /\ kept_under v = Some f /\
  argument_is (with_loan s v) (enc_context ds r) (given a) /\
  argument_is (with_loan s v) P (given b) /\ argument_is (with_loan s v) e (given c) /\
  argument_is (with_loan s v) (enc_limits L) (given d).
Proof.
  intros s p f ds r a b c d P e L Ref B F Loan B1 C1 D1 Np Ne NotP NotE v given.
  pose proof (loan_named _ _ _ _ Loan) as K. fold v in F, Loan, K.
  split.
  { destruct Ref as [->| ->]; change (let rest := loans (memory s) [b;c;d] in
      match fetch (memory s) p with
      | Some u => if is_lent p u && negb (existsb (fun l => place_same p (fst l)) rest)
          then (p,u) :: rest else rest
      | None => rest end = [(p,v)]);
    rewrite (none_lent _ _ _ _ B1 Np), (none_lent _ _ _ _ C1 Ne),
      (none_lent _ _ _ _ D1 eq_refl), F, Loan; reflexivity. }
  split; [exact K|]. split.
  { intros depth. unfold given. destruct Ref as [->| ->].
    all: first [rewrite (proj1 (loan_itself _ _ f _ B F))|rewrite (proj2 (loan_itself _ _ f _ B F))];
      cbn [read]; unfold load, fetch; cbn [at_cell root]; rewrite loan_there; reflexivity. }
  split; [exact (for_loan_is _ _ _ _ _ _ B F K Np NotP B1)|].
  split; [exact (for_loan_is _ _ _ _ _ _ B F K Ne NotE C1)|].
  exact (for_loan_is _ _ _ _ (enc_limits L) _ B F K eq_refl ltac:(discriminate) D1).
Qed.

Theorem check_gap_at_caller : forall beyond E s p f ds r a b c d P e L,
  (a = RLoc p \/ a = RMove p) ->
  below (next s) (memory s) ->
  fetch (memory s) p = Some (under f (enc_context ds r)) ->
  is_lent p (under f (enc_context ds r)) = true ->
  argument_is s (enc_any_prop P) b -> argument_is s (enc_any_evid e) c ->
  argument_is s (enc_limits L) d -> limits_fit L ->
  walk_prop P = false \/ walk_evid e = false ->
  exists o, leads E kernel_enter kernel_open
    (fun es => match o with Raised _ ex => caused E es ex | _ => True end)
    (Running (at_caller beyond entry_point [a;b;c;d] Return) [] s) (Stopped o) /\
    match o with
    | Returned t res => memory t = memory s /\ next s < next t /\ res = rejected (gap_rejection P L)
    | Raised t ex => memory t = memory s /\ next s < next t /\ storage_failure ex = true
    | _ => False
    end.
Proof.
  intros beyond E s p f ds r a b c d P e L Ref B F Loan B1 C1 D1 Fits Gap.
  set (v := under f (enc_context ds r)) in *.
  destruct (prepare_check _ _ _ _ _ _ _ _ _ _ _ _ Ref B F Loan B1 C1 D1
    ltac:(destruct P; reflexivity) ltac:(destruct e; reflexivity)
    ltac:(discriminate) ltac:(discriminate)) as (Loans & K & G & Gb & Gc & Gd).
  pose (given := for_loan s p f v).
  destruct (gap_refused (choosing_as E) _ (given b) (given c) (given d) ds r P e L
    (memory (with_loan s v)) (next (with_loan s v)) (loan_added _ _ B) Fits G Gb Gc Gd Gap)
    as (o & [N Ends] & Good).
  pose proof (lent_one beyond (kernel (choosing_as E)) entry_point _ N s p f v Loans K) as Run.
  cbn [map] in Run.
  specialize (Ends N (le_n N)). unfold given in Ends. fold v in Ends.
  replace (State (memory (with_loan s v)) (next (with_loan s v))) with (with_loan s v) in Ends by reflexivity.
  rewrite Ends in Run.
  destruct o as [t answer|t x| |]; try contradiction Good; destruct Good as [Mem [Time Out]].
  - rewrite (proj1 (settled_unchanged beyond s p f v N t (memory s) Mem) answer) in Run. subst answer.
    eexists. split; [eapply lent_ends; [exact Run|exact I]|]. exact (conj eq_refl (conj Time eq_refl)).
  - rewrite (proj2 (settled_unchanged beyond s p f v N t (memory s) Mem) x) in Run.
    eexists. split; [eapply lent_ends; [exact Run|exact Out]|]. exact (conj eq_refl (conj Time Out)).
Qed.

(* Splitting off the automatic cell after a parameter is initialized.
   Only a move can also write below the loan. *)
Lemma parameter_after_loan : forall s p f v r w,
  below (next s) (memory s) -> fetch (memory s) p = Some v ->
  argument_is s w r -> kept_under w = None -> (forall q, w <> VPtr (Some q)) ->
  (forall q, r = RMove q -> apart q p) ->
  forall M, passed (memory (with_loan s v)) (for_loan s p f v r) M ->
  exists N, M = (next s,Cell 0 (under F_definitions v)) :: N /\
    passed (memory s) r N /\ fetch N p = Some v.
Proof.
  intros s p f v r w B F Arg No Nonptr Apart M Pd.
  destruct r as [u|q|q].
  - specialize (Arg 0). cbn [read] in Arg. unfold ret in Arg. injection Arg as ->.
    unfold for_loan in Pd. cbn [first_named] in Pd. rewrite No in Pd.
    assert (T : forall move, through move (RVal w) = RVal w).
    { intros move. destruct w; try reflexivity.
      match goal with o : option place |- _ => destruct o; [exfalso; eapply Nonptr; reflexivity|reflexivity] end. }
    rewrite T in Pd. exists (memory s). exact (conj Pd (conj eq_refl F)).
  - exists (memory s). exact (conj Pd (conj eq_refl F)).
  - unfold for_loan in Pd. cbn [first_named through] in Pd.
    rewrite carried_apart in Pd by (intros Eq; exact (proj1 (Apart q eq_refl Eq))).
    pose proof (fetch_root _ _ _ _ (argument_reads _ _ _ (or_intror Arg)) B) as Lq.
    cbn [passed with_loan memory] in Pd.
    apply assign_beyond in Pd as (N & -> & As); [|lia].
    exists N. split; [reflexivity|]. split; [exact As|].
    rewrite (apart_reads_as_before _ _ _ p _ As); [exact F|].
    intros Eq. destruct (Apart q eq_refl (eq_sym Eq)) as [X Y]. exact (conj Y X).
Qed.

Theorem define_gap_at_caller : forall beyond E s p f ds r arg d,
  below (next s) (memory s) ->
  fetch (memory s) p = Some (under f (enc_context ds r)) ->
  is_lent p (under f (enc_context ds r)) = true ->
  argument_is s (enc_any_definition d) arg -> (forall q, arg = RMove q -> apart q p) ->
  fits_index (any_id d) -> walk_definition d = false ->
  exists o, leads E kernel_enter kernel_open
    (fun es => match o with Raised _ ex => caused E es ex | _ => True end)
    (Running (at_caller beyond define_point [RLoc p;arg] Return) [] s) (Stopped o) /\
    match o with
    | Returned t res => passed (memory s) arg (memory t) /\
        fetch (memory t) p = Some (under f (enc_context ds r)) /\ next s < next t /\ gap_answer ds d res
    | Raised t ex => passed (memory s) arg (memory t) /\
        fetch (memory t) p = Some (under f (enc_context ds r)) /\ next s < next t /\ storage_failure ex = true
    | _ => False
    end.
Proof.
  intros beyond E s p f ds r arg d B F Loan Arg Apart Fits Gap.
  set (v := under f (enc_context ds r)) in *.
  pose proof (loan_named _ _ _ _ Loan) as K. fold v in K.
  pose (given := for_loan s p f v arg).
  pose proof (parameter_after_loan s p f v arg (enc_any_definition d)) as Peel.
  assert (No : forall q, enc_any_definition d <> VPtr (Some q)) by discriminate.
  specialize (Peel B F Arg eq_refl No Apart).
  assert (Still : forall M, passed (memory (with_loan s v)) given M ->
    fetch M (at_cell (next s)) = Some (enc_context ds r)).
  { intros M Pd. destruct (Peel M Pd) as (N & -> & _).
    unfold fetch. cbn [at_cell root lookup]. rewrite Nat.eqb_refl. reflexivity. }
  destruct (definition_gap_refused (choosing_as E) (at_cell (next s)) given d ds r
    (memory (with_loan s v)) (next (with_loan s v)) (loan_added _ _ B)
    (argument_passes _ _ _ (for_loan_is _ _ _ _ (enc_any_definition d) _ B F K eq_refl No Arg))
    Fits Still Gap) as (o & [N Ends] & Good).
  assert (Loans : loans (memory s) [RLoc p;arg] = [(p,v)]).
  { change (let rest := loans (memory s) [arg] in
      match fetch (memory s) p with
      | Some u => if is_lent p u && negb (existsb (fun l => place_same p (fst l)) rest)
          then (p,u) :: rest else rest
      | None => rest end = [(p,v)]).
    rewrite (none_lent _ _ _ _ Arg eq_refl), F, Loan. reflexivity. }
  pose proof (lent_one beyond (kernel (choosing_as E)) define_point _ N s p f v Loans K) as Run.
  cbn [map] in Run. rewrite (proj1 (loan_itself _ _ f _ B F)) in Run.
  specialize (Ends N (le_n N)). unfold given in Ends.
  replace (State (memory (with_loan s v)) (next (with_loan s v))) with (with_loan s v) in Ends by reflexivity.
  rewrite Ends in Run.
  destruct o as [t a|t x| |]; try contradiction Good; destruct Good as [Out [Time Pd]];
    destruct (Peel _ Pd) as (M & Mem & Pass & Fetch).
  - rewrite (proj1 (settled_unchanged beyond s p f v N t M Mem) a) in Run.
    destruct (answer_is_error _ _ _ Out) as [e ->].
    eexists. split; [eapply lent_ends; [exact Run|exact I]|]. exact (conj Pass (conj Fetch (conj Time Out))).
  - rewrite (proj2 (settled_unchanged beyond s p f v N t M Mem) x) in Run.
    eexists. split; [eapply lent_ends; [exact Run|exact Out]|]. exact (conj Pass (conj Fetch (conj Time Out))).
Qed.
