From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrLibrary NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored NativeUnrTableMachine
  NativeUnrTableProjection NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableLoan
  NativeUnrTableSites NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableSubtractCalls NativeUnrTableSubtractBridge NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps
  NativeUnrTableCoefficients NativeKernelCertificate NativeArithmeticCertificate Certificate
  NativeUnrTableStorage NativeUnrTableRouting.
From CppL Require NativeUnrTableCallbacks NativeUnrBufferSource NativeUnrTableSubtractLoop NativeCxxLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation loan_walk := (walk (bool * segment)%type event loan_step).

Lemma term_served : forall i R sigma own h k K M c nodes m cq gq t keys g p q ix erase,
  let stored := HStore (State [] c) (State M c) (State nodes m) (calls R) (claims R) in
  let cmd := Invoke (term_id erase) [RLoc p;RLoc q] k in
  let start := (sigma,Running cmd K (State M c)) in
  let here := at_host i sigma own h cmd K in
  let s := Site p cq (src own h) (State nodes m) (calls R) (claims R) in
  addresses R p = Some cq -> space R = State nodes m ->
  natural_table T_terms stored cq gq t keys ->
  map_at T_terms (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index ix) -> fits_index ix -> (erase = true -> rows_inert (actual i) t) ->
  B.observes i here start -> returns_loan s here -> served i R here start.
Proof.
  intros * Addr Mem Table Map Obj Key Fit Kept View Discharge.
  exists s. split.
  - destruct erase; cbn [locate here cmd term_id snd target locals]; now rewrite Addr,Mem.
  - split;[|exact Discharge]. apply P.immediate;[destruct erase;reflexivity|].
    exact (A.term_progress i (src own h) sigma own h k K M c nodes m (calls R) (claims R)
      cq gq t keys g p q ix erase Table Map Obj Key Fit Kept View).
Qed.

Lemma loan_repaid : forall s p es z,
  loan_walk (false,AtClient s p) es (false,z) -> es <> [] ->
  returns_loan s p.
Proof.
  intros * Paid More _. destruct es as [|e es].
  - contradiction.
  - now exists e,es,z.
Qed.

Theorem addition_served : forall i R sigma own h K M c nodes m cq gq t keys g rs
    a env q s kind cur ret v y acc,
  let stored := HStore (State [] c) (State M c) (State nodes m) (calls R) (claims R) in
  let p := at_cell a in let scope := with_scaled env s in
  let cont := after_coefficient kind cur scope (fun _ => done CNext) ret in
  let cmd := Invoke 138 [RLoc p;RLoc q] cont in
  let here := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M c)) in
  addresses R p = Some cq -> space R = State nodes m ->
  natural_table T_terms stored cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  rows t = enc_terms rs -> tabulates rs acc ->
  coefficient_bindings scope p q -> assoc "std::unexpected" env = None -> root s <> a ->
  fetch M q = Some (V_index v) -> fits_index v ->
  fetch M s = Some (V_wide y) -> NativeKernelObjects.fits_wide y ->
  B.observes i here start -> served i R here start.
Proof.
  intros * Addr Mem Table Map Rows Tab Bind Std Other Key Fit Scaled FitY View.
  apply (term_served i R sigma own h cont K M c nodes m cq gq t keys g p q v false
    Addr Mem Table Map (conj eq_refl (Forall_nil _)) Key Fit ltac:(discriminate) View).
  assert (Client : B.client_at i here start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (combine_turn i (turn (actual i)) (src own h) sigma own h K M c nodes m (calls R)
    (claims R) cq gq t keys g rs a env q s kind cur ret v y acc Table Map Rows Tab Bind Std
    Other Key Fit Scaled FitY) as Case.
  cbv zeta in Case. rewrite (combine_invoke _ _ _ _ _ _ _ Bind) in Case.
  destruct (Case Client) as (full & physical & es & fs & saved & N & f & r & t' & keys' & g' &
    Loan & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Change).
  destruct r as [loc|ex].
  - destruct Change as (b & updated & L & more & events & after & _ & _ & _ & Paid & _).
    eapply loan_repaid;[exact Paid|].
    intro Nil. apply app_eq_nil in Nil. destruct Nil as [-> _]. inversion Loan.
  - eapply loan_repaid;[exact Loan|]. intros ->. inversion Loan.
Qed.

Module S := NativeUnrTableSubtractLoop.

Theorem subtraction_served : forall i R sigma own h K M c nodes m cq gq t keys g rs
    a env donor kind cur ret v y,
  let stored := HStore (State [] c) (State M c) (State nodes m) (calls R) (claims R) in
  let p := S.result_terms a in let q := S.variable_field donor in
  let cont := S.after_subscript a env donor kind cur ret in
  let cmd := Invoke 138 [RLoc p;RLoc q] cont in
  let here := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M c)) in
  addresses R p = Some cq -> space R = State nodes m ->
  natural_table T_terms stored cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  rows t = enc_terms rs -> root donor <> a -> fetch M donor = Some (VPair (V_index v) (V_wide y)) ->
  fits_index v -> NativeKernelObjects.fits_wide y ->
  B.observes i here start -> served i R here start.
Proof.
  intros * Addr Mem Table Map Rows Other Pair Fit FitY View.
  assert (Own : own_object p) by (split;[reflexivity|constructor;[eexists;reflexivity|constructor]]).
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index v) Pair eq_refl) as Key.
  apply (term_served i R sigma own h cont K M c nodes m cq gq t keys g p q v false
    Addr Mem Table Map Own Key Fit ltac:(discriminate) View).
  assert (Client : B.client_at i here start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  set (u := turn (actual i)).
  destruct (term_segment i u (src own h) sigma own h cont K M c nodes m (calls R) (claims R)
    cq gq t keys g p q v false Table Map Own Key Fit ltac:(discriminate) Client)
    as (full & physical & es & fs & saved & N & f & r & t' & keys' & g' &
        Seg & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Through & Back & Tbl & Last & Store & Change).
  assert (Nonempty : fs <> []) by (intros ->;inversion Seg).
  pose proof (loan_member _ _ _ _ _ Seg) as Loan.
  destruct r as [value|ex].
  - assert (Index : indexed t keys) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Table))))).
    pose proof (S.retained_donor _ _ _ _ _ _ _ _ _ _ _ _ Store Other Pair) as Kept.
    destruct (S.loop_adjust i u (src own h) sigma own (NativeUnrTableCallbacks.at_clock saved f) K c a env donor kind cur ret
      g t keys v f t' keys' g' physical value _ rs full cq gq N y start es
      Change Index Rows Tbl Last Other Kept FitY Fit Through Back)
      as (j & b & x & rs' & adjusted & L & failure & more & events & after &
          _ & _ & _ & _ & _ & _ & Assign & _).
    eapply loan_repaid;[exact (loan_join _ _ _ _ _ Loan Assign)|].
    intro Empty. exact (Nonempty (proj1 (app_eq_nil _ _ Empty))).
  - exact (loan_repaid _ _ _ _ Loan Nonempty).
Qed.
