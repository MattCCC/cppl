(* Resolve the physical reads of the guarded overflow operands once.
   A permutation may put the address first or between the two reads. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder
  NativeCxxOrderBridge NativeCxxTyping NativeKernelProgram NativeKernelSourceDispatch
  NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrRun NativeUnrAnswering NativeUnrAdaptive NativeUnrBufferMachine NativeUnrBufferHost
  NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferClient NativeUnrBufferEndpoint
  NativeUnrIntegrated NativeUnrCallCoverage NativeUnrPublishedHeap NativeUnrIntegratedOrder.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrPrimitiveReads
  NativeUnrPrimitiveOperands NativeUnrPrimitiveGuard NativeUnrOrder NativeUnrEveryPlatform.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module R := NativeUnrPrimitiveReads.
Module G := NativeUnrPrimitiveGuard.
Module P := NativeUnrPrimitiveOperands.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation live E rho c K own h := ((E,(rho,PRunning c K own h)) : point).
Local Abbreviation access := (NativeUnrTarget.Action Access).
Local Abbreviation visits := (walk point event stepP).

Section Reads.
Variable prior : list value.
Variable i : invocation.
Variable sigma : nat -> nat.
Variable pi : nat -> NativeUnrPlatforms.reply.
Variable E : platform.
Variable rho : nat -> nat.
Variable K : list frame.
Variable own : nat -> bool.
Variable h : hstore.
Local Abbreviation H := (integrated prior).
Local Abbreviation s := (launch i sigma pi).
Local Abbreviation run c := (live E rho c K own h).
Local Abbreviation here es c := (NativeUnrTarget.path H s es (Within point (run c))).
Local Abbreviation begin := (start H source_octets (symbol i) s).

Definition passes (u : L.operand) (r : rv) n :=
  forall k fs z, visits (run (k r)) fs z ->
    visits (run (L.act u k)) (List.repeat access n ++ fs) z.

Local Lemma inside : forall es p st k, begin -> here es (Part p st k) ->
  exists q, (forall f, stepP (run (Part p st f)) = Some (access,run (f q))) /\
    here (es ++ [access]) (k q).
Proof.
  intros * Start Here.
  destruct (proj2 (memory_prefix prior _ _ _ _ Start Here)) as (cl & At & Live & _).
  assert (Go : forall f, stepP (run (Part p st f)) =
      Some (access,run (f (extend (generation cl) p st)))).
  { intros f. unfold stepP, advance, ppace. cbn [fst snd pstep pperform parranges].
    now rewrite At,Live. }
  eexists. exact (conj Go (proj2 (client_step prior _ _ _ _ _ _ _ Start Here (Go k)))).
Qed.

Local Definition deref p v :=
  match v with
  | VObj c _ => match for_class c (stars kernel_tables) with
    | Some j => T.call j [RLoc p] | None => L.fault Control end
  | _ => L.sequel (L.pointee (RLoc p)) (fun q => L.done (RLoc q))
  end.

Local Lemma unboxed : forall p v, G.allowed v ->
  deref p v = L.sequel (L.pointee (RLoc p)) (fun q => L.done (RLoc q)) \/
  deref p v = L.fault Control.
Proof. intros p v A. destruct v; try now left. cbn [G.allowed] in A. subst c. right. reflexivity. Qed.

Local Lemma star : forall es p k, begin -> G.tested own h p -> here es (L.act (G.star p) k) ->
  exists r n, passes (G.star p) r n /\ here (es ++ List.repeat access n) (k r).
Proof.
  intros es p k Start [_ (v & Fetch & Guard)] Here.
  change (here es (Load p (fun v => deref p v k))) in Here.
  destruct (G.value_at prior i sigma pi E rho own es h p _ K Start Here)
    as (_ & x & Read & Saved & Next).
  rewrite Fetch in Read. injection Read as <-.
  destruct (unboxed p v Guard) as [Open|Bad].
  2: { rewrite Bad in Next. exact (False_rect _ (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Next _ eq_refl)). }
  rewrite Open in Next. cbn [L.sequel L.pointee L.read L.load] in Next.
  destruct (G.value_at prior i sigma pi E rho own _ h p _ K Start Next)
    as (_ & x & Read & _ & Last).
  rewrite Fetch in Read. injection Read as <-.
  destruct v; cbn [G.allowed] in Guard; try contradiction;
    try match goal with o : option _ |- _ => destruct o end;
    try match goal with b : bool |- _ => destruct b end;
    try solve [exfalso; exact (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Last _ eq_refl)].
  all: rewrite <- !app_assoc in Last.
  all: first [
    destruct (inside _ _ _ _ Start Last) as (q & Selected & More);
    rewrite <- !app_assoc in More; exists (RLoc q),3; split; [|exact More] |
    eexists; exists 2; split; [|exact Last]].
  all: intros f fs z Rest;
    change (L.act (G.star p) f) with (Load p (fun x => deref p x f));
    apply (Move _ _ _ _ _ _ _ _ (Saved (fun x => deref p x f)));
    cbn [L.sequel L.pointee L.read L.load];
    econstructor; [exact (Saved _)|];
    first [exact Rest|econstructor; [exact (Selected _)|exact Rest]].
Qed.

Definition guarded u :=
  (exists p, u = G.star p /\ G.tested own h p) \/ exists p, u = G.address p.

Local Lemma resolve : forall u es k, begin -> guarded u -> here es (L.act u k) ->
  exists r n, passes u r n /\ here (es ++ List.repeat access n) (k r).
Proof.
  intros * Start [(p & -> & Test)|(p & ->)] Here.
  - exact (star _ _ _ Start Test Here).
  - exists (RVal (VPtr (Some p))),0. cbn [List.repeat]. rewrite app_nil_r. split; [intros f fs z W; exact W|exact Here].
Qed.

Local Lemma together : forall order,
  Forall (fun u => guarded (snd u)) order ->
  forall es got (k : list (nat * rv) -> L.prog rv) ret, begin -> here es (L.each order got k ret) ->
  exists (xs : list (nat * rv)) n, map fst xs = map fst order /\
    here (es ++ List.repeat access n) (k (rev xs ++ got) ret) /\
    forall vs, Forall (fun x => R.prepared E rho K own h Some (snd x) (nth (fst x) vs VUnit)) xs ->
    forall saved (f : list (nat * rv) -> L.prog rv) last,
    visits (run (L.each (map P.eager order) saved f last))
      (List.repeat access n ++ R.trace xs)
      (run (f (rev (map (R.known vs) xs) ++ saved) last)).
Proof.
  intros order Good. induction Good as [|[j u] order One All IH];
    intros es got k ret Start Here.
  - exists [],0. cbn [List.repeat]. rewrite app_nil_r. split; [reflexivity|]. split; [exact Here|intros; apply Stay].
  - cbn [L.each L.sequel] in Here.
    destruct (resolve u _ _ Start One Here) as (r & n & Passed & Next).
    destruct (IH _ _ _ _ Start Next) as (xs & m & Names & Rest & Replay).
    exists ((j,r)::xs),(n + m). rewrite List.repeat_app. split; [cbn [map]; now rewrite Names|].
    split.
    + cbn [rev]. rewrite <- app_assoc, app_assoc. exact Rest.
    + intros vs Prepared saved f last.
      inversion Prepared as [|x l (v & Read & Eq) Others]; subst x l.
      cbn [fst snd] in Read,Eq. injection Eq as ->.
      set (v := nth j vs VUnit) in *.
      specialize (Replay vs Others ((j,RVal v)::saved) f last).
      unfold R.trace in *. cbn [flat_map snd fst rev map R.known].
      rewrite <- !app_assoc.
      set (after := fun w => L.each (map P.eager order) ((j,w)::saved) f last).
      change (L.each (P.eager (j,u)::map P.eager order) saved f last) with
        (L.act u (fun w => L.act (R.reading Some w) after)).
      apply Passed. destruct r as [w|p|p].
      { cbn [R.saved] in Read. subst w. exact Replay. }
      all: cbn [R.accesses app];
        replace (List.repeat access m ++ access :: _) with
          (access :: List.repeat access m ++ flat_map (fun x => R.accesses (snd x)) xs)
          by (clear; induction m; cbn; congruence);
        econstructor; [exact (Read _)|exact Replay].
Qed.
End Reads.

Local Lemma numbered : forall n m (xs : list (nat * rv)),
  Forall2 (fun i x => fst x = i) (seq n m) xs ->
  xs = indexed n (map snd xs).
Proof.
  intros n m. revert n. induction m as [|m IH]; intros n xs G;
    inversion G as [|a y left right Head Tail]; subst; [reflexivity|].
  destruct y as [j r]. cbn [indexed map fst snd].
  f_equal. apply IH. assumption.
Qed.

Local Lemma position : forall m (xs : list (nat * rv)), Permutation (map fst xs) (seq 0 m) ->
  exists rs, List.length rs = m /\ Permutation xs (indexed 0 rs) /\
    gathered m 0 (rev xs) = Some rs.
Proof.
  intros m xs Names.
  assert (Mark : Forall2 (fun i x => fst x = i) (map fst xs) xs).
  { clear Names. induction xs; constructor; auto. }
  destruct (@Permutation_Forall2 _ _ _ _ _ _ Names Mark) as (ys & Sort & Right).
  pose proof (numbered _ _ _ Right) as Index. rewrite Index in Sort.
  set (rs := map snd ys) in *.
  assert (Size : List.length rs = m).
  { unfold rs. rewrite length_map, <- (Forall2_length Right), length_seq. reflexivity. }
  exists rs. split; [exact Size|]. split; [exact Sort|].
  rewrite <- Size. apply gathered_found. intros j r At. cbn [Nat.add]. apply found_in.
  - rewrite map_rev. apply NoDup_rev. exact (Permutation_NoDup (Permutation_sym Names) (seq_NoDup _ _)).
  - apply in_rev. rewrite rev_involutive. apply (Permutation_in _ (Permutation_sym Sort)),indexed_in.
    split; [lia|now rewrite Nat.sub_0_r].
Qed.

Local Abbreviation prim name := (T.library_function kernel_layout name []).
Definition supplied prior i es E rho K own h name ws ret :=
  forall order, Permutation order (indexed 0 ws) ->
  exists t init label, let j := ordered_call i t in let s := launch j init label in
    let F := turning E t in let y := ticked h in let H := integrated prior in
    let trace := es ++ [Tick] in
    let at_call := NativeUnrOrder.arrangement ws order (prim name) ret in
    (forall m, m <> next (client h) -> t m = turn (environment i) m) /\
    start H source_octets (symbol i) s /\
    completes H (NativeUnrEveryPlatform.answered j label) s /\
    NativeUnrTarget.path H s trace (Within point (live F rho at_call K own y)) /\
    exists n rs vs,
      let reads := List.repeat access n ++ flat_map R.accesses rs in
      let last := live F rho (prim name (map RVal vs) ret) K own y in
      List.length rs = 3 /\
      R.read_schedule F rho K own y Some rs vs (fun args => prim name args ret) /\
      NativeUnrTarget.path H s (trace ++ List.repeat access n)
        (Within point (live F rho (prim name rs ret) K own y)) /\
      visits (live F rho (P.collected order (List.length ws) name ret) K own y) reads last /\
      NativeUnrTarget.path H s (trace ++ reads) (Within point last).

Theorem schedules : forall prior i sigma pi es E rho K own h name p q out ret,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  G.tested own h p -> G.tested own h q ->
  NativeUnrTarget.path H s es (Within point (live E rho (G.dispatch name p q out ret) K own h)) ->
  supplied prior i es E rho K own h name (G.operands p q out) ret.
Proof.
  intros prior i sigma pi es E rho K own h name p q out ret H s Start A B Here order Perm.
  set (ws := G.operands p q out) in *.
  destruct (every_order prior _ _ _ _ _ _ _ _ _ rv ws (prim name) ret false Start Here order Perm)
    as (t & init & label & Keep & Begin & Done & Walk).
  exists t,init,label. cbv zeta.
  split; [intros m Diff; apply Keep; now right|]. split; [exact Begin|].
  split; [exact Done|]. split; [exact Walk|].
  set (j := ordered_call i t) in *.
  replace (symbol i) with (symbol j) in Begin by (destruct i; reflexivity).
  assert (Safe : Forall (fun u => guarded own (ticked h) (snd u)) order).
  { eapply Permutation_Forall; [exact (Permutation_sym Perm)|].
    constructor; [left; exists p; split; [reflexivity|exact (G.still _ _ _ _ (G.ticking _ _) A)]|].
    constructor; [left; exists q; split; [reflexivity|exact (G.still _ _ _ _ (G.ticking _ _) B)]|].
    constructor; [right; now exists out|constructor]. }
  cbn iota in Walk. unfold NativeUnrOrder.arrangement in Walk.
  destruct (together prior j init label (turning E t) rho K own (ticked h)
    order Safe _ _ _ _ Begin Walk) as (xs & n & Names & More & Replay).
  rewrite app_nil_r in More.
  assert (Sorted : Permutation (map fst xs) (seq 0 (List.length ws))).
  { rewrite Names, <- (indexed_first _ ws 0). exact (Permutation_map _ Perm). }
  destruct (position _ _ Sorted) as (rs & Length & Indices & Collected).
  rewrite Collected in More.
  assert (Three : List.length rs = 3) by exact Length.
  pose proof (R.by_value prior _ _ _ _ _ _ Begin More) as Read.
  specialize (Read name [] rs ret ltac:(lia) eq_refl).
  destruct Read as [[_ (a & b & Bad)]|(vs & Prepared & Run & End)];
    [subst rs; discriminate|].
  assert (Eq : R.conversion name [] = Some).
  { unfold R.conversion. now destruct (String.eqb name "std::min" || String.eqb name "std::max"). }
  rewrite Eq in Prepared,Run.
  exists n,rs,vs. split; [exact Three|]. split; [exact Run|]. split; [exact More|].
  split; [|rewrite app_assoc; exact End].
  assert (Ready : Forall (fun x => R.prepared (turning E t) rho K own (ticked h) Some
      (snd x) (nth (fst x) vs VUnit)) xs).
  { apply Forall_forall. intros [r v] At.
    apply (Permutation_in _ Indices) in At. apply indexed_in in At as [_ At].
    rewrite Nat.sub_0_r in At.
    destruct (NativeUnrOrder.Forall2_at _ _ _ _ _ Prepared _ _ At) as (w & Named & Ok).
    cbn [snd fst]. now rewrite (nth_error_nth _ _ _ Named). }
  specialize (Replay vs Ready [] (fun got _ =>
    match gathered (List.length rs) 0 got with
    | Some args => prim name args ret | None => Stuck Control end) Return).
  rewrite app_nil_r, (R.regroup _ _ _ _ _ _ _ _ _ Prepared Indices), (R.same_trace _ _ Indices) in Replay.
  assert (Shape : forall x r, R.trace (indexed x r) = flat_map R.accesses r).
  { intros x r. revert x. induction r; intros; [reflexivity|].
    unfold R.trace in *. cbn [indexed flat_map snd]. now rewrite IHr. }
  rewrite Shape,Length in Replay. exact Replay.
Qed.

Definition guarded_step prior i sigma pi es u :=
  G.sites /\ G.implementation /\
  let H := integrated prior in let s := launch i sigma pi in
  forall E rho own h K a p b q args ty uop op kind cur tail k ret,
  let ls := G.locals a p b q args ty (LObj uop op) in
  let run := T.exec_stmt kernel_names kernel_global kernel_layout kernel_tables kernel_marks G.site in
  u = Within point (live E rho (run kind cur ls (G.guarded tail) k ret) K own h) ->
  (exists fs y, NativeUnrTarget.path H s (es ++ fs)
    (Within point (live E rho (k ls ret) K own y))) \/
  (exists fs y name out flag cont,
    let stack := Automatic (root flag)::Automatic (root out)::K in
    P.builtin name = true /\ G.tested own y p /\ G.tested own y q /\
    NativeUnrTarget.path H s (es ++ fs)
      (Within point (live E rho (G.dispatch name p q out cont) stack own y)) /\
    supplied prior i (es ++ fs) E rho stack own y name (G.operands p q out) cont).

Theorem early : forall prior f i sigma pi es u,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets f s -> NativeUnrTarget.path H s es u ->
  guarded_step prior i sigma pi es u.
Proof.
  intros prior f i sigma pi es u H s Start Path.
  destruct (G.guarded_prefix prior _ _ _ _ _ _ Start Path) as (Sites & Body & Step).
  split; [exact Sites|]. split; [exact Body|].
  intros H' s' E rho own h K a p b q args ty uop op kind cur tail k ret ls run Same.
  destruct (Step E rho own h K a p b q args ty uop op kind cur tail k ret Same)
    as [Done|(fs & y & name & out & flag & cont & Op & A & B & Here)]; [now left|right].
  exists fs,y,name,out,flag,cont. split; [exact Op|]. split; [exact A|].
  split; [exact B|]. split; [exact Here|].
  destruct (NativeUnrIntegrated.original prior _ _ Start) as (j & Read & Sym & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite NativeUnrAnswering.symbol_answered in Sym. subst f.
  exact (schedules prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start A B Here).
Qed.
