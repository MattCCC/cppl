(* A primitive may read several parameters by value and then write
   through a pointer which aliases an input. Record the values before
   the first write, retaining the actual allocation and selection state. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder NativeKernelProgram
  NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrAdaptive
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrIntegrated NativeUnrCallCoverage NativeUnrRun.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrOrder NativeUnrBufferSource NativeUnrEveryPlatform.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module O := NativeUnrOrder.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation visits := (walk point event stepP).
Local Abbreviation access := (NativeUnrTarget.Action Access).

Section Here.
Variable E : platform.
Variable rho : nat -> nat.
Variable K : list frame.
Variable own : nat -> bool.
Variable h : hstore.
Local Abbreviation run c := ((E,(rho,PRunning c K own h)) : point).

Definition saved (r : rv) (v : value) :=
  match r with
  | RVal x => v = x
  | RLoc p | RMove p => forall k, stepP (run (Load p k)) = Some (access,run (k v))
  end.
Definition accesses (r : rv) := match r with RVal _ => [] | _ => [access] end.

Local Lemma loaded : forall prior i sigma pi es r (k : value -> command),
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (Within point (run (L.read r k))) ->
  exists v, saved r v /\
    NativeUnrTarget.path H s (es ++ accesses r) (Within point (run (k v))).
Proof.
  intros prior i sigma pi es r k H s Start Here. destruct r as [v|p|p].
  { exists v. cbn [accesses]. rewrite app_nil_r. exact (conj eq_refl Here). }
  all: pose proof (fun e z => client_step prior _ _ _ _ _ e z Start Here) as Next;
    cbn [saved]; unfold stepP, advance, ppace in Next |- *;
    cbn [L.read L.load fst snd pstep pperform parranges] in Next |- *;
    destruct (whole own p); [exfalso; exact (proj1 (Next _ _ eq_refl))|];
    destruct (resolve NativeUnrBufferSource.kernel_anatomy own h p) as [l|];
      [|exfalso; exact (proj1 (Next _ _ eq_refl))];
    destruct (spot_fetch h l) as [[]|];
    first [solve [exfalso; exact (proj1 (Next _ _ eq_refl))] |
           eexists; split; [intros; reflexivity|exact (proj2 (Next _ _ eq_refl))]].
Qed.

Section Assignment.
Variable convert_one : value -> option value.
Definition prepared r v := exists x, saved r x /\ convert_one x = Some v.
Definition hand x := L.sequel (L.given Construct (convert_one x)) (fun v => L.done (RVal v)).
Definition reading (r : rv) :=
  L.Operand NativeCxxOperands.Name false (match r with RVal _ => true | _ => false end)
    (L.sequel (L.read r) hand).
Definition read_at (x : nat * rv) := (fst x, reading (snd x)).
Definition known (vs : list value) (x : nat * rv) :=
  (fst x, RVal (nth (fst x) vs VUnit)).
Definition trace (p : list (nat * rv)) := flat_map (fun x => accesses (snd x)) p.

Local Lemma replay : forall vs p,
  Forall (fun x => prepared (snd x) (nth (fst x) vs VUnit)) p ->
  forall A got (k : list (nat * rv) -> L.prog A) ret,
    visits (run (L.each (map read_at p) got k ret)) (trace p)
      (run (k (rev (map (known vs) p) ++ got) ret)).
Proof.
  intros vs p Reads. induction Reads as [|[i r] p One All IH]; intros A got k ret.
  - apply Stay.
  - cbn [map rev known fst snd]. rewrite <- app_assoc.
    specialize (IH A ((i,RVal (nth i vs VUnit))::got) k ret).
    destruct One as (x & Read & Conversion).
    cbn [snd fst] in Read,Conversion.
    set (next := fun v => L.each (map read_at p) ((i,v)::got) k ret).
    change (visits (run (L.read r (fun v => hand v next))) (trace ((i,r)::p))
      (run (k (rev (map (known vs) p) ++ (i,RVal (nth i vs VUnit))::got) ret))).
    assert (Taken : hand x next = next (RVal (nth i vs VUnit)))
      by (unfold hand; rewrite Conversion; reflexivity).
    assert (Pass : visits (run (hand x next)) (trace p)
      (run (k (rev (map (known vs) p) ++ (i,RVal (nth i vs VUnit))::got) ret)))
      by (rewrite Taken; exact IH).
    destruct r as [v|q|q].
    + cbn [saved] in Read. subst v. exact Pass.
    + econstructor; [exact (Read (fun v => hand v next))|exact Pass].
    + econstructor; [exact (Read (fun v => hand v next))|exact Pass].
Qed.

Local Lemma same_trace : forall p q, Permutation p q -> trace p = trace q.
Proof.
  intros p q Perm. induction Perm as [|x p q _ IH|[i x] [j y] p|p q r _ A _ B].
  - reflexivity.
  - unfold trace in *. cbn [flat_map]. now rewrite IH.
  - destruct x,y; reflexivity.
  - exact (eq_trans A B).
Qed.

Local Lemma regroup : forall rs vs p, Forall2 prepared rs vs ->
  Permutation p (indexed 0 rs) ->
  gathered (List.length rs) 0 (rev (map (known vs) p)) = Some (map RVal vs).
Proof.
  intros rs vs p Values Perm.
  assert (Names : Permutation (seq 0 (List.length rs)) (map fst (rev (map (known vs) p)))).
  { rewrite map_rev, map_map. change (Permutation (seq 0 (List.length rs)) (rev (map fst p))).
    rewrite <- (indexed_first _ rs 0). transitivity (map fst p);
      [exact (Permutation_map fst (Permutation_sym Perm))|apply Permutation_rev]. }
  replace (List.length rs) with (List.length (map RVal vs)) by (rewrite length_map, (Forall2_length Values); reflexivity).
  apply gathered_found. intros i x At.
  rewrite nth_error_map in At. destruct (nth_error vs i) as [v|] eqn:Read; [|discriminate].
  injection At as <-. apply found_in.
  - exact (Permutation_NoDup Names (seq_NoDup _ _)).
  - apply in_rev. rewrite rev_involutive. apply in_map_iff.
    destruct (nth_error rs i) as [r|] eqn:At.
    2: { apply nth_error_None in At. rewrite (Forall2_length Values) in At.
         apply nth_error_None in At. congruence. }
    exists (i,r). split.
    + unfold known. cbn [fst snd Nat.add]. now rewrite (nth_error_nth _ _ VUnit Read).
    + apply (Permutation_in _ (Permutation_sym Perm)), indexed_in. split; [lia|now rewrite Nat.sub_0_r].
Qed.

Definition read_schedule rs vs (k : list rv -> command) :=
  forall p, Permutation p (indexed 0 rs) ->
    visits (run (L.each (map read_at p) [] (fun got _ =>
      match gathered (List.length rs) 0 got with
      | Some args => k args | None => Stuck Control end) Return))
      (flat_map accesses rs) (run (k (map RVal vs))).

Local Lemma all_orders : forall rs vs, Forall2 prepared rs vs ->
  forall k : list rv -> command, read_schedule rs vs k.
Proof.
  intros rs vs Values k p Perm.
  assert (Good : Forall (fun x => prepared (snd x) (nth (fst x) vs VUnit)) p).
  { apply Forall_forall. intros [i r] Member.
    pose proof (Permutation_in _ Perm Member) as Here.
    apply indexed_in in Here as [_ At]. rewrite Nat.sub_0_r in At.
    destruct (O.Forall2_at _ _ _ _ _ Values _ _ At) as (v & Read & One).
    cbn [snd fst]. now rewrite (nth_error_nth _ _ VUnit Read). }
  pose proof (replay _ _ Good rv [] (fun got _ =>
    match gathered (List.length rs) 0 got with
    | Some args => k args | None => Stuck Control end) Return) as Replay.
  rewrite app_nil_r, (regroup _ _ _ Values Perm), (same_trace _ _ Perm) in Replay.
  assert (Shape : forall j xs, trace (indexed j xs) = flat_map accesses xs).
  { intros j xs. revert j. induction xs; intros; [reflexivity|].
    unfold trace in *. cbn [indexed flat_map snd]. now rewrite IHxs. }
  now rewrite Shape in Replay.
Qed.
End Assignment.

Fixpoint serial (rs : list rv) (k : list rv -> command) :=
  match rs with
  | [] => k []
  | r :: rest => L.read r (fun x => serial rest (fun xs => k (RVal x :: xs)))
  end.

Local Lemma acquired : forall prior i sigma pi rs es k,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (Within point (run (serial rs k))) ->
  exists vs, Forall2 saved rs vs /\
    NativeUnrTarget.path H s (es ++ flat_map accesses rs)
      (Within point (run (k (map RVal vs)))).
Proof.
  intros prior i sigma pi rs. induction rs as [|r rs IH]; intros es k H s Begin Path.
  - exists []. rewrite app_nil_r. split; [constructor|exact Path].
  - destruct (loaded prior _ _ _ es r (fun x => serial rs (fun xs => k (RVal x :: xs)))
      Begin Path) as (v & Read & Rest).
    destruct (IH _ _ Begin Rest) as (vs & More & Took).
    exists (v::vs). split; [now constructor|]. cbn [flat_map]. now rewrite app_assoc.
Qed.

Local Lemma admissible : forall prior i sigma pi es c,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (Within point (run c)) ->
  forall op, c <> Stuck op.
Proof.
  intros prior i sigma pi es c H s Start Here op ->.
  exact (proj1 (client_step prior _ _ _ _ _ (Fault op) (E,(rho,PStopped Undefined)) Start Here eq_refl)).
Qed.

Definition conversion name ts : value -> option value :=
  if String.eqb name "std::min" || String.eqb name "std::max" then
    match ts with [Some t] => coerce kernel_layout conversion_depth t | _ => Some end
  else Some.

Definition primitive name ts rs ret es prior i sigma pi :=
  let H := integrated prior in let s := launch i sigma pi in
  let k := fun args => T.library_function kernel_layout name [] args ret in
  exists vs, Forall2 (prepared (conversion name ts)) rs vs /\
    read_schedule (conversion name ts) rs vs k /\
    NativeUnrTarget.path H s (es ++ flat_map accesses rs)
      (Within point (run (k (map RVal vs)))).

Local Lemma unconverted : forall rs vs, Forall2 saved rs vs ->
  Forall2 (prepared Some) rs vs.
Proof.
  intros rs vs Values. induction Values as [|r v rs vs Read More IH]; [constructor|].
  constructor; [exists v; now split|exact IH].
Qed.

Local Opaque conversion_depth.

Local Lemma extrema : forall prior i sigma pi es name ts a b ret,
  let H := integrated prior in let s := launch i sigma pi in
  let test := String.eqb name "std::min" || String.eqb name "std::max" in
  start H source_octets (symbol i) s -> test = true ->
  NativeUnrTarget.path H s es
    (Within point (run (T.library_function kernel_layout name ts [a;b] ret))) ->
  primitive name ts [a;b] ret es prior i sigma pi.
Proof.
  intros prior i sigma pi es name ts a b ret H s test Start Kind Path.
  assert (Get : T.library_function kernel_layout name ts [a;b] ret =
      serial [a;b] (fun rs => T.library_function kernel_layout name ts rs ret)).
  { cbn [T.library_function serial]. fold test. now rewrite Kind. }
  rewrite Get in Path.
  destruct (acquired prior _ _ _ [a;b] es _ Start Path) as (vs & Values & Reach).
  inversion Values as [|? x ? tail A Rest]; subst. inversion Rest as [|? y ? out B Done]; subst.
  inversion Done; subst.
  cbv beta delta [primitive]. intros G z k.
  unfold conversion. fold test. rewrite Kind.
  assert (Step : forall x y, k [RVal x;RVal y] =
    L.extremum (String.eqb name "std::max") x y (fun v => ret (RVal v))).
  { intros. unfold k. cbn [T.library_function]. fold test. rewrite Kind. reflexivity. }
  cbn [map T.library_function] in Reach. fold test in Reach. rewrite Kind in Reach.
  destruct ts as [|[t|] [|u us]]; try solve [
    exists [x;y]; split; [now apply unconverted|split; [now apply all_orders,unconverted|]];
    cbn [map]; rewrite Step; exact Reach].
  pose proof (admissible prior _ _ _ _ _ Start Reach Construct) as Safe.
  cbv beta iota delta [L.sequel L.read L.done L.given] in Safe,Reach.
  destruct (coerce kernel_layout conversion_depth t x) as [v|] eqn:First;
    [|exact (False_rect _ (Safe eq_refl))].
  destruct (coerce kernel_layout conversion_depth t y) as [w|] eqn:Second;
    [|exact (False_rect _ (Safe eq_refl))].
  assert (Prep : Forall2 (prepared (coerce kernel_layout conversion_depth t)) [a;b] [v;w]).
  { constructor; [exists x; now split|]. constructor; [exists y; now split|constructor]. }
  exists [v;w]. split; [exact Prep|]. split; [now apply all_orders|].
  cbn [map]. rewrite Step. exact Reach.
Qed.

Local Lemma overflow : forall prior i sigma pi es name ts a b d ret,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  (name = "__builtin_add_overflow" \/ name = "__builtin_sub_overflow" \/ name = "__builtin_mul_overflow") ->
  NativeUnrTarget.path H s es
    (Within point (run (T.library_function kernel_layout name ts [a;b;d] ret))) ->
  primitive name ts [a;b;d] ret es prior i sigma pi.
Proof.
  intros prior i sigma pi es name ts a b d ret H s Start Kind Path.
  set (k := fun rs => T.library_function kernel_layout name [] rs ret).
  assert (Step : T.library_function kernel_layout name ts [a;b;d] ret = serial [a;b;d] k)
    by (unfold k; destruct Kind as [->|[->| ->]]; reflexivity).
  rewrite Step in Path.
  destruct (acquired prior _ _ _ [a;b;d] _ k Start Path) as (vs & Values & Reach).
  assert (Simple : conversion name ts = Some) by (destruct Kind as [->|[->| ->]]; reflexivity).
  exists vs. rewrite Simple. exact (conj (unconverted _ _ Values)
    (conj (all_orders _ _ _ (unconverted _ _ Values) k) Reach)).
Qed.
End Here.

Definition initialized prior i sigma pi es (u : stage point) :=
  match u with
  | Within _ (E,(rho,PRunning c K own h)) =>
      forall name ts rs ret, 2 <= List.length rs ->
      c = T.library_function kernel_layout name ts rs ret ->
      (name = "std::swap" /\ exists p q, rs = [RLoc p;RLoc q]) \/
      primitive E rho K own h name ts rs ret es prior i sigma pi
  | _ => True
  end.

Theorem by_value : forall prior f i sigma pi es u,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets f s -> NativeUnrTarget.path H s es u ->
  initialized prior i sigma pi es u.
Proof.
  intros prior f i sigma pi es [|[E [rho [cmd K own h| | |]]]] H s Begin Path; try exact I.
  intros name ts rs ret Many ->.
  destruct (original prior _ _ Begin) as (j & Read & Sym & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite NativeUnrAnswering.symbol_answered in Sym. subst f.
  pose proof (admissible _ _ _ _ _ prior _ _ _ _ _ Begin Path Library) as Safe.
  destruct rs as [|a [|b [|d [|e tail]]]]; cbn [List.length] in Many; try lia.
  - cbn [T.library_function] in Safe.
    destruct (String.eqb name "std::min" || String.eqb name "std::max") eqn:Kind.
    { right. exact (extrema _ _ _ _ _ prior _ _ _ _ _ _ _ _ _ Begin Kind Path). }
    destruct (String.eqb_spec name "std::swap") as [->|]; [|exact (False_rect _ (Safe eq_refl))].
    left. split; [reflexivity|]. destruct a,b;
      first [exact (False_rect _ (Safe eq_refl))|do 2 eexists; reflexivity].
  - right. eapply overflow; [exact Begin| |exact Path].
    cbn [T.library_function] in Safe.
    destruct (String.eqb_spec name "__builtin_add_overflow") as [->|]; [now left|].
    destruct (String.eqb_spec name "__builtin_sub_overflow") as [->|]; [now right; left|].
    destruct (String.eqb_spec name "__builtin_mul_overflow") as [->|]; [now right; right|].
    exact (False_rect _ (Safe eq_refl)).
  - exact (False_rect _ (Safe eq_refl)).
Qed.
