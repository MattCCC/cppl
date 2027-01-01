(* The unstarred overflow operands are names and address formation.
   Expose a complete unit per argument, including its value read.
   An output is allowed to be the very place that supplies an input. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder
  NativeCxxOrderBridge NativeCxxTyping NativeCxxParser NativeKernelProgram NativeKernelSourceDispatch
  NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrRun NativeUnrAnswering NativeUnrAdaptive NativeUnrBufferMachine NativeUnrBufferHost
  NativeUnrBufferEndpoint NativeUnrIntegrated NativeUnrIntegratedOrder NativeUnrCallCoverage.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrOrder NativeUnrPrimitiveReads
  NativeUnrEveryPlatform.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module O := NativeUnrOrder.
Module R := NativeUnrPrimitiveReads.
Local Abbreviation eval := (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks).
Local Abbreviation unit_at sc ls e :=
  (T.operand_of e (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls e)
     (eval sc ls e)).
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation live E rho c K own h := ((E,(rho,PRunning c K own h)) : point).

Definition builtin name :=
  String.eqb name "__builtin_add_overflow" ||
  String.eqb name "__builtin_sub_overflow" ||
  String.eqb name "__builtin_mul_overflow".
Definition bare_name x :=
  negb (String.eqb x "std::is_same_v" || member_of x (reference_fields kernel_tables)).
Local Definition checked e :=
  match e with
  | ECall (EId name _) ((EId _ _ :: _) as es) =>
      if builtin name then
        match es with
        | [EId x [];EId y [];EUn UAddr (EId z [])] =>
            bare_name x && bare_name y && bare_name z
        | _ => false end
      else true
  | _ => true end.
Local Lemma all_checked :
  forallb (fun row => forallb checked (NativeUnrCallCoverage.text (snd row))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Definition instant u r := L.act u = L.done r.
Definition simple u := (exists r, instant u r) \/ exists op, L.act u = L.fault op.
Local Lemma named : forall x sc ls, bare_name x = true ->
  simple (unit_at sc ls (EId x [])) /\
  simple (unit_at sc ls (EUn UAddr (EId x []))).
Proof.
  intros x sc ls Check. unfold bare_name in Check.
  apply negb_true_iff in Check. apply orb_false_iff in Check as [NotType Plain].
  unfold simple,instant. cbn [L.act T.operand_of T.eval]. rewrite NotType.
  unfold T.variable_named. rewrite Plain.
  repeat match goal with
    | |- context [match ?r with _ => _ end] => destruct r
  end; split; first [left; eexists; reflexivity | right; eexists; reflexivity].
Qed.

Local Lemma ready : forall ws, Forall simple ws -> forall (k : list rv -> L.prog rv) ret,
  (forall op, L.in_turn ws k ret <> Stuck op) -> exists rs, Forall2 instant ws rs.
Proof.
  intros ws Steps. induction Steps as [|w ws [[r Good]|[op Bad]] Rest IH]; intros k ret Safe.
  - exists []. constructor.
  - cbn [L.in_turn L.sequel] in Safe. rewrite Good in Safe.
    destruct (IH (fun rs => k (r::rs)) ret Safe) as [rs G].
    exists (r::rs). now constructor.
  - cbn [L.in_turn L.sequel] in Safe. rewrite Bad in Safe. exact (False_rect _ (Safe _ eq_refl)).
Qed.

Local Lemma given : forall ws rs, Forall2 instant ws rs -> Forall2 O.gives ws rs.
Proof.
  intros ws rs Values. induction Values as [|u r ws rs Eq Rest IH]; constructor; [|exact IH].
  intro z. rewrite Eq. reflexivity.
Qed.

(* Split the group at its first position. All the remaining positions
   meet the existing one-working-operand theorem with no steps. *)
Local Lemma raw : forall ws rs, Forall2 instant ws rs ->
  forall order, Permutation order (indexed 0 ws) -> forall (k : list rv -> L.prog rv) ret,
  O.arrangement ws order k ret = k rs ret.
Proof.
  intros ws rs Values order Perm k ret. destruct Values as [|u r ws rs Same Rest].
  - symmetry in Perm. apply Permutation_nil in Perm. now subst.
  - destruct (O.each_arranged rv [] u ws [] rs order (Forall2_nil _) (given _ _ Rest) Perm k)
      as (H & Takes & Returns).
    cbn [app] in Takes. unfold O.arrangement. rewrite (Takes ret),Same. exact (Returns ret r).
Qed.

(* Read the result at the point where its expression is evaluated. *)
Definition eager (x : nat * L.operand) :=
  (fst x, L.Operand (L.kind (snd x)) false false
    (L.sequel (L.act (snd x)) (fun r => L.act (R.reading Some r)))).

Local Lemma indexed_read : forall ws rs order, Forall2 instant ws rs ->
  Permutation order (indexed 0 ws) ->
  Permutation (O.noted rs order) (indexed 0 rs) /\
  @L.each rv (map eager order) = @L.each rv (map (R.read_at Some) (O.noted rs order)).
Proof.
  intros ws rs order Values Perm. split.
  - unfold O.noted. eapply Permutation_trans; [exact (Permutation_map _ Perm)|].
    replace (map (fun x : nat * L.operand => (fst x,O.table rs (fst x))) (indexed 0 ws))
      with (indexed 0 rs); [apply Permutation_refl|].
    change (indexed 0 rs =
      map (fun x => (fun i => (i,O.table rs i)) (fst x)) (indexed 0 ws)).
    rewrite <- map_map,indexed_first,(Forall2_length Values),<- (indexed_first rv rs 0),map_map.
    rewrite <- (map_id (indexed 0 rs)) at 1.
    apply map_ext_in. intros [i r] Member.
    apply indexed_in in Member as [_ At]. rewrite Nat.sub_0_r in At.
    cbn [fst]. now rewrite (O.table_at _ _ _ At).
  - assert (Good : Forall (fun x => instant (snd x) (O.table rs (fst x))) order).
    { apply Forall_forall. intros [i u] Member.
      pose proof (Permutation_in _ Perm Member) as Here.
      apply indexed_in in Here as [_ At]. rewrite Nat.sub_0_r in At.
      destruct (O.Forall2_at _ _ _ _ _ Values _ _ At) as (r & Read & One).
      cbn [fst snd]. now rewrite (O.table_at _ _ _ Read). }
    clear - Good. induction Good as [|[i u] p Step Rest IH]; [reflexivity|].
    cbn [fst snd] in Step. unfold O.noted in *. cbn [map].
    change ((fun got (k : list (nat * rv) -> L.prog rv) => L.sequel (L.act (snd (eager (i,u))))
      (fun r => L.each (map eager p) ((i,r)::got) k)) =
      @L.each rv (map (R.read_at Some) (O.noted rs ((i,u)::p)))).
    rewrite IH. unfold eager. cbn [fst snd L.act]. rewrite Step. reflexivity.
Qed.

Definition units sc ls es :=
  T.roles_in (T.drops_self ls) (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls)
    (eval sc ls) es.

(* The lowering drops recursive lambda names. Keep the actual filtered
   list and infer its arity from safety, including in the quiet case. *)
Local Lemma direct : forall n f name ts x tys es sc ls,
  In (n,f) kernel_functions ->
  In (ECall (EId name ts) (EId x tys :: es)) (NativeUnrCallCoverage.text f) -> builtin name = true ->
  let ws := units sc ls (EId x tys :: es) in
  Forall simple ws /\ existsb L.spends ws = false /\
  List.length ws <= 3 /\ (List.length ws = 3 -> L.interfere ws = true).
Proof.
  intros n f name ts x tys es sc ls Fn Call Op ws.
  pose proof (proj1 (forallb_forall _ _) all_checked _ Fn) as Scan.
  pose proof (proj1 (forallb_forall _ _) Scan _ Call) as Valid.
  cbn [checked] in Valid. rewrite Op in Valid.
  repeat match type of Valid with context [match ?r with _ => _ end] =>
    destruct r; try discriminate Valid end.
  apply andb_true_iff in Valid as [First C]. apply andb_true_iff in First as [A B].
  pose proof (proj1 (named _ sc ls A)) as X.
  pose proof (proj1 (named _ sc ls B)) as Y.
  pose proof (proj2 (named _ sc ls C)) as Z.
  unfold ws,units. cbn [T.roles_in].
  repeat match goal with |- context [if T.drops_self ls ?e then _ else _] =>
    destruct (T.drops_self ls e) end;
    (split; [repeat (constructor; [assumption|]); constructor|repeat split; first [reflexivity|cbn [List.length]; lia]]).
Qed.

Local Abbreviation prim name ts := (T.library_function kernel_layout name ts).
Local Lemma arity : forall prior i sigma pi es E rho K own h name ts ws ret,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s -> builtin name = true ->
  Forall simple ws -> existsb L.spends ws = false ->
  List.length ws <= 3 -> (List.length ws = 3 -> L.interfere ws = true) ->
  NativeUnrTarget.path H s es (Within point (live E rho
    (L.operands false ws (prim name ts) ret) K own h)) ->
  L.interfere ws = true /\ exists rs, List.length rs = 3 /\ Forall2 instant ws rs.
Proof.
  intros prior i sigma pi es E rho K own h name ts ws ret H s Start Op Simple Free Size Full Path.
  assert (Safe : forall op, L.in_turn ws (prim name ts) ret <> Stuck op).
  { unfold L.operands in Path. destruct (L.interfere ws) eqn:Asks.
    - rewrite Free in Path.
      destruct (every_order prior _ _ _ _ _ _ _ _ _ rv ws (prim name ts) ret false
        Start Path _ (Permutation_refl _)) as (t & init & label & _ & Begin & _ & Run).
      set (j := ordered_call i t).
      replace (symbol i) with (symbol j) in Begin by (destruct i; reflexivity).
      pose proof (R.admissible _ _ _ _ _ prior _ _ _ _ _ Begin Run) as Safe.
      destruct ws as [|u [|v [|w [|more ws]]]]; try exact Safe. cbn [List.length] in Size. lia.
    - exact (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Path). }
  destruct (ready ws Simple _ _ Safe) as [rs Values].
  rewrite (O.in_turn_given _ _ _ (given _ _ Values)) in Safe.
  assert (Length : List.length rs = 3).
  { rewrite (Forall2_length Values) in Size.
    unfold builtin in Op. apply orb_true_iff in Op as [Op|Op]; [apply orb_true_iff in Op as [Op|Op]|];
      apply String.eqb_eq in Op; subst name;
      destruct rs as [|a [|b [|c [|d rest]]]]; first [reflexivity|exact (False_rect _ (Safe Library eq_refl))|
        cbn [List.length] in Size; lia]. }
  split; [apply Full; now rewrite (Forall2_length Values)|]. exists rs. now split.
Qed.

Definition collected order n name ret :=
  L.each (map eager order) [] (fun got _ =>
    match gathered n 0 got with
    | Some args => prim name [] args ret
    | None => Stuck Control end) Return.

Definition supplied prior i es u :=
  forall E rho K own h n f name ts x tys rest sc ls types ret,
    In (n,f) kernel_functions ->
    In (ECall (EId name ts) (EId x tys :: rest)) (NativeUnrCallCoverage.text f) ->
    builtin name = true ->
    let ws := units sc ls (EId x tys :: rest) in
    u = Within point (live E rho (L.operands false ws (prim name types) ret) K own h) ->
    exists rs, List.length rs = 3 /\ Forall2 instant ws rs /\
    forall order, Permutation order (indexed 0 ws) ->
    exists t init label, let j := ordered_call i t in let s := launch j init label in
      let F := turning E t in let y := ticked h in let H := integrated prior in
      let trace := es ++ [Tick] in
      let at_call := O.arrangement ws order (prim name types) ret in
      (forall m, m <> next (client h) -> t m = turn (environment i) m) /\
      start H source_octets (symbol i) s /\
      completes H (NativeUnrEveryPlatform.answered j label) s /\
      NativeUnrTarget.path H s trace (Within point (live F rho at_call K own y)) /\
      exists vs,
        let reads := flat_map R.accesses rs in
        let last := live F rho (prim name [] (map RVal vs) ret) K own y in
        Forall2 (R.prepared F rho K own y Some) rs vs /\
        walk point event stepP (live F rho (collected order (List.length ws) name ret) K own y) reads last /\
        NativeUnrTarget.path H s (trace ++ reads) (Within point last).

Theorem early : forall prior f i sigma pi es u,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets f s -> NativeUnrTarget.path H s es u -> supplied prior i es u.
Proof.
  intros prior f i sigma pi es u H s Start Path E rho K own h n g name ts x tys rest sc ls types ret
    Fn Call Op ws ->.
  destruct (NativeUnrIntegrated.original prior _ _ Start) as (j & Read & Sym & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite NativeUnrAnswering.symbol_answered in Sym. subst f.
  destruct (direct _ _ _ _ _ _ _ sc ls Fn Call Op) as (Simple & Free & Size & Full).
  fold ws in Simple,Free,Size,Full.
  destruct (arity prior _ _ _ _ _ _ _ _ _ name types ws ret Start Op Simple Free Size Full Path)
    as (Ask & rs & Length & Values).
  exists rs. split; [exact Length|]. split; [exact Values|]. intros order Perm.
  unfold L.operands in Path. rewrite Ask,Free in Path.
  destruct (every_order prior _ _ _ _ _ _ _ _ _ rv ws (prim name types) ret false Start Path order Perm)
    as (t & init & label & Keep & Begin & Done & Walk).
  exists t,init,label. cbv zeta.
  split; [intros m Diff; apply Keep; now right|]. split; [exact Begin|].
  split; [exact Done|]. split; [exact Walk|].
  cbn iota in Walk. rewrite (raw _ _ Values order Perm) in Walk.
  pose proof (R.by_value prior _ _ _ _ _ _ Begin Walk) as Read.
  specialize (Read name types rs ret ltac:(lia) eq_refl).
  destruct Read as [[_ (p & q & Bad)]|(vs & Prepared & Run & End)];
    [subst rs; discriminate|].
  assert (Typed : R.conversion name types = Some).
  { unfold builtin in Op. apply orb_true_iff in Op as [Op|Op]; [apply orb_true_iff in Op as [Op|Op]|];
      apply String.eqb_eq in Op; subst name; reflexivity. }
  rewrite Typed in Prepared,Run.
  exists vs. split; [exact Prepared|]. split; [|exact End].
  destruct (indexed_read _ _ _ Values Perm) as [Names Early].
  unfold collected. rewrite Early,(Forall2_length Values). exact (Run _ Names).
Qed.
