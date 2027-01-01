(* In ordered_table.hpp the reads of the arguments of a recursive
   call run on one heap. A parameter pack contributes its arguments
   at its own position. No operand allocates or asks the comparator. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxParser NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeCxxOperands NativeCxxOrder NativeUnrTarget NativeUnrAdaptive NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableProjection NativeUnrSpecialSource NativeUnrTablePicks.
From CppL Require NativeUnrTableLibrary NativeUnrTableSource NativeUnrCallCoverage
  NativeCxxOrderBridge NativeUnrComparatorArguments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrTableLibrary.
Module T := NativeUnrTableSource.
Module C := NativeUnrCallCoverage.
Module R := NativeUnrComparatorArguments.
Local Abbreviation to_client := (walk segment event segment_step).
Local Abbreviation in_text E w ctx c sigma cmd K h :=
  (AtText E w ctx (InTable c sigma (TRunning cmd K h))).
Local Abbreviation access := (NativeUnrTarget.Action Access).
Local Abbreviation evaluate b I := (T.eval kernel_names b I (T.kernel_ops b I)).
Local Abbreviation arguments b I := (T.eval_args kernel_names b I (T.kernel_ops b I)).

Definition unit_at b I sc env e : L.tprog (list hrv) :=
  match e with
  | EExpand (ECall (EId _ _) [EId x _]) =>
      match assoc x env with Some (T.BPack rs) => L.done rs | _ => L.fault Control end
  | _ => L.sequel (evaluate b I sc env e) (fun r => L.done [r])
  end.

Local Opaque T.eval kernel_names.
Local Lemma split_args : forall b I sc env e args k,
  arguments b I sc env (e :: args) k =
  unit_at b I sc env e (fun rs => arguments b I sc env args (fun qs => k (rs ++ qs))).
Proof.
  intros b I sc env e args k. destruct e; try reflexivity.
  match goal with
  | |- context [EExpand ?x] => destruct x; try reflexivity
  end.
  match goal with
  | |- context [ECall ?x ?xs] => destruct x; try reflexivity;
    destruct xs as [|a [|v xs]]; try reflexivity; destruct a; try reflexivity
  end.
  cbn [T.eval_args unit_at]. destruct (assoc _ env) as [v|]; [destruct v|]; reflexivity.
Qed.

Local Transparent T.eval kernel_names.

(* Use the source evaluator's indexing. Each position in the chosen order
   executes the corresponding argument and keeps its result with it. *)
Local Definition found (got : list (nat * list hrv)) i :=
  match find (fun pair => Nat.eqb (fst pair) i) got with
  | Some (_,rs) => rs | None => [] end.
Local Lemma restored : forall values got, Permutation got (indexed 0 values) ->
  map (found got) (seq 0 (List.length values)) = values.
Proof.
  intros values got Perm. rewrite <- (indexed_first _ values 0), map_map.
  rewrite <- (NativeCxxOrderBridge.indexed_second _ values 0) at 2.
  apply map_ext_in. intros [i xs] At. cbn [fst snd]. unfold found.
  destruct (find _ got) as [[j ys]|] eqn:Pick.
  - apply find_some in Pick as [InGot Same]. cbn [fst] in Same.
    apply Nat.eqb_eq in Same. subst j.
    apply (Permutation_in _ Perm), indexed_in in InGot.
    apply indexed_in in At. destruct At as [_ A],InGot as [_ B]. congruence.
  - pose proof (find_none _ _ Pick (i,xs) (Permutation_in _ (Permutation_sym Perm) At)) as Bad.
    cbn [fst] in Bad. now rewrite Nat.eqb_refl in Bad.
Qed.

Section Group.
Variable b : bool.
Variable I : instance.
Variable sc : scope.
Variable env : T.benv.
Fixpoint each (order : list (nat * expr)) (k : list (nat * list hrv) -> tcommand) : tcommand :=
  match order with
  | [] => k []
  | (i,e) :: rest => unit_at b I sc env e (fun rs => each rest (fun got => k ((i,rs)::got)))
  end.
Definition arranged n order k := each order (fun got => k (List.concat (map (found got) (seq 0 n)))).

(* A read may take more than one step, for example to follow a child
   and fetch its pointer. Keep all those steps in their original order. *)
Record sample := Sample { term : expr; part : list hrv; count : nat; notes : list note }.
Local Definition replay E h s := forall k K,
  truns E kernel_special (TRunning (unit_at b I sc env (term s) k) K h)
    (List.repeat access (count s)) (notes s) (TRunning (k (part s)) K h).
Local Definition events xs := flat_map (fun s => List.repeat access (count s)) xs.

Local Lemma original : forall E w ctx c sigma h K t r args es k,
  Forall (fun e => R.reads_only (unit_at b I sc env e)) args ->
  to_client (in_text E w ctx c sigma (arguments b I sc env args k) K h) es (AtClient t r) ->
  exists xs, map term xs = args /\ Forall (replay E h) xs /\
    truns E kernel_special (TRunning (arguments b I sc env args k) K h)
      (events xs) (flat_map notes xs) (TRunning (k (flat_map part xs)) K h).
Proof.
  intros E w ctx c sigma h K t r args es k Reads. revert es k.
  induction Reads as [|e args Read Tail IH]; intros es k Path.
  - exists []. repeat constructor.
  - rewrite split_args in Path |- *.
    destruct (Read E w ctx c sigma (fun rs => arguments b I sc env args (fun qs => k (rs ++ qs)))
      K h t r es Path) as (rs & n & ns & fs & _ & Next & One).
    destruct (IH fs (fun qs => k (rs ++ qs)) Next) as (xs & Eq & All & More).
    exists (Sample e rs n ns :: xs). split; [cbn [map term]; now rewrite Eq|].
    split; [constructor; assumption|]. exact (truns_trans _ _ _ _ _ _ _ _ _ (One _ K) More).
Qed.

Local Definition slot_of (u : nat * sample) := (fst u,term (snd u)).
Local Definition result_of (u : nat * sample) := (fst u,part (snd u)).
Local Lemma number_samples : forall xs i,
  map slot_of (indexed i xs) = indexed i (map term xs) /\
  map result_of (indexed i xs) = indexed i (map part xs).
Proof.
  intros xs. induction xs as [|x xs IH]; intros i; [split; reflexivity|].
  destruct (IH (S i)) as [Left Right]. cbn [indexed map]. rewrite Left,Right. now split.
Qed.
Local Lemma scheduled : forall E h K ps k,
  Forall (replay E h) (map snd ps) ->
  truns E kernel_special (TRunning (each (map slot_of ps) k) K h)
    (events (map snd ps)) (flat_map notes (map snd ps))
    (TRunning (k (map result_of ps)) K h).
Proof.
  intros E h K ps. induction ps as [|[i x] ps IH]; intros k All; [constructor|].
  inversion All as [|? ? One Rest]; subst.
  exact (truns_trans _ _ _ _ _ _ _ _ _
    (One (fun rs => each (map slot_of ps) (fun got => k ((i,rs)::got))) K)
    (IH (fun got => k ((i,part x)::got)) Rest)).
Qed.

Local Lemma repeated : forall xs,
  events xs = List.repeat access (List.length (events xs)).
Proof.
  intros xs. induction xs as [|x xs IH]; [reflexivity|].
  change (List.repeat access (count x) ++ events xs =
    List.repeat access (List.length (List.repeat access (count x) ++ events xs))).
  rewrite length_app, repeat_length, List.repeat_app. now rewrite <- IH.
Qed.

Local Lemma any_order : forall E h K xs k order,
  Forall (replay E h) xs -> Permutation order (indexed 0 (map term xs)) ->
  exists ns, Permutation ns (flat_map notes xs) /\
    truns E kernel_special (TRunning (arranged (List.length xs) order k) K h)
      (events xs) ns (TRunning (k (flat_map part xs)) K h).
Proof.
  intros E h K xs k order All Chosen.
  destruct (number_samples xs 0) as [Terms Values]. rewrite <- Terms in Chosen.
  destruct (Permutation_map_inv slot_of _ Chosen) as (ps & -> & Perm).
  pose proof (Permutation_map snd (Permutation_sym Perm)) as Same.
  rewrite NativeCxxOrderBridge.indexed_second in Same.
  assert (Ready : Forall (replay E h) (map snd ps)).
  { apply Forall_forall. intros s At. exact (proj1 (Forall_forall _ _) All _
      (Permutation_in _ Same At)). }
  exists (flat_map notes (map snd ps)). split; [now apply Permutation_flat_map|].
  pose proof (scheduled E h K ps (fun got => k (List.concat (map (found got) (seq 0 (List.length xs)))))
    Ready) as Steps.
  pose proof (Permutation_map result_of (Permutation_sym Perm)) as Rs. rewrite Values in Rs.
  pose proof (restored _ _ Rs) as Back. rewrite length_map in Back.
  cbv beta in Steps. rewrite Back, <- flat_map_concat_map in Steps.
  assert (Size : List.length (events (map snd ps)) = List.length (events xs)).
  { apply Permutation_length. unfold events. now apply Permutation_flat_map. }
  rewrite (repeated (map snd ps)),Size, <- (repeated xs) in Steps. exact Steps.
Qed.
End Group.

Section Sites.
Variable b : bool.
Variable I : instance.
Variable sc : scope.
Variable env : T.benv.
Local Abbreviation pure e := (R.reads_only (evaluate b I sc env e)).

Local Lemma arrow : forall x field, pure (EId x []) ->
  pure (EArrow (EId x []) field).
Proof.
  intros * Name. cbn [T.eval]. apply R.next_read; [exact Name|].
  intro; apply R.next_read; [apply R.locations|].
  intro; apply R.next_read; [apply R.pointed_read|intro; apply R.projected].
Qed.
Local Lemma member : forall e f, pure e -> pure (EMember e f).
Proof. intros * Arg. cbn [T.eval]. apply R.next_read; [exact Arg|apply R.projected]. Qed.
Local Lemma address : forall e, pure e -> pure (EUn UAddr e).
Proof.
  intros * Arg. cbn [T.eval]. apply R.next_read; [exact Arg|].
  intros [v|l|l]; try apply R.failed_read. destruct l; first [apply R.value_read|apply R.failed_read].
Qed.
Local Lemma pointer : forall e, pure e -> pure (ECall (EMember e "get") []).
Proof.
  intros * Arg. change (R.reads_only (L.sequel (evaluate b I sc env e) L.get)).
  apply R.next_read; [exact Arg|]. intro. unfold L.get. apply R.next_read; [apply R.locations|].
  intro v. repeat match goal with
    | |- context [match ?r with _ => _ end] => destruct r
  end; first [apply R.value_read|apply R.failed_read].
Qed.
Local Lemma forwarded : forall x ts, pure (ECall (EId "std::forward" ts) [EId x []]).
Proof.
  intros x ts. cbn [T.eval]. destruct (assoc x env) as [v|]; [destruct v|];
    first [apply R.value_read|apply R.failed_read].
Qed.
Local Lemma pack : forall f ts x ys,
  R.reads_only (unit_at b I sc env (EExpand (ECall (EId f ts) [EId x ys]))).
Proof.
  intros f ts x ys. cbn [unit_at]. destruct (assoc x env) as [v|]; [destruct v|];
    first [apply R.value_read|apply R.failed_read].
Qed.

Local Definition pieces e :=
  match e with
  | ECall head ((_::_::_) as args) => match C.number head with Some _ => args | None => [] end
  | _ => [] end.
Local Definition sites :=
  flat_map (fun row => if String.eqb (fn_file (snd row)) T.table_text
    then flat_map pieces (C.text (snd row)) else []) kernel_functions.

Local Ltac checked :=
  lazymatch goal with
  | |- R.reads_only (_ (EMember _ _)) => apply member; checked
  | |- R.reads_only (_ (EArrow _ _)) => apply arrow; checked
  | |- R.reads_only (_ (ECall (EMember _ _) _)) => apply pointer; checked
  | |- R.reads_only (_ (ECall (EId _ _) _)) => apply forwarded
  | |- R.reads_only (_ (EUn UAddr _)) => apply address; checked
  | |- R.reads_only (_ (EId _ _)) => apply R.named
  | |- R.reads_only (_ ENull) => apply R.value_read
  end.
Local Lemma all_checked : Forall (fun e => R.reads_only (unit_at b I sc env e)) sites.
Proof.
  let calls := eval vm_compute in sites in
    change (Forall (fun e => R.reads_only (unit_at b I sc env e)) calls).
  repeat apply Forall_cons; try apply Forall_nil.
  all: lazymatch goal with
    | |- R.reads_only (_ (EExpand _)) => apply pack
    | |- R.reads_only (_ ?e) =>
      change (R.reads_only (L.sequel (evaluate b I sc env e) (fun r => L.done [r])));
      apply R.next_read; [checked|intro; apply R.value_read]
    end.
Qed.
Local Lemma from_member : forall j body head args id, In (j,body) kernel_functions ->
  fn_file body = T.table_text -> In (ECall head args) (C.text body) ->
  C.number head = Some id -> 2 <= List.length args ->
  Forall (fun e => R.reads_only (unit_at b I sc env e)) args.
Proof.
  intros j body head [|x [|y args]] id Fn File At Id Many; try solve [cbn [List.length] in Many; lia].
  apply Forall_forall. intros e InArgs. apply (proj1 (Forall_forall _ _) all_checked).
  apply in_flat_map. exists (j,body). split; [exact Fn|].
  cbn [snd]. rewrite File,String.eqb_refl. apply in_flat_map.
  exists (ECall head (x::y::args)). split; [exact At|]. cbn [pieces]. now rewrite Id.
Qed.
End Sites.

From CppL Require Import NativeSourceOctets NativeUnrMachine NativeUnrAnswering NativeUnrSortedHost
  NativeUnrTableRouting NativeUnrTableSorted.
From CppL Require NativeUnrIntegratedExecution.
Local Abbreviation node_at rho b E w ctx c sigma x a rs u :=
  (Within point (rho,(A.Point (b,AtText E w ctx (InTable c sigma x)) a rs u,0))).

(* Include the lists consumed directly by make_unique, before allocation,
   and those handed to a recursive member call. No caller precondition
   about what the table's operands denote is needed. *)
Theorem every_order : forall f s es rho b E w ctx c sigma h cmd K a rs u n,
  let node := Within point (rho,(A.Point (b,in_text E w ctx c sigma cmd K h) a rs u,n)) in
  start sorted_table source_octets f s -> NativeUnrTarget.path sorted_table s es node ->
  forall j body head args id batch I sc env k, In (j,body) kernel_functions ->
  fn_file body = T.table_text -> In (ECall head args) (C.text body) ->
  C.number head = Some id -> 2 <= List.length args ->
  cmd = arguments batch I sc env args k ->
  exists values m ns,
    let target := TRunning (k values) K h in let gs := List.repeat access m in
    let result := node_at (R.moved rho gs) b E w ctx c sigma target a rs u in
    truns E kernel_special (TRunning cmd K h) gs ns target /\
    NativeUnrTarget.path sorted_table s (es ++ gs) result /\
    forall order, Permutation order (indexed 0 args) ->
      let start_cmd := arranged batch I sc env (List.length args) order k in
      exists ms, Permutation ms ns /\
        truns E kernel_special (TRunning start_cmd K h) gs ms target /\
        NativeUnrTarget.path sorted_table
          (node_at rho b E w ctx c sigma (TRunning start_cmd K h) a rs u) gs result.
Proof.
  intros f s es rho b E w ctx c sigma h cmd K a rs u n node St Path.
  destruct (R.returns_to_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ St Path)
    as (Eq & Live & t & r & trace & End). subst n. unfold node in *; clear node.
  intros j body head args id batch I sc env k Fn File Site Id Many Shape. subst cmd.
  pose proof (from_member batch I sc env _ _ _ _ _ Fn File Site Id Many) as Read.
  destruct (original batch I sc env E w ctx c sigma h K t r args trace k Read End) as (xs & <- & All & Run).
  rewrite (repeated xs) in Run.
  assert (Only : Forall (eq access) (List.repeat access (List.length (events xs)))).
  { generalize (List.length (events xs)). intro m. clear. induction m; constructor; auto. }
  exists (flat_map part xs),(List.length (events xs)),(flat_map notes xs).
  split; [exact Run|]. split.
  - pose proof (R.through _ _ _ _ _ Run rho b w ctx c sigma a rs u _ _ _ eq_refl Only Live) as More.
    exact (NativeUnrIntegratedExecution.through _ _ _ _ _ _ Path More).
  - intros order Perm. rewrite length_map.
    destruct (any_order batch I sc env E h K xs k order All Perm) as (ms & Same & Chosen).
    rewrite (repeated xs) in Chosen.
    exists ms. split; [exact Same|]. split; [exact Chosen|].
    exact (R.through _ _ _ _ _ Chosen rho b w ctx c sigma a rs u _ _ _ eq_refl Only Live).
Qed.
