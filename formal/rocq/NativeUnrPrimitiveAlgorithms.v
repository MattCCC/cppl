(* A merge has two named input ranges, one output expression and a
   captureless comparator. The variant visitor carries references.
   Lambda instances are code for the alternatives, not extra arguments. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder
  NativeCxxOrderBridge NativeCxxTyping NativeCxxParser NativeKernelProgram NativeKernelSourceDispatch
  NativeKernelCallSites NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrRun NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferClient
  NativeUnrBufferEndpoint NativeUnrIntegrated NativeUnrCallCoverage NativeUnrPublishedHeap.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrOrder NativeCxxUnits NativeUnrEveryPlatform
  NativeUnrPrimitiveReads NativeUnrPrimitiveOperands NativeUnrPrimitiveGuard NativeUnrPrimitiveMaximum
  NativeUnrPrimitiveReferences NativeUnrBufferAccessVisit NativeUnrSpecialCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module O := NativeUnrOrder.
Module R := NativeUnrPrimitiveReads.
Module P := NativeUnrPrimitiveOperands.
Module G := NativeUnrPrimitiveGuard.
Module V := NativeUnrBufferAccessVisit.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation live E rho c K own h := ((E,(rho,PRunning c K own h)) : point).
Local Abbreviation run E rho c K own h := (Within point (live E rho c K own h)).
Local Abbreviation evaluate := (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks).
Local Abbreviation access := (NativeUnrTarget.Action Access).

Local Definition input sc ls e := T.operand_of e
  (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls e) (evaluate sc ls e).
Definition left_range := EId "left_factors" [].
Definition right_range := EId "right_factors" [].
Definition ranges sc ls :=
  [input sc ls left_range;input sc ls right_range;input sc ls V.output_iterator].

(* Once the two input names are evaluated without any action, the
   original evaluator and each order have the exact same continuation
   on the output expression, even if it fails. *)
Local Lemma three : forall a b c x y (k : list rv -> L.prog rv) ret order,
  P.instant a x -> P.instant b y ->
  Permutation order (indexed 0 [a;b;c]) ->
  O.arrangement [a;b;c] order k ret = L.act c (fun r => k [x;y;r] ret).
Proof.
  intros a b c x y k ret order A B Perm.
  destruct (each_order_chosen _ _ _ Perm) as [n Chosen].
  rewrite indexed_length in Chosen. subst order. unfold P.instant in A,B.
  assert (First : n mod 3 = 0 \/ n mod 3 = 1 \/ n mod 3 = 2)
    by (pose proof (Nat.mod_upper_bound n 3 ltac:(discriminate)); lia).
  assert (Second : (n / 3) mod 2 = 0 \/ (n / 3) mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound (n / 3) 2 ltac:(discriminate)); lia).
  unfold O.arrangement. cbn [List.length ordered indexed].
  destruct First as [->|[->| ->]]; destruct Second as [->| ->];
    cbn [taken_out]; rewrite ?Nat.mod_1_r; cbn [taken_out L.each L.sequel]; rewrite A,B; reflexivity.
Qed.

Local Lemma split_orders : forall A before after,
  @L.each A (before ++ after) =
    (fun got k => L.each before got (fun found => L.each after found k)).
Proof.
  intros A before. induction before as [|[n u] xs IH]; intros after; [reflexivity|].
  cbn [L.each app]. rewrite IH. reflexivity.
Qed.

Definition merged fn rs :=
  match rs with
  | [x;y;z] => L.merge (V.compare_at fn) x y z
  | _ => L.fault Control end.
Definition merge_call sc ls ps body :=
  L.sequel (evaluate sc ls left_range) (fun x =>
  L.sequel (evaluate sc ls right_range) (fun y =>
  L.sequel (evaluate sc ls V.output_iterator) (fun z =>
  L.merge (V.compare_at (V.comparator sc ls ps body)) x y z))).

Definition chosen before after fn :=
  L.each before [] (fun got =>
    L.sequel (L.done fn) (fun comparator =>
      L.each after got (fun results =>
        match gathered 3 0 results with
        | Some args => merged comparator args
        | None => L.fault Control end))).

Local Lemma comparator_at : forall ws before after fn,
  List.length ws = 3 ->
  chosen before after fn = O.arrangement ws (before ++ after) (merged fn).
Proof. intros. unfold chosen,O.arrangement. rewrite H,split_orders. reflexivity. Qed.

Local Lemma arbitrary : forall sc ls ps body ret,
  (forall op, merge_call sc ls ps body ret <> Stuck op) ->
  forall before after, Permutation (before ++ after) (indexed 0 (ranges sc ls)) ->
  merge_call sc ls ps body ret = chosen before after (V.comparator sc ls ps body) ret.
Proof.
  intros sc ls ps body ret Safe before after Perm.
  assert (Allowed : forall v, L.in_turn [input sc ls left_range;input sc ls right_range]
    (fun rs => match rs with
      | [a;b] => L.sequel (evaluate sc ls V.output_iterator)
          (fun r => L.merge (V.compare_at (V.comparator sc ls ps body)) a b r)
      | _ => L.fault Control end) ret <> Stuck v) by exact Safe.
  assert (Simple : Forall P.simple [input sc ls left_range;input sc ls right_range]).
  { constructor; [exact (proj1 (P.named "left_factors" sc ls eq_refl))|].
    constructor; [exact (proj1 (P.named "right_factors" sc ls eq_refl))|constructor]. }
  destruct (P.ready _ Simple _ _ Allowed) as (rs & Ready).
  rewrite (comparator_at (ranges sc ls) _ _ _ eq_refl).
  inversion Ready as [|a x aa xx A Tail]; subst.
  inversion Tail as [|b y bb yy B Last]; subst. inversion Last; subst.
  rewrite (three _ _ _ _ _ _ _ _ A B Perm).
  change (L.in_turn [input sc ls left_range;input sc ls right_range]
    (fun rs => match rs with
      | [a;b] => L.sequel (evaluate sc ls V.output_iterator)
          (fun r => L.merge (V.compare_at (V.comparator sc ls ps body)) a b r)
      | _ => L.fault Control end) ret = L.act (input sc ls V.output_iterator)
      (fun r => merged (V.comparator sc ls ps body) [x;y;r] ret)).
  rewrite (O.in_turn_given _ _ _ (P.given _ _ Ready)). reflexivity.
Qed.

Definition visitor e :=
  match e with ELambda _ [p] _ _ => is_reference (par_type p) | _ => false end.
Definition shape e :=
  match e with
  | ECall (EId "std::visit" _) es =>
      match es with _::fs => forallb visitor fs | _ => false end
  | ECall (EId "std::ranges::merge" _) es =>
      match es with [_;_;_;ELambda [] [p;q] _ _] =>
        is_reference (par_type p) && is_reference (par_type q) | _ => false end
  | _ => true end.
Local Lemma all_shapes : forallb (fun row => forallb shape (text (snd row))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Definition instances sc ls fs := map (T.instance kernel_names sc ls) fs.
Definition visitation prior i sigma pi trace u fs :=
  forall sc ls p ret E rho K own h,
  u = run E rho (T.visit_instances (instances sc ls fs) (RLoc p) ret) K own h ->
  exists a cap arg t body rk cl w,
    nth_error fs a = Some (ELambda cap [arg] t body) /\ is_reference (par_type arg) = true /\
    T.lambda_result kernel_names sc t = Some rk /\
    lookup (root p) (memory (client h)) = Some cl /\ current p cl = true /\
    fetch (memory (view kernel_anatomy own h)) p = Some (VAlt a w) /\
    NativeUnrTarget.path (integrated prior) (launch i sigma pi) (trace ++ [access] ++ [access])
      (run E rho (Apply (Lambda false sc rk [arg] body ls)
        [RLoc (extend (generation cl) p (PAlt a))] ret) K own h).

Local Lemma visit : forall prior i sigma pi trace u fs,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s -> NativeUnrTarget.path H s trace u ->
  forallb visitor fs = true -> visitation prior i sigma pi trace u fs.
Proof.
  intros prior i sigma pi trace u fs H s Start Here Good sc ls p ret E rho K own h ->.
  cbn [T.visit_instances L.located L.sequel L.load] in Here.
  destruct (G.value_at prior _ _ _ _ _ _ _ _ _ _ _ Start Here) as (_ & v & Read & _ & Next).
  destruct v; try solve [exfalso; exact (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Next _ eq_refl)].
  unfold instances in Next. rewrite nth_error_map in Next.
  destruct (nth_error fs i0) as [e|] eqn:Found;
    [|exact (False_rect _ (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Next _ eq_refl))].
  cbn [option_map L.sequel L.part] in Next.
  destruct (proj2 (memory_prefix prior _ _ _ _ Start Next)) as (cl & Live & Current & _).
  assert (ReadNext : NativeUnrTarget.path H s ((trace ++ [access]) ++ [access])
    (run E rho (T.instance kernel_names sc ls e (extend (generation cl) p (PAlt i0)) ret) K own h)).
  { assert (Go : forall f, stepP (live E rho (Part p (PAlt i0) f) K own h) =
      Some (access,live E rho (f (extend (generation cl) p (PAlt i0))) K own h)).
    { intro f. unfold stepP, advance, ppace. cbn [fst snd pstep pperform parranges].
      now rewrite Live,Current. }
    exact (proj2 (client_step prior _ _ _ _ _ _ _ Start Next (Go _))). }
  pose proof (proj1 (forallb_forall _ _) Good _ (nth_error_In _ _ Found)) as Reference.
  destruct e; try discriminate Reference. destruct l0 as [|arg [|q more]]; try discriminate Reference.
  unfold T.instance in ReadNext.
  destruct (T.lambda_result kernel_names sc _) as [rk|] eqn:Kind;
    [|exact (False_rect _ (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start ReadNext _ eq_refl))].
  rewrite <- app_assoc in ReadNext. do 8 eexists.
  exact (conj Found (conj Reference (conj Kind (conj Live (conj Current (conj Read ReadNext)))))).
Qed.

(* The call lookup is done before the primitive. Retain the source
   cases for an identifier bound to a local callable or a non-function. *)
Definition dispatch sc ls name args (p : L.prog rv) :=
  match assoc name ls with
  | Some (LFun g) => L.operands false (P.units sc ls args) (T.apply g)
  | Some _ => L.fault Control
  | None => p end.

Definition visitors prior i sigma pi trace u arg fs :=
  (forall sc ls, let call := evaluate sc ls (ECall (EId "std::visit" []) (arg::fs)) in
    let invoke := dispatch sc ls "std::visit" (arg::fs) in
    let handlers := instances sc ls fs in
    call = invoke (L.sequel (L.done handlers) (fun hs =>
      L.sequel (evaluate sc ls arg) (T.visit_instances hs))) /\
    call = invoke (L.sequel (evaluate sc ls arg) (fun r =>
      L.sequel (L.done handlers) (fun hs => T.visit_instances hs r)))) /\
  visitation prior i sigma pi trace u fs.

Definition merges prior i sigma pi trace u es :=
  exists a b t body, es = [left_range;right_range;V.output_iterator;ELambda [] [a;b] t body] /\
    is_reference (par_type a) = true /\ is_reference (par_type b) = true /\
    forall sc ls, let group := merge_call sc ls [a;b] body in
    evaluate sc ls (ECall (EId "std::ranges::merge" []) es) =
      dispatch sc ls "std::ranges::merge" es group /\
    forall ret E rho K own h, u = run E rho (group ret) K own h ->
      forall before after, Permutation (before ++ after) (indexed 0 (ranges sc ls)) ->
        let cmd := chosen before after (V.comparator sc ls [a;b] body) ret in
        group ret = cmd /\ NativeUnrTarget.path (integrated prior) (launch i sigma pi) trace
          (run E rho cmd K own h).

Local Definition untyped e :=
  match e with
  | ECall (EId name []) (x::_::_) =>
      negb (is_library name) || NativeUnrPrimitiveReferences.candidate (EId name []) ||
      String.eqb name "std::visit" || String.eqb name "std::ranges::merge" ||
      (P.builtin name && match x with EId _ _ | EUn UDeref _ => true | _ => false end)
  | _ => true end.
Local Definition outside e :=
  match e with ECall (EId name _) _ => negb (String.eqb name "std::ranges::merge") | _ => true end.
Local Lemma all_cases :
  forallb (fun row => let f := snd row in at_heap_level f ||
    (forallb untyped (text f) && forallb outside (NativeUnrCallCoverage.fields f))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

(* Cases covered by the typed maximum, reference and overflow proofs,
   or one of the two algorithms with a closure. *)
Definition calls prior i sigma pi trace u :=
  forall n f name ts x y rest,
  kernel_function n = Some f ->
  let es := x::y::rest in let head := EId name ts in
  In (ECall head es) (text f) -> is_library name = true ->
    (n = 376%positive /\ ECall head es = NativeUnrPrimitiveMaximum.maximum) \/
    (ts = [] /\
      (NativeUnrPrimitiveReferences.candidate head = true \/
       (P.builtin name = true /\ match x with EId _ _ | EUn UDeref _ => True | _ => False end) \/
       (name = "std::visit" /\ visitors prior i sigma pi trace u x (y::rest)) \/
       (name = "std::ranges::merge" /\ n = 297%positive /\ merges prior i sigma pi trace u es))).

Theorem algorithms : forall prior f i sigma pi trace u, let H := integrated prior in
  let s := launch i sigma pi in
  start H source_octets f s -> NativeUnrTarget.path H s trace u -> calls prior i sigma pi trace u.
Proof.
  intros prior f i sigma pi trace u H s Start Here n body name ts x y rest Fn es head Site Lib.
  destruct (NativeUnrIntegrated.original prior _ _ Start) as (j & Read & Sym & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite NativeUnrAnswering.symbol_answered in Sym. subst f.
  assert (Member : In (n,body) kernel_functions /\ at_heap_level body = false).
  { unfold kernel_function in Fn. destruct (table_lookup n kernel_functions) as [g|] eqn:Look; [|discriminate].
    destruct (at_heap_level g) eqn:Heap; [discriminate|]. injection Fn as <-.
    exact (conj (NativeUnrSpecialCode.table_lookup_in _ _ _ _ Look) Heap). }
  destruct Member as [Member Heap]. unfold head in *. destruct ts as [|ty ts].
  2: { left. exact (NativeUnrPrimitiveMaximum.typed_site n body name _ es Member Site Lib
      ltac:(discriminate) ltac:(unfold es; cbn [List.length]; lia)). }
  right. split; [reflexivity|].
  pose proof (proj1 (forallb_forall _ _) all_shapes _ Member) as Shapes.
  pose proof (proj1 (forallb_forall _ _) Shapes _ Site) as Form.
  pose proof (proj1 (forallb_forall _ _) all_cases _ Member) as Checked.
  cbn [snd] in Checked. rewrite Heap in Checked. apply andb_true_iff in Checked as [Cases Outside].
  pose proof (proj1 (forallb_forall _ _) Cases _ Site) as Case.
  unfold es in Case. cbn [untyped] in Case. rewrite Lib in Case.
  apply orb_true_iff in Case as [Other|Op].
  2: { right; left. apply andb_true_iff in Op as [Op Names].
       split; [exact Op|]. destruct x; try discriminate; auto. destruct u0; first [discriminate|exact I]. }
  apply orb_true_iff in Other as [First|Merge].
  - apply orb_true_iff in First as [Ref|Visit]; [left; exact Ref|].
    apply String.eqb_eq in Visit. subst name. right; right; left.
    split; [reflexivity|]. split; [intros; now split|].
    exact (visit prior _ _ _ _ _ _ Start Here Form).
  - apply String.eqb_eq in Merge. subst name. do 3 right. split; [reflexivity|].
    unfold text in Site. apply in_app_or in Site as [Use|Extra].
    2: { pose proof (proj1 (forallb_forall _ _) Outside _ Extra) as Bad. discriminate. }
    destruct (V.captured_merge _ _ _ _ Fn Use) as (At & cap & ps & t & b & Found).
    split; [exact At|]. unfold merges. rewrite Found in Form |- *.
    destruct cap as [|c cap]; try discriminate.
    destruct ps as [|a [|q [|p ps]]]; try discriminate.
    apply andb_true_iff in Form as [X Y]. exists a,q,t,b.
    split; [reflexivity|]. split; [exact X|]. split; [exact Y|].
    intros sc ls. split; [reflexivity|]. intros ret E rho K own h -> before after Perm.
    pose proof (arbitrary sc ls [a;q] b ret (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Here)
      before after Perm) as Same.
    split; [exact Same|]. now rewrite <- Same.
Qed.
