(* Permissions for the operator expressions, including the actual
   conversion to bool and the platform's choice of operand order. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxSyntax NativeCxxValue
  NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics
  NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferVisible
  NativeUnrBufferDirect NativeUnrBufferLinks NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferReview.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrMarks NativeUnrCalls
  NativeUnrRunWithin NativeUnrArgumentPositions NativeUnrBufferFuel.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Args := NativeUnrArgumentPositions.
Module Fuel := NativeUnrBufferFuel.
Local Abbreviation enter := (NativeUnrHost.entered captured).

Section Operators.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation yields := (delivers i a n).
Local Abbreviation safe := (protects i a n).

Lemma truthy_result : forall v, yields (L.truthy v) (fun _ => True).
Proof.
  intro v. unfold L.truthy. destruct v; try apply fault_result;
    try solve [apply done_result; exact I].
  destruct k; first [apply done_result; exact I|apply fault_result].
Qed.

Lemma integer_result : forall o, yields (L.integer o) results.
Proof.
  intros [[k z]|]; [|apply fault_result]. apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.
Lemma order_result : forall k x l y, yields (L.order_int k x l y) results.
Proof.
  intros *. unfold L.order_int. destruct (both k l); [|apply fault_result].
  apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.
Lemma cast_result : forall t v, yields (L.cast t v) results.
Proof.
  intros t v. destruct t; try apply fault_result. destruct v; try apply fault_result.
  - destruct k0; first [apply fault_result|apply done_result, O.every_leaf; [reflexivity|exact I]].
  - apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.
Lemma prefix_result : forall op v, yields (L.prefix_unary op v) results.
Proof.
  intros op v. destruct op; try apply fault_result.
  - cbn [L.prefix_unary]. eapply bind_result; [apply truthy_result|]. intros b _.
    apply done_result, O.every_leaf; [reflexivity|exact I].
  - destruct v; first [apply integer_result|apply fault_result].
  - destruct v; first [apply integer_result|apply fault_result].
Qed.

Lemma compared_places : forall p q (b : L.prog bool), reads p -> reads q ->
  yields b (fun _ => True) ->
  yields (L.sequel (L.peek p) (fun _ => L.sequel (L.peek q) (fun _ => b))) (fun _ => True).
Proof.
  intros * P Q B. eapply bind_result; [apply peek_result; exact P|]. intros v _.
  eapply bind_result; [apply peek_result; exact Q|]. intros w _. exact B.
Qed.
Lemma same_pointer_result : forall x y, results (VPtr x) -> results (VPtr y) ->
  yields (L.same_pointer x y) (fun _ => True).
Proof.
  intros [p|] [q|] X Y; try solve [apply done_result; exact I].
  apply compared_places; [exact (X _ (O.nodes_self _))|exact (Y _ (O.nodes_self _))|].
  apply done_result. exact I.
Qed.

Theorem equality_result : forall x y, results x -> results y ->
  yields (L.equality x y) (fun _ => True).
Proof.
  intros x y X Y. unfold L.equality.
  repeat lazymatch goal with
    | |- yields (L.done _) _ => apply done_result; exact I
    | |- yields (L.fault _) _ => apply fault_result
    | |- yields (L.given _ _) _ => apply given_result; intros; exact I
    | |- yields (L.same_pointer _ _) _ => apply same_pointer_result; assumption
    | |- yields (L.sequel (L.peek _) _) _ =>
        apply compared_places; [exact (X _ (O.nodes_self _))|exact (Y _ (O.nodes_self _))|]
    | |- yields (match ?t with _ => _ end) _ => destruct t
    end.
Qed.

(* Keep the original operands when treating equality, since comparing
   two pointers or iterators peeks at both. All other arithmetic cases
   return leaves and the text concatenation can request storage. *)
Local Ltac arithmetic_cases :=
  repeat lazymatch goal with
    | |- yields (L.done _) _ => apply done_result, O.every_leaf; [reflexivity|exact I]
    | |- yields (L.fault _) _ => apply fault_result
    | |- yields (L.integer _) _ => apply integer_result
    | |- yields (L.order_int _ _ _ _) _ => apply order_result
    | |- yields (L.sequel (L.acquire _) _) _ =>
        intros K k Catch Ret; apply protect_acquire; [exact Catch|];
        apply Ret, O.every_leaf; [reflexivity|exact I]
    | |- yields (match ?t with _ => _ end) _ => destruct t
    end.

Theorem binary_result : forall op x y, results x -> results y ->
  yields (L.binary op x y) results.
Proof.
  intros op x y X Y. unfold L.binary.
  lazymatch goal with
  | |- yields (match op with BAdd => ?normal | _ => _ end) results =>
    assert (Ordinary : yields normal results)
  end.
  { arithmetic_cases. }
  destruct op; try exact Ordinary.
  - eapply bind_result; [apply equality_result; assumption|]. intros b _. arithmetic_cases.
  - eapply bind_result; [apply equality_result; assumption|]. intros b _. arithmetic_cases.
  - arithmetic_cases.
Qed.

Lemma store_converted_result : forall p v, writes p -> results v ->
  yields (L.store_converted kernel_layout p v) (fun _ => True).
Proof.
  intros p v Place Value. unfold L.store_converted.
  eapply bind_result; [apply peek_result, writable_read; exact Place|]. intros old _.
  now apply adapted_result.
Qed.

Theorem compound_result : forall op p r, writes p -> gives r ->
  yields (L.compound kernel_layout op p r) (fun q => q = RLoc p).
Proof.
  intros * Place Good. unfold L.compound.
  eapply bind_result; [apply read_result; exact Good|]. intros y Y.
  eapply bind_result; [apply load_result, writable_read; exact Place|]. intros x X.
  eapply bind_result; [apply binary_result; assumption|]. intros z Z.
  eapply bind_result; [apply store_converted_result; assumption|]. intros _ _.
  apply done_result. reflexivity.
Qed.

(* The only implicit conversion to bool is Scope::operator bool.
   Use the same field as the destructor, also for a temporary receiver. *)
Lemma flag_program : forall r, enter 28 [r] = Enter Noexcept
  (L.located r (fun p =>
     L.into kernel_layout (RInt KBool) (RLoc (Fuel.entered_flag p)))
     (fun v => Leave (Return (RVal v)))).
Proof.
  intro r.
  let f := eval vm_compute in (kernel_function 28) in
  let code := match f with Some ?body => body end in
  assert (Decl : kernel_function 28 = Some code) by (vm_compute; reflexivity);
  rewrite NativeUnrCalls.same_entered;
  pose proof (NativeUnrRunWithin.entered_function 28 code 0%N [r] Decl) as Loaded;
  cbn [NativeUnrMarks.variant] in Loaded; rewrite Loaded.
  destruct r; reflexivity.
Qed.

Lemma flag_field_result : forall p, reads p ->
  yields (L.into kernel_layout (RInt KBool) (RLoc (Fuel.entered_flag p))) results.
Proof.
  intros p Read. apply into_result.
  exact (part_read _ _ p 0 (PField 106%positive) (proj1 Read)).
Qed.

Lemma flag_result : forall r, gives r -> yields (Text.call 28 [r]) gives.
Proof.
  intros r Good K k Catch Ret. apply protect_call. intros m Less.
  eapply protect_fewer; [exact (Nat.lt_le_incl _ _ Less)|].
  rewrite flag_program. apply protect_enter.
  destruct r as [v|p|p].
  - apply protect_ordinary; [exact Good| |].
    + intros b (t & j & ret & _ & Eq & _). discriminate.
    + intros b Place. apply (flag_field_result (at_cell b) (writable_read i a _ Place)).
      * apply catch_automatic, catch_noexcept.
      * intros w W. apply protect_leave, protect_leave, protect_return, Ret. exact W.
  - apply (flag_field_result p Good); [apply catch_noexcept|].
    intros w W. apply protect_leave, protect_return, Ret. exact W.
  - apply (flag_field_result p (writable_read i a _ Good)); [apply catch_noexcept|].
    intros w W. apply protect_leave, protect_return, Ret. exact W.
Qed.

Theorem truth_result : forall r, gives r ->
  yields (Text.truth (casts kernel_tables) r) (fun _ => True).
Proof.
  intros r Good. unfold Text.truth. eapply bind_result; [apply read_result; exact Good|].
  intros v _. destruct v; try apply truthy_result.
  assert (Casts : casts kernel_tables = [(9%positive,28%positive)]) by (vm_compute; reflexivity).
  rewrite Casts. cbn [for_class]. destruct (Pos.eqb _ _); [|apply fault_result].
  eapply bind_result; [apply flag_result; exact Good|]. intros u U.
  eapply bind_result; [apply read_result; exact U|]. intros w _. apply truthy_result.
Qed.

Theorem unsequenced_result : forall u Q, yields (L.act u) Q ->
  yields (L.act (L.unsequenced u)) Q.
Proof.
  intros u Q U. unfold L.unsequenced. destruct (L.kind u); try exact U.
  intros K k Catch Ret. apply protect_remember. intro M.
  apply U; [exact Catch|]. intros v V. apply protect_unchanged, Ret. exact V.
Qed.
Theorem operator_operand_result : forall calls u, yields (L.act u) gives ->
  yields (L.act (L.operator_operand calls u)) gives.
Proof.
  intros [|] u U; [|exact (unsequenced_result _ _ U)].
  cbn [L.operator_operand L.act]. eapply bind_result; [exact U|]. intros r Good.
  eapply bind_result; [apply read_result; exact Good|]. intros v V. apply done_result. exact V.
Qed.

(* The position theorem covers both Choose and Arrange, including the
   original order of the results when execution order is different. *)
Theorem operands_result : forall A braced us (k : list rv -> L.prog A) Q,
  (forall u, In u us -> yields (L.act u) gives) ->
  (forall rs, List.length rs = List.length us -> Forall gives rs -> yields (k rs) Q) ->
  yields (L.operands braced us k) Q.
Proof.
  intros * All More K ret Catch Ret.
  apply (Args.operand_positions (fun _ => gives) (safe K)).
  - apply protect_fault.
  - apply protect_choose.
  - apply protect_arrange.
  - intros j u Here. apply indexed_in in Here as [_ At].
    intros h Done. exact (All u (nth_error_In _ _ At) K h Catch Done).
  - intros rs Len Good. apply More; [exact Len| |exact Catch|exact Ret].
    apply Forall_forall. intros x Here. apply In_nth_error in Here as [j At].
    exact (Args.at_position _ _ _ _ _ Good At).
Qed.

Lemma ordered_result : forall op left right, yields left gives -> yields right gives ->
  yields (L.sequel left (fun r => L.sequel (L.read r) (fun x =>
          L.sequel right (fun s => L.sequel (L.read s) (fun y =>
          L.sequel (L.binary op x y) (fun z => L.done (RVal z))))))) gives.
Proof.
  intros * Left Right. eapply bind_result; [exact Left|]. intros r R.
  eapply bind_result; [apply read_result; exact R|]. intros x X.
  eapply bind_result; [exact Right|]. intros s S.
  eapply bind_result; [apply read_result; exact S|]. intros y Y.
  eapply bind_result; [apply binary_result; assumption|]. intros z Z.
  apply done_result. exact Z.
Qed.

Lemma unordered_result : forall op calls u v,
  yields (L.act u) gives -> yields (L.act v) gives ->
  yields (L.operands false (map (L.operator_operand calls) [u;v]) (fun rs =>
    match rs with
    | [r;s] => L.sequel (L.read r) (fun x => L.sequel (L.read s) (fun y =>
               L.sequel (L.binary op x y) (fun z => L.done (RVal z))))
    | _ => L.fault Control
    end)) gives.
Proof.
  intros * U V. apply operands_result.
  - intros t [<-|[<-|[]]]; apply operator_operand_result; assumption.
  - intros [|r [|s [|q rs]]] Len All; try discriminate Len.
    apply (ordered_result op (L.done r) (L.done s)); apply done_result.
    + exact (Forall_inv All).
    + exact (Forall_inv (Forall_inv_tail All)).
Qed.

Section Expressions.
Variable sc : scope.
Variable env : links.
Local Abbreviation run := (evaluated sc env).

(* The two logical operators execute the right operand only in the
   corresponding branch of the left operand's conversion. *)
Theorem binary_expression_result : forall op x y, yields (run x) gives ->
  yields (run y) gives -> yields (run (EBin op x y)) gives.
Proof.
  intros op x y Left Right. unfold evaluated in *. destruct op; cbn [Text.eval].
  all: try match goal with
    | |- yields (if ?b then _ else _) _ =>
       destruct b; [apply unordered_result|apply ordered_result]; assumption
    end.
  all: try solve [apply ordered_result; assumption].
  all: eapply bind_result; [exact Left|]; intros r R;
    eapply bind_result; [apply truth_result; exact R|]; intros [] _;
    try solve [apply done_result, O.every_leaf; [reflexivity|exact I]].
  all: eapply bind_result; [exact Right|]; intros s S;
    eapply bind_result; [apply truth_result; exact S|]; intros b _;
    apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.

Theorem cast_expression_result : forall t x, yields (run x) gives ->
  yields (run (ECast t x)) gives.
Proof.
  intros t x Operand. unfold evaluated. cbn [Text.eval].
  destruct (resolved _ _ _) as [ty|]; [|apply fault_result].
  eapply bind_result; [exact Operand|]. intros r R.
  eapply bind_result; [apply read_result; exact R|]. intros v V.
  eapply bind_result; [apply cast_result|]. intros w W. apply done_result. exact W.
Qed.

(* Only a location can reach the write. Other operand forms take the
   original fault exit, irrespective of their values. *)
Definition write_target r := forall p, r = RLoc p -> writes p.

Lemma compound_target : forall op r q, gives r -> write_target q ->
  yields (match q with
    | RLoc p => L.compound kernel_layout op p r
    | _ => L.fault Access
    end) gives.
Proof.
  intros op r [v|p|p] Good Place; try apply fault_result.
  specialize (Place p eq_refl).
  eapply widen_result; [apply compound_result; assumption|].
  intros u ->. exact (writable_read i a _ Place).
Qed.

Theorem compound_expression_result : forall op x y, yields (run x) write_target ->
  yields (run y) gives -> yields (run (EOpAssign op x y)) gives.
Proof.
  intros op x y Left Right. unfold evaluated. cbn [Text.eval].
  eapply bind_result; [exact Right|]. intros r R.
  eapply bind_result; [exact Left|]. intros q Q. apply compound_target; assumption.
Qed.

(* Prefix increment and decrement use the same converted assignment
   as the corresponding compound operator. *)
Theorem unary_expression_result : forall op x, op <> UDeref ->
  yields (run x) (match op with UPreInc | UPreDec => write_target | _ => gives end) ->
  yields (run (EUn op x)) gives.
Proof.
  intros op x Ordinary Operand. unfold evaluated.
  destruct op; try solve [exfalso; exact (Ordinary eq_refl)].
  all: cbn [Text.eval]; eapply bind_result; [exact Operand|]; intros r R.
  - eapply bind_result; [apply truth_result; exact R|]. intros b _.
    apply done_result, O.every_leaf; [reflexivity|exact I].
  - eapply bind_result; [apply read_result; exact R|]. intros v _.
    eapply bind_result; [apply prefix_result|]. intros w W. apply done_result. exact W.
  - eapply bind_result; [apply read_result; exact R|]. intros v _.
    eapply bind_result; [apply prefix_result|]. intros w W. apply done_result. exact W.
  - destruct r; try apply fault_result. apply done_result, O.every_leaf; [reflexivity|exact R].
  - apply (compound_target BAdd (RVal (VInt (KI 32) 1)) r); [|exact R].
    apply O.every_leaf; [reflexivity|exact I].
  - apply (compound_target BSub (RVal (VInt (KI 32) 1)) r); [|exact R].
    apply O.every_leaf; [reflexivity|exact I].
Qed.
End Expressions.
End Operators.
