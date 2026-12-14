(* Builder value registration for non-boolean equalities of literals and
   variables. Unlike the literal-only instance, this executes the fresh-slot
   guard, value cache, variable cache, and both machine bound rows. The
   positional system relation preserves certificate row indices. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Normalize Linear Certificate
  NativeBuilderArithmetic NativeBuilderMachine NativeBuilderRows
  NativeBuilderRegistration NativeSystemTransport NativeArithmeticCertificate.
Import ListNotations.
Local Open Scope Z_scope.

Definition native_constrain_row (a : state) (e : expr) (extra : Z) : option state :=
  option_map (with_cons a) (machine_finish e extra).
Lemma native_constrain_row_refines : forall a b e e' extra out,
  builder_state_equiv a b -> expr_equiv e e' ->
  native_constrain_row a e extra = Some out -> builder_state_equiv out (constrain b e' extra).
Proof.
  intros a b e e' extra out R V E. unfold native_constrain_row in E.
  destruct (machine_finish e extra) as [c|] eqn:C; cbn [option_map] in E; [|discriminate].
  inversion E; subst out. unfold constrain. apply builder_state_row; [exact R|].
  intros sg. rewrite (machine_finish_refines _ _ _ C sg). specialize (V sg).
  unfold Certificate.value, finish, eval_e in *. cbn [terms constant]. lia.
Qed.
Definition native_bound_rows (a : state) (e : expr) (w : nat) (s : bool) : option state :=
  match w with
  | O => Some a
  | S _ => match machine_scaled e (-1) with
    | Some neg => match native_constrain_row a neg (min_int w s) with
      | Some next => native_constrain_row next e (-max_int w s)
      | None => None end
    | None => None end
  end.
Theorem native_bound_rows_refines : forall a b e w s out,
  builder_state_equiv a b -> native_bound_rows a e w s = Some out ->
  builder_state_equiv out (bound b e w s).
Proof.
  intros a b e [|w] s out R E; cbn [native_bound_rows bound] in *.
  - inversion E; subst; exact R.
  - destruct (machine_scaled e (-1)) as [neg|] eqn:N; [|discriminate].
    destruct (native_constrain_row a neg (min_int (S w) s)) as [next|] eqn:C; [|discriminate].
    assert (V : expr_equiv neg (eneg e)).
    { intros sg. rewrite (machine_scaled_refines _ _ _ N sg), eval_escale, eval_eneg. ring. }
    pose proof (native_constrain_row_refines _ _ _ _ _ _ R V C) as R'.
    eapply native_constrain_row_refines; [exact R'|intros sg; reflexivity|exact E].
Qed.

(* The cache check precedes registration. An existing entry introduces no
   second variable or second copy of the range constraints. *)
Definition native_atomic_variable (fuel : nat) (a : state) w s i : option (state*nat) :=
  match fuel with
  | O => None
  | S _ => match find_var (svarmap a) w s (Var i) with
    | Some j => Some (a,j)
    | None => match native_register_value a w s (Var i) with
      | Some (next,j) => option_map (fun out => (out,j)) (native_bound_rows next (evar j) w s)
      | None => None end end
  end.
Theorem native_atomic_variable_refines : forall sig body G fuel a b w s i out j,
  builder_state_equiv a b -> native_atomic_variable fuel a w s i = Some (out,j) ->
  exists next, Linear.variable sig body G max_depth fuel b w s [Var i] = Some (next,j) /\ builder_state_equiv out next.
Proof.
  intros sig body G [|fuel] a b w s i out j R E; [discriminate|].
  cbn [native_atomic_variable] in E. cbn [Linear.variable rfactors rmul].
  rewrite <- (bs_map a b R).
  destruct (find_var (svarmap a) w s (Var i)) as [k|] eqn:K.
  - inversion E; subst. exists b. split; [reflexivity|exact R].
  - unfold native_register_value in E. rewrite K in E.
    destruct (native_append_variable a (mkV RValue w s (Var i) (enone 0))) as [[u k]|] eqn:A; [|discriminate].
    destruct (native_bound_rows (with_varmap u w s (Var i) k) (evar k) w s) as [v|] eqn:B;
      cbn [option_map] in E; [|discriminate].
    inversion E; subst out j. apply append_variable_exact in A as [I [U _]].
    subst u k. rewrite <- (bs_vars a b R).
    set (va := mkV RValue w s (Var i) (enone 0)).
    set (idx := length (svars a)).
    exists (bound (with_varmap (with_var b va) w s (Var i) idx) (evar idx) w s).
    split; [reflexivity|]. eapply native_bound_rows_refines; [|exact B].
    apply builder_state_registration. now apply builder_state_variables.
Qed.

Definition native_atomic_value (fuel : nat) (a : state) (t : term) w s : option (state*expr) :=
  match fuel,t with
  | S k,Var i => match find_value (svalues a) w s t with
    | Some e => Some (a,e)
    | None => match native_atomic_variable k a w s i with
      | Some (next,j) => Some (with_value next w s t (evar j),evar j)
      | None => None end end
  | _,_ => literal_value_run fuel a t w s
  end.
Theorem native_atomic_value_refines : forall sig body G fuel a b t w s out e,
  builder_state_equiv a b -> native_atomic_value fuel a t w s = Some (out,e) ->
  exists next, Linear.value sig body G max_depth fuel b t w s = Some (next,e) /\ builder_state_equiv out next.
Proof.
  intros sig body G [|fuel] a b t w s out e R E; [discriminate|].
  destruct t as [i|w' s' v|d ts|o w' s' ts|D i u|D u x|F bits|o T ts];
    try solve [eapply literal_value_refines; [exact R|exact E]].
  cbn [native_atomic_value] in E. cbn [Linear.value].
  assert (N : norm sig body max_depth (Var i) = Var i) by reflexivity.
  rewrite N, <- (bs_values a b R).
  destruct (find_value (svalues a) w s (Var i)) as [cached|] eqn:C.
  - inversion E; subst. exists b. split; [reflexivity|exact R].
  - destruct (native_atomic_variable fuel a w s i) as [[next j]|] eqn:V; [|discriminate].
    inversion E; subst out e.
    change (exists next0,
      (match Linear.variable sig body G max_depth fuel b w s [Var i] with
       | Some (a',j') => Some (with_value a' w s (Var i) (evar j'),evar j')
       | None => None end) = Some (next0,evar j) /\
      builder_state_equiv (with_value next w s (Var i) (evar j)) next0).
    destruct (native_atomic_variable_refines sig body G _ _ _ _ _ _ _ _ R V) as [next' [E' R']].
    rewrite E'. exists (with_value next' w s (Var i) (evar j)). split; [reflexivity|].
    now apply builder_state_cache.
Qed.

(* Shared sequencing for every fact and the final negated goal. The same
   theorem applies to any subsequently proved value execution, without
   copying or weakening the fact-list proof. Boolean truth translation is
   intentionally not included in this stage. *)
Definition value_procedure := nat -> state -> term -> nat -> bool -> option (state*expr).
Definition value_corresponds sig body G normal_fuel (run : value_procedure) : Prop :=
  forall fuel a b t w s out e, builder_state_equiv a b -> run fuel a t w s = Some (out,e) ->
  exists next, Linear.value sig body G normal_fuel fuel b t w s = Some (next,e) /\ builder_state_equiv out next.
Definition execute_eq (run : value_procedure) (goal : bool) fuel a (P : prop) : option state :=
  match P with
  | PFalse => if goal then Some a else None
  | PEq (TInt w s) l r => if Nat.eqb w 1 && negb s then None else
      match run fuel a l w s with
      | Some (a1,le) => match run fuel a1 r w s with
        | Some (a2,re) => if goal then native_differ_rows a2 le re else native_equal_rows a2 le re
        | None => None end
      | None => None end
  | _ => None end.
Theorem execute_eq_refines : forall sig body G normal_fuel run,
  value_corresponds sig body G normal_fuel run -> forall goal fuel a b P out,
  builder_state_equiv a b -> execute_eq run goal fuel a P = Some out ->
  exists next, (if goal then Linear.refuted sig body G normal_fuel fuel b P else Linear.fact sig body G normal_fuel fuel b P) = Some next /\
    builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel run V goal fuel a b P out R E.
  destruct P as [T l r|T Q|T Q|Q S|Q S|Q S|]; try discriminate E.
  - destruct T as [w s|id obs|U k|F]; try discriminate E.
    cbn [execute_eq] in E. destruct (Nat.eqb w 1 && negb s) eqn:B; [discriminate|].
    destruct (run fuel a l w s) as [[a1 le]|] eqn:LE; [|discriminate].
    destruct (run fuel a1 r w s) as [[a2 re]|] eqn:RE; [|discriminate].
    destruct (V _ _ _ _ _ _ _ _ R LE) as [b1 [L R1]].
    destruct (V _ _ _ _ _ _ _ _ R1 RE) as [b2 [RR R2]].
    destruct goal; cbn [Linear.refuted Linear.fact]; rewrite B,L,RR.
    + exists (differ b2 le re). split; [reflexivity|eapply native_differ_rows_refines; eauto].
    + exists (Linear.equal b2 le re). split; [reflexivity|eapply native_equal_rows_refines; eauto].
  - destruct goal; cbn [execute_eq] in E; [|discriminate].
    inversion E; subst. exists b. split; [reflexivity|exact R].
Qed.
Fixpoint execute_fact_list run fuel a Fs : option state :=
  match Fs with
  | [] => Some a
  | F::rest => match execute_eq run false fuel a F with
    | Some a1 => execute_fact_list run fuel a1 rest | None => None end
  end.
Theorem execute_fact_list_refines : forall sig body G normal_fuel run,
  value_corresponds sig body G normal_fuel run -> forall fuel Fs a b out,
  builder_state_equiv a b -> execute_fact_list run fuel a Fs = Some out ->
  exists next, Linear.facts sig body G normal_fuel fuel b Fs = Some next /\ builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel run V fuel Fs. induction Fs as [|F Fs IH]; intros a b out R E; cbn [execute_fact_list] in E.
  - inversion E; subst. exists b. split; [reflexivity|exact R].
  - destruct (execute_eq run false fuel a F) as [a1|] eqn:A; [|discriminate].
    destruct (execute_eq_refines sig body G normal_fuel run V false fuel a b F a1 R A) as [b1 [B R1]].
    change (Linear.fact sig body G normal_fuel fuel b F = Some b1) in B.
    destruct (IH a1 b1 out R1 E) as [next [N RN]].
    exists next. split; [cbn [Linear.facts]; now rewrite B|exact RN].
Qed.
Definition execute_builder (run : value_procedure) (fuel : nat) : builder_procedure := fun _ Fs P =>
  match execute_fact_list run fuel Linear.empty Fs with
  | Some a => option_map builder_system (execute_eq run true fuel a P)
  | None => None end.
Theorem execute_builder_correspondence : forall C normal_fuel run fuel,
  (forall G, value_corresponds (c_sig C) (c_body C) G normal_fuel run) ->
  builder_correspondence_at C normal_fuel fuel (execute_builder run fuel).
Proof.
  intros C normal_fuel run fuel V G Fs P sys E. unfold execute_builder in E.
  destruct (execute_fact_list run fuel Linear.empty Fs) as [a|] eqn:A; [|discriminate].
  destruct (execute_eq run true fuel a P) as [out|] eqn:O; cbn [option_map] in E; [|discriminate].
  inversion E; subst sys.
  destruct (execute_fact_list_refines (c_sig C) (c_body C) G normal_fuel run (V G) fuel Fs Linear.empty Linear.empty a
    (builder_state_refl _) A) as [b [B R]].
  destruct (execute_eq_refines (c_sig C) (c_body C) G normal_fuel run (V G) true fuel a b P out R O) as [next [N RN]].
  change (Linear.refuted (c_sig C) (c_body C) G normal_fuel fuel b P = Some next) in N.
  exists (builder_system next). split.
  - unfold arithmetic_system_at. rewrite B,N. reflexivity.
  - now apply builder_system_refines.
Qed.
Definition atomic_builder := execute_builder native_atomic_value.
Theorem atomic_builder_correspondence : forall C fuel, builder_correspondence C fuel (atomic_builder fuel).
Proof.
  intros C fuel. unfold atomic_builder, builder_correspondence. apply execute_builder_correspondence.
  intros G. unfold value_corresponds. intros. eapply native_atomic_value_refines; eauto.
Qed.

Example atomic_registers_only_once :
  match native_atomic_value 2 Linear.empty (Var 0) 8 true with
  | Some (a,e) => native_atomic_value 2 a (Var 0) 8 true = Some (a,e) /\
                  length (svars a) = 1%nat /\ length (scons a) = 2%nat
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example atomic_refuses_depth : native_atomic_value 1 Linear.empty (Var 0) 8 true = None.
Proof. vm_compute. reflexivity. Qed.
Example atomic_bound_rows :
  match native_atomic_value 2 Linear.empty (Var 0) 8 true with
  | Some (a,_) => scons a =
      [{| terms := [(0%nat,-1)]; constant := -128 |};
       {| terms := [(0%nat,1)]; constant := -127 |}]
  | None => False end.
Proof. vm_compute. reflexivity. Qed.
Example atomic_contradiction :
  transported_arithmetic (atomic_builder 2) [TInt 8 true]
    [PEq (TInt 8 true) (Var 0) (Lit 8 true 0);
     PEq (TInt 8 true) (Var 0) (Lit 8 true 1)] PFalse
    (FarkasSum [(2%nat,1);(5%nat,1)]) = true.
Proof. vm_compute. reflexivity. Qed.

From CppL Require Import NativePrimitiveExecution NativeNormalizerExecution NativeControlExecution KernelFuel NativeBudget.
Definition atomic_kernel (C : context) depth degree limit l m facts fuel P e : bool :=
  execute_public (c_sig C)
    (normalize_public (c_sig C) (c_body C) (extended_integer_leaf depth degree limit) extended_float_leaf limit depth)
    (transported_arithmetic (atomic_builder l)) m facts fuel P e.
Theorem atomic_kernel_refines : forall C depth degree limit l m facts fuel P e,
  0 <= limit <= uint64_max -> atomic_kernel C depth degree limit l m facts fuel P e = true ->
  kernel_check_at C (S depth) l check_certificate P e = true.
Proof.
  intros C depth degree limit l m facts fuel P e L E. unfold atomic_kernel in E.
  eapply normalized_control_refines; [exact L|now apply extended_primitive_contract|apply atomic_builder_correspondence|exact E].
Qed.
Theorem atomic_kernel_sound : forall (C : context) (M : model C) depth degree limit l m facts fuel P e,
  0 <= limit <= uint64_max -> atomic_kernel C depth degree limit l m facts fuel P e = true ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M depth degree limit l m facts fuel P e L E.
  eapply kernel_check_at_sound; [exact check_certificate_sound|].
  eapply atomic_kernel_refines; eauto.
Qed.
