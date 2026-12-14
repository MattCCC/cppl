(* Sequential monomial allocation and wrap-variable construction in the
   represented Builder. Logical registration order is retained in the state;
   the machine helper boundary canonicalizes distinct coefficient keys.
   Recursive definition continuations are supplied by NativeRecursiveBuilder. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Typing Normalize Linear Certificate
  NativeBuilderArithmetic NativeBuilderMachine NativeBuilderRows NativeAtomicBuilder
  NativeBuilderRegistration NativeSystemTransport NativeArithmeticCertificate
  NativeNormalizerExecution NativePrimitiveExecution NativePolynomialReader NativePolynomialExecution NativeBudget KernelFuel NativeMapOrder NativeBuilderTableLookup.
Import ListNotations.
Local Open Scope Z_scope.

Definition variable_step := state -> nat -> bool -> list term -> option (state*nat).
Definition variable_step_refines sig body G normal_fuel fuel (run : variable_step) : Prop :=
  forall a b w s fs out j, builder_state_equiv a b -> run a w s fs = Some (out,j) ->
  exists next, Linear.variable sig body G normal_fuel fuel b w s fs = Some (next,j) /\ builder_state_equiv out next.
Definition conversion_step := state -> nat -> nat -> bool -> term -> option state.
Definition division_step := state -> nat -> bool -> term -> term -> option state.
Definition conversion_step_refines sig body G normal_fuel k (run : conversion_step) : Prop :=
  forall a b i w s t out, builder_state_equiv a b -> run a i w s t = Some out ->
  exists next, Linear.define_conversion sig body G normal_fuel k b i w s t = Some next /\ builder_state_equiv out next.
Definition division_step_refines sig body G normal_fuel k (run : division_step) : Prop :=
  forall a b w s t u out, builder_state_equiv a b -> run a w s t u = Some out ->
  exists next, Linear.define_division sig body G normal_fuel k b w s t u = Some next /\ builder_state_equiv out next.

Definition factor_definition_step (convert : conversion_step) (divide : division_step)
    (a : state) i w s (fs : list term) (t : term) : option state :=
  match fs,t with
  | [_],Prim OConvert w' s' [u] =>
      if Nat.eqb w' w && Bool.eqb s' s then convert a i w s u else Some a
  | [_],Prim o w' s' [u;v] =>
      if is_division o && Nat.eqb w' w && Bool.eqb s' s then divide a w s u v else Some a
  | _,_ => Some a end.
Definition factor_definition_reference sig body G normal_fuel k b i w s (fs : list term) t : option state :=
  match fs,t with
  | [_],Prim OConvert w' s' [u] =>
      if Nat.eqb w' w && Bool.eqb s' s then Linear.define_conversion sig body G normal_fuel k b i w s u else Some b
  | [_],Prim o w' s' [u;v] =>
      if is_division o && Nat.eqb w' w && Bool.eqb s' s then Linear.define_division sig body G normal_fuel k b w s u v else Some b
  | _,_ => Some b end.
Lemma factor_definition_refines : forall sig body G normal_fuel k convert divide,
  conversion_step_refines sig body G normal_fuel k convert -> division_step_refines sig body G normal_fuel k divide ->
  forall a b i w s fs t out, builder_state_equiv a b ->
  factor_definition_step convert divide a i w s fs t = Some out ->
  exists next, factor_definition_reference sig body G normal_fuel k b i w s fs t = Some next /\ builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel k convert divide C D a b i w s fs t out R E.
  destruct fs as [|x [|y fs]];
    try solve [inversion E; subst; exists b; auto].
  destruct t as [j|w' s' v|d ts|o w' s' ts|T j u|T u v|F bits|o T ts];
    try solve [inversion E; subst; exists b; auto].
  destruct ts as [|u [|v [|z ts]]]; destruct o;
    cbn [factor_definition_step factor_definition_reference is_division andb] in *;
    try solve [inversion E; subst; exists b; auto];
    destruct (Nat.eqb w' w && Bool.eqb s' s) eqn:B;
    try solve [inversion E; subst; exists b; auto];
    first [eapply C; eauto | eapply D; eauto].
Qed.
Definition recursive_variable_step (convert : conversion_step) (divide : division_step) : variable_step :=
  fun a w s fs => let t := rfactors w s fs in
    match tree_find_variable (svarmap a) w s t with
    | Some j => Some (a,j)
    | None => match native_register_value a w s t with
      | Some (a1,j) => match native_bound_rows a1 (evar j) w s with
        | Some a2 => option_map (fun out => (out,j)) (factor_definition_step convert divide a2 j w s fs t)
        | None => None end
      | None => None end end.
Theorem recursive_variable_step_refines : forall sig body G normal_fuel k convert divide,
  conversion_step_refines sig body G normal_fuel k convert -> division_step_refines sig body G normal_fuel k divide ->
  variable_step_refines sig body G normal_fuel (S k) (recursive_variable_step convert divide).
Proof.
  intros sig body G normal_fuel k convert divide C D a b w s fs out j R E.
  unfold recursive_variable_step in E. rewrite tree_find_variable_exact in E. cbn [Linear.variable].
  fold (Linear.define_conversion sig body G normal_fuel) (Linear.define_division sig body G normal_fuel).
  set (t := rfactors w s fs) in *. rewrite <- (bs_map a b R).
  destruct (find_var (svarmap a) w s t) as [i|] eqn:K.
  - inversion E; subst. exists b. auto.
  - unfold native_register_value in E. rewrite K in E.
    destruct (native_append_variable a (mkV RValue w s t (enone 0))) as [[u i]|] eqn:A; [|discriminate].
    destruct (native_bound_rows (with_varmap u w s t i) (evar i) w s) as [a2|] eqn:B; [|discriminate].
    destruct (factor_definition_step convert divide a2 i w s fs t) as [v|] eqn:F; cbn [option_map] in E; [|discriminate].
    inversion E; subst out j. apply append_variable_exact in A as [I [U _]]. subst u i.
    rewrite <- (bs_vars a b R).
    set (idx := length (svars a)) in *.
    set (b2 := bound (with_varmap (with_var b (mkV RValue w s t (enone 0))) w s t idx) (evar idx) w s).
    assert (R2 : builder_state_equiv a2 b2).
    { unfold b2. eapply native_bound_rows_refines; [|exact B].
      apply builder_state_registration. now apply builder_state_variables. }
    destruct (factor_definition_refines sig body G normal_fuel k convert divide C D a2 b2 idx w s fs t v R2 F) as [next [N RN]].
    exists next. split; [|exact RN].
    (* The match in Linear.variable is the same dispatch; it wraps only a
       successful recursive definition in the returned index. *)
    clearbody t b2. clear -N.
    destruct fs as [|x [|y fs]];
      try solve [inversion N; reflexivity].
    destruct t as [j|w' s' z|d ts|o w' s' ts|T j u|T u v|F bits|o T ts];
      try solve [inversion N; reflexivity].
    destruct ts as [|u [|v [|z ts]]]; destruct o;
      cbn [factor_definition_reference is_division andb] in *;
      try solve [inversion N; reflexivity];
      destruct (Nat.eqb w' w && Bool.eqb s' s) eqn:B0;
      try solve [inversion N; reflexivity]; now rewrite N.
Qed.

(* Compatibility evaluator for the earlier restricted fragment. The full
   recursive evaluator supplies the previous fuel's conversion/division
   operations instead of these refusal continuations. *)
Definition factor_variable_run (fuel : nat) : variable_step :=
  match fuel with
  | O => fun _ _ _ _ => None
  | S _ => recursive_variable_step (fun _ _ _ _ _ => None) (fun _ _ _ _ _ => None)
  end.
Theorem factor_variable_refines : forall sig body G normal_fuel fuel a b w s fs out j,
  builder_state_equiv a b -> factor_variable_run fuel a w s fs = Some (out,j) ->
  exists next, Linear.variable sig body G normal_fuel fuel b w s fs = Some (next,j) /\ builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel [|k] a b w s fs out j R E; [discriminate|].
  eapply recursive_variable_step_refines; [| |exact R|exact E];
    first [unfold conversion_step_refines | unfold division_step_refines]; intros; discriminate.
Qed.

Fixpoint monomial_rows_with (run : variable_step) w s a (ms : list mono) : option (state * list (nat*Z)) :=
  match ms with
  | [] => Some (a,[])
  | (fs,c)::rest => match run a w s fs with
    | Some (next,i) => match checked_wide (centered w c) with
      | Some k => match monomial_rows_with run w s next rest with
        | Some (out,rows) => Some (out,(i,k)::rows)
        | None => None end
      | None => None end
    | None => None end end.
Theorem monomial_rows_with_refines : forall sig body G normal_fuel fuel run w s ms a b out rows,
  variable_step_refines sig body G normal_fuel fuel run ->
  builder_state_equiv a b -> monomial_rows_with run w s a ms = Some (out,rows) ->
  exists next, each_var (fun st fs => Linear.variable sig body G normal_fuel fuel st w s fs) w b ms = Some (next,rows) /\
    builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel fuel run w s ms a b out rows V. revert a b out rows.
  induction ms as [|[fs c] ms IH]; intros a b out rows R E; cbn [monomial_rows_with each_var] in *.
  - inversion E; subst. exists b. auto.
  - destruct (run a w s fs) as [[a1 i]|] eqn:A; [|discriminate].
    destruct (checked_wide (centered w c)) as [k|] eqn:C; [|discriminate].
    destruct (monomial_rows_with run w s a1 ms) as [[a2 tail]|] eqn:B; [|discriminate].
    inversion E; subst out rows. apply checked_wide_exact in C as [C _]. subst k.
    destruct (V _ _ _ _ _ _ _ R A) as [b1 [A' R1]].
    destruct (IH a1 b1 a2 tail R1 B) as [b2 [B' R2]].
    rewrite A',B'. exists b2. auto.
Qed.

Definition monomial_rows_run fuel := monomial_rows_with (factor_variable_run fuel).
Theorem monomial_rows_refines : forall sig body G normal_fuel fuel w s ms a b out rows,
  builder_state_equiv a b -> monomial_rows_run fuel w s a ms = Some (out,rows) ->
  exists next, each_var (fun st fs => Linear.variable sig body G normal_fuel fuel st w s fs) w b ms = Some (next,rows) /\
    builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel fuel w s ms a b out rows R E.
  eapply monomial_rows_with_refines; [unfold variable_step_refines; intros; eapply factor_variable_refines; eauto|exact R|exact E].
Qed.

(* Native Expression is an ordered map. Keep logical registration order in
   the cache; a distinct-key list has a lossless canonical map view. The
   machine helpers iterate that view, never insertion order. *)
Definition expression_keys_unique (e : expr) : bool := distinct_keys (map fst (eterms e)).
Definition cache_expression a w s t e : option (state*expr) :=
  if expression_keys_unique e then Some (with_value a w s t e,e) else None.
Lemma cache_expression_refines : forall a b w s t e out result,
  builder_state_equiv a b -> cache_expression a w s t e = Some (out,result) ->
  result = e /\ builder_state_equiv out (with_value b w s t e).
Proof.
  intros a b w s t e out result R E. unfold cache_expression in E.
  destruct (expression_keys_unique e); [|discriminate]. inversion E; subst. split; [reflexivity|].
  now apply builder_state_cache.
Qed.
Definition wrap_expression a w s t e0 : option (state*expr) :=
  match w with
  | O => cache_expression a w s t e0
  | S _ => match native_append_variable a (mkV RWrap w s t e0) with
    | Some (next,i) => let e := eplus e0 i (-modulus w) in
      match native_bound_rows next e w s with
      | Some out => cache_expression out w s t e
      | None => None end
    | None => None end end.
Theorem wrap_expression_refines : forall a b w s t e0 out result,
  builder_state_equiv a b -> wrap_expression a w s t e0 = Some (out,result) ->
  exists next, (match w with
    | O => Some (with_value b w s t e0,e0)
    | S _ => let i := length (svars b) in let e := eplus e0 i (-modulus w) in
        Some (with_value (bound (with_var b (mkV RWrap w s t e0)) e w s) w s t e,e)
    end) = Some (next,result) /\ builder_state_equiv out next.
Proof.
  intros a b [|w] s t e0 out result R E; cbn [wrap_expression] in E.
  - destruct (cache_expression_refines _ _ _ _ _ _ _ _ R E) as [-> R'].
    exists (with_value b O s t e0). auto.
  - destruct (native_append_variable a (mkV RWrap (S w) s t e0)) as [[next i]|] eqn:A; [|discriminate].
    destruct (native_bound_rows next (eplus e0 i (-modulus (S w))) (S w) s) as [v|] eqn:B; [|discriminate].
    apply append_variable_exact in A as [I [U _]]. subst next i.
    pose proof (builder_state_variables _ _ (mkV RWrap (S w) s t e0) R) as RV.
    pose proof (native_bound_rows_refines _ _ _ _ _ _ RV B) as RB.
    destruct (cache_expression_refines _ _ _ _ _ _ _ _ RB E) as [V RC].
    cbn beta iota. rewrite <- (bs_vars a b R). subst result.
    eexists. split; [reflexivity|exact RC].
Qed.
(* A single normalization depth and polynomial cap are shared by the Reader,
   the public checker, and the Builder. The reference fuel is S depth. *)
Definition builder_normal_configured (C : context) depth degree limit max_terms : term -> option term :=
  normalize_public (c_sig C) (c_body C)
    (extended_integer_leaf_at depth degree limit max_terms) extended_float_leaf limit depth.
Definition builder_normal_with_terms C degree limit max_terms :=
  builder_normal_configured C (Nat.pred max_depth) degree limit max_terms.

Local Opaque normalize_public Normalize.norm.
Lemma builder_normal_configured_exact : forall C depth degree limit max_terms t u,
  0 <= limit <= uint64_max -> builder_normal_configured C depth degree limit max_terms t = Some u ->
  u = norm (c_sig C) (c_body C) (S depth) t.
Proof.
  intros C depth degree limit max_terms t u L E. unfold builder_normal_configured in E.
  exact (@normalize_public_refines (c_sig C) (c_body C)
    (extended_integer_leaf_at depth degree limit max_terms) extended_float_leaf
    limit depth t u L (extended_primitive_contract_at depth degree limit max_terms L) E).
Qed.
Lemma builder_normal_with_terms_at : forall C degree limit max_terms t u depth,
  (0 < depth)%nat -> 0 <= limit <= uint64_max ->
  normalize_public (c_sig C) (c_body C)
    (extended_integer_leaf_at (Nat.pred depth) degree limit max_terms) extended_float_leaf limit
    (Nat.pred depth) t = Some u ->
  u = norm (c_sig C) (c_body C) depth t.
Proof.
  intros C degree limit max_terms t u [|depth] D L E; [inversion D|].
  cbn [Nat.pred] in E.
  exact (@builder_normal_configured_exact C depth degree limit max_terms t u L E).
Qed.
Lemma builder_normal_with_terms_exact : forall C degree limit max_terms t u,
  0 <= limit <= uint64_max -> builder_normal_with_terms C degree limit max_terms t = Some u ->
  u = nf (c_sig C) (c_body C) t.
Proof.
  intros C degree limit max_terms t u L E. unfold builder_normal_with_terms, builder_normal_configured in E. unfold nf.
  exact (@builder_normal_with_terms_at C degree limit max_terms t u max_depth
    ltac:(unfold max_depth; lia) L E).
Qed.

Definition builder_normal C degree limit :=
  builder_normal_with_terms C degree limit native_default_polynomial_terms.
Lemma builder_normal_at : forall C degree limit t u depth,
  (0 < depth)%nat -> 0 <= limit <= uint64_max ->
  normalize_public (c_sig C) (c_body C)
    (extended_integer_leaf (Nat.pred depth) degree limit) extended_float_leaf limit
    (Nat.pred depth) t = Some u ->
  u = norm (c_sig C) (c_body C) depth t.
Proof.
  intros C degree limit t u depth D L E.
  exact (@builder_normal_with_terms_at C degree limit native_default_polynomial_terms t u depth D L E).
Qed.
Lemma builder_normal_exact : forall C degree limit t u,
  0 <= limit <= uint64_max -> builder_normal C degree limit t = Some u ->
  u = nf (c_sig C) (c_body C) t.
Proof.
  intros C degree limit t u L E.
  exact (@builder_normal_with_terms_exact C degree limit native_default_polynomial_terms t u L E).
Qed.
Local Transparent normalize_public Normalize.norm.

Definition polynomial_value_step_with_terms (C : context) depth degree limit max_terms (run : variable_step) a t w s : option (state*expr) :=
    if int_ty_ok w s then
      match builder_normal_configured C depth degree limit max_terms t with
      | Some u => match tree_find_expression (svalues a) w s u with
        | Some e => Some (a,e)
        | None => match read_run_at w s limit degree max_terms (S depth) 0 u with
          | Some (p,_) => match fst p with
            | [] => match checked_wide (twrap w s (snd p)) with
              | Some z => cache_expression a w s u (enone z)
              | None => None end
            | ms => match single ms (snd p) with
              | Some fs => match run a w s fs with
                | Some (a1,i) => cache_expression a1 w s u (evar i)
                | None => None end
              | None => match monomial_rows_with run w s a ms with
                | Some (a1,rows) => match checked_wide (centered w (snd p)) with
                  | Some z => wrap_expression a1 w s u (mkE rows z)
                  | None => None end
                | None => None end end end
          | None => None end end
      | None => None end
    else None.
Theorem polynomial_value_step_with_terms_refines : forall C depth degree limit max_terms G k run,
  0 <= limit <= uint64_max -> variable_step_refines (c_sig C) (c_body C) G (S depth) k run ->
  forall a b t w s out e, builder_state_equiv a b -> polynomial_value_step_with_terms C depth degree limit max_terms run a t w s = Some (out,e) ->
  exists next, Linear.value (c_sig C) (c_body C) G (S depth) (S k) b t w s = Some (next,e) /\ builder_state_equiv out next.
Proof.
  intros C depth degree limit max_terms G k run L V a b t w s out e R E.
  unfold polynomial_value_step_with_terms in E. destruct (int_ty_ok w s) eqn:T; [|discriminate].
  destruct (builder_normal_configured C depth degree limit max_terms t) as [u|] eqn:N; [|discriminate].
  rewrite tree_find_expression_exact in E.
  pose proof (builder_normal_configured_exact _ _ _ _ _ _ _ L N) as NF.
  cbn [Linear.value]. fold (Linear.variable (c_sig C) (c_body C) G (S depth)).
  rewrite <- NF, <- (bs_values a b R).
  destruct (find_value (svalues a) w s u) as [cached|] eqn:C0.
  - inversion E; subst. exists b. auto.
  - destruct (read_run_at w s limit degree max_terms (S depth) 0 u) as [[p used]|] eqn:P; [|discriminate].
    pose proof (admitted_coefficient_modulus w s T) as M.
    destruct (reader_read_refines_at w s limit degree max_terms M L (S depth) 0 u p used ltac:(lia) P) as [PE _].
    rewrite <- PE. destruct p as [ms c]. cbn [fst snd] in E |- *.
    destruct ms as [|row ms].
    + destruct (checked_wide (twrap w s c)) as [z|] eqn:Z0; [|discriminate].
      apply checked_wide_exact in Z0 as [Z0 _]. subst z.
      destruct (cache_expression_refines _ _ _ _ _ _ _ _ R E) as [-> R'].
      exists (with_value b w s u (enone (twrap w s c))). auto.
    + destruct (single (row::ms) c) as [fs|] eqn:S0.
      * destruct (run a w s fs) as [[a1 i]|] eqn:A; [|discriminate].
        destruct (V _ _ _ _ _ _ _ R A) as [b1 [B R1]].
        rewrite B. destruct (cache_expression_refines _ _ _ _ _ _ _ _ R1 E) as [-> R'].
        exists (with_value b1 w s u (evar i)). auto.
      * destruct (monomial_rows_with run w s a (row::ms)) as [[a1 rows]|] eqn:A; [|discriminate].
        destruct (checked_wide (centered w c)) as [z|] eqn:Z0; [|discriminate].
        apply checked_wide_exact in Z0 as [Z0 _]. subst z.
        destruct (monomial_rows_with_refines (c_sig C) (c_body C) G (S depth) k run _ _ _ _ _ _ _ V R A) as [b1 [B R1]].
        rewrite B. eapply wrap_expression_refines; eauto.
Qed.
Definition polynomial_value_run_with_terms (C : context) depth degree limit max_terms : value_procedure :=
  fun fuel a t w s => match fuel with
  | O => None
  | S k => polynomial_value_step_with_terms C depth degree limit max_terms (factor_variable_run k) a t w s end.
Theorem polynomial_value_with_terms_corresponds : forall C depth degree limit max_terms G,
  0 <= limit <= uint64_max -> value_corresponds (c_sig C) (c_body C) G (S depth) (polynomial_value_run_with_terms C depth degree limit max_terms).
Proof.
  intros C depth degree limit max_terms G L [|k] a b t w s out e R E; [discriminate|].
  eapply polynomial_value_step_with_terms_refines; [exact L| |exact R|exact E].
  unfold variable_step_refines. intros. eapply factor_variable_refines; eauto.
Qed.
(* Default entry points retain their previous types and computational behavior. *)
Definition polynomial_value_step C degree limit :=
  polynomial_value_step_with_terms C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition polynomial_value_step_refines C degree limit :=
  polynomial_value_step_with_terms_refines C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition polynomial_value_run C degree limit :=
  polynomial_value_run_with_terms C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition polynomial_value_corresponds C degree limit :=
  polynomial_value_with_terms_corresponds C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition normalized_value := polynomial_value_run.
Theorem normalized_value_corresponds : forall C degree limit G,
  0 <= limit <= uint64_max -> value_corresponds (c_sig C) (c_body C) G max_depth (normalized_value C degree limit).
Proof. exact polynomial_value_corresponds. Qed.

Arguments polynomial_value_run _ _%_nat_scope _%_Z_scope _%_nat_scope _ _ _%_nat_scope _.
Example polynomial_allocates_wrap :
  match polynomial_value_run chain_context 8 100 3 Linear.empty
    (Prim AddWrap 8 true [Var 0;Var 1]) 8 true with
  | Some (out,e) => length (svars out) = 3%nat /\ length (scons out) = 6%nat /\
                    eterms e = [(0%nat,1);(1%nat,1);(2%nat,-256)]
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example polynomial_math_has_no_wrap :
  match polynomial_value_run chain_context 8 100 3 Linear.empty
    (Prim AddWrap 0 true [Var 0;Var 1]) 0 true with
  | Some (out,e) => length (svars out) = 2%nat /\ scons out = [] /\ eterms e = [(0%nat,1);(1%nat,1)]
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* A preexisting variable can have a lower index even if its monomial is
   visited later. The reference cache retains registration order while the
   native map view is sorted at each helper boundary. *)
Example descending_expression_cache_admitted :
  let e := mkE [(1%nat,1);(0%nat,2)] 0 in
  cache_expression Linear.empty 0 true (Var 0) e =
    Some (with_value Linear.empty 0 true (Var 0) e,e).
Proof. vm_compute. reflexivity. Qed.
Example repeated_expression_key_refused :
  cache_expression Linear.empty 0 true (Var 0) (mkE [(1%nat,1);(1%nat,2)] 0) = None.
Proof. vm_compute. reflexivity. Qed.

Example polynomial_reuses_later_monomial_first :
  match polynomial_value_run chain_context 8 100 3 Linear.empty (Var 1) 0 true with
  | Some (a,_) =>
      match polynomial_value_run chain_context 8 100 3 a
        (Prim AddWrap 0 true [Var 0;Var 1]) 0 true with
      | Some (out,e) => length (svars out) = 2%nat /\ eterms e = [(1%nat,1);(0%nat,1)] /\
                        machine_finish e 0 = Some {| terms := [(0%nat,1);(1%nat,1)]; constant := 0 |}
      | None => False end
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem cache_expression_native_view : forall a w s t e out result,
  cache_expression a w s t e = Some (out,result) ->
  result = e /\ uint_key_rows (canonical_rows (eterms e)) /\
  canonical_rows (eterms e) = map_rows_of_list (eterms e) /\
  expr_equiv (mkE (canonical_rows (eterms e)) (econst e)) e.
Proof.
  intros a w s t e out result E. unfold cache_expression in E.
  destruct (expression_keys_unique e) eqn:U; [|discriminate]. inversion E; subst result out.
  unfold expression_keys_unique in U. split; [reflexivity|].
  split; [now apply canonical_rows_key_order|]. split.
  - apply canonical_rows_map_exact. now apply distinct_keys_exact.
  - apply canonical_expression_equiv.
Qed.

Example polynomial_configured_cap_one_refuses_two_terms :
  polynomial_value_run_with_terms chain_context (Nat.pred max_depth) 8 100 1 3%nat Linear.empty
    (Prim AddWrap 0 true [Var 0;Var 1]) 0%nat true = None.
Proof. vm_compute. reflexivity. Qed.
Example polynomial_configured_cap_two_accepts_two_terms :
  match polynomial_value_run_with_terms chain_context (Nat.pred max_depth) 8 100 2 3%nat Linear.empty
    (Prim AddWrap 0 true [Var 0;Var 1]) 0%nat true with
  | Some (out,e) => length (svars out) = 2%nat /\ scons out = [] /\
                    eterms e = [(0%nat,1);(1%nat,1)]
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
