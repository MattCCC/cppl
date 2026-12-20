(* Checked row emission for the conversion and quotient/remainder branches of
   Builder in kernel/src/linear.cpp. These operations preserve the positional
   relation to Linear.v, without assuming the final arithmetic system agrees.
   Allocation, native map representation and C++ execution remain separate. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Linear Certificate NativeBuilderRows
  NativeBuilderMachine NativeBuilderArithmetic NativeAtomicBuilder NativeFitsBuilder
  NativeBuilderRegistration NativePolynomialBuilder NativeArithmeticCertificate NativeBuilderTableLookup.
Import ListNotations.
Local Open Scope Z_scope.

Lemma builder_state_range : forall a b i r,
  builder_state_equiv a b -> builder_state_equiv (with_range a i r) (with_range b i r).
Proof.
  intros a b i r R. destruct R. constructor;
    cbn [with_range svars svalues svarmap sdivs sranges scons sdisj]; try assumption; congruence.
Qed.
Lemma builder_state_division : forall a b w s t,
  builder_state_equiv a b -> builder_state_equiv (with_div a w s t) (with_div b w s t).
Proof.
  intros a b w s t R. destruct R. constructor;
    cbn [with_div svars svalues svarmap sdivs sranges scons sdisj]; try assumption; congruence.
Qed.
Definition native_either_rows (a : state) (l : expr) (x : Z) (r : expr) (y : Z) : option state :=
  match machine_finish l x with
  | Some c => option_map (fun d => with_disj a (c,d)) (machine_finish r y)
  | None => None end.
Lemma native_either_refines : forall a b l l' x r r' y out,
  builder_state_equiv a b -> expr_equiv l l' -> expr_equiv r r' ->
  native_either_rows a l x r y = Some out -> builder_state_equiv out (either b l' x r' y).
Proof.
  intros a b l l' x r r' y out R L RR E. unfold native_either_rows in E.
  destruct (machine_finish l x) as [c|] eqn:C; [|discriminate].
  destruct (machine_finish r y) as [d|] eqn:D; cbn [option_map] in E; [|discriminate].
  inversion E; subst out. unfold either. apply builder_state_disjunction; [exact R|].
  split; cbn [fst snd]; eapply finish_expression_equiv; eauto.
Qed.
Definition native_same_sign (a : state) (dividend rem : expr) : option state :=
  match machine_scaled rem (-1) with
  | Some negrem => match native_either_rows a dividend 1 negrem 0 with
    | Some a1 => match machine_scaled dividend (-1) with
      | Some negdiv => native_either_rows a1 negdiv 0 rem 0
      | None => None end
    | None => None end
  | None => None end.
Lemma native_same_sign_refines : forall a b dividend rem out,
  builder_state_equiv a b -> native_same_sign a dividend rem = Some out ->
  builder_state_equiv out (same_sign b dividend rem).
Proof.
  intros a b dividend rem out R E. unfold native_same_sign in E.
  destruct (machine_scaled rem (-1)) as [negrem|] eqn:N; [|discriminate].
  destruct (native_either_rows a dividend 1 negrem 0) as [a1|] eqn:A; [|discriminate].
  destruct (machine_scaled dividend (-1)) as [negdiv|] eqn:D; [|discriminate].
  assert (NR : expr_equiv negrem (eneg rem)) by
    (eapply negated_expression_equiv; [intros sg; reflexivity|exact N]).
  assert (ND : expr_equiv negdiv (eneg dividend)) by
    (eapply negated_expression_equiv; [intros sg; reflexivity|exact D]).
  unfold same_sign. eapply native_either_refines; [|exact ND|intros sg; reflexivity|exact E].
  eapply native_either_refines; [exact R|intros sg; reflexivity|exact NR|exact A].
Qed.
Lemma native_before_equiv : forall a b l l' r r' margin out,
  builder_state_equiv a b -> expr_equiv l l' -> expr_equiv r r' ->
  native_before_row a l r margin = Some out -> builder_state_equiv out (before b l' r' margin).
Proof.
  intros a b l l' r r' margin out R L RR E. unfold native_before_row in E.
  destruct (machine_linear l r margin) as [c|] eqn:C; cbn [option_map] in E; [|discriminate].
  inversion E; subst out. unfold before, constrain. apply builder_state_row; [exact R|].
  intros sg. rewrite (machine_linear_refines _ _ _ _ C sg).
  assert (V : eval_e sg (esub l r) = eval_e sg (esub l' r')).
  { rewrite !eval_esub, (L sg), (RR sg). reflexivity. }
  unfold Certificate.value, finish, eval_e in *. cbn [terms constant]. lia.
Qed.
Lemma native_equal_equiv : forall a b l l' r r' out,
  builder_state_equiv a b -> expr_equiv l l' -> expr_equiv r r' ->
  native_equal_rows a l r = Some out -> builder_state_equiv out (Linear.equal b l' r').
Proof.
  intros a b l l' r r' out R L RR E. unfold native_equal_rows in E.
  destruct (native_before_row a l r 0) as [next|] eqn:N; [|discriminate].
  unfold Linear.equal. eapply native_before_equiv; [|exact RR|exact L|exact E].
  eapply native_before_equiv; [exact R|exact L|exact RR|exact N].
Qed.

(* The remainder can have been registered first. Sort the two map entries
   rather than refusing that legitimate native order. A duplicate slot is
   still rejected; two different quotient/remainder terms need distinct slots. *)
Definition division_identity (q r : nat) (c : Z) : option expr :=
  match Nat.compare q r with
  | Eq => None
  | Lt => Some (mkE [(q,c);(r,1)] 0)
  | Gt => Some (mkE [(r,1);(q,c)] 0) end.
Lemma division_identity_refines : forall q r c e,
  division_identity q r c = Some e -> expr_equiv e (mkE [(q,c);(r,1)] 0).
Proof.
  intros q r c e E. unfold division_identity in E. destruct (Nat.compare q r); [discriminate| |].
  - inversion E; subst. intros sg. reflexivity.
  - inversion E; subst. intros sg. unfold eval_e, linear; cbn [eterms econst fold_right fst snd]. ring.
Qed.

Definition native_known_divisor (a : state) (s : bool) (c : Z) (q r : nat) (dividend : expr) : option state :=
  if (-1 <=? c) && (c <=? 1) then Some a else
  let rem := evar r in
  match division_identity q r c, checked_wide (Z.abs c) with
  | Some identity,Some absolute =>
    match checked_wide (absolute - 1) with
    | Some largest => match native_equal_rows a dividend identity with
      | Some a1 => match native_constrain_row a1 rem (-largest) with
        | Some a2 => if negb s then Some a2 else
          match machine_scaled rem (-1) with
          | Some negrem => match native_constrain_row a2 negrem (-largest) with
            | Some a3 => native_same_sign a3 dividend rem
            | None => None end
          | None => None end
        | None => None end
      | None => None end
    | None => None end
  | _,_ => None end.
Theorem native_known_divisor_refines : forall a b s c q r dividend out,
  builder_state_equiv a b -> native_known_divisor a s c q r dividend = Some out ->
  exists next, known_divisor b s c q r dividend = Some next /\ builder_state_equiv out next.
Proof.
  intros a b s c q r dividend out R E. unfold native_known_divisor in E; unfold known_divisor.
  destruct ((-1 <=? c) && (c <=? 1)); [inversion E; subst; exists b; auto|].
  destruct (division_identity q r c) as [identity|] eqn:I; [|discriminate].
  destruct (checked_wide (Z.abs c)) as [absolute|] eqn:Abs; [|discriminate].
  apply checked_wide_exact in Abs as [Abs _]. subst absolute.
  destruct (checked_wide (Z.abs c-1)) as [largest|] eqn:L; [|discriminate].
  apply checked_wide_exact in L as [L _]. subst largest.
  destruct (native_equal_rows a dividend identity) as [a1|] eqn:A; [|discriminate].
  assert (R1 : builder_state_equiv a1 (Linear.equal b dividend (mkE [(q,c);(r,1)] 0))).
  { eapply native_equal_equiv; [exact R|intros sg; reflexivity|eapply division_identity_refines; exact I|exact A]. }
  destruct (native_constrain_row a1 (evar r) (- (Z.abs c-1))) as [a2|] eqn:B; [|discriminate].
  assert (R2 : builder_state_equiv a2
    (constrain (Linear.equal b dividend (mkE [(q,c);(r,1)] 0)) (evar r) (- (Z.abs c-1)))).
  { eapply native_constrain_row_refines; [exact R1|intros sg; reflexivity|exact B]. }
  destruct (negb s); [inversion E; subst; eexists; split; [reflexivity|exact R2]|].
  destruct (machine_scaled (evar r) (-1)) as [negrem|] eqn:N; [|discriminate].
  destruct (native_constrain_row a2 negrem (- (Z.abs c-1))) as [a3|] eqn:C; [|discriminate].
  eexists; split; [reflexivity|]. eapply native_same_sign_refines; [|exact E].
  eapply native_constrain_row_refines; [exact R2| |exact C].
  eapply negated_expression_equiv; [intros sg; reflexivity|exact N].
Qed.
Definition native_unknown_divisor (a : state) (s : bool) (dividend rem d : expr) : option state :=
  match machine_subtract rem d with
  | Some excess => match native_either_rows a d 0 excess 1 with
    | Some a1 => if negb s then
        match machine_subtract rem dividend with
        | Some within => native_constrain_row a1 within 0 | None => None end
      else match machine_scaled rem (-1) with
        | Some negrem => match machine_subtract negrem d with
          | Some shortfall => match native_either_rows a1 d 0 shortfall 1 with
            | Some a2 =>
              match machine_scaled d (-1), machine_scaled shortfall (-1) with
              | Some negd, Some upper =>
                match native_either_rows a2 negd 0 upper 1 with
                | Some a3 => match machine_scaled excess (-1) with
                  | Some lower => match native_either_rows a3 negd 0 lower 1 with
                    | Some a4 => native_same_sign a4 dividend rem | None => None end
                  | None => None end
                | None => None end
              | _, _ => None end
            | None => None end
          | None => None end
        | None => None end
    | None => None end
  | None => None end.
Theorem native_unknown_divisor_refines : forall a b s dividend rem d out,
  builder_state_equiv a b -> native_unknown_divisor a s dividend rem d = Some out ->
  exists next, unknown_divisor (Some (b,d)) s dividend rem = Some next /\ builder_state_equiv out next.
Proof.
  intros a b s dividend rem d out R E. unfold native_unknown_divisor in E; cbn [unknown_divisor].
  destruct (machine_subtract rem d) as [excess|] eqn:X; [|discriminate].
  destruct (native_either_rows a d 0 excess 1) as [a1|] eqn:A; [|discriminate].
  assert (R1 : builder_state_equiv a1 (either b d 0 (esub rem d) 1)).
  { eapply native_either_refines; [exact R|intros sg; reflexivity|exact (machine_subtract_refines _ _ _ X)|exact A]. }
  destruct (negb s).
  - destruct (machine_subtract rem dividend) as [within|] eqn:W; [|discriminate].
    eexists; split; [reflexivity|]. eapply native_constrain_row_refines; [exact R1|exact (machine_subtract_refines _ _ _ W)|exact E].
  - destruct (machine_scaled rem (-1)) as [negrem|] eqn:N; [|discriminate].
    destruct (machine_subtract negrem d) as [shortfall|] eqn:S; [|discriminate].
    destruct (native_either_rows a1 d 0 shortfall 1) as [a2|] eqn:B; [|discriminate].
    destruct (machine_scaled d (-1)) as [negd|] eqn:D; [|discriminate].
    destruct (machine_scaled shortfall (-1)) as [upper|] eqn:U; [|discriminate].
    destruct (native_either_rows a2 negd 0 upper 1) as [a3|] eqn:C; [|discriminate].
    destruct (machine_scaled excess (-1)) as [lower|] eqn:L; [|discriminate].
    destruct (native_either_rows a3 negd 0 lower 1) as [a4|] eqn:F; [|discriminate].
    assert (ND : expr_equiv negd (eneg d)) by
      (eapply negated_expression_equiv; [intros sg; reflexivity|exact D]).
    assert (NS : expr_equiv shortfall (esub (eneg rem) d)).
    { intros sg. rewrite (machine_subtract_refines _ _ _ S sg), !eval_esub.
      rewrite (negated_expression_equiv rem rem negrem ltac:(intros z; reflexivity) N sg). reflexivity. }
    eexists; split; [reflexivity|]. eapply native_same_sign_refines; [|exact E].
    eapply native_either_refines; [|exact ND|eapply negated_expression_equiv; [exact (machine_subtract_refines _ _ _ X)|exact L]|exact F].
    eapply native_either_refines; [|exact ND|eapply negated_expression_equiv; [exact NS|exact U]|exact C].
    eapply native_either_refines; [exact R1|intros sg; reflexivity|exact NS|exact B].
Qed.

(* Conversion rows: exact widening (including into mathematical integers),
   or a fresh wrap variable and the two equality constraints. *)
Definition conversion_rows_run a i w s fw fs t operand : option state :=
  let exact := fun st => native_equal_rows st (evar i) operand in
  let ranged := match tree_find_range (sranges a) i with Some _ => None | None =>
    exact (with_range a i (min_int fw fs,max_int fw fs)) end in
  let wrapped := match native_append_variable a (mkV RWrap w s (Prim OConvert w s [t]) operand) with
    | Some (a1,j) => let reduced := eplus operand j (-modulus w) in
        if expression_keys_unique reduced then native_equal_rows a1 (evar i) reduced else None
    | None => None end in
  match fw,w with
  | O,O => exact a
  | O,S _ => wrapped
  | S _,O => ranged
  | S _,S _ => if (min_int w s <=? min_int fw fs) && (max_int fw fs <=? max_int w s)
                 then ranged else wrapped
  end.
Definition conversion_rows_reference b i w s fw fs t operand : state :=
  let wrapped := Linear.equal (with_var b (mkV RWrap w s (Prim OConvert w s [t]) operand))
    (evar i) (eplus operand (length (svars b)) (-modulus w)) in
  let ranged := Linear.equal (with_range b i (min_int fw fs,max_int fw fs)) (evar i) operand in
  match fw,w with
  | O,O => Linear.equal b (evar i) operand
  | O,S _ => wrapped
  | S _,O => ranged
  | S _,S _ => if (min_int w s <=? min_int fw fs) && (max_int fw fs <=? max_int w s)
                 then ranged else wrapped
  end.
Theorem conversion_rows_refines : forall a b i w s fw fs t operand out,
  builder_state_equiv a b -> conversion_rows_run a i w s fw fs t operand = Some out ->
  builder_state_equiv out (conversion_rows_reference b i w s fw fs t operand).
Proof.
  intros a b i w s fw fs t operand out R E.
  unfold conversion_rows_run in E; rewrite tree_find_range_exact in E; unfold conversion_rows_reference.
  destruct fw as [|fw], w as [|w]; cbn beta iota zeta in *;
    try (destruct ((min_int (S w) s <=? min_int (S fw) fs) && (max_int (S fw) fs <=? max_int (S w) s)));
    try solve [eapply native_equal_rows_refines; [exact R|exact E]];
    try solve [destruct (find_range (sranges a) i); [discriminate|];
      eapply native_equal_rows_refines; [exact (builder_state_range a b i _ R)|exact E]];
    match type of E with
    | context [native_append_variable a ?v] =>
      destruct (native_append_variable a v) as [[a1 j]|] eqn:A; [|discriminate];
      apply append_variable_exact in A as [I [U _]]; subst a1 j;
      destruct (expression_keys_unique (eplus operand (length (svars a)) (-modulus (S w)))); [|discriminate];
      (* Fix the input states before applying refinement: inferring the
         left state from the reference result leaves it unconstrained. *)
      pose proof (builder_state_variables a b v R) as RV;
      pose proof (native_equal_rows_refines (with_var a v) (with_var b v)
        (evar i) (eplus operand (length (svars a)) (-modulus (S w))) out RV E) as RE;
      rewrite (bs_vars a b R) in RE; exact RE
    end.
Qed.

Example known_divisor_small_no_rows : native_known_divisor Linear.empty true 1 0%nat 1%nat (evar 2) = Some Linear.empty.
Proof. reflexivity. Qed.
Example known_divisor_duplicate_slot_refused : native_known_divisor Linear.empty true 3 0%nat 0%nat (evar 2) = None.
Proof. vm_compute. reflexivity. Qed.
Example known_divisor_signed_rows :
  match native_known_divisor Linear.empty true 3 0%nat 1%nat (evar 2) with
  | Some out => length (scons out) = 4%nat /\ length (sdisj out) = 2%nat
  | None => False end.
Proof. vm_compute. split; reflexivity. Qed.
Example unknown_divisor_unsigned_rows :
  match native_unknown_divisor Linear.empty false (evar 0) (evar 1) (evar 2) with
  | Some out => length (scons out) = 1%nat /\ length (sdisj out) = 1%nat
  | None => False end.
Proof. vm_compute. split; reflexivity. Qed.
Example reverse_registration_identity :
  division_identity 1%nat 0%nat 3 = Some (mkE [(0%nat,1);(1%nat,3)] 0).
Proof. reflexivity. Qed.
Example minimum_absolute_divisor_refused :
  native_known_divisor Linear.empty true (-wide_limit) 0%nat 1%nat (evar 2) = None.
Proof. vm_compute. reflexivity. Qed.
