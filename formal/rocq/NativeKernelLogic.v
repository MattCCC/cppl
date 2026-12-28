(* Symbolic execution of the kernel's functions with NativeCxxLogic.

   `enter` replaces a call of a kernel function by its body, computed from the
   source tree; `go` then runs the body, one machine operation at a time, as
   far as the goal determines what happens. What it leaves are the decisions
   the code makes on unknown data, and the facts the specification asks for. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxOrder
  NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelDepth NativeKernelObjects NativeKernelEncoding NativeKernelValues
  Syntax CheckedSubstitution NativeKernelTrees.
Import ListNotations.
Local Open Scope exec_scope.

(* What a call yields. *)
Definition yields (v : value) (r : rv) : Prop := r = RVal v.

(* A call ends as its body does. *)
Lemma wp_enter : forall refuse i args Q E s, wp (kernel_body refuse (kernel refuse) i args) Q E s -> wp (kernel refuse i args) Q E s.
Proof. intros refuse i args Q E s [o [R H]]. exists o. split; [apply kernel_ends, R | exact H]. Qed.
Lemma pure_enter : forall refuse i args M n P X,
  pure (kernel_body refuse (kernel refuse) i args) M n P X -> pure (kernel refuse i args) M n P X.
Proof. intros refuse i args M n P X H. apply wp_enter, H. Qed.

(* The machine operations stay; everything the compiler decides is computed. *)
Declare Reduction residual := lazy -[
  kernel ret undefined diverge raise chain catching quiet with_cell spanned destroying acquire load peek store part read located
  copy obtain moved_from initialize into bind_reference store_converted assign_from truthy equality binary compound prefix_unary cast pointee
  subscript holds get_if get_alternative visit_instances map_emplace map_find map_erase map_subscript call_method observe to_string
  make_unique make_shared ordering bit_width limit_max extremum overflowing swap merge repeat range_over for_each elements members_of
  then_ anchor among in_any_order turn watched run_groups select_default switch recursive kernel_layout coerce blank fresh has_type
  field_access member truth dereference arrow index_any call_member finish with_order construct
  by_order map_compare compared_find compared_emplace natural_order
  VBool VSize enc_ty enc_of_term enc_of_prop op_number fop_number sign_number fmt_number].

(* The body of a function for any arguments; then the arguments. *)
Ltac residual_body refuse call i args :=
  lazymatch args with
  | [] => let b := constr:(kernel_body refuse call i []) in eval residual in b
  | [?a] => let b := constr:(fun x => kernel_body refuse call i [x]) in
      let r := eval residual in b in eval cbv beta in (r a)
  | [?a; ?b'] => let b := constr:(fun x y => kernel_body refuse call i [x; y]) in
      let r := eval residual in b in eval cbv beta in (r a b')
  | [?a; ?b'; ?c] => let b := constr:(fun x y z => kernel_body refuse call i [x; y; z]) in
      let r := eval residual in b in eval cbv beta in (r a b' c)
  | [?a; ?b'; ?c; ?d] => let b := constr:(fun x y z w => kernel_body refuse call i [x; y; z; w]) in
      let r := eval residual in b in eval cbv beta in (r a b' c d)
  | [?a; ?b'; ?c; ?d; ?e] => let b := constr:(fun x y z w v => kernel_body refuse call i [x; y; z; w; v]) in
      let r := eval residual in b in eval cbv beta in (r a b' c d e)
  | [?a; ?b'; ?c; ?d; ?e; ?f] => let b := constr:(fun x y z w v u => kernel_body refuse call i [x; y; z; w; v; u]) in
      let r := eval residual in b in eval cbv beta in (r a b' c d e f)
  | [?a; ?b'; ?c; ?d; ?e; ?f; ?g] => let b := constr:(fun x y z w v u t => kernel_body refuse call i [x; y; z; w; v; u; t]) in
      let r := eval residual in b in eval cbv beta in (r a b' c d e f g)
  | [?a; ?b'; ?c; ?d; ?e; ?f; ?g; ?h] => let b := constr:(fun x y z w v u t s => kernel_body refuse call i [x; y; z; w; v; u; t; s]) in
      let r := eval residual in b in eval cbv beta in (r a b' c d e f g h)
  end.
Ltac enter :=
  lazymatch goal with
  | |- pure (kernel _ _ _) _ _ _ _ => apply pure_enter
  | |- wp (kernel _ _ _) _ _ _ => apply wp_enter
  | _ => idtac
  end;
  lazymatch goal with
  | |- pure (kernel_body ?refuse ?call ?i ?args) ?M ?n ?P ?X =>
      let r := residual_body refuse call i args in change (pure r M n P X)
  | |- wp (kernel_body ?refuse ?call ?i ?args) ?Q ?E ?s =>
      let r := residual_body refuse call i args in change (wp r Q E s)
  end.
(* Arguments that the parameters' types make the same object. *)
Definition alike (refuse : platform) (i : positive) (args args' : list rv) : Prop :=
  forall call, kernel_body refuse call i args = kernel_body refuse call i args'.
Lemma wp_alike : forall refuse i args args' Q E s, alike refuse i args args' ->
  wp (kernel refuse i args') Q E s -> wp (kernel refuse i args) Q E s.
Proof.
  intros refuse i args args' Q E s A [o [[k R] H]]. exists o. split; [|exact H]. exists k. intros d L. rewrite <- (R d L). unfold kernel.
  destruct d as [|d]; [reflexivity|]. cbn [kernel_at]. rewrite A. reflexivity.
Qed.
Lemma pure_alike : forall refuse i args args' M n P X, alike refuse i args args' ->
  pure (kernel refuse i args') M n P X -> pure (kernel refuse i args) M n P X.
Proof.
  intros. eapply wp_alike; eassumption.
Qed.
Ltac literal_arguments :=
  intros; intros call;
  lazymatch goal with |- kernel_body ?r _ ?i ?x = kernel_body _ _ _ ?y =>
    let u := residual_body r call i x in let w := residual_body r call i y in change (u = w) end;
  reflexivity.
(* Functions whose calls are run instead of specified: the small constructors
   and forwarders. *)
Variant inlined (i : positive) : Prop := Inlined.
Create HintDb inlined_functions discriminated.

Ltac literal z := lazymatch z with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac | (?a - ?b)%Z => literal a; literal b end.
(* Bounds of the kernel's objects as inequalities between numerals. *)
Ltac numerals :=
  unfold fits_byte, fits_width, fits_index, fits_size, fits_wide, fits_long, fits_word in *;
  repeat match goal with
  | H : context [(2 ^ ?e)%Z] |- _ => literal e; let r := eval vm_compute in (2 ^ e)%Z in change (2 ^ e)%Z with r in H
  | |- context [(2 ^ ?e)%Z] => literal e; let r := eval vm_compute in (2 ^ e)%Z in change (2 ^ e)%Z with r
  end.
(* Linear arithmetic, with quotients and remainders by constants. *)
Ltac arithmetic := first [lia | Z.div_mod_to_equations; lia].
(* Ranges of integer kinds. *)
Ltac range :=
  lazymatch goal with
  | |- in_kind ?k ?z = true =>
      apply in_range; let l := eval vm_compute in (lowest k) in let h := eval vm_compute in (highest k) in
      change (l <= z <= h)%Z; try solve [arithmetic]
  end.

(* The object of a tree of the model whose form is known. *)
Ltac open_tree t :=
  lazymatch t with
  | enc_ty (TInt ?w ?s) => rewrite (enc_ty_int w s)
  | enc_ty (TValue ?i ?ts) => rewrite (enc_ty_value i ts)
  | enc_ty (TIndexed ?U ?k) => rewrite (enc_ty_indexed U k)
  | enc_ty (TFloat ?F) => rewrite (enc_ty_float F)
  | enc_of_term (Var ?i) => rewrite (enc_term_var i)
  | enc_of_term (Lit ?w ?s ?v) => rewrite (enc_term_lit w s v)
  | enc_of_term (Call ?d ?ts) => rewrite (enc_term_call d ts)
  | enc_of_term (Prim ?o ?w ?s ?ts) => rewrite (enc_term_prim o w s ts)
  | enc_of_term (Proj ?D ?i ?u) => rewrite (enc_term_proj D i u)
  | enc_of_term (Elem ?D ?u ?x) => rewrite (enc_term_elem D u x)
  | enc_of_term (FLit ?F ?b) => rewrite (enc_term_flit F b)
  | enc_of_term (FPrim ?o ?T ?ts) => rewrite (enc_term_fprim o T ts)
  | enc_of_prop (PEq ?T ?a ?b) => rewrite (enc_prop_eq T a b)
  | enc_of_prop (PAll ?T ?P) => rewrite (enc_prop_all T P)
  | enc_of_prop (PEx ?T ?P) => rewrite (enc_prop_ex T P)
  | enc_of_prop (PImp ?P ?Q) => rewrite (enc_prop_imp P Q)
  | enc_of_prop (PAnd ?P ?Q) => rewrite (enc_prop_and P Q)
  | enc_of_prop (POr ?P ?Q) => rewrite (enc_prop_or P Q)
  | enc_of_prop PFalse => rewrite enc_prop_false
  | _ => idtac
  end.
Ltac step_get_tac := lazymatch goal with |- step_get _ ?v = _ => open_tree v; cbn [step_get field_get Pos.eqb]; reflexivity end.

(* What a store reads at a place. *)
Ltac lookup_tac :=
  lazymatch goal with
  | |- lookup ?a ((?a, _) :: _) = _ => cbn [lookup]; rewrite Nat.eqb_refl; reflexivity
  | |- lookup _ ((_, _) :: _) = _ => apply lookup_there; [lookup_tac | lia]
  | |- lookup ?a (update ?a _ _) = _ => eapply update_same; lookup_tac
  | |- lookup _ (update _ _ _) = _ => erewrite update_other; [lookup_tac | lookup_tac | lia]
  | H : lookup ?a ?M = _ |- lookup ?a ?M = _ => exact H
  end.
Ltac below_tac :=
  match goal with
  | H : below ?n ?M |- below ?n ?M => exact H
  | |- below _ (_ :: _) => apply below_cons; [below_tac | lia]
  | |- below _ (update _ _ _) => apply below_update; below_tac
  | H : below _ ?M |- below _ ?M => eapply below_later; [exact H | lia]
  | |- below _ [] => apply below_nil
  end.
Ltac extends_tac :=
  lazymatch goal with
  | |- extends ?M ?M => apply extends_refl
  | H : extends ?M ?M' |- extends ?M ?M' => exact H
  | |- extends ?M (_ :: _) =>
      match goal with B : below ?n M |- _ => apply (extends_cons M _ _ _ n); [extends_tac | exact B | lia]
                 | H : extends M ?M1, B : below ?n ?M1 |- _ =>
                     apply (extends_trans _ M1); [exact H | apply (extends_cons M1 _ _ _ n); [extends_tac | exact B | lia]] end
  | |- extends ?M (update _ _ _) =>
      match goal with B : below ?n M |- _ => eapply (extends_update M _ n); [extends_tac | exact B | lia | lookup_tac] end
  | H : extends ?M1 ?M' |- extends ?M ?M' => apply (extends_trans _ M1); [extends_tac | exact H]
  end.
Ltac fetch_tac :=
  lazymatch goal with
  | |- fetch ?M (member ?p ?f) = _ => eapply fetch_member; [fetch_tac | step_get_tac]
  | |- fetch ((?a, Cell _ _) :: _) (at_cell ?a) = _ => unfold at_cell; rewrite fetch_here; cbn [path_get]; reflexivity
  | |- fetch ((?a, Cell _ _) :: _) (Place ?a None _) = _ =>
      rewrite fetch_here; cbn [path_get step_get field_get Pos.eqb nth_error Nat.eqb]; reflexivity
  | |- fetch ((?a, Cell ?g _) :: _) (Place ?a (Some ?g) _) = _ =>
      rewrite fetch_here_at; cbn [path_get step_get field_get Pos.eqb nth_error Nat.eqb]; reflexivity
  | |- fetch ((_, _) :: _) (at_cell _) = _ => rewrite fetch_there by (cbn [root at_cell]; lia); fetch_tac
  | |- fetch ((_, _) :: _) (Place _ _ _) = _ => rewrite fetch_there by (cbn [root]; lia); fetch_tac
  | H : fetch ?M ?p = Some _ |- fetch ?M ?p = _ => exact H
  | H : fetch ?M ?p = Some _ |- fetch _ ?p = _ => refine (fetch_extends M _ p _ H _); extends_tac
  | |- fetch _ (at_cell _) = _ => eapply fetch_cell; lookup_tac
  | |- fetch _ (Place _ None _) = _ =>
      erewrite fetch_cell_path; [cbn [path_get step_get field_get Pos.eqb nth_error Nat.eqb]; reflexivity | lookup_tac]
  end.
Ltac gives_tac :=
  lazymatch goal with
  | |- gives _ (RVal _) _ => reflexivity
  | |- gives _ (RLoc _) _ => cbn [gives]; fetch_tac
  | H : gives ?M ?r _ |- gives _ ?r _ => refine (gives_extends M _ r _ H _); extends_tac
  end.

Lemma wp_truth_bool : forall call us b (Q : state -> bool -> Prop) E s,
  Q s b -> wp (truth call us (RVal (VBool b))) Q E s.
Proof. intros. unfold truth. apply wp_chain_ret. apply wp_truthy_bool. assumption. Qed.

Lemma wp_equal_enums : forall refuse e x y (Q : state -> value -> Prop) E s,
  Q s (VBool (x =? y)%Z) -> wp (binary refuse BEq (VEnum e x) (VEnum e y)) Q E s.
Proof. intros. eapply wp_equal_values; [reflexivity | cbn; rewrite Pos.eqb_refl; reflexivity | assumption]. Qed.
Lemma wp_differ_enums : forall refuse e x y (Q : state -> value -> Prop) E s,
  Q s (VBool (negb (x =? y)%Z)) -> wp (binary refuse BNe (VEnum e x) (VEnum e y)) Q E s.
Proof. intros. eapply wp_differ_values; [reflexivity | cbn; rewrite Pos.eqb_refl; reflexivity | assumption]. Qed.
Lemma wp_into_bool : forall refuse layout b (Q : state -> value -> Prop) E s,
  Q s (VBool b) -> wp (into refuse layout (RInt KBool) (RVal (VBool b))) Q E s.
Proof. intros refuse layout [|] Q E s H; returns_by H. Qed.

Lemma wp_initialize_bool : forall refuse layout b (Q : state -> value -> Prop) E s,
  Q s (VBool b) -> wp (initialize refuse layout (RInt KBool) (VBool b)) Q E s.
Proof. intros refuse layout [|] Q E s H; returns_by H. Qed.
Lemma wp_store_bool : forall layout p x b (Q : state -> unit -> Prop) E s,
  fetch (memory s) p = Some (VBool x) -> wp (store false p (VBool b)) Q E s -> wp (store_converted layout p (VBool b)) Q E s.
Proof. intros layout p x b Q E s F H. eapply (wp_store_int layout p KBool _ KBool (Z.b2z b) (Z.b2z b)); [exact F | right; eexists; reflexivity | destruct b; reflexivity | returns_by H]. Qed.
Lemma wp_equal_null : forall refuse a (Q : state -> value -> Prop) E s,
  Q s (VBool match a with None => true | Some _ => false end) -> wp (binary refuse BEq (VPtr a) (VPtr None)) Q E s.
Proof. intros refuse [|] Q E s H; returns_by H. Qed.
Lemma wp_differ_null : forall refuse a (Q : state -> value -> Prop) E s,
  Q s (VBool match a with None => false | Some _ => true end) -> wp (binary refuse BNe (VPtr a) (VPtr None)) Q E s.
Proof. intros refuse [|] Q E s H; returns_by H. Qed.
Lemma wp_initialize_int : forall refuse layout k l z z' (Q : state -> value -> Prop) E s,
  convert k z = z' -> Q s (VInt k z') -> wp (initialize refuse layout (RInt k) (VInt l z)) Q E s.
Proof. intros. subst. returns_by H0. Qed.
Lemma wp_cast_int : forall k l z z' (Q : state -> value -> Prop) E s,
  l <> KLiteral -> convert k z = z' -> Q s (VInt k z') -> wp (cast (RInt k) (VInt l z)) Q E s.
Proof. intros k l z z' Q E s N C H. subst. destruct l; try returns_by H. congruence. Qed.
Lemma wp_negate : forall k z a (Q : state -> value -> Prop) E s,
  promote k = Some a -> in_kind a (- z) = true -> Q s (VInt a (- z)) -> wp (prefix_unary UNeg (VInt k z)) Q E s.
Proof. intros k z a Q E s P R H. unfold prefix_unary, negate. rewrite P, represent_in_kind by exact R. returns_by H. Qed.
Lemma wp_complement : forall b z (Q : state -> value -> Prop) E s,
  promote (KU b) = Some (KU b) -> Q s (VInt (KU b) (2 ^ b - 1 - z)) -> wp (prefix_unary UCompl (VInt (KU b) z)) Q E s.
Proof. intros b z Q E s P H. unfold prefix_unary, complement. rewrite P. returns_by H. Qed.

(* == on the kernel's objects: the answer b is whether they are the same tree. *)
Create HintDb comparisons discriminated.
Lemma math_compares : forall w s,
  decides (same_value (enc_int w s) (VObj C_IntType [(F_width, VInt (KU 16) 0); (F_signedness, VEnum E_Signedness 0)]))
    (w = 0 /\ s = 0).
Proof. intros. exact (int_compares w s 0 0). Qed.
#[export] Hint Resolve math_compares int_compares ty_compares tree_compares statement_compares type_compares term_compares prop_compares decides_string : comparisons.
#[export] Hint Extern 4 => tauto : comparisons.
Lemma wp_equal_decides : forall refuse x y P (Q : state -> value -> Prop) E s,
  memberwise x = true -> decides (same_value x y) P -> (forall b, (b = true <-> P) -> Q s (VBool b)) ->
  wp (binary refuse BEq x y) Q E s.
Proof. intros refuse x y P Q E s H [r [Er R]] K. eapply wp_equal_values; eauto. Qed.
Lemma wp_differ_decides : forall refuse x y P (Q : state -> value -> Prop) E s,
  memberwise x = true -> decides (same_value x y) P -> (forall b, (b = true <-> P) -> Q s (VBool (negb b))) ->
  wp (binary refuse BNe x y) Q E s.
Proof. intros refuse x y P Q E s H [r [Er R]] K. eapply wp_differ_values; eauto. Qed.

(* A function that returns a reference: to an object of its caller, which is
   known by what it reads in the store M. *)
Definition refers (M : heap) (v : value) (r : rv) : Prop := exists q, r = RLoc q /\ fetch M q = Some v.

(* A function that computes a partial function of the model: where that has no
   result, it throws the exception for an index that cannot be represented. *)
Definition computes {A} (o : option A) (enc : A -> value) (R : A -> Prop) (r : rv) : Prop :=
  exists a, o = Some a /\ r = RVal (enc a) /\ R a.
Definition overflows {A} (o : option A) (e : exception_kind) : Prop :=
  only_allocation e \/ e = SubstitutionFailure /\ o = None.

(* Specifications of kernel functions, found by the number of the function. *)
Create HintDb kernel_specs discriminated.
#[export] Hint Extern 1 (below _ _) => below_tac : kernel_specs.
#[export] Hint Extern 1 (gives _ _ _) => gives_tac : kernel_specs.
Ltac fits_tac := first [assumption | cbn [ty_fits term_fits prop_fits fits_type fits_term fits_prop fits_certificate fits_evid every fst snd]; repeat split; first [assumption | exact Logic.I | numerals; cbn [List.length String.length] in *; lia]
  | unfold fits_byte, fits_width, fits_index, fits_size, fits_wide, fits_long, fits_word in *; numerals; lia].
Ltac base_place p := lazymatch p with member ?q _ => base_place q | _ => p end.
(* The store that a caller's object is known in. *)
Ltac known_tac :=
  lazymatch goal with
  | |- fetch ?M ?p = Some _ =>
      let b := base_place p in match goal with H : fetch ?N b = Some _ |- _ => first [constr_eq M N | is_evar M; unify M N]; fetch_tac end
  end.
#[export] Hint Extern 1 (fetch _ _ = Some _) => known_tac : kernel_specs.
#[export] Hint Extern 2 (fits_type _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (fits_term _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (fits_prop _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (fits_width _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (fits_byte _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (fits_wide _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (fits_index _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (ty_fits _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (term_fits _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (prop_fits _) => fits_tac : kernel_specs.
#[export] Hint Extern 1 (extends _ _) => extends_tac : kernel_specs.

(* Conversions and constructions of objects computed on their shape, with the
   parts that are unknown trees or numbers left alone. *)
Declare Reduction objects := lazy -[
  ret undefined enc_ty enc_of_term enc_of_prop op_number fop_number sign_number fmt_number diverge raise chain acquire load peek store part copy obtain moved_from located with_cell of_option
  enc_type_node enc_term_node enc_prop_node enc_certificate_node enc_evid_node enc_row
  Z.of_nat Z.to_nat Z.pow Z.leb Z.ltb Z.eqb Nat.leb Nat.ltb Nat.eqb negb andb orb Z.add Z.mul Z.sub Z.opp Z.quot Z.rem Z.modulo Z.div Z.land Z.lor Z.lxor Z.shiftl Z.shiftr
  convert in_kind map List.length List.app firstn skipn String.append String.length VBool VSize kernel].

(* The member of an encoded object, and the objects in it, when the case of the
   tree is known. *)
Ltac shapes :=
  unfold yields in *;
  cbn [enc_type_node enc_term_node enc_prop_node enc_certificate_node enc_evid_node] in *;
  fold enc_type enc_term enc_prop enc_certificate enc_evid in *.

Ltac power_numeral :=
  repeat match goal with |- context [(2 ^ ?e)%Z] => literal e; let r := eval vm_compute in (2 ^ e)%Z in change (2 ^ e)%Z with r end.
Ltac closed_number z :=
  lazymatch z with
  | Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac
  | Z.of_nat ?n => closed_nat n
  | Z.add ?a ?b => closed_number a; closed_number b
  | Z.sub ?a ?b => closed_number a; closed_number b
  | Z.mul ?a ?b => closed_number a; closed_number b
  | Z.opp ?a => closed_number a
  end
with closed_nat n := lazymatch n with O => idtac | S ?m => closed_nat m end.
Ltac convert_tac :=
  lazymatch goal with
  | |- convert ?k ?z = _ =>
      first [ closed_number z; vm_compute; reflexivity
            | apply convert_in_kind; solve [range] | refine (eq_trans (convert_wraps _ _ _) _); [lia | power_numeral; reflexivity]
            | refine (eq_trans (convert_centers _ _ _) _); [lia | power_numeral; reflexivity] | reflexivity ]
  end.
Ltac arith_tac :=
  lazymatch goal with
  | |- arith BShl _ _ _ _ = _ =>
      first [ eapply arith_shift_left; [reflexivity | reflexivity | cbn [shift_count]; booleans_of_range
                                       | power_numeral; reflexivity | solve [range]]
            | eapply arith_shift_left_wraps; [reflexivity | reflexivity | cbn [shift_count]; booleans_of_range
                                             | power_numeral; reflexivity] ]
  | |- arith BShr _ _ _ _ = _ =>
      refine (eq_trans (arith_shift_right _ _ _ _ _ _ _ _ _) _);
      [reflexivity | reflexivity | cbn [shift_count]; booleans_of_range | power_numeral; reflexivity]
  | |- arith ?op ?k _ ?l _ = _ =>
      let shared := eval vm_compute in (both k l) in
      lazymatch shared with
      | Some (KU ?wide) =>
          first [ refine (eq_trans (arith_divides _ _ _ _ _ wide _ _ _ _ _) _);
                  [reflexivity | range | range | nonzero_tac | exact I | cbv iota; reflexivity]
                | eapply arith_bitwise with (b := wide); [reflexivity | lia | range | range | exact I | reflexivity]
                | eapply arith_exact with (c := KU wide); [reflexivity | solve [range] | solve [range] | divisor_tac | solve [range]
                                      | first [discriminate | intros _; solve [range]]]
                | eapply arith_wraps with (b := wide); [reflexivity | lia | range | range | divisor_tac | discriminate | power_numeral; reflexivity] ]
      | Some ?kind => eapply arith_exact with (c := kind); [reflexivity | range | range | divisor_tac | range
                                  | first [discriminate | intros _; range]]
      end
  end
with nonzero_tac := first [lia | assumption | Z.div_mod_to_equations; lia]
with divisor_tac :=
  cbn [exact_result];
  lazymatch goal with
  | |- (if (?y =? 0)%Z then _ else _) = _ => replace (y =? 0)%Z with false by (symmetry; apply Z.eqb_neq; lia); reflexivity
  | |- _ => reflexivity
  end
with booleans_of_range :=
  apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Ltac assign_tac :=
  lazymatch goal with
  | |- assign _ ((?a, Cell _ _) :: _) (at_cell ?a) _ = _ =>
      unfold at_cell; apply assign_here; cbn [path_set step_get step_set field_get field_set option_map list_set Pos.eqb]; reflexivity
  | |- assign _ ((?a, Cell _ _) :: _) (Place ?a None _) _ = _ =>
      apply assign_here; cbn [path_set step_get step_set field_get field_set option_map list_set Pos.eqb]; reflexivity
  | |- assign _ ((?a, Cell ?g _) :: _) (Place ?a (Some ?g) _) _ = _ =>
      apply assign_here_at; cbn [path_set step_get step_set field_get field_set option_map list_set Pos.eqb Nat.eqb]; reflexivity
  | |- assign _ ((_, _) :: _) (at_cell _) _ = _ => apply assign_there; [cbn [root at_cell]; lia | assign_tac]
  | |- assign _ ((_, _) :: _) (Place _ _ _) _ = _ => apply assign_there; [cbn [root]; lia | assign_tac]
  | |- assign _ _ (member _ _) _ = _ => unfold member, at_cell; cbn [root version path List.app]; assign_tac
  | |- assign _ _ (at_cell _) _ = _ =>
      unfold at_cell; eapply assign_cell; [lookup_tac | cbn [path_set step_get step_set field_get field_set option_map list_set Pos.eqb]; reflexivity]
  | |- assign _ _ (Place _ None _) _ = _ =>
      eapply assign_cell; [lookup_tac | cbn [path_set step_get step_set field_get field_set option_map list_set Pos.eqb]; reflexivity]
  end.
Create HintDb copies.
#[export] Hint Resolve ty_copies tree_copies statement_copies boxed_statement_copies tys_copy trees_copy type_copies term_copies prop_copies : copies.
#[export] Hint Extern 2 (ty_fits _) => fits_tac : copies.
#[export] Hint Extern 2 (term_fits _) => fits_tac : copies.
#[export] Hint Extern 2 (prop_fits _) => fits_tac : copies.
#[export] Hint Extern 2 (every _ _) => fits_tac : copies.
(* A copy of a tree whose constructor is in sight. *)
Ltac copying_tree :=
  lazymatch goal with
  | |- copying (VObj _ [(_, enc_type_node (NativeTypeAdmission.encode_native_type ?T))]) = _ => change (copying (enc_ty T) = CopyOk)
  | |- copying (VObj _ [(_, enc_term_node (native_of_term ?t))]) = _ => change (copying (enc_of_term t) = CopyOk)
  | |- copying (VObj _ [(_, enc_prop_node (native_of_prop ?P))]) = _ => change (copying (enc_of_prop P) = CopyOk)
  | E : enc_of_term ?t = ?v |- copying ?v = _ => rewrite <- E
  end; solve [eauto with copies].
(* A braced list of objects, and an object built in place. *)
Ltac copying_deep :=
  lazymatch goal with
  | |- copying (VVec _ []) = _ => reflexivity
  | |- copying (VVec _ (_ :: _)) = _ => apply copies_cons; copying_one
  | |- copying (VAlt _ _) = _ => apply copies_alternative; copying_one
  | |- copying (VObj _ [(_, VUniq (Some ?v))]) = _ => change (copying (box v) = CopyOk); apply copies_box; [reflexivity | copying_one]
  | |- copying (VObj _ _) = _ => apply copies_object; repeat (apply copies_field; [copying_one | ]); apply copies_nil
  end
with copying_one := first [reflexivity | solve [eauto with copies] | copying_tree | copying_deep].
Ltac copying_tac := copying_one.
Ltac leave :=
  match goal with |- returns _ _ _ _ _ => unfold returns; cbn [memory next]; split; [reflexivity | split; [lia | ]] end.

Ltac int_compare := eapply wp_compare_ints; [reflexivity | range | range | reflexivity | ].
Ltac comparing op := lazymatch op with BEq => idtac | BNe => idtac | BLt => idtac | BLe => idtac | BGt => idtac | BGe => idtac end.
(* Unfold the operation at the head of the computation and take the case its
   operands are in. *)
Ltac head_of m := lazymatch m with ?f _ => head_of f | _ => m end.
Ltac open m Q E s :=
  let h := head_of m in
  let r := eval unfold h in m in
  let r := eval cbv beta iota zeta in r in
  change (wp r Q E s).
(* An object of the type already. *)
Lemma wp_initialize_same : forall refuse t v (Q : state -> value -> Prop) E s,
  initialize refuse kernel_layout t v = ret v -> Q s v -> wp (initialize refuse kernel_layout t v) Q E s.
Proof. intros refuse t v Q E s H K. rewrite H. apply wp_ret, K. Qed.
(* A call of a member function on an object of the class the function belongs to. *)
Definition has_class (M : heap) (p : place) (c : sym) : Prop := exists fs, fetch M p = Some (VObj c fs).
Lemma wp_call_object : forall call c i p args (Q : state -> rv -> Prop) E M n,
  has_class M p c -> wp (call i (RLoc p :: args)) Q E (State M n) -> wp (call_member call c i (RLoc p) args) Q E (State M n).
Proof.
  intros call c i p args Q E M n [fs F] H. unfold call_member. apply wp_chain. eapply wp_peek; [exact F|].
  cbv beta iota. rewrite Pos.eqb_refl. exact H.
Qed.
Create HintDb kernel_objects.
Ltac whole v := lazymatch v with enc_ty _ => idtac | enc_of_term _ => idtac | enc_of_prop _ => idtac | VVec _ _ => idtac end.
Ltac initialize_tac t v Q E s refuse :=
  let r := eval objects in (initialize refuse kernel_layout t v) in
  change (wp r Q E s);
  repeat match goal with
  | |- context [in_kind ?k ?z] => replace (in_kind k z) with true by (symmetry; first [vm_compute; reflexivity | solve [range]]); cbv iota
  end;
  repeat match goal with
  | |- wp (of_option ?o) _ _ _ =>
      match o with context [convert ?k ?z] => let H := fresh in
        eassert (H : convert k z = _) by convert_tac; rewrite H; clear H end
  end.
(* A match on an encoded object, whose constructor is known. *)
Ltac constructed y :=
  lazymatch y with
  | VInt _ _ => idtac | VEnum _ _ => idtac | VStr _ => idtac | VObj _ _ => idtac | VVec _ _ => idtac
  | VOpt _ _ => idtac | VExp _ _ _ _ => idtac | VAlt _ _ => idtac | VUniq _ => idtac | VShared _ => idtac
  | VMap _ _ _ _ => idtac | VPtr _ => idtac | VSpan _ _ _ => idtac | VIter _ _ => idtac | VOrder _ => idtac
  | VUnit => idtac | VInit _ => idtac | Some _ => idtac | None => idtac | pair _ _ => idtac
  | nil => idtac | cons _ _ => idtac | RVal _ => idtac | RLoc _ => idtac | RMove _ => idtac
  | true => idtac | false => idtac | CNext => idtac | CBreak => idtac | CContinue => idtac | CReturn _ => idtac
  end.
Ltac look_at x m Q E s :=
  let y := eval hnf in x in constructed y;
  let y := eval fold enc_type enc_term enc_prop enc_certificate enc_evid in y in
  let m1 := eval pattern x in m in
  lazymatch m1 with
  | ?f _ => let m2 := eval cbv beta iota in (f y) in change (wp m2 Q E s)
  end;
  lazymatch x with VBool ?b => change (VInt KBool (Z.b2z b)) with (VBool b) | _ => idtac end.
Ltac compute_test b m Q E s :=
  lazymatch b with
  | Z.leb _ _ => fail | Z.ltb _ _ => fail | Z.eqb _ _ => fail | negb _ => fail
  | Nat.leb _ _ => fail | Nat.ltb _ _ => fail | Nat.eqb _ _ => fail | _ => idtac
  end;
  let c := eval lazy in b in
  lazymatch c with true => idtac | false => idtac end;
  let m1 := eval pattern b in m in
  lazymatch m1 with ?f _ => let m2 := eval cbv beta iota in (f c) in change (wp m2 Q E s) end.
Ltac result_tac :=
  let n := fresh "n" in let r := fresh "r" in let L := fresh "L" in let Y := fresh "Y" in
  intros n r L Y; cbv beta in Y; unfold yields in Y;
  lazymatch type of Y with
  | refers _ _ _ => let q := fresh "q" in let F := fresh "F" in destruct Y as [q [Y F]]
  | computes _ _ _ _ => let a := fresh "a" in let O := fresh "O" in let F := fresh "F" in destruct Y as [a [O [Y F]]]
  | _ => idtac
  end;
  try subst r; cbv beta iota.
Ltac divided := eapply wp_arith_ints; [arith_tac | exact I | cbv beta iota].
(* The bounds of a mask or a union stay known. *)
Ltac masked :=
  let wide := lazymatch goal with |- wp (binary _ _ (VInt ?k _) (VInt ?l _)) _ _ _ =>
    lazymatch eval vm_compute in (both k l) with Some (KU ?b) => b end end in
  eapply (wp_bitwise_ints) with (b := wide); [reflexivity | lia | range | range | exact I | reflexivity | ];
  let R := fresh "R" in intros R; apply in_kind_range in R; cbn [lowest highest] in R;
  repeat match type of R with context [(2 ^ ?e)%Z] => literal e; let r := eval vm_compute in (2 ^ e)%Z in change (2 ^ e)%Z with r in R end;
  cbv beta iota.
(* A part of a caller's object, which is known by what it reads. *)
Ltac part_tac q F R :=
  lazymatch goal with
  | |- wp (part ?p _) _ _ _ =>
      let b := base_place p in
      match goal with H : fetch ?M b = Some _ |- _ =>
        eapply (wp_part M); [fetch_tac | cbn [memory]; extends_tac
                            | lazymatch goal with |- step_get _ ?v = _ => open_tree v end; cbn [step_get enc_type_node enc_term_node enc_prop_node enc_certificate_node enc_evid_node nth_error Nat.eqb];
                              fold enc_type enc_term enc_prop enc_certificate enc_evid; reflexivity
                            | intros q F R; cbv beta iota] end
  end.
(* A switch on an enumerator: the case of a known one, or a case for each label. *)
Ltac switch_tac m v Q E s :=
  let r := eval unfold switch in m in
  let r := eval lazy beta iota zeta delta [select select_default existsb same_value Pos.eqb map fst snd orb] in r in
  change (wp r Q E s);
  lazymatch v with VEnum _ ?z =>
    first [ let c := eval vm_compute in z in literal c; change z with c;
            repeat match goal with |- context [Z.eqb c ?k] => let b := eval vm_compute in (Z.eqb c k) in change (Z.eqb c k) with b end; cbv iota
          | repeat match goal with |- context [Z.eqb z ?k] => destruct (Z.eqb_spec z k); cbv iota end ]
  end.
(* The exception of an operation without storage, whichever it is. *)
(* The catch clauses for kernel errors do not intercept a storage failure. *)
Ltac uncaught_storage :=
  match goal with H : only_allocation ?x |- match (if match ?x with _ => _ end then _ else _) with _ => _ end =>
    destruct x; try discriminate H; cbv iota
  end.
Ltac failing := let x := fresh "x" in let X := fresh "X" in intros x X.
Ltac whole_value_tac :=
  unfold whole_value;
  first [reflexivity | lazymatch goal with |- context [copying ?v] =>
    let C := fresh "C" in assert (C : copying v = CopyOk) by copying_tac; rewrite C; reflexivity end].
(* What an operand tried alone gave does not name a moved object. *)
Ltac readable_tac :=
  cbn [readable whole_at memory];
  first [ reflexivity
        | unfold whole_at; match goal with |- context [fetch ?M ?p] =>
            let v := fresh "v" in let F := fresh "F" in
            evar (v : value); assert (F : fetch M p = Some v) by (subst v; fetch_tac); rewrite F; subst v; clear F end;
          whole_value_tac
        | whole_value_tac ].
(* A store without the objects an operand spends. *)
Ltac without_tac :=
  cbn [memory]; try unfold extend, at_cell; cbn [is_dynamic root version path List.app];
  repeat (eapply without_one; [assign_tac |]); cbn [without]; rewrite ?update_update; reflexivity.
(* Operands in any order. Where none is moved from: each that may come before
   the first that acts, on its own from any counter; then one after the other,
   each from any counter. Otherwise: each that may be the first, alone; then
   one after the other. *)
(* Enumerate just the operand positions for a fixed, short argument list.
   Unlike the read-only rule, this also handles units that move from storage. *)
Lemma wp_unit_codes : forall E A us (k : list rv -> exec A) Q X M n,
  (forall c, wp (in_any_order c us k) Q X (State M (S n))) ->
  wp (fun d s => in_any_order (turn E (next s)) us k d (State (memory s) (S (next s)))) Q X (State M n).
Proof. intros E A us k Q X M n H. exact (H (turn E n)). Qed.

Ltac take_digit code bound :=
  let Small := fresh "Small" in
  let digit := fresh "digit" in
  let split_values recn :=
    let rec cases n :=
      lazymatch n with
      | O => exfalso; clear -Small; lia
      | S ?n' => destruct digit as [|digit]; [clear Small | cases n']
      end in cases recn in
  pose proof (Nat.mod_upper_bound code bound ltac:(discriminate)) as Small;
  generalize dependent (Nat.modulo code bound);
  intros digit Small;
  split_values bound.

Ltac evaluate_units :=
  let code := fresh "unit_code" in apply wp_unit_codes; intros code;
  unfold in_any_order at 1; cbn [indexed List.length];
  repeat lazymatch goal with |- context [ordered (S ?m) ?n ?xs] =>
    rewrite (ordered_step _ m n xs); take_digit n (S m); cbn [taken_out]
  end;
  cbv beta iota zeta delta [ordered each act gathered found Nat.eqb].

Ltac beside :=
  first
  [ apply wp_any_order;
    [ reflexivity
    | cbv beta iota zeta delta [safely safe kind];
      repeat lazymatch goal with |- _ /\ _ => split | |- True => exact I end;
      cbv beta iota zeta delta [watched act kind spent places_named]
    | cbv beta iota zeta delta [staged raising spread watched act kind spent places_named] ]
  | apply wp_among;
    [ reflexivity
    | cbv beta iota zeta delta [trials trials_after all_spent joined kind spent all_alone];
      repeat lazymatch goal with |- _ /\ _ => split | |- True => exact I end;
      cbv beta iota zeta delta [alone watched act spent places_named]
    | cbv beta iota zeta delta [in_turn spread watched act kind spent places_named] ] ].
(* How far the counter a is beyond b, where that is a number. *)
Ltac distance a b :=
  lazymatch a with
  | b => constr:(O)
  | S ?a' => let d := distance a' b in constr:(S d)
  end.
(* The counter a number further on. *)
Ltac settle_clock :=
  repeat match goal with
  | |- context [further O ?c] => change (further O c) with c
  | |- context [further (S ?k) ?c] => change (further (S k) c) with (further k (S c))
  end.
(* The counter some way further on: only that it is no earlier is kept. *)
Ltac forget_clock a b :=
  lazymatch goal with
  | |- context [further (a - b) ?c] =>
      let clock := fresh "clock" in let Lc := fresh "Later" in
      assert (Lc : c <= further (a - b) c) by (rewrite further_add; lia);
      revert Lc; generalize (further (a - b) c); intros clock Lc
  | |- _ => idtac
  end.
(* The next operand of a group in any order starts at any later counter, and
   the one before it left the store as it was. What follows the group starts
   where its operands left the counter: a number further on where each of them
   moved it by a number, and at some later counter otherwise. *)
Ltac moved_by same :=
  lazymatch goal with
  | |- moved ?M ?j ?R (State ?N ?j') ?a =>
      first
      [ let d := distance j' j in
        apply (moved_at _ M j R N d a j');
        [first [reflexivity | assumption | congruence | solve [same]] | reflexivity | cbv beta; settle_clock]
      | apply (moved_later _ M j R N a j');
        [first [reflexivity | assumption | congruence | solve [same]] | lia | cbv beta; forget_clock j' j] ]
  end.
(* Two stores that are the same without being written the same, as where a flag
   was decided in one of them: a development that meets them says how. *)
Ltac store_same := fail.
Ltac moved_tac := moved_by store_same.
Ltac gives_here := match goal with H : gives _ ?r _ |- gives _ ?r _ => exact H end.
(* A swap within one vector keeps both element places usable until the
   second write. This follows from the equal roots of the two places. *)
Lemma enc_term_compound : forall t, is_scalar (enc_of_term t) = false.
Proof. intros []; reflexivity. Qed.
Ltac term_store :=
  lazymatch goal with
  | |- wp (store (_ && negb (Nat.eqb (root _) (root _))) _ _) _ _ _ =>
      cbn [root]; rewrite Nat.eqb_refl; cbn [negb]; rewrite andb_false_r
  | |- wp (store (negb (is_scalar (enc_of_term ?t))) _ _) _ _ _ =>
      rewrite (enc_term_compound t); cbn [negb]
  end.
Ltac step :=
  lazymatch goal with
  | |- wp ?m ?Q ?E ?s =>
    lazymatch m with
    | ?f (extend ?g ?p ?st) =>
        let q := eval unfold extend, is_dynamic, at_cell in (extend g p st) in
        let q := eval cbn [root version path List.app] in q in change (wp (f q) Q E s)
    | ?f (extend ?g ?p ?st) ?v =>
        let q := eval unfold extend, is_dynamic, at_cell in (extend g p st) in
        let q := eval cbn [root version path List.app] in q in change (wp (f q v) Q E s)
    | chain (ret _) _ => apply wp_chain_ret; cbv beta iota
    | chain (elements _) _ => fail
    | among _ _ _ _ => beside
    | (fun d t => in_any_order (turn ?p _) ?us ?k d _) =>
        change (wp (among p false us k) Q E s); beside
    | store_now => apply wp_store_now; cbn [memory]; cbv beta iota
    | steady [] _ => apply wp_steady_here; [first [reflexivity | solve [cbn [memory]; store_same]] | cbv beta iota]
    | steady _ _ => eapply wp_steady; [without_tac | without_tac | cbv beta iota]
    | take_away _ => eapply wp_take_away; [without_tac | cbn [next]; cbv beta iota]
    | read_whole _ => apply wp_read_whole; [solve [readable_tac] | cbv beta iota]
    | chain _ _ => apply wp_chain_later; let K := fresh "K" in let HK := fresh "HK" in intros K HK
    | ret _ => apply wp_ret; cbv beta iota
    | raise _ => apply wp_raise; cbv beta iota
    | then_ _ _ => apply wp_then_later; let K := fresh "K" in let HK := fresh "HK" in intros K HK
    | of_option (Some _) => apply wp_ret; cbv beta iota
    | catching _ _ => apply wp_catching
    | quiet _ => apply wp_quiet
    | with_cell _ _ => apply wp_cell; cbv beta
    | acquire _ [Append _ _] => apply wp_append_room; [let G := fresh "G" in intros G; lazymatch type of G with (Z.of_nat ?m < _)%Z => change (fits_size m) in G end; rewrite ?length_map in G | failing ]; cbv beta
    | acquire _ _ => apply wp_acquire; [| failing]; cbv beta
    | load _ => eapply wp_load; [cbn [memory]; fetch_tac | first [reflexivity | assumption] | cbv beta iota]
    | peek _ => eapply wp_peek; [cbn [memory]; fetch_tac | cbv beta iota]
    | store _ _ _ => try term_store; repeat match goal with |- context [moved_from ?v] => let x := eval cbn [moved_from Pos.eqb is_scalar] in (moved_from v) in lazymatch x with moved_from _ => fail | _ => change (moved_from v) with x end end; eapply wp_store; [assign_tac | rewrite ?update_update; cbv beta iota]
    | copy _ ?v =>
        lazymatch eval lazy in (is_scalar v) with
        | true => change (wp (ret v) Q E s); apply wp_ret; cbv beta iota
        | _ => apply wp_copy; [copying_tac | | | failing]; cbv beta iota
        end
    | read (RVal _) => open m Q E s
    | read (RLoc _) => open m Q E s
    | read (RMove _) => open m Q E s
    | obtain _ (RVal _) => open m Q E s
    | obtain _ (RLoc _) => open m Q E s
    | obtain _ (RMove _) => open m Q E s
    | read ?r => is_var r; eapply wp_read; [gives_here | cbn [memory]; extends_tac | reflexivity | cbv beta iota]
    | obtain _ ?r => is_var r;
        first [ eapply wp_obtain_scalar; [gives_here | cbn [memory]; extends_tac | reflexivity | reflexivity | cbv beta iota]
              | eapply wp_obtain; [gives_here | extends_tac | reflexivity | copying_tac | | | failing]; cbv beta iota ]
    | truth _ _ (RVal (VBool _)) => apply wp_truth_bool; cbv beta iota
    | truthy (VBool _) => apply wp_truthy_bool; cbv beta iota
    | binary ?r ?op (VSize ?x) ?y => change (wp (binary r op (VInt (KU 64) (Z.of_nat x)) y) Q E s); rewrite ?length_map
    | binary ?r ?op ?x (VSize ?y) => change (wp (binary r op x (VInt (KU 64) (Z.of_nat y))) Q E s); rewrite ?length_map
    | binary _ BEq (VPtr _) (VPtr None) => apply wp_equal_null; cbv beta iota
    | binary _ BNe (VPtr _) (VPtr None) => apply wp_differ_null; cbv beta iota
    | binary _ BNe (VBool _) (VBool _) => apply wp_differ_bools; cbv beta iota
    | binary _ BEq (VBool _) (VBool _) => apply wp_equal_bools; cbv beta iota
    | binary _ BDiv (VInt _ ?x) (VInt _ ?y) =>
        try assert (0 <= x / y <= x)%Z by (apply quotient_bounds; [arithmetic | nonzero_tac]); divided
    | binary _ BRem (VInt _ ?x) (VInt _ ?y) =>
        try assert (0 <= x mod y < y)%Z by (apply Z.mod_pos_bound; nonzero_tac); divided
    | binary _ BAnd (VInt _ _) (VInt _ _) => first [masked | divided]
    | binary _ BOr (VInt _ _) (VInt _ _) => first [masked | divided]
    | binary _ BXor (VInt _ _) (VInt _ _) => first [masked | divided]
    | binary _ ?op (VInt _ _) (VInt _ _) =>
        first [ comparing op; int_compare; cbv beta iota
              | eapply wp_arith_ints; [arith_tac | exact I | cbv beta iota] ]
    | binary _ BEq (VEnum _ _) (VEnum _ _) => apply (wp_equal_enums); cbv beta iota
    | binary _ BNe (VEnum _ _) (VEnum _ _) => apply (wp_differ_enums); cbv beta iota
    | binary _ BEq (VIter _ _) (VIter _ _) =>
        eapply wp_equal_iterators; [cbn [memory]; fetch_tac | cbn [memory]; fetch_tac | cbn [root path at_cell]; congruence
                                   | cbn [root path at_cell]; congruence | cbv beta iota]
    | binary _ BNe (VIter _ _) (VIter _ _) =>
        eapply wp_differ_iterators; [cbn [memory]; fetch_tac | cbn [memory]; fetch_tac | cbn [root path at_cell]; congruence
                                    | cbn [root path at_cell]; congruence | cbv beta iota]
    | binary _ BEq _ _ =>
        eapply wp_equal_decides; [reflexivity | solve [eauto with comparisons] |
          let b := fresh "b" in let D := fresh "D" in intros b D; cbv beta iota]
    | binary _ BNe _ _ =>
        eapply wp_differ_decides; [reflexivity | solve [eauto with comparisons] |
          let b := fresh "b" in let D := fresh "D" in intros b D; cbv beta iota]
    | into _ _ (RInt KBool) (RVal (VBool _)) => apply wp_into_bool; cbv beta iota
    | spanned ?r _ => tryif is_var r then fail else open m Q E s
    | into _ _ RSpan _ => open m Q E s
    | into ?r ?L ?t ?a => change (wp (chain (obtain r a) (fun x => initialize r L t x)) Q E s)
    | store_converted _ _ (VBool _) => eapply wp_store_bool; [cbn [memory]; fetch_tac |]
    | store_converted _ _ (VInt _ _) =>
        eapply wp_store_int; [cbn [memory]; fetch_tac | first [left; reflexivity | right; eexists; reflexivity] | convert_tac |]
    | cast (RInt _) (VInt _ _) =>
        eapply wp_cast_int; [discriminate | convert_tac | cbv beta iota]
    | prefix_unary UNeg (VInt _ _) => eapply wp_negate; [reflexivity | range | cbv beta iota]
    | prefix_unary UCompl (VInt (KU _) _) =>
        apply wp_complement; [reflexivity | cbv beta iota;
          lazymatch goal with |- context [(2 ^ ?b)%Z] => let r := eval vm_compute in (2 ^ b)%Z in change (2 ^ b)%Z with r | _ => idtac end]
    | initialize _ _ RAny ?v => change (wp (ret v) Q E s); apply wp_ret; cbv beta iota
    | initialize _ _ (RInt KBool) (VBool _) => apply wp_initialize_bool; cbv beta iota
    | initialize _ _ (RInt ?k) (VInt _ _) => eapply wp_initialize_int; [convert_tac | cbv beta iota]
    | initialize ?r _ ?t ?v => first [whole v; apply wp_initialize_same; [reflexivity | cbv beta iota] | initialize_tac t v Q E s r]
    | part ?p ?st =>
        first [ eapply wp_part_at; [cbn [root memory lookup at_cell]; rewrite ?Nat.eqb_refl; reflexivity
                                   | unfold current; cbn [version generation at_cell]; rewrite ?Nat.eqb_refl; reflexivity
                                   | cbn [extend is_dynamic root version path at_cell generation List.app]; cbv beta iota ]
              | let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in
                part_tac q F R ]
    | anchor ?p =>
        first [ eapply wp_anchor_at; [cbn [root memory lookup at_cell]; rewrite ?Nat.eqb_refl; reflexivity
                                     | unfold current; cbn [version generation at_cell]; rewrite ?Nat.eqb_refl; reflexivity
                                     | cbn [root version path at_cell generation]; cbv beta iota ]
              | let b := base_place p in
                match goal with H : fetch ?M b = Some _ |- _ =>
                  eapply (wp_anchor M); [fetch_tac | cbn [memory]; extends_tac
                    | let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in let P := fresh "P" in
                      intros q F R P; cbv beta iota] end ]
    | call_member _ _ _ _ _ =>
        first [eapply wp_call_object; [cbn [memory]; solve [auto 1 with kernel_objects nocore] | cbv beta iota] | open m Q E s]
    | kernel ?r (fst (?i, _)) ?args => change (wp (kernel r i args) Q E s)
    | kernel _ ?i _ =>
        first [ let H := fresh in assert (H : inlined i) by solve [auto 1 with inlined_functions nocore]; clear H; enter | 
        eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shapes
                        | cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end] ]
    | (if ?b then _ else _) => lazymatch type of b with bool => compute_test b m Q E s | _ => look_at b m Q E s end
    | (match ?x with _ => _ end) => look_at x m Q E s
    | switch ?v _ => switch_tac m v Q E s
    | repeat _ _ _ => fail
    | recursive _ _ => fail
    | for_each _ _ => fail
    | find_row _ _ _ _ (List.length []) => refine (wp_now _ _ s (0, false) Q E s (fun _ => eq_refl) _); cbv beta iota
    | again _ (List.length []) _ ?b => refine (wp_now _ _ s b Q E s (fun _ => eq_refl) _); cbv beta iota
    | find_row _ _ _ _ _ => fail
    | again _ _ _ _ => fail
    | _ _ => open m Q E s
    end
  | HK : forall t a, _ -> ?K t a |- ?K _ _ => apply HK; clear HK K; cbv beta iota
  | |- anywhere ?m ?R ?X ?M ?n =>
      let j := fresh "stage" in let L := fresh "After" in
      change (forall j, n <= j -> wp m (moved M j R) X (State M j)); intros j L
  | |- moved _ _ _ _ _ => moved_tac
  | |- pure _ _ _ _ _ => unfold pure
  | |- popping _ _ _ _ => cbn [popping memory next]; split; [reflexivity|]
  | |- ?a = ?a /\ _ => split; [reflexivity|]
  | |- True => exact I
  | |- returns _ _ only_allocation _ _ => solve [leave; first [reflexivity | assumption]]
  | H : ?r = RVal _ |- context [?r] => is_var r; subst r
  | |- _ => progress cbv beta iota
  end.
Ltac go := repeat step.

(* Parameters. A parameter taken by value is a new object; here one that the
   body does not assign to. *)
Ltac bind :=
  lazymatch goal with
  | |- pure (bind_reference _ _ _ ?r _) ?M ?n _ _ =>
      let M' := fresh "M" in let p := fresh "p" in let n' := fresh "n" in
      let B := fresh "B" in let L := fresh "L" in let X := fresh "X" in let F := fresh "F" in
      eapply pure_bind_reference; [below_tac | gives_tac | reflexivity | first [right; reflexivity | left; reflexivity] |];
      intros M' p n' B L X F
  | |- pure (chain (into _ _ _ ?r) _) ?M ?n _ _ =>
      unfold pure; apply wp_chain; apply wp_chain;
      first [ eapply wp_obtain_scalar; [gives_here | cbn [memory]; extends_tac | reflexivity | reflexivity |]
            | eapply wp_obtain; [gives_here | extends_tac | reflexivity | copying_tac | | | failing] ];
      cbv beta; repeat lazymatch goal with |- wp (with_cell _ _) _ _ _ => fail | |- _ => step end;
      lazymatch goal with
      | |- wp (with_cell _ _) (returns ?M ?n _) (returns ?M ?n _) (State ?M ?n') =>
          let M' := fresh "M" in let p := fresh "p" in let n'' := fresh "n" in
          let B := fresh "B" in let L := fresh "L" in let X := fresh "X" in let F := fresh "F" in
          apply (pure_later _ _ M n n'); [lia|]; apply pure_cell; [below_tac|]; intros M' p n'' B L X F
      | |- _ => idtac
      end
  end.

(* Decisions on comparisons, as inequalities. *)
Ltac decide_comparison b :=
  lazymatch b with
  | negb ?c => decide_comparison c
  | (if ?c then _ else _) => decide_comparison c
  | andb ?c _ => decide_comparison c
  | orb ?c _ => decide_comparison c
  | (?x <=? ?y)%Z => destruct (Z.leb_spec x y)
  | (?x <? ?y)%Z => destruct (Z.ltb_spec x y)
  | (?x =? ?y)%Z => destruct (Z.eqb_spec x y)
  | Nat.leb ?x ?y => destruct (Nat.leb_spec x y)
  | Nat.ltb ?x ?y => destruct (Nat.ltb_spec x y)
  | Nat.eqb ?x ?y => destruct (Nat.eqb_spec x y)
  | _ => let H := fresh "D" in destruct b eqn:H
  end.
(* A decided comparison as a fact about what it compares. *)
Ltac decided_fact D :=
  lazymatch type of D with
  | (_ <=? _)%Z = true => apply Z.leb_le in D | (_ <=? _)%Z = false => apply Z.leb_gt in D
  | (_ <? _)%Z = true => apply Z.ltb_lt in D | (_ <? _)%Z = false => apply Z.ltb_ge in D
  | (_ =? _)%Z = true => apply Z.eqb_eq in D | (_ =? _)%Z = false => apply Z.eqb_neq in D
  | Nat.leb _ _ = true => apply Nat.leb_le in D | Nat.leb _ _ = false => apply Nat.leb_gt in D
  | Nat.ltb _ _ = true => apply Nat.ltb_lt in D | Nat.ltb _ _ = false => apply Nat.ltb_ge in D
  | Nat.eqb _ _ = true => apply Nat.eqb_eq in D | Nat.eqb _ _ = false => apply Nat.eqb_neq in D
  | _ => idtac
  end.
Ltac split_if :=
  lazymatch goal with
  (* Decide the source category before splitting on program data.
     A VBool assignment need not expose the overflow test. *)
  | |- wp (if owner_temporary ?r then ?a else ?b) ?Q ?E ?s =>
      let is_owner := eval hnf in (owner_temporary r) in
      lazymatch is_owner with
      | false => change (wp b Q E s)
      | true => change (wp a Q E s)
      end
  | |- wp (if negb _ then _ else _) _ _ _ => apply wp_branch_not; split_if
  | |- wp (if (if _ then _ else _) then _ else _) _ _ _ => apply wp_branch_both; split_if
  | |- wp (if andb ?b _ then _ else _) _ _ _ => decide_comparison b; cbn [negb andb]; cbv iota
  | |- wp (if orb ?b _ then _ else _) _ _ _ => decide_comparison b; cbn [negb orb]; cbv iota
  | |- wp (if ?b then _ else _) _ _ _ =>
      apply wp_branch; let D := fresh "D" in intros D; rewrite ?D; decided_fact D
  | |- if ?b then _ else _ => decide_comparison b; cbn [negb]; cbv iota
  end.
Ltac run := repeat (go; try (split_if; try (exfalso; congruence))).
(* A copy that may have taken storage or not, followed as one path: `run`
   follows two, which is twice as many for every copy. *)
Lemma wp_copy_once : forall refuse v (Q : state -> value -> Prop) (E : state -> exception_kind -> Prop) M n,
  copying v = CopyOk -> (forall m, n <= m -> Q (State M m) v) -> (forall m x, n <= m -> only_allocation x -> E (State M m) x) ->
  wp (copy refuse v) Q E (State M n).
Proof. intros refuse v Q E M n C HQ HE. apply wp_copy; [exact C | apply HQ | apply HQ | intros x X; apply HE]; first [exact X | lia]. Qed.
Ltac copy_once :=
  lazymatch goal with |- wp (copy _ ?v) _ _ _ =>
    lazymatch eval lazy in (is_scalar v) with
    | true => fail
    | _ => let m := fresh "m" in let L := fresh "L" in
           apply wp_copy_once; [copying_tac | intros m L | let x := fresh "x" in let X := fresh "X" in intros m x L X]; cbv beta iota
    end end.
Ltac run_once := repeat (repeat first [copy_once | step]; try (split_if; try (exfalso; congruence))).
Ltac booleans :=
  repeat match goal with
  | |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y)
  | |- context [(?x <? ?y)%Z] => destruct (Z.ltb_spec x y)
  | |- context [(?x =? ?y)%Z] => destruct (Z.eqb_spec x y)
  | |- context [Nat.leb ?x ?y] => destruct (Nat.leb_spec x y)
  | |- context [Nat.ltb ?x ?y] => destruct (Nat.ltb_spec x y)
  | |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y)
  end; cbn [negb andb orb]; try reflexivity; try (exfalso; lia).

(* A specification with its statement opened, as hints need it. *)
Abbreviation rule L := ltac:(let T := type of L in let t := eval red in T in exact (L : t)) (only parsing).
(* The number of a function: its file, its qualified name and its position
   among the overloads there. *)
Ltac function_number file name nth :=
  let r := eval vm_compute in (kernel_lookup file name nth) in
  lazymatch r with
  | Some ?i => exact i
  | None => fail "No defined kernel function" file name nth
  end.

Create Rewrite HintDb truths.
(* Equalities of decisions, through what each side decides. *)
#[export] Hint Rewrite Bool.andb_true_iff Bool.orb_true_iff Bool.negb_true_iff Bool.negb_false_iff Bool.andb_false_iff
  Bool.orb_false_iff Nat.leb_le Nat.ltb_lt Nat.eqb_eq Nat.leb_gt Nat.ltb_ge Nat.eqb_neq
  Z.leb_le Z.ltb_lt Z.eqb_eq Z.leb_gt Z.ltb_ge Z.eqb_neq : truths.
Ltac truths :=
  apply Bool.eq_true_iff_eq; autorewrite with truths in *; first [tauto | lia | intuition (first [lia | congruence])].
(* The result is a decision f. *)
Ltac leave_truth f := leave; f_equal; f_equal; unfold f; truths.
Ltac leave_number := leave; f_equal; f_equal; arithmetic.
(* Where the execution stands, for writing proofs. *)
Ltac report_facts :=
  try match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac | _ => fail end;
      lazymatch T with forall _ : state, _ => fail | below _ _ => fail | extends _ _ => fail | gives _ _ _ => fail | _ => idtac H ":" T end; fail
  end.
Ltac report :=
  lazymatch goal with
  | |- wp (repeat ?c ?b _) _ _ _ => idtac "LOOP" c
  | |- wp (for_each ?ps _) _ _ _ => idtac "EACH" ps
  | |- wp ?m _ _ ?s => idtac "WP" m "AT" s; report_facts
  | |- returns _ _ _ ?s ?r => idtac "RETURNS" r
  | |- if ?b then _ else _ => idtac "IF" b
  | |- ?G => idtac G
  end.
(* The result is an expression by cases on decisions already taken. *)
Ltac decided :=
  repeat match goal with
  | |- context [if ?b then _ else _] => decide_comparison b; cbn [negb andb orb]; try (exfalso; first [lia | congruence])
  end.
Ltac leave_choice := leave; f_equal; f_equal; cbn [andb orb negb]; decided; first [reflexivity | arithmetic].
(* What an object's members are, as separate facts. *)
Ltac known_members :=
  cbn [ty_fits term_fits prop_fits fits_type fits_term fits_prop fits_certificate fits_evid every fst snd] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end; numerals.
(* The facts about the parts of trees and the bounds that the facts about
   trees give, next to those facts. *)
Variant opened (P : Prop) : Prop := Opened.
Ltac open_fact H :=
  let T := type of H in
  lazymatch goal with _ : opened T |- _ => fail | _ => idtac end;
  assert (opened T) by constructor;
  let P := fresh "P" in pose proof H as P; cbn [ty_fits term_fits prop_fits every] in P;
  repeat match type of P with _ /\ _ => let Q := fresh "P" in destruct P as [Q P] end.
Ltac bounded x b proof := lazymatch goal with _ : (Z.of_nat x < b)%Z |- _ => fail | _ => assert (Z.of_nat x < b)%Z by exact proof end.
Ltac known_bounds :=
  repeat match goal with
  | H : ty_fits ?t |- _ => lazymatch t with TInt _ _ => idtac | TValue _ _ => idtac | TIndexed _ _ => idtac end; open_fact H
  | H : term_fits ?t |- _ =>
      lazymatch t with Var _ => idtac | Lit _ _ _ => idtac | Call _ _ => idtac | Prim _ _ _ _ => idtac | Proj _ _ _ => idtac
                     | Elem _ _ _ => idtac | FLit _ _ => idtac | FPrim _ _ _ => idtac end; open_fact H
  | H : prop_fits ?P |- _ =>
      lazymatch P with PEq _ _ _ => idtac | PAll _ _ => idtac | PEx _ _ => idtac | PImp _ _ => idtac | PAnd _ _ => idtac
                     | POr _ _ => idtac end; open_fact H
  | H : every _ [_; _] |- _ => open_fact H
  | H : every _ [_] |- _ => open_fact H
  | H : fits_index ?x |- _ => bounded x 4294967296%Z H
  | H : fits_size ?x |- _ => bounded x 9223372036854775808%Z H
  | H : fits_width ?x |- _ => bounded x 65536%Z H
  | H : fits_byte ?x |- _ => bounded x 256%Z H
  end.
(* A change of one object of the caller, after other changes of it. *)
Ltac settle := rewrite ?update_cons by lia; rewrite ?update_update.

(* A vector built from another one, element by element: for (x : xs)
   out.push_back(f(x)). `out` is the newest object or a member of it, and the
   step of f may fail by leaving the loop or by an exception. *)
Lemma collect_fails : forall A B (f : A -> option B) xs i x,
  nth_error xs i = Some x -> f x = None -> collect (map f xs) = None.
Proof.
  intros A B f xs i x. revert xs. induction i as [|i IH]; intros [|y xs] H F; try discriminate; cbn [nth_error] in H.
  - injection H as ->. cbn [map collect]. rewrite F. reflexivity.
  - cbn [map collect]. rewrite (IH xs H F). destruct (f y); reflexivity.
Qed.
Lemma collect_extends : forall A B (f : A -> option B) xs i x ys y,
  nth_error xs i = Some x -> collect (map f (firstn i xs)) = Some ys -> f x = Some y ->
  collect (map f (firstn (S i) xs)) = Some (ys ++ [y]).
Proof.
  intros A B f xs i x. revert xs. induction i as [|i IH]; intros [|z xs] ys y H C F; try discriminate; cbn [nth_error] in H.
  - injection H as ->. cbn [firstn map collect] in *. injection C as <-. rewrite F. reflexivity.
  - rewrite firstn_cons in *. cbn [map collect] in *. destruct (f z) as [u|]; [|discriminate].
    destruct (collect (map f (firstn i xs))) as [us|] eqn:Cs; [|discriminate]. cbn [lift2] in C. injection C as <-.
    rewrite (IH xs us y H Cs F). reflexivity.
Qed.
Lemma every_app : forall A (P : A -> Prop) xs y, every P xs -> P y -> every P (xs ++ [y]).
Proof. induction xs; intros y H Hy; cbn [app every] in *; [tauto|]. split; [tauto | apply IHxs; tauto]. Qed.
Lemma wp_each_collected : forall A B (f : A -> option B) (encA : A -> value) (encB : B -> value) (Ra : A -> Prop) (R : B -> Prop) (out : value -> value)
    M0 m p t ts body v a g rest n Q E,
  fetch M0 p = Some (VVec t (map encA ts)) -> every Ra ts -> extends M0 rest -> below m M0 -> m <= a ->
  (forall j x done q g' n' (K : state -> control -> Prop),
     nth_error ts j = Some x -> fetch M0 q = Some (encA x) -> Ra x -> root q = root p -> n <= n' -> every R done ->
     extends M0 ((a, Cell g' (out (VVec v (map encB done)))) :: rest) ->
     (forall y g'' n'', f x = Some y -> R y -> n' <= n'' ->
        K (State ((a, Cell g'' (out (VVec v (map encB done ++ [encB y])))) :: rest) n'') CNext) ->
     wp (body q) K E (State ((a, Cell g' (out (VVec v (map encB done)))) :: rest) n')) ->
  (forall ys g' n', collect (map f ts) = Some ys -> every R ys -> List.length ys = List.length ts -> n <= n' ->
     Q (State ((a, Cell g' (out (VVec v (map encB ys)))) :: rest) n') CNext) ->
  wp (ps <- elements (RLoc p) ; for_each ps body) Q E (State ((a, Cell g (out (VVec v []))) :: rest) n).
Proof.
  intros A B f encA encB Ra R out M0 m p t ts body v a g rest n Q E F RA X B0 L0 Hbody Hend.
  assert (X' : forall g' w, extends M0 ((a, Cell g' w) :: rest)) by (intros; eapply extends_cons; eauto).
  eapply (wp_each_element (fun i s => exists done g' n', collect (map f (firstn i ts)) = Some done /\ every R done /\
      List.length done = i /\ n <= n' /\ s = State ((a, Cell g' (out (VVec v (map encB done)))) :: rest) n') M0);
    [exact F | apply X' | exists [], g, n; repeat split; lia | | ].
  - intros i w q s Hi Fq Rq (done & g' & n' & C & RD & Ld & Ln & ->). rewrite nth_error_map in Hi.
    destruct (nth_error ts i) as [x|] eqn:Ex; [|discriminate]. injection Hi as <-.
    pose proof (every_nth _ _ _ _ _ RA Ex) as Rx. eapply (Hbody i x done q g' n'); eauto. intros y g'' n'' Fy Ry L'. exists (done ++ [y]), g'', n''.
    rewrite map_app. split; [eapply collect_extends; eauto|].
    repeat split; [apply every_app; assumption | rewrite length_app; cbn; lia | lia].
  - intros s (done & g' & n' & C & RD & Ld & Ln & ->). rewrite length_map in *. rewrite firstn_all in C.
    apply Hend; auto.
Qed.

Lemma overflows_mono : forall A B (o : option A) (o' : option B) e, overflows o e -> (o = None -> o' = None) -> overflows o' e.
Proof. intros A B o o' e [H | [H O]] K; [left | right]; auto. Qed.
Ltac collecting f encA encB Ra R out :=
  lazymatch goal with |- wp (ps <- elements (RLoc ?p) ; _) _ _ _ =>
    match goal with B : below ?n ?M, F : fetch ?M _ = Some _ |- _ =>
      eapply (wp_each_collected _ _ f encA encB Ra R out M n); [fetch_tac | first [assumption | fits_tac] | extends_tac | exact B | lia | | ] end end.
