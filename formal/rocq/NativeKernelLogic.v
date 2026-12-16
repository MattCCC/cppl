(* Symbolic execution of the kernel's functions with NativeCxxLogic.

   `enter` replaces a call of a kernel function by its body, computed from the
   source tree; `go` then runs the body, one machine operation at a time, as
   far as the goal determines what happens. What it leaves are the decisions
   the code makes on unknown data, and the facts the specification asks for. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding.
Import ListNotations.
Local Open Scope exec_scope.

(* What a call yields. *)
Definition yields (v : value) (r : rv) : Prop := r = RVal v.

Definition kernel_body (refuse : nat -> bool) (fuel : nat) (i : positive) (args : list rv) : exec rv :=
  match kernel_function i with
  | Some f => run_function kernel_names kernel_global kernel_layout refuse kernel_tables (kernel refuse fuel) fuel f args
  | None => undefined
  end.
Lemma kernel_step : forall refuse fuel i args, kernel refuse (S fuel) i args = kernel_body refuse fuel i args.
Proof. reflexivity. Qed.
Lemma pure_fuel : forall refuse fuel i args M n P X,
  (forall k, fuel = S k -> pure (kernel_body refuse k i args) M n P X) -> pure (kernel refuse fuel i args) M n P X.
Proof. intros refuse [|k] i args M n P X H; [exact I | rewrite kernel_step; auto]. Qed.

(* The machine operations stay; everything the compiler decides is computed. *)
Declare Reduction residual := lazy -[
  kernel ret undefined diverge raise chain catching quiet with_cell destroying allocate load peek store part read located
  copy obtain initialize into bind_reference store_converted assign_from truthy equality binary compound prefix_unary cast pointee
  subscript holds get_if get_alternative visit map_emplace map_find map_erase map_subscript call_method observe to_string
  make_unique make_shared ordering bit_width limit_max extremum overflowing swap merge repeat for_each elements members_of
  then_ run_groups select_default switch unrolled kernel_layout coerce blank fresh has_type
  field_access member truth dereference arrow index_any method_call finish with_order argument_values choose construct
  VBool VSize].

Ltac residual_of i args refuse fuel :=
  let body := constr:(kernel_body refuse fuel i args) in eval residual in body.
Ltac enter :=
  lazymatch goal with
  | |- pure (kernel _ _ _ _) _ _ _ _ => apply pure_fuel; let k := fresh "fuel" in intros k ->
  | _ => idtac
  end;
  lazymatch goal with
  | |- pure (kernel_body ?refuse ?fuel ?i ?args) ?M ?n ?P ?X =>
      let r := residual_of i args refuse fuel in change (pure r M n P X)
  | |- wp (kernel_body ?refuse ?fuel ?i ?args) ?Q ?E ?s =>
      let r := residual_of i args refuse fuel in change (wp r Q E s)
  end.

(* Bounds of the kernel's objects as inequalities between numerals. *)
Ltac numerals :=
  unfold fits_byte, fits_width, fits_index, fits_size, fits_wide, fits_long, fits_word in *;
  repeat match goal with
  | H : context [(2 ^ ?e)%Z] |- _ => let r := eval vm_compute in (2 ^ e)%Z in change (2 ^ e)%Z with r in H
  | |- context [(2 ^ ?e)%Z] => let r := eval vm_compute in (2 ^ e)%Z in change (2 ^ e)%Z with r
  end.
(* Ranges of integer kinds. *)
Ltac range :=
  lazymatch goal with
  | |- in_kind ?k ?z = true =>
      apply in_range; let l := eval vm_compute in (lowest k) in let h := eval vm_compute in (highest k) in
      change (l <= z <= h)%Z; try lia
  end.

(* What a store reads at a place. *)
Ltac extends_tac :=
  lazymatch goal with
  | |- extends ?M ?M => apply extends_refl
  | H : extends ?M ?M' |- extends ?M ?M' => exact H
  | |- extends _ (_ :: _) => eapply extends_cons; [extends_tac | eassumption | lia]
  | H : extends ?M1 ?M' |- extends ?M ?M' => apply (extends_trans _ M1); [extends_tac | exact H]
  end.
Ltac below_tac :=
  match goal with
  | H : below ?n ?M |- below ?n ?M => exact H
  | |- below _ (_ :: _) => apply below_cons; [below_tac | lia]
  | H : below _ ?M |- below _ ?M => eapply below_later; [exact H | lia]
  | |- below _ [] => apply below_nil
  end.
Ltac fetch_tac :=
  lazymatch goal with
  | |- fetch ?M (member ?p ?f) = _ => eapply fetch_member; [fetch_tac | cbn [step_get field_get Pos.eqb]; reflexivity]
  | |- fetch ((?a, Cell _ _) :: _) (at_cell ?a) = _ => unfold at_cell; rewrite fetch_here; cbn [path_get]; reflexivity
  | |- fetch ((?a, Cell _ _) :: _) (Place ?a None _) = _ =>
      rewrite fetch_here; cbn [path_get step_get field_get Pos.eqb nth_error Nat.eqb]; reflexivity
  | |- fetch ((?a, Cell ?g _) :: _) (Place ?a (Some ?g) _) = _ =>
      rewrite fetch_here_at; cbn [path_get step_get field_get Pos.eqb nth_error Nat.eqb]; reflexivity
  | |- fetch ((_, _) :: _) (at_cell _) = _ => rewrite fetch_there by (cbn [root at_cell]; lia); fetch_tac
  | |- fetch ((_, _) :: _) (Place _ _ _) = _ => rewrite fetch_there by (cbn [root]; lia); fetch_tac
  | H : fetch ?M ?p = Some _ |- fetch ?M ?p = _ => exact H
  | H : fetch ?M ?p = Some _ |- fetch _ ?p = _ => refine (fetch_extends M _ p _ H _); extends_tac
  end.
Ltac gives_tac :=
  lazymatch goal with
  | |- gives _ (RVal _) _ => reflexivity
  | |- gives _ (RLoc _) _ => cbn [gives]; fetch_tac
  | H : gives ?M ?r _ |- gives _ ?r _ => refine (gives_extends M _ r _ H _); extends_tac
  end.

Lemma wp_truth_bool : forall layout call us b (Q : state -> bool -> Prop) E s,
  Q s b -> wp (truth layout call us (RVal (VBool b))) Q E s.
Proof. intros. unfold truth. apply wp_chain_ret. apply wp_truthy_bool. assumption. Qed.

Lemma wp_equal_enums : forall refuse e x y (Q : state -> value -> Prop) E s,
  Q s (VBool (x =? y)%Z) -> wp (binary refuse BEq (VEnum e x) (VEnum e y)) Q E s.
Proof. intros. eapply wp_equal_values; [reflexivity | cbn; rewrite Pos.eqb_refl; reflexivity | assumption]. Qed.
Lemma wp_differ_enums : forall refuse e x y (Q : state -> value -> Prop) E s,
  Q s (VBool (negb (x =? y)%Z)) -> wp (binary refuse BNe (VEnum e x) (VEnum e y)) Q E s.
Proof. intros. eapply wp_differ_values; [reflexivity | cbn; rewrite Pos.eqb_refl; reflexivity | assumption]. Qed.
Lemma wp_into_bool : forall refuse layout b (Q : state -> value -> Prop) E s,
  Q s (VBool b) -> wp (into refuse layout (RInt KBool) (RVal (VBool b))) Q E s.
Proof. intros refuse layout [|] Q E s H; exact H. Qed.

(* Specifications of kernel functions, found by the number of the function. *)
Create HintDb kernel_specs discriminated.
#[export] Hint Extern 1 (below _ _) => below_tac : kernel_specs.
#[export] Hint Extern 1 (gives _ _ _) => gives_tac : kernel_specs.
Ltac fits_tac := first [assumption | unfold fits_byte, fits_width, fits_index, fits_size, fits_wide, fits_long, fits_word in *; numerals; lia].

(* Conversions and constructions of objects computed on their shape, with the
   parts that are unknown trees or numbers left alone. *)
Declare Reduction objects := lazy -[
  ret undefined diverge raise chain allocate load peek store part copy obtain located with_cell of_option
  enc_type_node enc_term_node enc_prop_node enc_certificate_node enc_evid_node enc_row
  Z.of_nat Z.to_nat Z.add Z.mul Z.sub Z.opp Z.quot Z.rem Z.modulo Z.div Z.land Z.lor Z.lxor Z.shiftl Z.shiftr
  convert in_kind map List.length List.app firstn skipn String.append String.length VBool VSize kernel].

(* Objects in the shape the code looks at. *)
Ltac shapes :=
  unfold yields, enc_type, enc_term, enc_prop, enc_certificate, enc_evid, enc_int, box in *;
  cbn [enc_type_node enc_term_node enc_prop_node enc_certificate_node enc_evid_node] in *.

Ltac convert_tac :=
  first [ reflexivity_of_numeral | apply convert_in_kind; solve [range] | apply convert_wraps; lia ]
with reflexivity_of_numeral :=
  lazymatch goal with |- convert ?k ?z = _ =>
    let r := eval vm_compute in (convert k z) in
    lazymatch r with 0%Z => idtac | Zpos _ => idtac | Zneg _ => idtac end; vm_compute; reflexivity end.
Ltac arith_tac :=
  lazymatch goal with
  | |- arith BShl _ _ _ _ = _ =>
      eapply arith_shift_left; [reflexivity | reflexivity | cbn [shift_count]; booleans_of_range | reflexivity | range]
  | |- arith BShr _ _ _ _ = _ =>
      eapply arith_shift_right; [reflexivity | reflexivity | cbn [shift_count]; booleans_of_range]
  | |- arith ?op ?k _ ?l _ = _ =>
      let c := eval vm_compute in (both k l) in
      lazymatch c with
      | Some (KU _) =>
          first [ eapply arith_exact; [reflexivity | solve [range] | solve [range] | divisor_tac | solve [range]
                                      | first [discriminate | intros _; solve [range]]]
                | eapply arith_wraps; [reflexivity | range | range | divisor_tac | discriminate] ]
      | _ => eapply arith_exact; [reflexivity | range | range | divisor_tac | range
                                  | first [discriminate | intros _; range]]
      end
  end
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
  end.
Create HintDb copies.
Ltac copying_tac := first [reflexivity | solve [eauto with copies]].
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
Ltac result_tac :=
  let n := fresh "n" in let r := fresh "r" in let L := fresh "L" in let Y := fresh "Y" in
  intros n r L Y; cbv beta in Y; unfold yields in Y; try subst r; cbv beta iota.
Ltac step :=
  lazymatch goal with
  | |- wp ?m ?Q ?E ?s =>
    lazymatch m with
    | chain (ret _) _ => apply wp_chain_ret; cbv beta iota
    | chain _ _ => apply wp_chain
    | ret _ => apply wp_ret; cbv beta iota
    | raise _ => apply wp_raise; cbv beta iota
    | diverge => apply wp_diverge
    | then_ _ _ => apply wp_then
    | of_option (Some _) => apply wp_ret; cbv beta iota
    | catching _ _ => apply wp_catching
    | quiet _ => apply wp_quiet
    | with_cell _ _ => apply wp_cell; cbv beta
    | allocate _ => apply wp_allocate; cbv beta
    | load _ => eapply wp_load; [fetch_tac | reflexivity | cbv beta iota]
    | peek _ => eapply wp_peek; [fetch_tac | cbv beta iota]
    | store _ _ _ => eapply wp_store; [assign_tac | cbv beta iota]
    | copy _ ?v =>
        lazymatch eval lazy in (is_scalar v) with
        | true => change (wp (ret v) Q E s); apply wp_ret; cbv beta iota
        | _ => apply wp_copy; [copying_tac | | |]; cbv beta iota
        end
    | truth _ _ _ (RVal (VBool _)) => apply wp_truth_bool; cbv beta iota
    | truthy (VBool _) => apply wp_truthy_bool; cbv beta iota
    | binary _ ?op (VInt _ _) (VInt _ _) =>
        first [ comparing op; int_compare; cbv beta iota
              | eapply wp_arith_ints; [arith_tac | exact I | cbv beta iota] ]
    | binary _ BEq (VEnum _ _) (VEnum _ _) => apply (wp_equal_enums); cbv beta iota
    | binary _ BNe (VEnum _ _) (VEnum _ _) => apply (wp_differ_enums); cbv beta iota
    | into _ _ (RInt KBool) (RVal (VBool _)) => apply wp_into_bool; cbv beta iota
    | into _ _ RSpan _ => open m Q E s
    | into ?r ?L ?t ?a => change (wp (chain (obtain r a) (fun x => initialize r L t x)) Q E s)
    | store_converted _ _ (VInt _ _) =>
        eapply wp_store_int; [fetch_tac | first [left; reflexivity | right; eexists; reflexivity] | convert_tac |]
    | cast (RInt ?k) (VInt ?l ?z) =>
        change (wp (ret (VInt k (convert k z))) Q E s); apply wp_ret; cbv beta iota;
        let H := fresh in eassert (H : convert k z = _) by convert_tac; rewrite H; clear H
    | initialize ?r _ ?t ?v => initialize_tac t v Q E s r
    | part ?p ?st =>
        first [ eapply wp_part_at; [cbn [root memory lookup at_cell]; rewrite ?Nat.eqb_refl; reflexivity
                                   | unfold current; cbn [version generation at_cell]; rewrite ?Nat.eqb_refl; reflexivity
                                   | cbn [extend is_dynamic root version path at_cell generation List.app]; cbv beta iota ]
              | let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in
                eapply wp_part; [eassumption | extends_tac | cbn [step_get nth_error Nat.eqb]; reflexivity
                                | intros q F R; cbv beta iota] ]
    | kernel _ _ _ _ =>
        eapply wp_pure; [solve [eauto with kernel_specs] | result_tac | cbv beta; intros]
    | (if ?b then _ else _) => lazymatch b with true => cbv iota | false => cbv iota end
    | (match ?x with _ => _ end) => fail
    | repeat _ _ _ _ => fail
    | for_each _ _ => fail
    | _ _ => open m Q E s
    end
  | |- pure _ _ _ _ _ => unfold pure
  | |- popping _ _ _ _ => cbn [popping memory next]; split; [reflexivity|]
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
      first [ eapply wp_obtain_scalar; [gives_tac | cbn [memory]; extends_tac | reflexivity | reflexivity |]
            | eapply wp_obtain; [gives_tac | extends_tac | reflexivity | copying_tac | | |] ];
      cbv beta; go;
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
  | (?x <=? ?y)%Z => destruct (Z.leb_spec x y)
  | (?x <? ?y)%Z => destruct (Z.ltb_spec x y)
  | (?x =? ?y)%Z => destruct (Z.eqb_spec x y)
  | Nat.leb ?x ?y => destruct (Nat.leb_spec x y)
  | Nat.ltb ?x ?y => destruct (Nat.ltb_spec x y)
  | Nat.eqb ?x ?y => destruct (Nat.eqb_spec x y)
  | _ => let H := fresh "D" in destruct b eqn:H
  end.
Ltac split_if :=
  lazymatch goal with
  | |- wp (if ?b then _ else _) _ _ _ => decide_comparison b; cbn [negb]; cbv iota
  end.
Ltac run := repeat (go; try split_if).
Ltac booleans :=
  repeat match goal with
  | |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y)
  | |- context [(?x <? ?y)%Z] => destruct (Z.ltb_spec x y)
  | |- context [(?x =? ?y)%Z] => destruct (Z.eqb_spec x y)
  | |- context [Nat.leb ?x ?y] => destruct (Nat.leb_spec x y)
  | |- context [Nat.ltb ?x ?y] => destruct (Nat.ltb_spec x y)
  | |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y)
  end; cbn [negb andb orb]; try reflexivity; try (exfalso; lia).

(* The number of a function: its file, its qualified name and its position
   among the overloads there. *)
Ltac function_number file name nth :=
  let r := eval vm_compute in (kernel_named file name nth) in exact r.
