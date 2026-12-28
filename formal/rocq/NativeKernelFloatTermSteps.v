(* kernel/src/float_terms.cpp: the steps of its proofs, and its local functions
   but fold. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSpanPlaces NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/float_terms.cpp" name nth) (only parsing).

(* An operation whose arity the run has compared, by its number: those of
   another arity are excluded. *)
Ltac arity_excluded :=
  exfalso; match goal with D : context [float_arity ?k] |- _ =>
    let v := eval vm_compute in (float_arity k) in change (float_arity k) with v in D; cbn [List.length] in D; lia end.
(* A switch on an operation whose number is unknown, a group of one label at a
   time: the operation of the label, or any other one. *)
Lemma label_enum_miss : forall e z c, z <> c -> existsb (label_hit (VEnum e z)) [Some (VEnum e c)] = false.
Proof.
  intros e z c N. cbn [existsb label_hit same_value]. destruct (Pos.eqb e e); [|reflexivity].
  rewrite (proj2 (Z.eqb_neq z c) N). reflexivity.
Qed.
Ltac switch_operation :=
  lazymatch goal with
  | |- wp (switch (VEnum ?e (Z.of_nat ?o)) (([Some (VEnum ?e ?c)], _) :: _)) _ _ _ =>
      is_var o; let Eo := fresh "Eo" in destruct (Z.eqb_spec (Z.of_nat o) c) as [Eo|];
      [ let c' := eval vm_compute in (Z.to_nat c) in
        let H := fresh in assert (H : o = c') by lia; subst o; clear Eo;
        first [ arity_excluded | apply wp_switch_hit; [vm_compute; reflexivity |] ]
      | apply wp_switch_miss; [apply label_enum_miss; assumption | reflexivity |] ]
  end.
(* A test the run stops at: the facts it is decided by. Only the test is
   searched, never the whole program. *)
Ltac decide_test c :=
  first
    [ match c with context [float_arity ?o] =>
        let k := eval vm_compute in (float_arity o) in lazymatch k with O => idtac | S _ => idtac end;
        change (float_arity o) with k end
    | match c with context [machine ?w (sign_number ?s)] => rewrite (machine_signed w s) end
    | match c with context [supported_int ?w (sign_number ?s)] => rewrite (supported_signed w s) end
    | match c with context [int_ok ?w] => match goal with K : int_ok w = true |- _ => rewrite K end end
    | match c with context [admit_native_type ?x] =>
        match goal with K : admit_native_type x = _ |- _ => rewrite K end end
    | match c with context [tcmp ?x ?y] => match goal with K : tcmp x y = _ |- _ => rewrite K end end
    | match c with context [tcmp ?x ?y] => let K := fresh "K" in destruct (tcmp x y) eqn:K end
    | match c with context [match ?x with _ => _ end] => is_var x; destruct x end ].

(* elements takes the generation of the backing vector before constructing
   the iteration places. Even an empty window takes this step. *)
Lemma wp_window_generation : forall M p v (Q : state -> place -> Prop) E s,
  fetch M p = Some v -> extends M (memory s) ->
  (forall g, fetch M (Place (root p) (version (extend g p (PIdx 0))) (path p)) = Some v ->
     Q s (extend g p (PIdx 0))) -> wp (part p (PIdx 0)) Q E s.
Proof.
  intros M p v Q E s F X K. unfold fetch in F.
  destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c) eqn:C; [|discriminate].
  apply (wp_part_at p _ c); [exact (X _ _ L) | exact C |]. apply K.
  unfold fetch, current in *. cbn [root version path extend is_dynamic]. rewrite L.
  destruct (version p); [rewrite C | rewrite Nat.eqb_refl]; exact F.
Qed.

(* The elements of a span as the loop over it reads them. *)
Ltac element_facts :=
  lazymatch goal with
  | |- wp (for_each ?ps _) _ _ _ =>
      let rec go ps i :=
        lazymatch ps with
        | nil => idtac
        | cons (Place ?r ?v (?pth ++ [PIdx ?k])) ?rest =>
            match goal with
            | Fs : fetch ?M ?sp = Some (VVec ?t (window ?bf ?vs ?af)) |- _ =>
                let base := eval cbn [root] in (root sp) in constr_eq r base;
                let H := fresh "Fe" in
                assert (H : fetch M (Place r v (pth ++ [PIdx k])) = Some (nth i vs VUnit))
                  by (eapply (fetch_window M sp t bf vs af i k); [exact Fs | cbn [List.length map]; lia | lia]);
                cbn [nth map] in H
            end; go rest (S i)
        end in
      go ps O
  end.
Ltac span_loop :=
  lazymatch goal with |- wp (for_each ?ps ?body) ?Q ?E ?s =>
    let ps' := eval cbn [map seq List.length] in ps in change (wp (for_each ps' body) Q E s); element_facts; cbn [for_each];
    (* The span's storage is older than the cells the loop allocates. *)
    match goal with Fs : fetch ?M ?sp = Some (VVec _ (window _ _ _)), Bn : below ?n ?M |- _ =>
      let R := fresh "R" in pose proof (fetch_root _ _ _ _ Fs Bn) as R; cbn [root] in R end end.

Ltac cell_fact M k :=
  lazymatch goal with _ : fetch M (at_cell k) = Some _ |- _ => fail | _ => idtac end;
  match M with context [(k, {| generation := _; contents := ?v |})] =>
    let F := fresh "Fk" in assert (F : fetch M (at_cell k) = Some v) by fetch_tac;
    (* What is read in this store stays when cells are added to it. *)
    try lazymatch goal with |- wp _ _ _ (State M ?n) =>
      let B := fresh "Bk" in assert (B : below n M) by below_tac end end.
(* The same for an element of a cell, by its path. *)
Ltac place_fact M b :=
  lazymatch goal with _ : fetch M b = Some _ |- _ => fail | _ => idtac end;
  let k := eval cbn [root] in (root b) in let q := eval cbn [path] in (path b) in
  match M with context [(k, {| generation := _; contents := ?v |})] =>
    let w := eval cbn [path_get step_get field_get nth_error Z.to_nat app Pos.eqb] in (path_get q v) in
    lazymatch w with Some ?x => let F := fresh "Fk" in assert (F : fetch M b = Some x) by fetch_tac end end.
Ltac term_extra :=
  match goal with
  | H : term_fits (_ _) |- _ => progress cbn [term_fits every] in H; lazymatch type of H with _ /\ _ => destruct H as [? H] | _ => idtac end
  | Y : some_text ?r |- _ => is_var r; let s := fresh "text" in destruct Y as [s Y]; subst r
  | Y : operand_read ?t _ ?r |- _ =>
      is_var r; unfold operand_read in Y;
      let Nt := fresh "Nt" in let x := fresh "x" in let Et := fresh "Et" in let Cx := fresh "Cx" in
      let e := fresh "e" in let k := fresh "k" in let s := fresh "text" in let K := fresh "K" in let Ee := fresh "Ee" in
      destruct Y as [[Y Nt] | [(x & Et & Cx & Y) | (e & Y & (k & s & K & Ee))]]; subst r;
      [ try (cbn [flit_bits] in Nt; discriminate Nt)
      | first [subst t | injection Et; intros; subst x]; pose proof (canonical_operand _ _ Cx); pose proof (canonical_word _ _ Cx)
      | subst e ]
  | Y : word_result _ ?r |- _ =>
      is_var r; let z := fresh "z" in let Wz := fresh "Wz" in let Nz := fresh "Nz" in
      destruct Y as (z & Y & Wz & Nz); subst r; unfold fits_word in Wz
  | Y : wide_result _ ?r |- _ =>
      is_var r; let z := fresh "z" in let Wz := fresh "Wz" in let Nz := fresh "Nz" in
      destruct Y as (z & Y & Wz & Nz); subst r; unfold fits_wide in Wz
  | Y : order_result _ ?r |- _ =>
      is_var r; let c := fresh "c" in let Nc := fresh "Nc" in destruct Y as (c & Y & Nc); subst r; destruct c as [[| |]|]
  | Y : class_result _ ?r |- _ =>
      is_var r; let k := fresh "k" in let Nk := fresh "Nk" in destruct Y as (k & Y & Nk); subst r; destruct k
  | Y : term_result _ ?r |- _ =>
      is_var r; let u := fresh "u" in let Nu := fresh "Nu" in destruct Y as (u & Y & Nu); subst r
  | Y : bool_result _ ?r |- _ =>
      is_var r; let c := fresh "c" in let Nc := fresh "Nc" in destruct Y as (c & Y & Nc); subst r; destruct c
  | H : _ /\ _ |- _ => destruct H
  | H : every _ (_ :: _) |- _ => cbn [every term_fits ty_fits] in H
  | |- wp (if ?c then _ else _) _ _ _ => decide_test c
  | Fs : fetch ?M ?sp = Some (VVec _ (window _ _ _)) |- wp (span_places ?sp ?f ?n) _ _ _ =>
      rewrite (backed_span_places M sp _ f n Fs)
  | Fs : fetch ?M ?sp = Some (VVec _ (window _ _ _)) |- wp (part ?sp (PIdx 0)) _ _ _ =>
      eapply (wp_window_generation M sp); [exact Fs | cbn [memory]; extends_tac | intros ? ?]
  | |- wp (for_each (map _ (seq (List.length _) _)) _) _ _ _ => span_loop
  | |- (0 <= Z.of_nat (float_arity ?o) <= _)%Z => pose proof (float_arity_bound o); lia
  | |- (0 <= Z.of_nat ?k <= _)%Z =>
      lazymatch k with context [List.length _] => idtac end;
      unfold fits_size in *; cbn [List.length] in *; rewrite ?length_map in *; numerals; lia
  | |- wp (switch (VEnum _ (Z.of_nat ?o)) (([Some _], _) :: _)) _ _ _ => switch_operation
  | |- wp (switch (VEnum _ (Z.of_nat ?o)) _) _ _ _ => is_var o; enumerate o 16 idtac ltac:(idtac); try arity_excluded
  (* A prepared word argument keeps its value when the original bits fit. *)
  | |- wp (kernel _ _ ?args) _ _ _ =>
      match args with context [V_wide ((?x + ?b) mod ?m - ?b)%Z] =>
        rewrite (Z.mod_small (x + b) m) by
          (try rewrite representable_twrap by assumption; unfold fits_wide in *; numerals; lia);
        rewrite Z.add_simpl_r end
  | |- wp (kernel _ _ ?args) _ _ _ =>
      match args with context [VInt (KU 64) (?x mod 18446744073709551616)%Z] =>
        rewrite (Z.mod_small x 18446744073709551616) by first [assumption | lia] end
  (* An object in a cell of the frame that a specification reads, or a part
     of it: what the cell holds now. *)
  | |- wp (kernel _ _ ?args) _ _ (State ?M _) => match args with context [RLoc (at_cell ?k)] => cell_fact M k end
  | |- wp (kernel _ _ ?args) _ _ (State ?M _) =>
      match args with context [RLoc ?p] => let b := base_place p in lazymatch b with Place _ _ _ => place_fact M b end end
  | |- wp (part ?p _) _ _ (State ?M _) =>
      let b := base_place p in lazymatch b with at_cell ?k => cell_fact M k | Place _ _ _ => place_fact M b end
  end.
Ltac term_unit_step := first [term_extra | fact_extra | copy_once | step].
Ltac term_step := first [term_unit_step
  | lazymatch goal with
    | |- wp (fun d s => NativeCxxOperands.in_any_order _ _ _ d _) _ _ _ =>
      eapply wp_argument_result;
        [ evaluate_units; repeat term_unit_step;
          first [cbn [memory next]; split; [reflexivity | split; [reflexivity | lia]] |
            match goal with D : annotation_refused _ _ _ _ = false |- _ => rewrite D end;
            cbv beta; split; [eexists; split; [cbn [next]; lia|cbn [memory]; reflexivity]|first [reflexivity|assumption]]]
        | let j := fresh "j" in let L := fresh "L" in intros j L; cbv beta iota ]
    end].
Ltac term_run := repeat (repeat term_step; try (split_if; try excluded)).

(* Bounds the floating statements ask for. *)
Ltac operand_ranges :=
  repeat match goal with
  | H : canonical ?F ?x |- _ =>
      lazymatch goal with _ : (0 <= x < 2 * FloatEncode.span _)%Z |- _ => fail | _ => idtac end;
      pose proof (canonical_operand F x H); pose proof (canonical_word F x H)
  end.
#[export] Hint Extern 2 ((0 <= _ < _)%Z) => first [assumption | numerals; lia] : kernel_specs.
#[export] Hint Extern 1 (fits_type (encode_native_type _)) => apply ty_fits_iff; fits_tac : kernel_specs.
#[export] Hint Resolve is_supported_type_spec : kernel_specs.

Ltac failed := leave; right; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia.

(* ------------------------------------------------------------------------ *)
(* The local functions.                                                      *)

(* An error: the object the caller returns. *)
Lemma fail_spec : forall refuse a b k s M n,
  below n M -> gives M a (VEnum E_CoreErrorKind k) -> gives M b (VStr s) ->
  pure (kernel refuse (here "fail" 0) [a; b]) M n
    (yields (VUnexpected (VObj C_CoreError [(F_kind, VEnum E_CoreErrorKind k); (F_detail, VStr s)]))) only_allocation.
Proof. intros refuse a b k s M n B A1 A2. enter. unfold pure. term_run. all: close. Qed.

Lemma is_format_spec : forall refuse a f M n,
  below n M -> gives M a (VEnum E_FloatFormat (Z.of_nat f)) ->
  pure (kernel refuse (here "is_format" 0) [a]) M n (yields (VBool (Nat.ltb f 2))) only_allocation.
Proof.
  intros refuse a f M n B A. enter. unfold pure. term_run.
  all: leave; unfold yields; do 2 f_equal; truths.
Qed.

Lemma beyond_bound_spec : forall refuse a o M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse (here "beyond_bound" 0) [a]) M n
    (fun r => exists e, r = RVal (VUnexpected e) /\ core_error e) only_allocation.
Proof.
  intros refuse a o M n B A O. enter. inline (here "fail" 0). unfold pure. term_run.
  all: leave; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia.
Qed.

Lemma boolean_spec : forall refuse a b M n,
  below n M -> gives M a (VBool b) ->
  pure (kernel refuse (here "boolean" 0) [a]) M n (yields (enc_of_term (ubit b))) only_allocation.
Proof. intros refuse a b M n B A. destruct b; enter; inline_terms; unfold pure; term_run; close. Qed.
#[export] Hint Resolve is_format_spec boolean_spec : kernel_specs.

Lemma literal_operand_spec : forall refuse a b t F M n,
  below n M -> gives M (RLoc a) (enc_of_term t) -> term_fits t -> gives M b (V_fmt F) ->
  pure (kernel refuse (here "literal_operand" 0) [RLoc a; b]) M n (operand_read t F) only_allocation.
Proof.
  intros refuse a b t F M n B A1 T A2. references.
  destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | G x | o U ts]; cbn [term_fits] in T.
  7: pose proof (byte_fmt G); pose proof (byte_fmt F);
     cbn [fits_word] in T.
  all: enter; inline (here "fail" 0); unfold pure; term_run.
  all: leave; unfold operand_read.
  all: try solve [left; split; reflexivity].
  all: try solve [right; right; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia].
  all: right; left; exists x; split; [f_equal; destruct G, F; cbn in *; congruence | split; [unfold canonical, decided in *; first [congruence | rewrite Z.mod_small in * by (unfold fits_word in T; lia); congruence]|]].
  all: rewrite Z.mod_small by (unfold fits_word in T; lia); reflexivity.
Qed.
#[export] Hint Resolve literal_operand_spec : kernel_specs.
