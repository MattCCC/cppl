(* The type checker of kernel/src/context.cpp on the integer primitives, and
   type_of_impl and type_of on every term. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelContext NativeKernelSizes
  NativeCxxOperands NativeCxxOrderedReads NativeKernelTypingFrame.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* Primitives of integer type.                                               *)

Definition prim_result (o : nat) (T : ty) : ty := if comparison_number o || representability_number o then u1 else T.
Definition prim_argument (o : nat) (T : ty) (j : nat) : ty := if Nat.eqb o 8 && Nat.eqb j 0 then u1 else T.
Lemma typed_args : forall sig G ts (f : nat -> ty),
  (forall j t, nth_error ts j = Some t -> typed sig G t (f j)) ->
  exists us, CheckedSubstitution.collect (map term_of_native ts) = Some us /\ List.length us = List.length ts /\
    forall j u, nth_error us j = Some u -> type_of sig G u = Some (f j).
Proof.
  intros sig G ts. induction ts as [|t ts IHt]; intros f H.
  - exists []. split; [reflexivity|]. split; [reflexivity|]. intros [|j] u E; discriminate.
  - destruct (H 0 t eq_refl) as (_ & u & Tu & Ty).
    destruct (IHt (fun j => f (S j)) (fun j => H (S j))) as (us & Cu & Lu & Hu).
    exists (u :: us). cbn [map CheckedSubstitution.collect]. rewrite Tu, Cu. split; [reflexivity|].
    split; [cbn [List.length]; f_equal; exact Lu|].
    intros [|j] v E; cbn [nth_error] in E; [injection E as <-; exact Ty | exact (Hu j v E)].
Qed.
Lemma classified_small : forall o,
  arithmetic_number o = true \/ comparison_number o = true \/ representability_number o = true -> o < 16.
Proof.
  intros o H. unfold arithmetic_number, comparison_number, representability_number, between in H.
  repeat rewrite ?orb_true_iff, ?andb_true_iff, ?Nat.leb_le, ?Nat.eqb_eq in H. lia.
Qed.
Lemma primitive_arity_small : forall o, primitive_arity o <= 3.
Proof. intros o. unfold primitive_arity. destruct (op_of o) as [[]|]; cbn; lia. Qed.
Lemma encode_int_eq : forall T w s bs, encode_native_type T = RawInt w s -> sign_of s = Some bs -> T = TInt w bs.
Proof.
  intros [w' b | nm l | U k | Fm] w s bs E S; cbn [encode_native_type] in E; try discriminate. injection E as -> <-.
  destruct b; cbn in S; congruence.
Qed.
Lemma prim_typed : forall sig G o w s bs ts,
  sign_of s = Some bs -> ty_ok (TInt w bs) = true -> fits_width w -> o < 16 ->
  List.length ts = primitive_arity o -> (o = 7 -> w = 1 /\ s = 1) ->
  (representability_number o = true -> unbounded w s = false) ->
  (forall j t, nth_error ts j = Some t -> typed sig G t (prim_argument o (TInt w bs) j)) ->
  typed sig G (NPrim o w s ts) (prim_result o (TInt w bs)).
Proof.
  intros sig G o w s bs ts Sg Ok W O Len Not Fits H.
  destruct (typed_args _ _ _ _ H) as (us & Cu & Lu & Hu). clear H.
  assert (Io : representability_number o = true -> int_ok w = true).
  { intros R. specialize (Fits R). unfold unbounded in Fits. cbn [ty_ok] in Ok. unfold int_ty_ok in Ok.
    destruct s as [|[|s]]; cbn in Sg; try discriminate; injection Sg as <-;
      destruct (int_ok w); auto; destruct w; cbn in *; congruence. }
  split. { unfold prim_result. destruct (_ || _); [unfold u1; cbn [ty_fits]; unfold fits_width; lia | exact W]. }
  destruct (op_of o) as [p|] eqn:Op; [| apply nth_error_None in Op; cbn in Op; lia].
  exists (Prim p w bs us). cbn [term_of_native]. rewrite Op, Sg, Cu. split; [reflexivity|].
  unfold primitive_arity in Len. rewrite Op in Len. rewrite <- Lu in Len. clear Cu Lu.
  numbered o 16; [..| lia]. all: cbn in Op; injection Op as <-.
  all: cbn [arity] in Len; destruct us as [|a [|b [|c [|d us]]]]; cbn [List.length] in Len; try discriminate.
  all: pose proof (Hu 0) as H0; pose proof (Hu 1) as H1; pose proof (Hu 2) as H2; cbn [nth_error] in H0, H1, H2.
  all: try specialize (H0 _ eq_refl); try specialize (H1 _ eq_refl); try specialize (H2 _ eq_refl).
  all: unfold prim_argument, prim_result in *; cbn [Nat.eqb andb orb comparison_number representability_number between Nat.leb] in *.
  all: cbn [type_of]; rewrite Ok; cbn [negb]; rewrite ?H0, ?H1, ?H2; cbn [teq]; rewrite ?ty_eqb_refl; cbn [andb]; try reflexivity.
  - destruct (Not eq_refl) as [-> ->]. cbn in Sg. injection Sg as <-. reflexivity.
  - rewrite (Io eq_refl). reflexivity.
  - rewrite (Io eq_refl). reflexivity.
  - rewrite (Io eq_refl). reflexivity.
Qed.
Lemma convert_typed : forall sig G w s bs t U, sign_of s = Some bs -> ty_ok (TInt w bs) = true -> fits_width w ->
  typed sig G t U -> match U with TInt _ _ => true | _ => false end = true -> typed sig G (NPrim 16 w s [t]) (TInt w bs).
Proof.
  intros sig G w s bs t U Sg Ok W (_ & u & Tu & Ty) I. split; [exact W|]. exists (Prim OConvert w bs [u]).
  cbn [term_of_native op_of nth_error map CheckedSubstitution.collect]. rewrite Sg, Tu. split; [reflexivity|].
  cbn [type_of]. rewrite Ok, Ty. cbn [negb]. destruct U; try discriminate; reflexivity.
Qed.

(* The integer types the checker of primitives builds. *)
Lemma int_type_compares : forall T w s, ty_fits T -> fits_width w -> fits_byte s ->
  decides (same_value (enc_ty T) (VObj C_Type [(F_node, VAlt 0 (enc_int w s))])) (encode_native_type T = RawInt w s).
Proof. intros T w s HT W S. exact (ty_compares_any T (RawInt w s) HT (conj W S)). Qed.
Lemma bool_type_compares : forall T, ty_fits T ->
  decides (same_value (enc_ty T)
    (VObj C_Type [(F_node, VAlt 0 (VObj C_IntType [(F_width, VInt (KU 16) 1); (F_signedness, VEnum E_Signedness 1)]))]))
    (encode_native_type T = RawInt 1 1).
Proof. intros T HT. apply (ty_compares_any T (RawInt 1 1)); [exact HT | cbn; unfold fits_width, fits_byte; lia]. Qed.
#[local] Hint Resolve int_type_compares bool_type_compares : comparisons.
Lemma describe_int_type_spec : forall refuse a w s M n, below n M ->
  gives M a (VObj C_Type [(F_node, VAlt 0 (enc_int w s))]) -> fits_width w -> fits_byte s ->
  pure (kernel refuse (type_function "describe" 3) [a]) M n some_text only_allocation.
Proof. intros. eapply (describe_any_type_spec _ _ (RawInt w s)); eauto. cbn; auto. Qed.
Lemma describe_bool_type_spec : forall refuse a M n, below n M ->
  gives M a (VObj C_Type [(F_node, VAlt 0 (VObj C_IntType [(F_width, VInt (KU 16) 1); (F_signedness, VEnum E_Signedness 1)]))]) ->
  pure (kernel refuse (type_function "describe" 3) [a]) M n some_text only_allocation.
Proof. intros. eapply (describe_any_type_spec _ _ (RawInt 1 1)); eauto. cbn; unfold fits_width, fits_byte; lia. Qed.
#[local] Hint Resolve describe_int_type_spec describe_bool_type_spec : kernel_specs.

(* A variable decided to be a numeral, and decisions on numerals that fail. *)
Ltac fix_numbers :=
  repeat match goal with D : (Z.of_nat ?x = ?k)%Z |- _ => is_var x;
    let k' := eval vm_compute in (Z.to_nat k) in let E := fresh in assert (E : x = k') by lia; subst x; clear D
  end;
  repeat match goal with H : context [primitive_arity ?k] |- _ =>
    lazymatch k with O => idtac | S _ => idtac end;
    let v := eval vm_compute in (primitive_arity k) in change (primitive_arity k) with v in H
  end;
  repeat match goal with H : context [(Z.of_nat ?v mod 18446744073709551616)%Z] |- _ =>
    lazymatch v with O => idtac | S _ => idtac end;
    let z := eval vm_compute in (Z.of_nat v mod 18446744073709551616)%Z in change (Z.of_nat v mod 18446744073709551616)%Z with z in H
  end.
Ltac closed_contradiction :=
  match goal with
  | X : arithmetic_number _ = _ |- _ => vm_compute in X; discriminate X
  | X : comparison_number _ = _ |- _ => vm_compute in X; discriminate X
  | X : representability_number _ = _ |- _ => vm_compute in X; discriminate X
  | X : (Z.of_nat _ <> _)%Z |- _ => apply X; reflexivity
  | X : (Z.of_nat ?m = _)%Z |- _ => lazymatch m with S _ => idtac | O => idtac end; vm_compute in X; discriminate X
  end.
(* The primitive classes are disjoint. Prune impossible paths before entering
   the argument loop, where every path would check the same operand again. *)
Lemma arithmetic_excludes_predicates : forall o,
  arithmetic_number o = true -> comparison_number o = false /\ representability_number o = false.
Proof.
  intros o A. pose proof (classified_small o (or_introl A)).
  do 16 (destruct o as [|o]; [try discriminate; split; reflexivity |]). lia.
Qed.
Lemma comparison_excludes_tests : forall o,
  comparison_number o = true -> representability_number o = false.
Proof.
  intros o C. pose proof (classified_small o (or_intror (or_introl C))).
  do 16 (destruct o as [|o]; [first [discriminate | reflexivity] |]). lia.
Qed.
Ltac incompatible_class :=
  match goal with
  | A : arithmetic_number ?o = true, C : comparison_number ?o = true |- _ =>
      rewrite (proj1 (arithmetic_excludes_predicates o A)) in C; discriminate
  | A : arithmetic_number ?o = true, R : representability_number ?o = true |- _ =>
      rewrite (proj2 (arithmetic_excludes_predicates o A)) in R; discriminate
  | C : comparison_number ?o = true, R : representability_number ?o = true |- _ =>
      rewrite (comparison_excludes_tests o C) in R; discriminate
  end.
(* The integer operator table has three classes tested as groups by
   context.cpp. The remaining operations are tested individually. *)
Definition classified (o : nat) : bool :=
  arithmetic_number o || comparison_number o || representability_number o.

Ltac other_group :=
  match goal with
  | H : classified ?o = true, A : arithmetic_number ?o = false,
    C : comparison_number ?o = false, R : representability_number ?o = false |- _ =>
      unfold classified in H; rewrite A, C, R in H; discriminate
  | H : classified ?o = false, D : ?f ?o = true |- _ =>
      lazymatch f with arithmetic_number => idtac | comparison_number => idtac | representability_number => idtac end;
      unfold classified in H; rewrite D, ?orb_true_r in H; discriminate
  end.
Ltac prun := repeat (cgo; open_results; fix_numbers;
  try (split_if; try (exfalso; congruence); try (exfalso; shape_contradiction); try (exfalso; closed_contradiction); try incompatible_class; try other_group)).

(* An argument of a primitive, read from its vector. *)
Ltac prim_element :=
  lazymatch goal with |- wp (part (member ?q 182%positive) (PIdx (Z.to_nat ?e))) _ _ _ =>
    match goal with F : fetch ?M1 q = Some (VObj 67%positive [_; _; (182%positive, VVec _ (map enc_term ?ts))]) |- _ =>
      let ti := fresh "ti" in let Ei := fresh "Ei" in
      destruct (nth_error ts (Z.to_nat e)) as [ti|] eqn:Ei; [|apply nth_error_None in Ei; rewrite ?length_map in *; lia];
      eapply (wp_part_element M1); [fetch_tac | cbn [memory]; extends_tac | rewrite nth_error_map, Ei; reflexivity |];
      let q1 := fresh "q" in let F1 := fresh "F" in let R1 := fresh "R" in intros q1 F1 R1; cbv beta;
      match goal with H : every fits_term ts |- _ => pose proof (every_nth _ _ _ _ _ H Ei) end
    end
  end.
(* The argument just checked has the type the invariant asks for. *)
Ltac int_facts :=
  decided_facts;
  repeat match goal with
  | E : encode_native_type ?T = RawInt 1 1 |- _ => pose proof (encode_int_eq T 1 1 false E eq_refl); clear E; subst T
  | E : encode_native_type ?T = RawInt _ _, Sg : sign_of _ = Some _ |- _ => apply (fun E => encode_int_eq _ _ _ _ E Sg) in E; subst T
  end.
(* The numbers of a concrete primitive in the goal, computed. *)
Ltac fix_goal_numbers :=
  repeat match goal with |- context [primitive_arity ?k] =>
    lazymatch k with O => idtac | S _ => idtac end;
    let v := eval vm_compute in (primitive_arity k) in change (primitive_arity k) with v end;
  repeat match goal with |- context [(Z.of_nat ?v mod 18446744073709551616)%Z] =>
    lazymatch v with O => idtac | S _ => idtac end;
    let z := eval vm_compute in (Z.of_nat v mod 18446744073709551616)%Z in
    change (Z.of_nat v mod 18446744073709551616)%Z with z end.
Ltac prim_invariant :=
  fix_goal_numbers;
  lazymatch goal with |- exists _, _ /\ exists _ _, _ /\ _ /\ _ /\ _ /\ State ((_, Cell _ (VInt _ ?v)) :: _) ?n2 = _ =>
    let i := lazymatch v with (Z.of_nat ?i + 1)%Z => i | _ => let z := eval vm_compute in (Z.to_nat v - 1) in z end in
    match goal with Hp : forall j t, j < i -> nth_error ?ts j = Some t -> _ |- _ =>
      exists (List.length ts - S i); split; [lia|] end;
    exists (S i), n2; split; [lia|]; split; [lia|]; split; [|split; [lia | repeat f_equal; first [reflexivity | lia]]];
    let j := fresh "j" in let tj := fresh "tj" in let Lj := fresh "Lj" in let Ej := fresh "Ej" in
    intros j tj Lj Ej; destruct (Nat.eq_dec j i) as [->|];
    [ lazymatch type of Ej with nth_error ?l _ = _ =>
        match goal with Ei : nth_error l ?e = Some ?ti |- _ =>
          tryif constr_eq Ei Ej then fail else idtac;
          first [ constr_eq e i | lazymatch e with context [Z.to_nat] => idtac end; replace e with i in Ei by lia ];
          rewrite Ei in Ej; injection Ej as <- end end;
      int_facts; unfold prim_argument;
      repeat match goal with |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y); [subst|] end;
      cbn [andb]; first [eassumption | exfalso; lia]
    | match goal with Hp : forall j t, j < i -> _ |- _ => apply Hp; [lia | exact Ej] end ]
  end.
(* The result of a primitive, after its loop. *)
Ltac prim_result_value :=
  unfold prim_result;
  repeat match goal with H : ?f ?x = ?c |- context [?f ?x] =>
    lazymatch f with comparison_number => idtac | representability_number => idtac end; rewrite H end;
  cbn [comparison_number representability_number between Nat.leb andb orb];
  first [reflexivity | match goal with Ee : enc_type _ = enc_ty _ |- _ => rewrite <- Ee; reflexivity end].
Ltac prim_close :=
  leave; left;
  match goal with |- context [typed _ _ (NPrim ?op ?w ?s _)] => match goal with Sg : sign_of s = Some ?bs |- _ =>
    exists (prim_result op (TInt w bs)) end end;
  split; [prim_result_value|];
  apply prim_typed;
  [ assumption | assumption | unfold fits_width; lia
  | first [lia | apply classified_small; auto]
  | first [ match goal with D : (Z.of_nat (List.length _) = Z.of_nat (primitive_arity ?x) mod _)%Z |- _ =>
              pose proof (primitive_arity_small x); rewrite Z.mod_small in D by lia; lia end
          | match goal with |- List.length _ = primitive_arity ?x =>
              let v := eval vm_compute in (primitive_arity x) in change (primitive_arity x) with v; lia end ]
  | let E7 := fresh in intros E7; first [tauto | lia | int_facts; tauto]
  | let X := fresh in intros X; first [assumption | congruence | vm_compute in X; discriminate X]
  | let j := fresh "j" in let tj := fresh "tj" in let Ej := fresh "Ej" in intros j tj Ej;
    match type of Ej with nth_error ?l _ = _ => assert (j < List.length l) by (apply nth_error_Some; congruence) end;
    match goal with Hp : forall j t, j < ?i -> _ |- _ => apply Hp; [rewrite ?length_map in *; lia | exact Ej] end ].
Ltac convert_close :=
  leave; left;
  match goal with |- context [typed _ _ (NPrim 16 ?w ?s ?ts)] =>
    match goal with Sg : sign_of s = Some ?bs, Ee : enc_type _ = enc_ty _ |- _ =>
      exists (TInt w bs); split; [rewrite <- Ee; reflexivity|];
      match goal with D : (Z.of_nat (List.length ts) = 1)%Z |- _ => idtac end;
      destruct ts as [|? [|? ?]]; cbn [List.length] in *; [lia| |lia] end end;
  match goal with Ei : nth_error [_] _ = Some _ |- _ => cbn in Ei; injection Ei as -> end;
  eapply convert_typed; [eassumption | eassumption | unfold fits_width; lia | eassumption | eassumption].

Ltac prim_loop :=
  lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?x, Cell ?g (VInt (KU 64) _)) :: ?R) ?k) =>
    match goal with
    | Fq : fetch _ _ = Some (VObj 67%positive [(183%positive, VEnum _ (Z.of_nat ?op)); (100%positive, enc_int ?w ?s); (182%positive, VVec _ (map enc_term ?ts))]),
      Sg : sign_of ?s = Some ?bs, Hds : context_fits ?ds, Gb : span_shows _ _ (map enc_ty (rev ?G)) |- _ =>
    eapply (wp_repeat (fun v st => exists i k', v = List.length ts - i /\ i <= List.length ts /\
      (forall j t, j < i -> nth_error ts j = Some t -> typed (signature_of ds) G t (prim_argument op (TInt w bs) j)) /\
      k <= k' /\ st = State ((x, Cell g (VInt (KU 64) (Z.of_nat i))) :: R) k') _ _ _ _ _ (List.length ts));
    [exists 0; eexists; split; [lia|]; split; [lia|]; split; [intros; lia|]; split; [|reflexivity]; lia |
     let v := fresh "v" in let st := fresh "st" in let i := fresh "i" in let k' := fresh "k" in let Hi := fresh "Hi" in
     let Hp := fresh "Hp" in let Hk := fresh "Hk" in intros v st (i & k' & -> & Hi & Hp & Hk & ->)] end
  end.

Ltac run_primitive :=
  prun; try too_deep; try (leave; errors); try (exfalso; rewrite ?length_map in *; lia);
 try (prim_element; prun; try (leave; errors); try (exfalso; rewrite ?length_map in *; lia); convert_close);
  try prim_loop;
  prun; try too_deep; try (leave; errors); try (exfalso; rewrite ?length_map in *; lia);
  try solve [prim_close].
Ltac check_argument :=
  abstract (prim_element; prun; try (leave; errors);
                 try (exfalso; rewrite ?length_map in *; lia); prim_invariant).

Lemma frame_type_of_classified : forall refuse order child jb o w s ts, typing_promise child jb -> native_term_size (NPrim o w s ts) <= jb ->
  classified o = true -> typing_case (typing_frame refuse order child) (NPrim o w s ts).
Proof.
  intros refuse order child jb o w s ts IHt Hsize Group. unfold typing_promise in IHt. start_impl.
  destruct (admit_native_type (RawInt w s)) as [U|] eqn:A; [|crun; try too_deep; leave; errors].
  destruct (admitted_int _ _ _ A) as (bs & Sg & -> & Ok & Ee).
  run_primitive.
  Optimize Proof. Optimize Heap.
  all: check_argument.
Qed.

Lemma type_of_classified : forall refuse jb o w s ts, impl_promise refuse jb -> native_term_size (NPrim o w s ts) <= jb ->
  classified o = true -> impl_case refuse (NPrim o w s ts).
Proof.
  intros refuse jb o w s ts IH Size Group. apply original_typing_case.
  eapply frame_type_of_classified; eauto.
Qed.
