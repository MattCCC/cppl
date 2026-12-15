(* Successful-return model of context.cpp::type_of_impl. Native locals are
   outermost first; every child starts one level below its parent. The
   argument vector is traversed left to right, not independently normalized.
   This is a represented-value execution; it does not prove that the C++
   frontend, std::variant, std::vector, or allocator realizes this model. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeBudget
  NativeRawSubstitution.
From CppL Require FloatEncode.
From Stdlib Require String.
Import ListNotations.
Local Open Scope nat_scope.

Definition native_type_supported (T : ty) : bool :=
  match admit_native_type (encode_native_type T) with
  | Some U => ty_eqb U T
  | None => false
  end.
Lemma native_type_supported_sound : forall T,
  native_type_supported T = true -> ty_ok T = true.
Proof.
  intro T. unfold native_type_supported.
  pose proof (admitted_native_type_valid (encode_native_type T)) as Valid.
  revert Valid. generalize (admit_native_type (encode_native_type T)).
  intros [U|] Valid E; [|discriminate].
  apply ty_eqb_eq in E. subst U. now apply Valid.
Qed.

Fixpoint infer_children (infer : term -> option ty) (ts : list term) : option (list ty) :=
  match ts with
  | [] => Some []
  | a::rest => match infer a with
    | Some A => match infer_children infer rest with
      | Some As => Some (A::As) | None => None end
    | None => None end
  end.
Lemma infer_children_sound : forall infer spec,
  (forall t T, infer t = Some T -> spec t = Some T) ->
  forall ts As, infer_children infer ts = Some As ->
  Forall2 (fun t T => spec t = Some T) ts As.
Proof.
  intros infer spec H ts. induction ts as [|a ts IH]; intros As E; cbn [infer_children] in E.
  - inversion E; constructor.
  - destruct (infer a) as [A|] eqn:A0; [|discriminate].
    destruct (infer_children infer ts) as [Bs|] eqn:B; [|discriminate].
    inversion E; subst. constructor; [now apply H|now apply IH].
Qed.
Fixpoint match_types (actual expected : list ty) : bool :=
  match actual, expected with
  | [], [] => true
  | a::as', e::es => ty_eqb a e && match_types as' es
  | _, _ => false end.
Lemma match_types_eq : forall actual expected,
  match_types actual expected = true -> actual = expected.
Proof.
  intros actual. induction actual as [|a rest IH]; intros [|e es] H; cbn [match_types] in H; try discriminate; try reflexivity.
  apply andb_true_iff in H as [A B]. apply ty_eqb_eq in A. apply IH in B. congruence.
Qed.

Definition when_type (b : bool) (T : ty) : option ty := if b then Some T else None.
Definition native_integer_result (o : op) (w : nat) (s : bool) (args : list ty) : option ty :=
  let T := TInt w s in
  match o,args with
  | OConvert, [TInt _ _] => Some T
  | OSelect, [c;x;y] => when_type (ty_eqb c u1 && ty_eqb x T && ty_eqb y T) T
  | ONot, [a] => when_type (ty_eqb T u1 && ty_eqb a T) T
  | (AddWrap | SubWrap | MulWrap | OQuot | ORem), [a;b] => when_type (ty_eqb a T && ty_eqb b T) T
  | (OEq | ONe | OLt | OLe | OGt | OGe), [a;b] => when_type (ty_eqb a T && ty_eqb b T) u1
  | (AddFits | SubFits | MulFits), [a;b] => when_type (int_ok w && ty_eqb a T && ty_eqb b T) u1
  | _,_ => None end.
Definition native_float_result (o : fop) (T : ty) (args : list ty) : option ty :=
  match o,T,args with
  | (FAdd | FSub | FMul | FDiv), TFloat _, [a;b] => when_type (ty_eqb a T && ty_eqb b T) T
  | FNeg, TFloat _, [a] => when_type (ty_eqb a T) T
  | (FEq | FLt | FLe | FUnord), TFloat _, [a;b] => when_type (ty_eqb a T && ty_eqb b T) u1
  | (IsNan | IsInf | IsFinite | Signbit), TFloat _, [a] => when_type (ty_eqb a T) u1
  | FOfInt, TFloat _, [TInt _ _] => Some T
  | FConvert, TFloat _, [TFloat _] => Some T
  | FTrunc, TInt w _, [TFloat _] => when_type (int_ok w) T
  | _,_,_ => None end.

(* The native call compares arguments at their declared parameter positions. *)
Lemma call_children_sound : forall sig G ts As d ps R,
  sig d = Some (ps,R) ->
  Forall2 (fun t T => type_of sig G t = Some T) ts As ->
  match_types As ps = true -> type_of sig G (Call d ts) = Some R.
Proof.
  intros sig G ts As d ps R D H M. apply match_types_eq in M. subst ps.
  cbn [type_of]. rewrite D. clear D.
  induction H as [|t T ts As E H IH]; cbn beta iota zeta in *.
  - reflexivity.
  - rewrite E. cbn [teq]. rewrite ty_eqb_refl. exact IH.
Qed.

(* Decompose only the actual Forall2 child relation; a successful result
   fixes arity before these inversions. Each child has its own typing fact. *)
Ltac decompose_inferred := repeat match goal with
  | H : Forall2 _ _ (_ :: _) |- _ => inversion H; subst; clear H
  | H : Forall2 _ _ [] |- _ => inversion H; subst; clear H
  end.
Ltac use_inferred := repeat match goal with
  | H : type_of ?sig ?G ?t = Some ?T |- context [type_of ?sig ?G ?t] => rewrite H
  end.
Lemma native_integer_result_sound : forall sig G o w s ts As T,
  ty_ok (TInt w s) = true ->
  Forall2 (fun t U => type_of sig G t = Some U) ts As ->
  native_integer_result o w s As = Some T ->
  type_of sig G (Prim o w s ts) = Some T.
Proof.
  intros sig G o w s ts As T OK H R.
  destruct o; destruct As as [|a [|b [|c [|d rest]]]];
    cbn [native_integer_result] in R; try discriminate;
    decompose_inferred; cbn [type_of]; rewrite OK; cbn [negb]; use_inferred;
    cbn [teq]; try exact R; destruct a; try discriminate; exact R.
Qed.
Lemma native_float_result_sound : forall sig G o U ts As T,
  Forall2 (fun t A => type_of sig G t = Some A) ts As ->
  native_float_result o U As = Some T ->
  type_of sig G (FPrim o U ts) = Some T.
Proof.
  intros sig G o U ts As T H R.
  destruct o, U; destruct As as [|a [|arg2 [|arg3 rest]]];
    cbn [native_float_result] in R; try discriminate;
    decompose_inferred; cbn [type_of]; use_inferred;
    cbn [teq]; try exact R;
    destruct a; try discriminate; cbn [native_float_result when_type] in R; exact R.
Qed.

Definition native_integer_guard o w s n :=
  native_type_supported (TInt w s) && (n =? arity o) &&
  (match o with ONot => ty_eqb (TInt w s) u1
   | AddFits | SubFits | MulFits => int_ok w | _ => true end).
Lemma native_integer_guard_supported : forall o w s n,
  native_integer_guard o w s n = true -> ty_ok (TInt w s) = true.
Proof.
  intros o w s n E. unfold native_integer_guard in E.
  repeat rewrite andb_true_iff in E. destruct E as [[B _] _].
  now apply native_type_supported_sound.
Qed.

(* Only indexed domains and nominal lookup signatures have elements.
   Inspect the outer constructor before running the bounded type decoder. *)
Definition native_element_domain (D : ty) :=
  match D with
  | TIndexed _ _ | TValue _ _ => native_type_supported D
  | _ => false
  end.

Lemma native_element_domain_sound : forall D, native_element_domain D = true -> ty_ok D = true.
Proof.
  destruct D; cbn [native_element_domain]; try discriminate; apply native_type_supported_sound.
Qed.

(* Each recursive call uses the same locals and one less depth allowance.
   Native type validation checks nominal identifiers and aggregate type
   bounds as well as the logical type rules. Wide values outside the native
   representable interval cannot enter successful literal typing. *)
Fixpoint infer_native_type (sig : nat -> option (list ty * ty))
  (locals : list ty) (fuel : nat) (t : term) {struct fuel} : option ty :=
  match fuel with
  | O => None
  | S k =>
    let infer := infer_native_type sig locals k in
    match t with
    | Var i => match nth_error (rev locals) i with
      | Some T => when_type (native_type_supported T) T | None => None end
    | Lit w s v => let T := TInt w s in
      when_type (native_type_supported T && tin_rangeb w s v &&
        (Z.abs v <=? 2^127-1)%Z) T
    | Call d ts => match sig d with
      | Some (ps,R) => if length ps =? length ts then
          match infer_children infer ts with
          | Some As => when_type (match_types As ps) R | None => None end
        else None
      | None => None end
    | Prim o w s ts => if native_integer_guard o w s (length ts) then
        match infer_children infer ts with
        | Some As => native_integer_result o w s As | None => None end
      else None
    | Proj D i u => match D with
      | TValue _ obs => if native_type_supported D then
          match nth_error obs i with
          | Some U => if teq (infer u) D then Some U else None
          | None => None end
        else None
      | _ => None end
    | Elem D u x => if native_element_domain D && teq (infer u) D then
        match infer x with Some X => element_result D X | None => None end
      else None
    | FLit F b => when_type (FloatEncode.canonicalb (fformat F) b) (TFloat F)
    | FPrim o T ts => match infer_children infer ts with
      | Some As => if native_type_supported T then native_float_result o T As else None
      | None => None end
    end
  end.
Lemma when_type_sound : forall b T U, when_type b T = Some U -> b = true /\ T = U.
Proof. intros [] T U E; cbn [when_type] in E; [inversion E; auto|discriminate]. Qed.
Lemma inferred_teq : forall (infer spec : term -> option ty),
  (forall t T, infer t = Some T -> spec t = Some T) ->
  forall t T, teq (infer t) T = true -> teq (spec t) T = true.
Proof.
  intros infer spec H t T E. apply teq_true in E. rewrite (H _ _ E). apply teq_some.
Qed.
Theorem infer_native_type_refines : forall fuel sig locals t T,
  infer_native_type sig locals fuel t = Some T -> type_of sig (rev locals) t = Some T.
Proof.
  induction fuel as [|k IH]; intros sig locals t T E; [discriminate|].
  destruct t as [i|w s v|d ts|o w s ts|D i u|D u x|F b|o U ts];
    cbn [infer_native_type] in E.
  - destruct (nth_error (rev locals) i) as [A|] eqn:N; [|discriminate].
    apply when_type_sound in E as [B <-]. cbn [type_of]. now rewrite N, (native_type_supported_sound _ B).
  - apply when_type_sound in E as [B <-]. repeat rewrite andb_true_iff in B.
    destruct B as [[OK Range] Wide]. cbn [type_of]. now rewrite (native_type_supported_sound _ OK), Range.
  - destruct (sig d) as [[ps R]|] eqn:D; [|discriminate].
    destruct (length ps =? length ts); [|discriminate].
    destruct (infer_children (infer_native_type sig locals k) ts) as [As|] eqn:A; [|discriminate].
    apply when_type_sound in E as [M <-].
    change (type_of sig (rev locals) (Call d ts) = Some R).
    eapply call_children_sound; [exact D| |exact M].
    eapply infer_children_sound; [intros; eapply IH; eauto|exact A].
  - destruct (native_integer_guard o w s (length ts)) eqn:B; [|discriminate].
    destruct (infer_children (infer_native_type sig locals k) ts) as [As|] eqn:A; [|discriminate].
    change (type_of sig (rev locals) (Prim o w s ts) = Some T).
    eapply native_integer_result_sound; [eapply native_integer_guard_supported; exact B| |exact E].
    eapply infer_children_sound; [intros; eapply IH; eauto|exact A].
  - destruct D as [w s|id obs|U n|F]; try discriminate.
    destruct (native_type_supported (TValue id obs)) eqn:B; [|discriminate].
    destruct (nth_error obs i) as [A|] eqn:N; [|discriminate].
    destruct (teq (infer_native_type sig locals k u) (TValue id obs)) eqn:Q; [|discriminate].
    inversion E; subst. cbn [type_of]. rewrite (native_type_supported_sound _ B).
    rewrite (inferred_teq _ (type_of sig (rev locals)) ltac:(intros; eapply IH; eauto) _ _ Q).
    exact N.
  - destruct (native_element_domain D && teq (infer_native_type sig locals k u) D) eqn:B; [|discriminate].
    apply andb_true_iff in B as [OK Q].
    destruct (infer_native_type sig locals k x) as [A|] eqn:X; [|discriminate].
    cbn [type_of]. rewrite (native_element_domain_sound _ OK).
    rewrite (inferred_teq _ (type_of sig (rev locals)) ltac:(intros; eapply IH; eauto) _ _ Q).
    rewrite (IH _ _ _ _ X). exact E.
  - cbn [when_type] in E. exact E.
  - destruct (infer_children (infer_native_type sig locals k) ts) as [As|] eqn:A; [|discriminate].
    destruct (native_type_supported U); [|discriminate].
    change (type_of sig (rev locals) (FPrim o U ts) = Some T).
    eapply native_float_result_sound; [|exact E].
    eapply infer_children_sound; [intros; eapply IH; eauto|exact A].
Qed.

Definition infer_native_public sig locals depth t :=
  if (Z.of_nat depth <? uint32_max)%Z then infer_native_type sig locals (S depth) t else None.
Theorem infer_native_public_refines : forall sig locals depth t T,
  infer_native_public sig locals depth t = Some T ->
  (Z.of_nat depth < uint32_max)%Z /\ type_of sig (rev locals) t = Some T.
Proof.
  intros sig locals depth t T E. unfold infer_native_public in E.
  destruct (Z.of_nat depth <? uint32_max)%Z eqn:B; [|discriminate].
  split; [now apply Z.ltb_lt in B|eapply infer_native_type_refines; eauto].
Qed.
(* Malformed vector arities are refused at the representation boundary.
   This wrapper does not model error priority on malformed inputs. *)
Definition infer_native_raw sig locals depth t :=
  match decode_term t with Some u => infer_native_public sig locals depth u | None => None end.
Theorem infer_native_raw_refines : forall sig locals depth t T,
  infer_native_raw sig locals depth t = Some T ->
  exists u, decode_term t = Some u /\ type_of sig (rev locals) u = Some T.
Proof.
  intros sig locals depth t T E. unfold infer_native_raw in E.
  destruct (decode_term t) as [u|] eqn:D; [|discriminate].
  exists u. split; [reflexivity|]. exact (proj2 (infer_native_public_refines _ _ _ _ _ E)).
Qed.

Definition typing_i8 := TInt 8 true.
Definition typing_u16 := TInt 16 false.
Definition typing_empty_sig : nat -> option (list ty * ty) := fun _ => None.
Example native_typing_reverse_binder : infer_native_public typing_empty_sig [typing_i8;typing_u16] 0 (Var 1) = Some typing_i8.
Proof. vm_compute. reflexivity. Qed.
Example native_typing_refuses_child_depth : infer_native_public typing_empty_sig [] 0
  (Prim AddWrap 8 true [Lit 8 true 1%Z;Lit 8 true 2%Z]) = None.
Proof. vm_compute. reflexivity. Qed.
Example native_typing_exact_child_depth : infer_native_public typing_empty_sig [] 1
  (Prim AddWrap 8 true [Lit 8 true 1%Z;Lit 8 true 2%Z]) = Some typing_i8.
Proof. vm_compute. reflexivity. Qed.
Example native_typing_rejects_mixed_operands : infer_native_public typing_empty_sig [] 1
  (Prim AddWrap 8 true [Lit 8 true 1%Z;Lit 16 false 2%Z]) = None.
Proof. vm_compute. reflexivity. Qed.
Example native_typing_float_conversion : infer_native_public typing_empty_sig [] 1
  (FPrim FOfInt (TFloat Binary32) [Lit 8 true 1%Z]) = Some (TFloat Binary32).
Proof. vm_compute. reflexivity. Qed.
Example native_typing_rejects_bad_projection_vector : infer_native_raw typing_empty_sig [] 1
  (RawProj (TValue String.EmptyString [typing_i8]) 0 []) = None.
Proof. reflexivity. Qed.

(* The C++ enum has an 8-bit underlying type: only the following sixteen
   numeric tags denote FloatOps. The native entry points now reject the zero
   arity sentinel returned for every other enum value. *)
Definition native_float_ops := [FAdd;FSub;FMul;FDiv;FNeg;FEq;FLt;FLe;FUnord;
  IsNan;IsInf;IsFinite;Signbit;FOfInt;FTrunc;FConvert].
Definition decode_float_op (tag : nat) := nth_error native_float_ops tag.
Definition native_float_arity_tag tag := match decode_float_op tag with
  | Some (FAdd | FSub | FMul | FDiv | FEq | FLt | FLe | FUnord) => 2
  | Some _ => 1 | None => 0 end.
Definition float_result_tag tag T As :=
  if native_float_arity_tag tag =? 0 then None else
  match decode_float_op tag with Some o => native_float_result o T As | None => None end.
Theorem decode_float_op_roundtrip : forall o, decode_float_op (fop_rank o) = Some o.
Proof. destruct o; reflexivity. Qed.
Theorem unknown_float_op_refused : forall tag, 16 <= tag -> decode_float_op tag = None.
Proof. intros tag H. unfold decode_float_op. apply nth_error_None. cbn. exact H. Qed.
Theorem unknown_float_arity_zero : forall tag, 16 <= tag -> native_float_arity_tag tag = 0.
Proof. intros tag H. unfold native_float_arity_tag. now rewrite unknown_float_op_refused by exact H. Qed.
Theorem unknown_float_result_refused : forall tag T As, 16 <= tag -> float_result_tag tag T As = None.
Proof. intros tag T As H. unfold float_result_tag. now rewrite unknown_float_arity_zero by exact H. Qed.
Theorem float_result_tag_refines : forall tag T As U,
  float_result_tag tag T As = Some U ->
  exists o, decode_float_op tag = Some o /\ native_float_result o T As = Some U.
Proof.
  intros tag T As U E. unfold float_result_tag in E.
  destruct (native_float_arity_tag tag =? 0); [discriminate|].
  destruct (decode_float_op tag) as [o|] eqn:D; [|discriminate]. exists o. auto.
Qed.
Example native_typing_rejects_all_unknown_byte_tags :
  forallb (fun tag => match float_result_tag tag (TFloat Binary32) [] with
    | None => true | Some _ => false end) (seq 16 240) = true.
Proof. vm_compute. reflexivity. Qed.

(* Increasing the depth allowance cannot change a successful typing result.
   This is a property of the executable bounded inference, not just of the
   unbounded logical typing relation. *)
Lemma infer_children_preserves_success : forall (f g : term -> option ty),
  (forall t T, f t = Some T -> g t = Some T) ->
  forall ts As, infer_children f ts = Some As -> infer_children g ts = Some As.
Proof.
  intros f g H ts. induction ts as [|t ts IH]; intros As E.
  - exact E.
  - cbn [infer_children] in E |- *.
    destruct (f t) as [T|] eqn:F; [|discriminate].
    destruct (infer_children f ts) as [Bs|] eqn:B; [|discriminate].
    rewrite (H _ _ F), (IH _ eq_refl). exact E.
Qed.

Theorem infer_native_type_more_fuel : forall fuel sig locals t T,
  infer_native_type sig locals fuel t = Some T ->
  infer_native_type sig locals (S fuel) t = Some T.
Proof.
  induction fuel as [|k IH]; intros sig locals t T E; [discriminate|].
  assert (Child : forall u U, infer_native_type sig locals k u = Some U ->
      infer_native_type sig locals (S k) u = Some U) by (intros; eapply IH; eauto).
  assert (Children : forall ts As,
      infer_children (infer_native_type sig locals k) ts = Some As ->
      infer_children (infer_native_type sig locals (S k)) ts = Some As).
  { eapply infer_children_preserves_success. exact Child. }
  assert (Eq : forall u U, teq (infer_native_type sig locals k u) U = true ->
      teq (infer_native_type sig locals (S k) u) U = true).
  { intros u U H. apply teq_true in H. rewrite (Child _ _ H). apply teq_some. }
  remember (S k) as more in Child, Children, Eq |- *.
  destruct t as [i|w s v|d ts|o w s ts|D i u|D u x|F b|o U ts];
    cbn [infer_native_type] in E |- *.
  - exact E.
  - exact E.
  - destruct (sig d) as [[ps R]|]; [|discriminate].
    destruct (length ps =? length ts); [|discriminate].
    destruct (infer_children (infer_native_type sig locals k) ts) as [As|] eqn:A;
      [|discriminate].
    rewrite (Children _ _ A). exact E.
  - destruct (native_integer_guard o w s (length ts)); [|discriminate].
    destruct (infer_children (infer_native_type sig locals k) ts) as [As|] eqn:A;
      [|discriminate].
    rewrite (Children _ _ A). exact E.
  - destruct D as [w s|id obs|U n|F]; try discriminate.
    destruct (native_type_supported (TValue id obs)); [|discriminate].
    destruct (nth_error obs i); [|discriminate].
    destruct (teq (infer_native_type sig locals k u) (TValue id obs)) eqn:Q;
      [|discriminate].
    rewrite (Eq _ _ Q). exact E.
  - destruct (native_element_domain D) eqn:B; cbn [andb] in E |- *;
      [|discriminate].
    destruct (teq (infer_native_type sig locals k u) D) eqn:Q;
      [|discriminate].
    rewrite (Eq _ _ Q). cbn [andb].
    destruct (infer_native_type sig locals k x) as [A|] eqn:X; [|discriminate].
    rewrite (Child _ _ X). exact E.
  - exact E.
  - destruct (infer_children (infer_native_type sig locals k) ts) as [As|] eqn:A;
      [|discriminate].
    rewrite (Children _ _ A). exact E.
Qed.

Theorem infer_native_type_fuel_monotone : forall low high sig locals t T,
  low <= high -> infer_native_type sig locals low t = Some T ->
  infer_native_type sig locals high t = Some T.
Proof.
  intros low high sig locals t T L E. induction L.
  - exact E.
  - now apply infer_native_type_more_fuel.
Qed.

Theorem infer_native_public_depth_monotone : forall low high sig locals t T,
  low <= high -> (Z.of_nat high < uint32_max)%Z ->
  infer_native_public sig locals low t = Some T ->
  infer_native_public sig locals high t = Some T.
Proof.
  intros low high sig locals t T L B E. unfold infer_native_public in *.
  destruct (Z.of_nat low <? uint32_max)%Z; [|discriminate].
  apply Z.ltb_lt in B. rewrite B.
  eapply infer_native_type_fuel_monotone; [|exact E]. lia.
Qed.

Theorem infer_native_public_depth_failure : forall low high sig locals t,
  low <= high -> (Z.of_nat high < uint32_max)%Z ->
  infer_native_public sig locals high t = None ->
  infer_native_public sig locals low t = None.
Proof.
  intros low high sig locals t L B E.
  destruct (infer_native_public sig locals low t) as [T|] eqn:A; [|reflexivity].
  pose proof (infer_native_public_depth_monotone low high sig locals t T L B A) as H.
  congruence.
Qed.
