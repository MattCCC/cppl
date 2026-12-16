(* Operational refinement of the recursive lambda in types.cpp. The visit
   counter is shared by every sibling, including refused visits. A valueless
   std::variant is not the same as an invalid enumerator: the final get<ValueType>
   raises bad_variant_access. RawInvalid represents that case here. The physical
   realization of a live variant/vector/string is still a separate boundary. *)
From Stdlib Require Import List String Bool Arith Lia ZArith.
From CppL Require Import Syntax NativeTypeAdmission NativeSourceFragment NativeBoxSource.
Import ListNotations.
Local Open Scope nat_scope.
Module TypeTraversal.

Inductive visit_status := VisitAccepted | VisitMalformed | VisitDepthLimit
  | VisitNodeLimit | VisitBadVariant.
Record visit_result := VisitResult {
  visit_code : visit_status;
  visit_remaining : nat
}.
Definition accept n := VisitResult VisitAccepted n.
Definition refuse c n := VisitResult c n.
Definition accepted_remaining r :=
  match visit_code r with VisitAccepted => Some (visit_remaining r) | _ => None end.

(* The left-to-right for-loop stops at the first refusal or exception. It
   does not give the next projection an independent copy of the budget. *)
Fixpoint visit_vector (visit : nat -> raw_type -> visit_result)
    (remaining : nat) (xs : list raw_type) : visit_result :=
  match xs with
  | [] => accept remaining
  | x :: tail =>
      let r := visit remaining x in
      match visit_code r with
      | VisitAccepted => visit_vector visit (visit_remaining r) tail
      | _ => r
      end
  end.
Definition int_test w s := native_supported w s.
Definition float_test f := (f =? 0) || (f =? 1).
Definition value_test name (xs : list raw_type) :=
  (0 <? String.length name) && (String.length name <=? 4096) && (List.length xs <=? 256).

(* At depth 64 the last allowed invocation still consumes a node. A call at
   depth 65 consumes another node BEFORE the depth test, exactly as ++nodes
   in the source. When there are no remaining nodes the first excess visit
   reports VisitNodeLimit. That extra increment is accounted for below. *)
Fixpoint visit_type (depth_fuel remaining : nat) (x : raw_type)
    {struct depth_fuel} : visit_result :=
  match remaining with
  | O => refuse VisitNodeLimit 0
  | S rem => match depth_fuel with
    | O => refuse VisitDepthLimit rem
    | S depth => match x with
      | RawInt w s => if int_test w s then accept rem else refuse VisitMalformed rem
      | RawFloat f => if float_test f then accept rem else refuse VisitMalformed rem
      | RawIndexed extent [elem] =>
          if (0 <? extent)%Z then visit_type depth rem elem else refuse VisitMalformed rem
      | RawIndexed _ _ => refuse VisitMalformed rem
      | RawValue name xs => if value_test name xs then visit_vector (visit_type depth) rem xs
                            else refuse VisitMalformed rem
      | RawInvalid => refuse VisitBadVariant rem
      end
    end
  end.

Definition visits budget r := budget - visit_remaining r +
  match visit_code r with VisitNodeLimit => 1 | _ => 0 end.
Definition projected (d : option (ty * nat)) := option_map snd d.

Lemma int_test_exact : forall w s,
  int_test w s = match decode_int_type w s with Some _ => true | None => false end.
Proof.
  intros w s. unfold int_test. rewrite native_supported_contract.
  destruct s as [|[|s]].
  - rewrite NativeIntegerRefinement.supported_exact_valid_sign by reflexivity.
    change (int_ty_ok w true = match (if int_ty_ok w true then Some (TInt w true) else None) with
      Some _ => true | None => false end).
    destruct (int_ty_ok w true); reflexivity.
  - rewrite NativeIntegerRefinement.supported_exact_valid_sign by reflexivity.
    change (int_ty_ok w false = match (if int_ty_ok w false then Some (TInt w false) else None) with
      Some _ => true | None => false end).
    destruct (int_ty_ok w false); reflexivity.
  - unfold NativeIntegerRefinement.supported, NativeIntegerRefinement.machine,
      NativeIntegerRefinement.sign_valid, NativeIntegerRefinement.unbounded,
      NativeIntegerRefinement.signed, decode_int_type.
    change ((int_ok w && false) || (Nat.eqb w 0 && false) = false).
    now rewrite !andb_false_r.
Qed.
Lemma float_test_exact : forall f,
  float_test f = match decode_float_type f with Some _ => true | None => false end.
Proof. intros [|[|f]]; reflexivity. Qed.

Lemma vector_projection : forall visit decode,
  (forall n x, accepted_remaining (visit n x) = projected (decode n x)) ->
  forall xs n, accepted_remaining (visit_vector visit n xs) =
    option_map snd (decode_type_vector decode n xs).
Proof.
  intros visit decode Eq xs. induction xs as [|x xs IH]; intros n; [reflexivity|].
  cbn [visit_vector decode_type_vector]. specialize (Eq n x).
  destruct (visit n x) as [code rem] eqn:V.
  destruct code; cbn [accepted_remaining visit_code visit_remaining] in Eq |- *;
    destruct (decode n x) as [[t k]|] eqn:D; cbn [projected option_map] in Eq;
    try discriminate; try reflexivity.
  inversion Eq; subst k. rewrite IH.
  destruct (decode_type_vector decode rem xs) as [[ts endrem]|]; reflexivity.
Qed.

Theorem visit_decode_exact : forall depth remaining x,
  accepted_remaining (visit_type depth remaining x) =
  projected (decode_native_type depth remaining x).
Proof.
  induction depth as [|depth IH]; intros [|n] x; try reflexivity.
  destruct x as [w s|name ts|extent es|f|]; cbn [visit_type decode_native_type].
  - rewrite int_test_exact. unfold pack_type. destruct (decode_int_type w s); reflexivity.
  - unfold value_test. destruct ((0 <? String.length name) && (String.length name <=? 4096) &&
      (List.length ts <=? 256)); [|reflexivity].
    rewrite (vector_projection (visit_type depth) (decode_native_type depth) IH ts n).
    destruct (decode_type_vector (decode_native_type depth) n ts) as [[Ts k]|]; reflexivity.
  - destruct es as [|elem [|extra rest]]; try reflexivity.
    destruct (0 <? extent)%Z; [|reflexivity]. rewrite IH.
    destruct (decode_native_type depth n elem) as [[T k]|]; reflexivity.
  - rewrite float_test_exact. unfold pack_type. destruct (decode_float_type f); reflexivity.
  - reflexivity.
Qed.

Definition result_bounded n r := visit_remaining r <= n /\
  (visit_code r = VisitNodeLimit -> visit_remaining r = 0).
Lemma vector_bounded : forall visit,
  (forall n x, result_bounded n (visit n x)) ->
  forall xs n, result_bounded n (visit_vector visit n xs).
Proof.
  intros visit B xs. induction xs as [|x xs IH]; intros n.
  - split; [apply Nat.le_refl|discriminate].
  - cbn [visit_vector]. specialize (B n x).
    destruct (visit n x) as [code rem]. destruct B as [L Z].
    destruct code; cbn [visit_code visit_remaining] in *;
      try (split; assumption).
    destruct (IH rem) as [L' Z']. split; [lia|exact Z'].
Qed.
Theorem visit_bounded : forall depth n x, result_bounded n (visit_type depth n x).
Proof.
  induction depth as [|depth IH]; intros [|n] x.
  - split; [apply Nat.le_refl|intros; reflexivity].
  - split; [cbn [visit_type refuse visit_remaining]; lia|discriminate].
  - split; [apply Nat.le_refl|intros; reflexivity].
  - destruct x as [w s|name ts|extent es|f|]; cbn [visit_type].
    + destruct (int_test w s); split; simpl; try lia; discriminate.
    + destruct (value_test name ts).
      * destruct (vector_bounded (visit_type depth) IH ts n) as [L Z]. split; [lia|exact Z].
      * split; simpl; [lia|discriminate].
    + destruct es as [|elem [|extra rest]]; try (split; simpl; [lia|discriminate]).
      destruct (0 <? extent)%Z.
      * destruct (IH n elem) as [L Z]. split; [lia|exact Z].
      * split; simpl; [lia|discriminate].
    + destruct (float_test f); split; simpl; try lia; discriminate.
    + split; simpl; [lia|discriminate].
Qed.
Theorem visit_counter_bound : forall depth n x,
  visits n (visit_type depth n x) <= S n.
Proof. intros. unfold visits. destruct (visit_code (visit_type depth n x)); lia. Qed.
Theorem visit_excess_exact : forall depth n x,
  visit_code (visit_type depth n x) = VisitNodeLimit -> visits n (visit_type depth n x) = S n.
Proof.
  intros depth n x E. destruct (visit_bounded depth n x) as [_ B].
  unfold visits. rewrite (B E), E. lia.
Qed.
Theorem visit_success_exact : forall depth n x k,
  accepted_remaining (visit_type depth n x) = Some k ->
  exists T, decode_native_type depth n x = Some (T,k) /\
    encode_native_type T = x /\ ty_ok T = true /\ k + raw_type_nodes x = n.
Proof.
  intros depth n x k E. rewrite visit_decode_exact in E.
  unfold projected in E. destruct (decode_native_type depth n x) as [[T r]|] eqn:D; [|discriminate].
  inversion E; subst r. exists T. split; [reflexivity|].
  split; [eapply native_type_decode_inverse; exact D|].
  split; [exact (proj1 (native_type_admission_refines depth n x T k D))|eapply native_type_exact_nodes; exact D].
Qed.
Theorem visit_refusal_not_admitted : forall depth n x,
  visit_code (visit_type depth n x) <> VisitAccepted -> decode_native_type depth n x = None.
Proof.
  intros depth n x N. pose proof (visit_decode_exact depth n x) as E.
  unfold accepted_remaining in E. destruct (visit_code (visit_type depth n x)); try contradiction;
    destruct (decode_native_type depth n x) as [[T k]|]; try discriminate; reflexivity.
Qed.
Lemma visit_accepts_exact : forall depth n x,
  visit_code (visit_type depth n x) = VisitAccepted <->
  exists T, option_map fst (decode_native_type depth n x) = Some T.
Proof.
  intros depth n x. pose proof (visit_decode_exact depth n x) as E.
  unfold accepted_remaining, projected in E.
  destruct (visit_code (visit_type depth n x));
    destruct (decode_native_type depth n x) as [[T k]|]; cbn [option_map fst snd] in *;
    try discriminate E; split; intros H; try discriminate H;
    try (destruct H; discriminate); eauto.
Qed.
Definition public_visit x := visit_type 65 4096 x.
Theorem public_visit_accepts_exact : forall x,
  visit_code (public_visit x) = VisitAccepted <-> exists T, admit_native_type x = Some T.
Proof.
  intro x. exact (visit_accepts_exact 65 4096 x).
Qed.
Theorem public_counter_word_safe : forall x,
  (Z.of_nat (visits 4096 (public_visit x)) < 2 ^ 32)%Z.
Proof.
  intro x. unfold public_visit. pose proof (visit_counter_bound 65 4096 x) as B.
  set (seen := visits 4096 (visit_type 65 4096 x)) in *. clearbody seen.
  apply Nat2Z.inj_le in B. apply (Z.le_lt_trans _ _ _ B). vm_compute. reflexivity.
Qed.

(* Exact source recognition, shared with the existing source-fragment gate.
   No new digest or trusted claim is used to establish source identity. *)
Local Open Scope string_scope.
Definition walk_source : list string := [
  "bool is_supported(const Type& type) {";
  "    std::size_t nodes = 0;";
  "    const auto valid = [&](auto&& self, const Type& current, unsigned depth) -> bool {";
  "        if (++nodes > 4096 || depth > 64)";
  "            return false;";
  "        if (current.is_integer())";
  "            return is_supported(current.integer_type());";
  "        if (current.is_float()) {";
  "            const FloatFormat format = std::get<FloatType>(current.node).format;";
  "            return format == FloatFormat::Binary32 || format == FloatFormat::Binary64;";
  "        }";
  "        if (current.is_indexed()) {";
  "            const auto& indexed = std::get<IndexedType>(current.node);";
  "            // A domain of no components admits no observation, and a malformed";
  "            // one carrying other than a single element type is not a type.";
  "            if (indexed.element.size() != 1 || indexed.extent <= 0)";
  "                return false;";
  "            return self(self, indexed.element[0], depth + 1);";
  "        }";
  "        const auto& value = std::get<ValueType>(current.node);";
  "        if (value.identity.empty() || value.identity.size() > 4096 || value.projections.size() > 256)";
  "            return false;";
  "        for (const auto& projection : value.projections)";
  "            if (!self(self, projection, depth + 1))";
  "                return false;";
  "        return true;";
  "    };";
  "    return valid(valid, type, 0);";
  "}"] .
Definition compile_walk src := lines_eqb src walk_source.
Definition execute_walk src x := if compile_walk src then Some (public_visit x) else None.
Theorem source_walk_exact : forall src x r,
  execute_walk src x = Some r -> src = walk_source /\ r = public_visit x.
Proof.
  intros src x r E. unfold execute_walk in E. destruct (compile_walk src) eqn:S; [|discriminate].
  inversion E; subst r. split; [apply lines_eqb_exact; exact S|reflexivity].
Qed.
Theorem source_walk_accepts : forall src x r,
  execute_walk src x = Some r -> visit_code r = VisitAccepted ->
  exists T, admit_native_type x = Some T /\ ty_ok T = true /\ encode_native_type T = x.
Proof.
  intros src x r E A. apply source_walk_exact in E as [_ ->].
  apply public_visit_accepts_exact in A as [T D]. exists T. split; [exact D|].
  split; [eapply admitted_native_type_valid; exact D|eapply admitted_native_type_inverse; exact D].
Qed.
Example variant_exception : public_visit RawInvalid = VisitResult VisitBadVariant 4095.
Proof. reflexivity. Qed.
Example invalid_enum_refused : public_visit (RawFloat 2) = VisitResult VisitMalformed 4095.
Proof. reflexivity. Qed.
Example depth_before_children : visit_type 0 3 (RawIndexed 1 [RawInvalid]) = VisitResult VisitDepthLimit 2.
Proof. reflexivity. Qed.
Example count_before_depth : visit_type 0 0 RawInvalid = VisitResult VisitNodeLimit 0.
Proof. reflexivity. Qed.
Example siblings_share_counter : visit_type 3 2 (RawValue "x" [RawFloat 0;RawFloat 1]) =
  VisitResult VisitNodeLimit 0.
Proof. reflexivity. Qed.
Example early_failure_stops : visit_type 3 4 (RawValue "x" [RawFloat 2;RawInvalid]) =
  VisitResult VisitMalformed 2.
Proof. reflexivity. Qed.
End TypeTraversal.
