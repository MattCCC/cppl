(* Operational refinement of types.cpp::describe(Wide).  The decimal loop
   is not specified by a call to a decimal formatting oracle: the quotient,
   remainder and append execute in source order. The string operations reuse
   NativeLibraryComposition. They still describe the admitted STL interface,
   not the linked allocator or standard library implementation. *)
From Stdlib Require Import List Bool Arith Lia ZArith NArith String.
From CppL Require Import NativeExecution NativeSourceFragment NativeBoxSource
  NativeContainers NativeLibraryComposition.
Import ListNotations.
Import NativeLibraryComposition.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Module DecimalExecution.

Definition wide_domain x := - (2^127) <= x < 2^127.
Definition digit_ok d := 0 <= d < 10.
Fixpoint decimal_capacity (fuel : nat) : Z :=
  match fuel with O => 1 | S k => 10 * decimal_capacity k end.
Fixpoint little_value (ds : list Z) : Z :=
  match ds with [] => 0 | d::rest => d + 10 * little_value rest end.
Fixpoint canonical (ds : list Z) : Prop :=
  match ds with
  | [] => True
  | d::rest => match rest with
    | [] => 0 < d < 10
    | _::_ => digit_ok d /\ canonical rest end
  end.

(* The guard is evaluated even after the last permitted iteration. Fuel is
   a metatheoretic bound, not an additional native rejection. *)
Fixpoint digit_loop (fuel : nat) (rest : Z) : option (list Z) :=
  if rest =? 0 then Some [] else
  match fuel with
  | O => None
  | S k => option_map (cons (rest mod 10)) (digit_loop k (rest / 10))
  end.

Lemma capacity_positive : forall k, 0 < decimal_capacity k.
Proof. induction k as [|k IH]; cbn [decimal_capacity]; lia. Qed.
Lemma capacity_39 : 2^127 < decimal_capacity 39.
Proof. vm_compute. reflexivity. Qed.
Lemma quotient_range : forall x k,
  0 <= x < decimal_capacity (S k) -> 0 <= x / 10 < decimal_capacity k.
Proof.
  intros x k H. cbn [decimal_capacity] in H. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; lia.
Qed.
Lemma quotient_decreases : forall x, 0 < x -> 0 <= x / 10 < x.
Proof. intros x H. split; [apply Z.div_pos; lia|apply Z.div_lt; lia]. Qed.
Lemma remainder_digit : forall x, digit_ok (x mod 10).
Proof. intros; unfold digit_ok; apply Z.mod_pos_bound; lia. Qed.
Lemma quotient_remainder : forall x, x = x mod 10 + 10 * (x / 10).
Proof. intros x. pose proof (Z.div_mod x 10 ltac:(lia)); lia. Qed.

Theorem digit_loop_complete : forall k x,
  0 <= x < decimal_capacity k -> exists ds, digit_loop k x = Some ds.
Proof.
  induction k as [|k IH]; intros x H.
  - cbn [decimal_capacity] in H. assert (x=0) by lia. subst; exists []; reflexivity.
  - cbn [digit_loop]. destruct (x =? 0) eqn:B.
    + exists []; reflexivity.
    + destruct (IH (x/10) (quotient_range x k H)) as [ds D]. rewrite D. eexists; reflexivity.
Qed.
Theorem digit_loop_exact : forall k x ds,
  0 <= x -> digit_loop k x = Some ds ->
  little_value ds = x /\ Forall digit_ok ds /\ (List.length ds <= k)%nat.
Proof.
  induction k as [|k IH]; intros x ds H E; cbn [digit_loop] in E;
    destruct (x =? 0) eqn:B; try discriminate.
  all: try (apply Z.eqb_eq in B; subst x; inversion E; subst ds; simpl; repeat split; try constructor; lia).
  destruct (digit_loop k (x/10)) as [tail|] eqn:D; [|discriminate].
  inversion E; subst ds. destruct (IH (x/10) tail ltac:(apply Z.div_pos; lia) D) as [V [Digits Len]].
  split.
  - simpl. rewrite V. symmetry; apply quotient_remainder.
  - split; [constructor; [apply remainder_digit|exact Digits]|simpl; lia].
Qed.
Lemma digit_loop_empty : forall k x,
  digit_loop k x = Some [] <-> x = 0.
Proof.
  intros [|k] x; cbn [digit_loop]; destruct (x =? 0) eqn:B;
    try (apply Z.eqb_eq in B; subst; split; intro; reflexivity).
  all: apply Z.eqb_neq in B; split; [|congruence].
  - discriminate.
  - destruct (digit_loop k (x/10)); discriminate.
Qed.
Theorem digit_loop_canonical : forall k x ds,
  0 <= x -> digit_loop k x = Some ds -> canonical ds.
Proof.
  induction k as [|k IH]; intros x ds H E; cbn [digit_loop] in E;
    destruct (x =? 0) eqn:B; try discriminate.
  all: try (inversion E; subst ds; exact I).
  destruct (digit_loop k (x/10)) as [tail|] eqn:D; [|discriminate].
  inversion E; subst ds. destruct tail as [|d tail].
  - apply digit_loop_empty in D. apply Z.eqb_neq in B.
    pose proof (quotient_remainder x). pose proof (remainder_digit x) as R.
    unfold digit_ok in R. simpl. lia.
  - change (digit_ok (x mod 10) /\ canonical (d::tail)). split; [apply remainder_digit|].
    apply (IH (x/10)); [apply Z.div_pos; lia|exact D].
Qed.
Lemma canonical_tail : forall d ds, canonical (d::ds) -> canonical ds.
Proof. intros d [|x xs] H; [exact I|exact (proj2 H)]. Qed.
Lemma canonical_head : forall d ds, canonical (d::ds) -> digit_ok d.
Proof. intros d [|x xs] H; simpl in H; unfold digit_ok in *; [lia|tauto]. Qed.
Lemma canonical_nonnegative : forall ds, canonical ds -> 0 <= little_value ds.
Proof.
  induction ds as [|d ds IH]; intro C; [simpl; lia|].
  pose proof (canonical_head d ds C) as D. pose proof (IH (canonical_tail d ds C)).
  unfold digit_ok in D. cbn [little_value]; lia.
Qed.
Lemma canonical_nonzero : forall d ds, canonical (d::ds) -> 0 < little_value (d::ds).
Proof.
  intros d ds. revert d. induction ds as [|x xs IH]; intros d C.
  - cbn [canonical little_value] in *; lia.
  - pose proof (canonical_head d (x::xs) C) as D.
    specialize (IH x (canonical_tail d (x::xs) C)). unfold digit_ok in D.
    change (0 < d + 10 * little_value (x::xs)); lia.
Qed.
(* Uniqueness does not rely on any chosen decimal library. *)
Theorem canonical_digits_unique : forall a b,
  canonical a -> canonical b -> little_value a = little_value b -> a=b.
Proof.
  induction a as [|x xs IH]; intros [|y ys] A B E; try reflexivity.
  - pose proof (canonical_nonzero y ys B). change (0 = little_value (y::ys)) in E. lia.
  - pose proof (canonical_nonzero x xs A). change (little_value (x::xs) = 0) in E. lia.
  - pose proof (canonical_head x xs A) as X. pose proof (canonical_head y ys B) as Y.
    unfold digit_ok in X,Y. change (x + 10*little_value xs = y + 10*little_value ys) in E.
    assert (x=y /\ little_value xs=little_value ys) as [-> R] by lia.
    f_equal. apply IH; [eapply canonical_tail; exact A|eapply canonical_tail; exact B|exact R].
Qed.
Theorem wide_magnitude_range : forall x,
  wide_domain x -> 0 <= native_magnitude x < decimal_capacity 39.
Proof.
  intros x H. rewrite native_magnitude_sound by exact H.
  unfold wide_domain in H. pose proof capacity_39.
  destruct (Z_le_gt_dec 0 x).
  - rewrite Z.abs_eq by lia. lia.
  - rewrite Z.abs_neq by lia. lia.
Qed.
Theorem wide_loop_exact : forall x,
  wide_domain x -> exists ds, digit_loop 39 (native_magnitude x) = Some ds /\
  little_value ds = Z.abs x /\ canonical ds /\ (List.length ds <= 39)%nat.
Proof.
  intros x H. pose proof (wide_magnitude_range x H) as R.
  destruct (digit_loop_complete 39 _ R) as [ds E].
  destruct (digit_loop_exact 39 _ ds (proj1 R) E) as [V [_ L]].
  exists ds. split; [exact E|]. split.
  - rewrite V. now apply native_magnitude_sound.
  - split; [eapply digit_loop_canonical; [exact (proj1 R)|exact E]|exact L].
Qed.

(* '0'..'9' fit a character byte and an int. The chosen character set is
   the ASCII-compatible execution character set used by the existing byte
   string model; a different execution character set is outside this slice. *)
Definition digit_byte (d : Z) : byte := Z.to_N (48+d).
Definition zero_byte : byte := 48%N.
Definition minus_byte : byte := 45%N.
Definition signed_bytes x ds :=
  if x =? 0 then [zero_byte]
  else rev (map digit_byte ds ++ if x <? 0 then [minus_byte] else []).
Lemma digit_byte_bounds : forall d, digit_ok d -> (48 <= digit_byte d <= 57)%N.
Proof.
  intros d H. unfold digit_ok in H. unfold digit_byte.
  split; apply N2Z.inj_le; rewrite Z2N.id by lia;
    [change (48 <= 48 + d)|change (48 + d <= 57)]; lia.
Qed.
Lemma digit_byte_valid : forall d, digit_ok d -> byte_ok (digit_byte d).
Proof. intros d H. pose proof (digit_byte_bounds d H). unfold byte_ok; lia. Qed.
Lemma digit_byte_injective : forall a b, digit_ok a -> digit_ok b -> digit_byte a = digit_byte b -> a=b.
Proof.
  intros a b A B E. unfold digit_byte in E. apply (f_equal Z.of_N) in E.
  unfold digit_ok in A,B. rewrite !Z2N.id in E by lia. lia.
Qed.
Lemma digit_bytes_valid : forall ds, Forall digit_ok ds -> Forall byte_ok (map digit_byte ds).
Proof. intros ds H; induction H; simpl; constructor; auto using digit_byte_valid. Qed.
Lemma bytes_valid_complete : forall xs, Forall byte_ok xs -> bytes_valid xs = true.
Proof.
  intros xs H. unfold bytes_valid. apply forallb_forall. intros x I.
  apply N.ltb_lt. rewrite Forall_forall in H. exact (H x I).
Qed.
Lemma signed_bytes_valid : forall x ds, Forall digit_ok ds -> Forall byte_ok (signed_bytes x ds).
Proof.
  intros x ds D. unfold signed_bytes. destruct (x =? 0); [constructor; [vm_compute; reflexivity|constructor]|].
  apply Forall_rev. apply Forall_app. split; [now apply digit_bytes_valid|].
  destruct (x <? 0); [constructor; [vm_compute; reflexivity|constructor]|constructor].
Qed.
Lemma signed_bytes_length : forall x ds,
  (List.length ds <= 39)%nat -> (List.length (signed_bytes x ds) <= 40)%nat.
Proof.
  intros x ds H. unfold signed_bytes. destruct (x =? 0); [simpl; lia|].
  rewrite length_rev, length_app, length_map. destruct (x <? 0); simpl; lia.
Qed.

(* Model push_back on a local string with no escaping iterators. Exact growth
   is a permissible represented choice, not a claim about a particular STL
   growth factor. All failure choices stop before rest /= 10. *)
Definition append_byte (b : byte) (failure : option exception_kind) (s : string_state) :=
  string_append [b] (S (List.length (string_values s))) failure s.
Lemma append_byte_no_failure : forall b s,
  string_wf s -> byte_ok b ->
  append_byte b None s = Returned (publish_buffer s (string_values s ++ [b]) (S (List.length (string_values s)))) tt.
Proof.
  intros b s [_ W] B. unfold append_byte, string_append, string_assign.
  assert (V : bytes_valid (string_values s ++ [b]) = true).
  { apply bytes_valid_complete, Forall_app. split; [exact W|constructor; auto; constructor]. }
  rewrite V. unfold replace_buffer. rewrite length_app. simpl. replace (List.length (string_values s) + 1)%nat with (S (List.length (string_values s))) by lia.
  now rewrite Nat.leb_refl.
Qed.
Lemma append_byte_failure : forall b s ex,
  string_wf s -> byte_ok b -> append_byte b (Some ex) s = Raised s ex.
Proof.
  intros b s ex [_ W] B. unfold append_byte, string_append, string_assign.
  assert (V : bytes_valid (string_values s ++ [b]) = true).
  { apply bytes_valid_complete, Forall_app. split; [exact W|constructor; auto; constructor]. }
  rewrite V. unfold replace_buffer. rewrite length_app. simpl. replace (List.length (string_values s) + 1)%nat with (S (List.length (string_values s))) by lia.
  now rewrite Nat.leb_refl.
Qed.
Lemma append_byte_returned : forall b f s t,
  append_byte b f s = Returned t tt -> string_values t = string_values s ++ [b] /\ string_wf t.
Proof. intros; unfold append_byte in H; eapply string_append_exact; eauto. Qed.

Definition append_plan := nat -> option exception_kind.
Fixpoint execute_digits (fuel : nat) (rest : Z) (plan : append_plan) (s : string_state)
  : option (outcome string_state unit) :=
  if rest =? 0 then Some (Returned s tt) else
  match fuel with
  | O => None
  | S k => match append_byte (digit_byte (rest mod 10)) (plan (string_length s)) s with
    | Returned t _ => execute_digits k (rest/10) plan t
    | Raised t ex => Some (Raised t ex)
    | Undefined => Some Undefined | Terminated => Some Terminated end
  end.
Definition completed_string (r : option (outcome string_state unit)) : Prop :=
  match r with Some (Returned t _) | Some (Raised t _) => string_wf t | _ => False end.
Theorem execute_digits_defined : forall k x plan s,
  0 <= x < decimal_capacity k -> string_wf s -> completed_string (execute_digits k x plan s).
Proof.
  induction k as [|k IH]; intros x plan s H W.
  - cbn [decimal_capacity] in H. assert (x=0) by lia. subst; exact W.
  - cbn [execute_digits]. destruct (x =? 0); [exact W|].
    pose proof (digit_byte_valid _ (remainder_digit x)) as D.
    destruct (plan (string_length s)) as [ex|].
    + rewrite append_byte_failure by assumption. exact W.
    + pose proof (append_byte_no_failure _ _ W D) as R. rewrite R.
      apply IH; [now apply quotient_range|]. exact (proj2 (append_byte_returned _ _ _ _ R)).
Qed.
Theorem execute_digits_returned : forall k x plan s t,
  0 <= x -> execute_digits k x plan s = Some (Returned t tt) ->
  exists ds, digit_loop k x = Some ds /\ string_values t = string_values s ++ map digit_byte ds.
Proof.
  induction k as [|k IH]; intros x plan s t H E; cbn [execute_digits] in E;
    destruct (x =? 0) eqn:B; try discriminate.
  all: try (inversion E; subst t; exists []; cbn [digit_loop]; rewrite B; split; [reflexivity|now rewrite app_nil_r]).
  destruct (append_byte (digit_byte (x mod 10)) (plan (string_length s)) s) as [u []|u ex| |] eqn:A; try discriminate.
  destruct (IH (x/10) plan u t ltac:(apply Z.div_pos; lia) E) as [ds [D V]].
  apply append_byte_returned in A as [A _]. exists (x mod 10 :: ds). split.
  - cbn [digit_loop]. now rewrite B,D.
  - rewrite V,A. change ((string_values s ++ [digit_byte (x mod 10)]) ++ map digit_byte ds =
      string_values s ++ ([digit_byte (x mod 10)] ++ map digit_byte ds)).
    symmetry. apply app_assoc.
Qed.
Theorem execute_digits_success_no_faults : forall k x s,
  0 <= x < decimal_capacity k -> string_wf s ->
  exists t, execute_digits k x (fun _ => None) s = Some (Returned t tt).
Proof.
  induction k as [|k IH]; intros x s H W.
  - cbn [decimal_capacity] in H. assert (x=0) by lia. subst; eexists; reflexivity.
  - cbn [execute_digits]. destruct (x =? 0); [eexists; reflexivity|].
    pose proof (append_byte_no_failure _ _ W (digit_byte_valid _ (remainder_digit x))) as E.
    rewrite E. apply IH; [now apply quotient_range|exact (proj2 (append_byte_returned _ _ _ _ E))].
Qed.
Theorem wide_digit_loop_total : forall x plan id,
  wide_domain x -> completed_string (execute_digits 39 (native_magnitude x) plan (string_empty id)).
Proof. intros; apply execute_digits_defined; [now apply wide_magnitude_range|apply string_empty_wf]. Qed.

(* The final result is constructed from reverse iterators over the local
   digits. The sign is appended to the same local string before reversal.
   The result allocation is independent from every earlier append. *)
Definition finish_text (x : Z) (failure : option exception_kind) (s : string_state) (result_id : nat) :=
  let bs := if x =? 0 then [zero_byte] else rev (string_values s) in
  string_assign bs (List.length bs) failure (string_empty result_id).
Definition describe_wide (x : Z) (plan : append_plan) (failure : option exception_kind) (scratch result_id : nat)
  : option (outcome string_state unit) :=
  if x =? 0 then Some (finish_text x failure (string_empty scratch) result_id) else
  match execute_digits 39 (native_magnitude x) plan (string_empty scratch) with
  | Some (Returned t _) =>
      if x <? 0 then
        match append_byte minus_byte (plan (string_length t)) t with
        | Returned u _ => Some (finish_text x failure u result_id)
        | Raised _ ex => Some (Raised (string_empty result_id) ex)
        | Undefined => Some Undefined | Terminated => Some Terminated end
      else Some (finish_text x failure t result_id)
  | Some (Raised _ ex) => Some (Raised (string_empty result_id) ex)
  | Some Undefined => Some Undefined | Some Terminated => Some Terminated | None => None end.
Lemma finish_text_exact : forall x f s id t,
  finish_text x f s id = Returned t tt ->
  string_values t = (if x =? 0 then [zero_byte] else rev (string_values s)) /\ string_wf t.
Proof. intros; unfold finish_text in H; eapply string_assign_exact; eauto. Qed.
Lemma finish_text_defined : forall x f s id,
  string_wf s -> completed_string (Some (finish_text x f s id)).
Proof.
  intros x f s id [_ W]. unfold finish_text.
  set (bs := if x =? 0 then [zero_byte] else rev (string_values s)).
  assert (B : Forall byte_ok bs).
  { unfold bs; destruct (x =? 0); [constructor; [vm_compute; reflexivity|constructor]|now apply Forall_rev]. }
  unfold string_assign. rewrite (bytes_valid_complete bs B). unfold replace_buffer. rewrite Nat.leb_refl.
  destruct f.
  - change (string_wf (string_empty id)). apply string_empty_wf.
  - change (string_wf (publish_buffer (string_empty id) bs (List.length bs))).
    split; [apply published_buffer_wf; lia|].
    unfold string_values. now rewrite published_buffer_values.
Qed.
Theorem describe_wide_defined : forall x plan f scratch id,
  wide_domain x -> completed_string (describe_wide x plan f scratch id).
Proof.
  intros x plan f scratch id H. unfold describe_wide. destruct (x =? 0); [apply finish_text_defined, string_empty_wf|].
  pose proof (wide_digit_loop_total x plan scratch H) as W.
  destruct (execute_digits 39 (native_magnitude x) plan (string_empty scratch)) as [[t []|t ex| |]|]; simpl in W; try contradiction.
  - destruct (x <? 0); [|now apply finish_text_defined].
    assert (B : byte_ok minus_byte) by (vm_compute; reflexivity).
    destruct (plan (string_length t)) as [ex|].
    + rewrite append_byte_failure by assumption. apply string_empty_wf.
    + pose proof (append_byte_no_failure _ _ W B) as E. rewrite E. apply finish_text_defined.
      exact (proj2 (append_byte_returned _ _ _ _ E)).
  - apply string_empty_wf.
Qed.
Theorem describe_wide_exact : forall x plan f scratch id t,
  wide_domain x -> describe_wide x plan f scratch id = Some (Returned t tt) ->
  exists ds, digit_loop 39 (native_magnitude x) = Some ds /\
    little_value ds = Z.abs x /\ canonical ds /\ string_values t = signed_bytes x ds /\ string_wf t.
Proof.
  intros x plan f scratch id t H E. destruct (wide_loop_exact x H) as [ds [D [V [C Len]]]].
  exists ds. split; [exact D|]. split; [exact V|]. split; [exact C|].
  unfold describe_wide in E. unfold signed_bytes. destruct (x =? 0) eqn:Zero.
  - injection E as E. apply finish_text_exact in E as [T W]. rewrite Zero in T. exact (conj T W).
  - destruct (execute_digits 39 (native_magnitude x) plan (string_empty scratch)) as [[u []|u ex| |]|] eqn:Run; try discriminate.
    destruct (execute_digits_returned 39 _ plan (string_empty scratch) u (proj1 (wide_magnitude_range x H)) Run) as [digits [Same Text]].
    rewrite D in Same. inversion Same; subst digits. change (string_values u = map digit_byte ds) in Text.
    destruct (x <? 0) eqn:Neg.
    + destruct (append_byte minus_byte (plan (string_length u)) u) as [v []|v ex| |] eqn:A; try discriminate.
      injection E as E. apply finish_text_exact in E as [T W]. apply append_byte_returned in A as [A _].
      rewrite Zero, A, Text in T. auto.
    + injection E as E. apply finish_text_exact in E as [T W]. rewrite Zero, Text in T. rewrite app_nil_r. auto.
Qed.

Local Open Scope string_scope.
Definition describe_wide_source : list string := [
  "std::string describe(Wide value) {";
  "    if (value == 0) {";
  "        return ""0"";";
  "    }";
  "    Unsigned rest = magnitude(value);";
  "    std::string digits;";
  "    while (rest != 0) {";
  "        digits.push_back(static_cast<char>('0' + static_cast<int>(rest % 10u)));";
  "        rest /= 10u;";
  "    }";
  "    if (value < 0) {";
  "        digits.push_back('-');";
  "    }";
  "    return {digits.rbegin(), digits.rend()};";
  "}"
].
Definition compile_describe src := lines_eqb src describe_wide_source.
Inductive source_decimal_result := DecimalSourceRefused | DecimalExecuted : option (outcome string_state unit) -> source_decimal_result.
Definition execute_describe src x plan failure scratch id :=
  if compile_describe src then DecimalExecuted (describe_wide x plan failure scratch id) else DecimalSourceRefused.
Theorem source_describe_exact : forall src x plan f scratch id r,
  execute_describe src x plan f scratch id = DecimalExecuted r ->
  src = describe_wide_source /\ r = describe_wide x plan f scratch id.
Proof.
  intros; unfold execute_describe in H. destruct (compile_describe src) eqn:C; [|discriminate].
  apply lines_eqb_exact in C. inversion H; auto.
Qed.
Theorem source_describe_defined : forall src x plan f scratch id r,
  wide_domain x -> execute_describe src x plan f scratch id = DecimalExecuted r -> completed_string r.
Proof. intros; apply source_describe_exact in H0 as [_ ->]; now apply describe_wide_defined. Qed.
Theorem source_describe_value : forall src x plan f scratch id t,
  wide_domain x -> execute_describe src x plan f scratch id = DecimalExecuted (Some (Returned t tt)) ->
  exists ds, digit_loop 39 (native_magnitude x) = Some ds /\ little_value ds = Z.abs x /\
    canonical ds /\ string_values t = signed_bytes x ds /\ string_wf t.
Proof. intros; apply source_describe_exact in H0 as [_ E]; symmetry in E; eapply describe_wide_exact; eauto. Qed.
Theorem source_describe_changed_refused : forall src x plan f scratch id,
  src <> describe_wide_source -> execute_describe src x plan f scratch id = DecimalSourceRefused.
Proof. intros; unfold execute_describe; destruct (compile_describe src) eqn:C; [apply lines_eqb_exact in C; contradiction|reflexivity]. Qed.

(* Adversarial boundaries for the mathematical interpreter. These are not
   finite substitutes for the universal theorems above. *)
Example zero_digits : digit_loop 0 0 = Some [].
Proof. reflexivity. Qed.
Example largest_wide_magnitude_fits : exists ds, digit_loop 39 (2^127) = Some ds.
Proof. apply digit_loop_complete. pose proof capacity_39; lia. Qed.
Example first_append_exception :
  execute_digits 39 123 (fun _ => Some AllocationFailure) (string_empty 0) = Some (Raised (string_empty 0) AllocationFailure).
Proof. reflexivity. Qed.
Example decimal_ten : digit_loop 2 10 = Some [0;1].
Proof. reflexivity. Qed.
End DecimalExecution.
