(* Finite differential validation for the native typing regression. Keys and
   results are captured from actual C++ calls; the model constructs the full
   expected key sequence independently. This is not a universal proof of
   compiler execution or a substitute for source semantics. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import Syntax Typing Normalize NativeRawSubstitution NativeTypingExecution.
Import ListNotations.
Local Open Scope nat_scope.
Definition typing_universe : list ty :=
  [TInt 8 true; TInt 16 false; u1; z_ty; TFloat Binary32; TFloat Binary64;
   TValue "abstract"%string [TInt 8 true; TFloat Binary32]; TIndexed (TInt 8 true) 4].
Definition typing_values : list term :=
  [Lit 8 true 1%Z; Lit 16 false 2%Z; Lit 1 false 1%Z; Lit 0 true (-1)%Z;
   FLit Binary32 1065353216%Z; FLit Binary64 4607182418800017408%Z; Var 1; Var 0].
Definition typing_locals := [nth 6 typing_universe u1; nth 7 typing_universe u1].
Definition typing_key := (nat * nat * list nat)%type.
Definition typing_row := (typing_key * nat)%type.
Definition typing_indices := seq 0 8.
Definition integer_tags := [AddWrap;OEq;ONe;OLt;OLe;OGt;OGe;ONot;OSelect;
  SubWrap;MulWrap;AddFits;SubFits;MulFits;OQuot;ORem;OConvert].
Lemma integer_tag_roundtrip : forall o, nth_error integer_tags (op_rank o) = Some o.
Proof. destruct o; reflexivity. Qed.
Lemma unknown_integer_tag_refused : forall tag, 17 <= tag -> nth_error integer_tags tag = None.
Proof. intros tag H. apply nth_error_None. cbn. exact H. Qed.
Fixpoint find_type_code (T : ty) (ts : list ty) (next : nat) : nat :=
  match ts with [] => 9 | U::rest => if ty_eqb T U then next else find_type_code T rest (S next) end.
Definition typing_result_code (res : option ty) :=
  match res with Some T => find_type_code T typing_universe 1 | None => 0 end.
Definition int_case_result (key : typing_key) : option ty :=
  let '(tag,ann,args) := key in
  match nth_error integer_tags tag, nth_error typing_universe ann with
  | Some o, Some (TInt w s) =>
      infer_native_public (fun _ => None) typing_locals 1
        (Prim o w s (map (fun i => nth i typing_values (Var 999)) args))
  | _,_ => None end.
Definition float_case_result (key : typing_key) : option ty :=
  let '(tag,ann,args) := key in
  match nth_error typing_universe ann with
  | Some T => if native_type_supported T then
      float_result_tag tag T (map (fun i => nth i typing_universe u1) args) else None
  | None => None end.
Definition int_args (tag : nat) : list (list nat) :=
  [] :: flat_map (fun a => [a] :: flat_map (fun b => [a;b] ::
      (if tag =? 8 then map (fun c => [a;b;c]) typing_indices else [])) typing_indices) typing_indices.
Definition float_args : list (list nat) :=
  int_args 0 ++ [[4;4;4]].
Definition integer_case_keys : list typing_key :=
  flat_map (fun tag => flat_map (fun ann => map (fun args => (tag,ann,args)) (int_args tag))
    (seq 0 4)) (seq 0 17) ++
  flat_map (fun tag => map (fun ann => (tag,ann,[])) (seq 0 4)) (seq 17 239).
Definition float_case_keys : list typing_key :=
  flat_map (fun tag => flat_map (fun ann => map (fun args => (tag,ann,args)) float_args)
    typing_indices) (seq 0 16) ++
  flat_map (fun tag => flat_map (fun ann => map (fun n => (tag,ann,repeat ann n)) (seq 0 4))
    [4;5]) (seq 16 240).
Definition integer_reference_rows : list typing_row :=
  map (fun key => (key,typing_result_code (int_case_result key))) integer_case_keys.
Definition float_reference_rows : list typing_row :=
  map (fun key => (key,typing_result_code (float_case_result key))) float_case_keys.
Example integer_case_count : N.of_nat (List.length integer_case_keys) = 7968%N.
Proof. vm_compute. reflexivity. Qed.
Example float_case_count : N.of_nat (List.length float_case_keys) = 11392%N.
Proof. vm_compute. reflexivity. Qed.
Theorem successful_integer_case_typed : forall key T,
  int_case_result key = Some T ->
  exists o w s args, let '(tag,ann,indices) := key in
    nth_error integer_tags tag = Some o /\ nth_error typing_universe ann = Some (TInt w s) /\
    args = map (fun i => nth i typing_values (Var 999)) indices /\
    type_of (fun _ => None) (rev typing_locals) (Prim o w s args) = Some T.
Proof.
  intros [[tag ann] indices] T E. cbn [int_case_result] in E.
  destruct (nth_error integer_tags tag) as [o|] eqn:O; [|discriminate].
  destruct (nth_error typing_universe ann) as [[w s|id obs|U k|F]|] eqn:A; try discriminate.
  apply infer_native_public_refines in E as [_ E].
  exists o,w,s,(map (fun i => nth i typing_values (Var 999)) indices).
  cbn beta iota. repeat split; assumption || reflexivity.
Qed.
Theorem captured_integer_key_coverage : forall rows,
  rows = integer_reference_rows -> map fst rows = integer_case_keys.
Proof. intros rows ->. unfold integer_reference_rows. rewrite map_map. apply map_id. Qed.
Theorem captured_float_key_coverage : forall rows,
  rows = float_reference_rows -> map fst rows = float_case_keys.
Proof. intros rows ->. unfold float_reference_rows. rewrite map_map. apply map_id. Qed.

(* Element rows: a key is (form, key type, value type :: operands). Form 0 is
   the nominal lookup signature; 1 to 3 and 6 miss it in one place, 4 is an
   indexed domain and 5 the type itself. The first operand names the subject,
   of the row's domain, of the domain with key and value traded, or of the two
   aggregates of the universe. Operand lists of other lengths are raw vectors
   no Elem represents. *)
Definition element_domain (form k v : nat) : ty :=
  let K := nth k typing_universe u1 in
  let V := nth v typing_universe u1 in
  match form with
  | 0 => TValue "cppl:math:lookup"%string [K;V]
  | 1 => TValue "cppl:math:lookups"%string [K;V]
  | 2 => TValue "cppl:math:lookup"%string [K]
  | 3 => TValue "cppl:math:lookup"%string [K;V;K]
  | 4 => TIndexed K 4
  | 5 => K
  | _ => TValue "cppl:math:lookup"%string [K;TIndexed V 0]
  end.
Definition element_locals (form k v : nat) : list ty :=
  element_domain form v k :: element_domain form k v :: typing_locals.
Definition element_operands (operands : list nat) : list raw_term :=
  match operands with
  | [] => []
  | s::rest => RawVar (nth s [2;3;1;0] 999) ::
      map (fun i => encode_term (nth i typing_values (Var 999))) rest
  end.
Definition element_case_result (key : typing_key) : option ty :=
  let '(form,k,args) := key in
  match args with
  | [] => None
  | v::operands => infer_native_raw (fun _ => None) (element_locals form k v) 1
      (RawElem (element_domain form k v) (element_operands operands))
  end.
Definition element_args (k : nat) : list (list nat) :=
  [] :: [0] :: flat_map (fun s => map (fun x => [s;x]) typing_indices) (seq 0 4) ++ [[0;k;k]].
Definition element_case_keys : list typing_key :=
  flat_map (fun fv => flat_map (fun k => map (fun operands => (fst fv,k,snd fv::operands)) (element_args k))
    typing_indices) (map (pair 0) typing_indices ++ map (fun form => (form,0)) (seq 1 6)).
Definition element_reference_rows : list typing_row :=
  map (fun key => (key,typing_result_code (element_case_result key))) element_case_keys.
Example element_case_count : N.of_nat (List.length element_case_keys) = 3920%N.
Proof. vm_compute. reflexivity. Qed.
(* Each lookup accepts its exact key and nothing else: 64 signatures and the 8
   that trading key and value leaves unchanged. The other 48 are indexed. *)
Definition accepted_element_forms : list nat :=
  map (fun row => fst (fst (fst row))) (filter (fun row => negb (snd row =? 0)) element_reference_rows).
Example element_cases_accepted :
  (count_occ Nat.eq_dec accepted_element_forms 0, List.length accepted_element_forms) = (72,120).
Proof. vm_compute. reflexivity. Qed.
Theorem successful_element_case_typed : forall form k v operands T,
  element_case_result (form,k,v::operands) = Some T ->
  exists t, decode_term (RawElem (element_domain form k v) (element_operands operands)) = Some t /\
    type_of (fun _ => None) (rev (element_locals form k v)) t = Some T.
Proof.
  intros form k v operands T E. cbn [element_case_result] in E.
  exact (infer_native_raw_refines _ _ _ _ _ E).
Qed.
Theorem captured_element_key_coverage : forall rows,
  rows = element_reference_rows -> map fst rows = element_case_keys.
Proof. intros rows ->. unfold element_reference_rows. rewrite map_map. apply map_id. Qed.
