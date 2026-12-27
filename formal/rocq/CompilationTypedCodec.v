(* Bounded total codec between typed observations and the raw transport.
   Encoder and decoder share only field ordering, not a verdict. Every field
   is decoded; there is no default for an absent or ill-shaped constructor. *)
From Stdlib Require Import List String Bool Arith NArith ZArith.
From CppL Require Import RefinementWire RefinementWireEquality.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
From CppL Require Import CompilationTypedData CompilationSnapshotSchema.
Import CompilationTypedData.
Module CompilationTypedCodec.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Definition decode_N d := match d with DNat n => Some n | _ => None end.
Definition encode_N (n : N) := Some (DNat n).
Definition encode_Z (n : Z) := Some (DInt n).
Definition encode_bool (b : bool) := Some (DBool b).
Definition encode_string (s : string) := Some (DBytes (encode_bytes s)).
Fixpoint encode_items {A} (f : A -> option datum) xs : option (list datum) :=
  match xs with [] => Some [] | x::rest => y <- f x ;; ys <- encode_items f rest ;; Some (y::ys) end.
Definition encode_sequence {A} (f : A -> option datum) xs := option_map DList (encode_items f xs).
Definition encode_optional {A} (f : A -> option datum) x :=
  match x with None => Some DNone | Some a => option_map DSome (f a) end.
(* EXPR-002. Both representations must retain the two continuations,
   including when the choice is evaluation order rather than a throw. *)
Definition continuations {A} (read : datum -> option A) (d : datum) :=
  match d with
  | DList [a;b] => first <- read a ;; second <- read b ;; Some [first;second]
  | _ => None
  end.
Lemma decode_N_encode : forall n, decode_N (DNat n) = Some n.
Proof. reflexivity. Qed.
Lemma encode_items_length : forall A (f : A -> option datum) xs ys,
  encode_items f xs = Some ys -> List.length xs = List.length ys.
Proof.
  intros A f xs. induction xs as [|x xs IH]; intros ys E; cbn [encode_items RefinementWire.bind] in E.
  - inversion E; reflexivity.
  - destruct (f x) eqn:X; [|discriminate]. destruct (encode_items f xs) eqn:R; [|discriminate].
    inversion E; subst. simpl. f_equal. eauto.
Qed.
Lemma encode_items_exact : forall A (f : A -> option datum) xs ys,
  encode_items f xs = Some ys <-> Forall2 (fun x d => f x = Some d) xs ys.
Proof.
  intros A f xs. induction xs as [|x xs IH]; intros ys; cbn [encode_items RefinementWire.bind].
  - split; intro H; inversion H; constructor.
  - split.
    + destruct (f x) eqn:X; [|discriminate]. destruct (encode_items f xs) eqn:R; [|discriminate].
      intro E; inversion E; subst. constructor; [exact X|now apply IH].
    + intro E. inversion E as [|x' y xs' ys' X R]; subst. rewrite X. apply IH in R. now rewrite R.
Qed.
Lemma sequence_roundtrip : forall A (enc : A -> option datum) dec xs d,
  (forall x a, enc x = Some a -> dec a = Some x) ->
  encode_sequence enc xs = Some d -> list_of dec d = Some xs.
Proof.
  intros A enc dec xs d H E. unfold encode_sequence in E. destruct (encode_items enc xs) as [ys|] eqn:Y; [|discriminate].
  inversion E; subst. apply list_of_exact. exists ys. split; [reflexivity|].
  apply encode_items_exact in Y. induction Y; constructor; auto.
Qed.
Lemma optional_roundtrip : forall A (enc : A -> option datum) dec x d,
  (forall a b, enc a = Some b -> dec b = Some a) ->
  encode_optional enc x = Some d -> optional dec d = Some x.
Proof.
  intros A enc dec [x|] d H E; cbn [encode_optional] in E.
  - destruct (enc x) as [v|] eqn:V; [|discriminate]. inversion E; subst. simpl. now rewrite (H _ _ V).
  - inversion E; reflexivity.
Qed.
(* DEP-006. Each node uses the enclosing slot. A variable names a
   parameter, never a literal, and every operator has its exact arity.
   Integer definedness is still owed by the generated obligation. *)
Definition bound_shape (i p w : N) (s b : bool) (op : N) (v : Z) (args : list data_BoundIndex) :=
  let arity := if (op <? 2)%N then 0%nat else if (op <? 6)%N then 1%nat
               else if N.eqb op 6 then 3%nat else 2%nat in
  ((i <? 32) && (p <=? 4294967295) && (0 <? w) && (w <=? 64) &&
   (negb b || (N.eqb w 1 && negb s)) &&
   ((op <=? 22) || ((24 <=? op) && (op <=? 27) && negb b)) &&
   (N.eqb op 0 || N.eqb p 0) && (N.eqb op 1 || Z.eqb v 0) &&
   (negb (N.eqb op 2 || N.eqb op 3) || negb b) &&
   (-9223372036854775808 <=? v)%Z && (v <=? 9223372036854775807)%Z &&
   Nat.eqb (List.length args) arity &&
   forallb (fun a => match a with make_BoundIndex j _ _ _ _ _ _ _ => N.eqb i j end) args)%N.

Fixpoint decode_bound_term (fuel : nat) (d : datum) : option data_BoundIndex :=
  match fuel, d with
  | S k, DRecord "BoundIndex" [DNat i; DNat p; DNat w; DBool s; DBool b; DNat op; DInt v; children] =>
      args <- list_of (decode_bound_term k) children ;;
      if bound_shape i p w s b op v args
      then Some (make_BoundIndex i p w s b op v args) else None
  | _, _ => None
  end.

Fixpoint encode_bound_term (fuel : nat) (x : data_BoundIndex) : option datum :=
  match fuel, x with
  | S k, make_BoundIndex i p w s b op v args =>
      children <- encode_sequence (encode_bound_term k) args ;;
      Some (DRecord "BoundIndex" [DNat i; DNat p; DNat w; DBool s; DBool b; DNat op; DInt v; children])
  | _, _ => None
  end.

Definition decode_BoundIndex := decode_bound_term 128.
Definition encode_BoundIndex := encode_bound_term 128.


Fixpoint ordered_slots (start count : N) (bs : list data_BoundIndex) :=
  match bs with
  | [] => true
  | make_BoundIndex i _ _ _ _ _ _ _ :: rest =>
      ((start <=? i) && (i <? count) && ordered_slots (N.succ i) count rest)%N
  end.

Definition decode_bindings (args : list Z) d :=
  bs <- list_of decode_BoundIndex d ;;
  let count := N.of_nat (List.length args + List.length bs) in
  if ordered_slots 0 count bs then Some bs else None.

Fixpoint decode_CRefinement (fuel : nat) (d : datum) {struct fuel} : option data_CRefinement :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CRefinement" [d0; d1; d2; d3] =>
        f_name <- bytes d0 ;;
        f_arguments <- (list_of integer) d1 ;;
        f_identity <- bytes d2 ;;
        bindings <- decode_bindings f_arguments d3 ;;
        Some (make_CRefinement f_name f_arguments f_identity bindings)
    | _ => None
    end
  end
.

Fixpoint encode_CRefinement (fuel : nat) (x : data_CRefinement) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CRefinement f_name f_arguments f_identity bindings =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_sequence encode_Z) f_arguments ;;
        d2 <- encode_string f_identity ;;
        d3 <- encode_sequence encode_BoundIndex bindings ;;
        Some (DRecord "CRefinement" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_CEnumerator (fuel : nat) (d : datum) {struct fuel} : option data_CEnumerator :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CEnumerator" [d0; d1] =>
        f_name <- bytes d0 ;;
        f_value <- integer d1 ;;
        Some (make_CEnumerator f_name f_value)
    | _ => None
    end
  end
.

Fixpoint encode_CEnumerator (fuel : nat) (x : data_CEnumerator) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CEnumerator f_name f_value =>
        d0 <- encode_string f_name ;;
        d1 <- encode_Z f_value ;;
        Some (DRecord "CEnumerator" [d0; d1])
    end
  end
.

Fixpoint decode_Location (fuel : nat) (d : datum) {struct fuel} : option data_Location :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "Location" [d0; d1; d2] =>
        f_file <- bytes d0 ;;
        f_line <- decode_N d1 ;;
        f_column <- decode_N d2 ;;
        Some (make_Location f_file f_line f_column)
    | _ => None
    end
  end
.

Fixpoint encode_Location (fuel : nat) (x : data_Location) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_Location f_file f_line f_column =>
        d0 <- encode_string f_file ;;
        d1 <- encode_N f_line ;;
        d2 <- encode_N f_column ;;
        Some (DRecord "Location" [d0; d1; d2])
    end
  end
.

Fixpoint decode_Component (fuel : nat) (d : datum) {struct fuel} : option data_Component :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "Component" [d0; d1; d2] =>
        f_name <- bytes d0 ;;
        f_declaration <- (decode_Location k) d1 ;;
        f_accessible <- boolean d2 ;;
        Some (make_Component f_name f_declaration f_accessible)
    | _ => None
    end
  end
.

Fixpoint encode_Component (fuel : nat) (x : data_Component) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_Component f_name f_declaration f_accessible =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_Location k) f_declaration ;;
        d2 <- encode_bool f_accessible ;;
        Some (DRecord "Component" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CRepresentation (fuel : nat) (d : datum) {struct fuel} : option data_CRepresentation :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CRepresentation" [d0; d1; d2; d3; d4; d5] =>
        f_identity <- bytes d0 ;;
        f_name <- bytes d1 ;;
        f_enumerators <- (list_of (decode_CEnumerator k)) d2 ;;
        f_kind <- decode_N d3 ;;
        f_components <- (list_of (decode_Component k)) d4 ;;
        f_rejection <- bytes d5 ;;
        Some (make_CRepresentation f_identity f_name f_enumerators f_kind f_components f_rejection)
    | _ => None
    end
  end
.

Fixpoint encode_CRepresentation (fuel : nat) (x : data_CRepresentation) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CRepresentation f_identity f_name f_enumerators f_kind f_components f_rejection =>
        d0 <- encode_string f_identity ;;
        d1 <- encode_string f_name ;;
        d2 <- (encode_sequence (encode_CEnumerator k)) f_enumerators ;;
        d3 <- encode_N f_kind ;;
        d4 <- (encode_sequence (encode_Component k)) f_components ;;
        d5 <- encode_string f_rejection ;;
        Some (DRecord "CRepresentation" [d0; d1; d2; d3; d4; d5])
    end
  end
.

Fixpoint decode_CType (fuel : nat) (d : datum) {struct fuel} : option data_CType :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CType" [d0; d1; d2; d3; d4; d5; d6; d7] =>
        f_kind <- decode_N d0 ;;
        f_width <- decode_N d1 ;;
        f_is_signed <- boolean d2 ;;
        f_spelling <- bytes d3 ;;
        f_refinements <- (list_of (decode_CRefinement k)) d4 ;;
        f_representation <- (decode_CRepresentation k) d5 ;;
        f_projections <- (list_of (decode_CType k)) d6 ;;
        f_bit_width <- decode_N d7 ;;
        Some (make_CType f_kind f_width f_is_signed f_spelling f_refinements f_representation f_projections f_bit_width)
    | _ => None
    end
  end
.

Fixpoint encode_CType (fuel : nat) (x : data_CType) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CType f_kind f_width f_is_signed f_spelling f_refinements f_representation f_projections f_bit_width =>
        d0 <- encode_N f_kind ;;
        d1 <- encode_N f_width ;;
        d2 <- encode_bool f_is_signed ;;
        d3 <- encode_string f_spelling ;;
        d4 <- (encode_sequence (encode_CRefinement k)) f_refinements ;;
        d5 <- (encode_CRepresentation k) f_representation ;;
        d6 <- (encode_sequence (encode_CType k)) f_projections ;;
        d7 <- encode_N f_bit_width ;;
        Some (DRecord "CType" [d0; d1; d2; d3; d4; d5; d6; d7])
    end
  end
.

Fixpoint decode_CParameterRef (fuel : nat) (d : datum) {struct fuel} : option data_CParameterRef :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CParameterRef" [d0; d1] =>
        f_index <- decode_N d0 ;;
        f_name <- bytes d1 ;;
        Some (make_CParameterRef f_index f_name)
    | _ => None
    end
  end
.

Fixpoint encode_CParameterRef (fuel : nat) (x : data_CParameterRef) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CParameterRef f_index f_name =>
        d0 <- encode_N f_index ;;
        d1 <- encode_string f_name ;;
        Some (DRecord "CParameterRef" [d0; d1])
    end
  end
.

Fixpoint decode_CIntLiteral (fuel : nat) (d : datum) {struct fuel} : option data_CIntLiteral :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CIntLiteral" [d0] =>
        f_value <- integer d0 ;;
        Some (make_CIntLiteral f_value)
    | _ => None
    end
  end
.

Fixpoint encode_CIntLiteral (fuel : nat) (x : data_CIntLiteral) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CIntLiteral f_value =>
        d0 <- encode_Z f_value ;;
        Some (DRecord "CIntLiteral" [d0])
    end
  end
.

Fixpoint decode_CCallEffect (fuel : nat) (d : datum) {struct fuel} : option data_CCallEffect :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CCallEffect" [d0; d1; d2] =>
        f_argument <- decode_N d0 ;;
        f_version <- decode_N d1 ;;
        f_declared <- (decode_CType k) d2 ;;
        Some (make_CCallEffect f_argument f_version f_declared)
    | _ => None
    end
  end
.

Fixpoint encode_CCallEffect (fuel : nat) (x : data_CCallEffect) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CCallEffect f_argument f_version f_declared =>
        d0 <- encode_N f_argument ;;
        d1 <- encode_N f_version ;;
        d2 <- (encode_CType k) f_declared ;;
        Some (DRecord "CCallEffect" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CCaseBinder (fuel : nat) (d : datum) {struct fuel} : option data_CCaseBinder :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CCaseBinder" [d0; d1; d2] =>
        f_marker <- bytes d0 ;;
        f_arm <- decode_N d1 ;;
        f_index <- decode_N d2 ;;
        Some (make_CCaseBinder f_marker f_arm f_index)
    | _ => None
    end
  end
.

Fixpoint encode_CCaseBinder (fuel : nat) (x : data_CCaseBinder) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CCaseBinder f_marker f_arm f_index =>
        d0 <- encode_string f_marker ;;
        d1 <- encode_N f_arm ;;
        d2 <- encode_N f_index ;;
        Some (DRecord "CCaseBinder" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CCaseArm (fuel : nat) (d : datum) {struct fuel} : option data_CCaseArm :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CCaseArm" [d0; d1] =>
        f_label <- (optional decode_N) d0 ;;
        f_binders <- decode_N d1 ;;
        Some (make_CCaseArm f_label f_binders)
    | _ => None
    end
  end
.

Fixpoint encode_CCaseArm (fuel : nat) (x : data_CCaseArm) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CCaseArm f_label f_binders =>
        d0 <- (encode_optional encode_N) f_label ;;
        d1 <- encode_N f_binders ;;
        Some (DRecord "CCaseArm" [d0; d1])
    end
  end
.

Fixpoint decode_CThrowingSite (fuel : nat) (d : datum) {struct fuel} : option data_CThrowingSite :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CThrowingSite" [d0; d1; d2; d3] =>
        f_callee_usr <- bytes d0 ;;
        f_callee <- bytes d1 ;;
        f_construct <- bytes d2 ;;
        f_location <- (decode_Location k) d3 ;;
        Some (make_CThrowingSite f_callee_usr f_callee f_construct f_location)
    | _ => None
    end
  end
.

Fixpoint encode_CThrowingSite (fuel : nat) (x : data_CThrowingSite) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CThrowingSite f_callee_usr f_callee f_construct f_location =>
        d0 <- encode_string f_callee_usr ;;
        d1 <- encode_string f_callee ;;
        d2 <- encode_string f_construct ;;
        d3 <- (encode_Location k) f_location ;;
        Some (DRecord "CThrowingSite" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_CPlaceRoot (fuel : nat) (d : datum) {struct fuel} : option data_CPlaceRoot :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CPlaceRoot" [d0; d1; d2] =>
        f_kind <- decode_N d0 ;;
        f_id <- decode_N d1 ;;
        f_version <- decode_N d2 ;;
        Some (make_CPlaceRoot f_kind f_id f_version)
    | _ => None
    end
  end
.

Fixpoint encode_CPlaceRoot (fuel : nat) (x : data_CPlaceRoot) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CPlaceRoot f_kind f_id f_version =>
        d0 <- encode_N f_kind ;;
        d1 <- encode_N f_id ;;
        d2 <- encode_N f_version ;;
        Some (DRecord "CPlaceRoot" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CPlaceStep (fuel : nat) (d : datum) {struct fuel} : option data_CPlaceStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CPlaceStep" [d0; d1; d2] =>
        f_kind <- decode_N d0 ;;
        f_index <- decode_N d1 ;;
        f_symbol <- decode_N d2 ;;
        Some (make_CPlaceStep f_kind f_index f_symbol)
    | _ => None
    end
  end
.

Fixpoint encode_CPlaceStep (fuel : nat) (x : data_CPlaceStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CPlaceStep f_kind f_index f_symbol =>
        d0 <- encode_N f_kind ;;
        d1 <- encode_N f_index ;;
        d2 <- encode_N f_symbol ;;
        Some (DRecord "CPlaceStep" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CPlace (fuel : nat) (d : datum) {struct fuel} : option data_CPlace :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CPlace" [d0; d1; d2] =>
        f_root <- (decode_CPlaceRoot k) d0 ;;
        f_path <- (list_of (decode_CPlaceStep k)) d1 ;;
        f_spelling <- bytes d2 ;;
        Some (make_CPlace f_root f_path f_spelling)
    | _ => None
    end
  end
.

Fixpoint encode_CPlace (fuel : nat) (x : data_CPlace) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CPlace f_root f_path f_spelling =>
        d0 <- (encode_CPlaceRoot k) f_root ;;
        d1 <- (encode_sequence (encode_CPlaceStep k)) f_path ;;
        d2 <- encode_string f_spelling ;;
        Some (DRecord "CPlace" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CPlaceRef (fuel : nat) (d : datum) {struct fuel} : option data_CPlaceRef :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CPlaceRef" [d0; d1] =>
        f_version <- decode_N d0 ;;
        f_place <- (decode_CPlace k) d1 ;;
        Some (make_CPlaceRef f_version f_place)
    | _ => None
    end
  end
.

Fixpoint encode_CPlaceRef (fuel : nat) (x : data_CPlaceRef) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CPlaceRef f_version f_place =>
        d0 <- encode_N f_version ;;
        d1 <- (encode_CPlace k) f_place ;;
        Some (DRecord "CPlaceRef" [d0; d1])
    end
  end
.

Fixpoint decode_CUnsupported (fuel : nat) (d : datum) {struct fuel} : option data_CUnsupported :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CUnsupported" [d0] =>
        f_reason <- bytes d0 ;;
        Some (make_CUnsupported f_reason)
    | _ => None
    end
  end
.

Fixpoint encode_CUnsupported (fuel : nat) (x : data_CUnsupported) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CUnsupported f_reason =>
        d0 <- encode_string f_reason ;;
        Some (DRecord "CUnsupported" [d0])
    end
  end
.

Fixpoint decode_LibraryCall (fuel : nat) (d : datum) {struct fuel} : option data_LibraryCall :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "LibraryCall" [d0; d1; d2] =>
        f_container <- decode_N d0 ;;
        f_operation <- decode_N d1 ;;
        f_projection <- decode_N d2 ;;
        Some (make_LibraryCall f_container f_operation f_projection)
    | _ => None
    end
  end
.

Fixpoint encode_LibraryCall (fuel : nat) (x : data_LibraryCall) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_LibraryCall f_container f_operation f_projection =>
        d0 <- encode_N f_container ;;
        d1 <- encode_N f_operation ;;
        d2 <- encode_N f_projection ;;
        Some (DRecord "LibraryCall" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CAggregate (fuel : nat) (d : datum) {struct fuel} : option data_CAggregate :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CAggregate" [d0] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        Some (make_CAggregate f_operands)
    | _ => None
    end
  end
with decode_CBinary (fuel : nat) (d : datum) {struct fuel} : option data_CBinary :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CBinary" [d0; d1] =>
        f_op <- decode_N d0 ;;
        f_operands <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CBinary f_op f_operands)
    | _ => None
    end
  end
with decode_CCall (fuel : nat) (d : datum) {struct fuel} : option data_CCall :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CCall" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9] =>
        f_callee_usr <- bytes d0 ;;
        f_callee_name <- bytes d1 ;;
        f_arguments <- (list_of (decode_CExpr k)) d2 ;;
        f_effects <- (list_of (decode_CCallEffect k)) d3 ;;
        f_library <- (optional (decode_LibraryCall k)) d4 ;;
        f_validation <- (optional bytes) d5 ;;
        f_default_argument <- bytes d6 ;;
        f_dispatch <- (list_of bytes) d7 ;;
        f_formal_membership <- (optional bytes) d8 ;;
        f_dependent_equality <- boolean d9 ;;
        Some (make_CCall f_callee_usr f_callee_name f_arguments f_effects f_library f_validation f_default_argument f_dispatch f_formal_membership f_dependent_equality)
    | _ => None
    end
  end
with decode_CCaseSplit (fuel : nat) (d : datum) {struct fuel} : option data_CCaseSplit :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CCaseSplit" [d0; d1; d2] =>
        f_marker <- bytes d0 ;;
        f_arms <- (list_of (decode_CCaseArm k)) d1 ;;
        f_operands <- (list_of (decode_CExpr k)) d2 ;;
        Some (make_CCaseSplit f_marker f_arms f_operands)
    | _ => None
    end
  end
with decode_CConditional (fuel : nat) (d : datum) {struct fuel} : option data_CConditional :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CConditional" [d0] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        Some (make_CConditional f_operands)
    | _ => None
    end
  end
with decode_CConnective (fuel : nat) (d : datum) {struct fuel} : option data_CConnective :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CConnective" [d0; d1] =>
        f_kind <- decode_N d0 ;;
        f_operands <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CConnective f_kind f_operands)
    | _ => None
    end
  end
with decode_CConversion (fuel : nat) (d : datum) {struct fuel} : option data_CConversion :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CConversion" [d0; d1; d2; d3] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        f_written <- boolean d1 ;;
        f_stored <- boolean d2 ;;
        f_enumerated <- boolean d3 ;;
        Some (make_CConversion f_operands f_written f_stored f_enumerated)
    | _ => None
    end
  end
with decode_CElement (fuel : nat) (d : datum) {struct fuel} : option data_CElement :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CElement" [d0] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        Some (make_CElement f_operands)
    | _ => None
    end
  end
with decode_CElementBound (fuel : nat) (d : datum) {struct fuel} : option data_CElementBound :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CElementBound" [d0; d1] =>
        f_extent <- (list_of (decode_CExpr k)) d0 ;;
        f_operands <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CElementBound f_extent f_operands)
    | _ => None
    end
  end
with decode_CEntryValue (fuel : nat) (d : datum) {struct fuel} : option data_CEntryValue :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CEntryValue" [d0] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        Some (make_CEntryValue f_operands)
    | _ => None
    end
  end
with decode_CExceptionalEdge (fuel : nat) (d : datum) {struct fuel} : option data_CExceptionalEdge :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CExceptionalEdge" [d0; d1] =>
        f_sites <- (list_of (decode_CThrowingSite k)) d0 ;;
        f_operands <- continuations (decode_CExpr k) d1 ;;
        Some (make_CExceptionalEdge f_sites f_operands)
    | _ => None
    end
  end
with decode_CExceptionalExit (fuel : nat) (d : datum) {struct fuel} : option data_CExceptionalExit :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CExceptionalExit" [d0] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        Some (make_CExceptionalExit f_operands)
    | _ => None
    end
  end
with decode_CExistential (fuel : nat) (d : datum) {struct fuel} : option data_CExistential :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CExistential" [d0; d1] =>
        f_binders <- (list_of (decode_CType k)) d0 ;;
        f_body <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CExistential f_binders f_body)
    | _ => None
    end
  end
with decode_CExpr (fuel : nat) (d : datum) {struct fuel} : option data_CExpr :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CExpr" [d0; d1; d2] =>
        f_f_type <- (decode_CType k) d0 ;;
        f_location <- (decode_Location k) d1 ;;
        f_node <- (decode_CExprNode k) d2 ;;
        Some (make_CExpr f_f_type f_location f_node)
    | _ => None
    end
  end
with decode_CExprNode (fuel : nat) (d : datum) {struct fuel} : option data_CExprNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CParameterRef" _ => option_map choose_CParameterRef (decode_CParameterRef k d)
    | DRecord "CIntLiteral" _ => option_map choose_CIntLiteral (decode_CIntLiteral k d)
    | DRecord "CCall" _ => option_map choose_CCall (decode_CCall k d)
    | DRecord "CBinary" _ => option_map choose_CBinary (decode_CBinary k d)
    | DRecord "CNegation" _ => option_map choose_CNegation (decode_CNegation k d)
    | DRecord "CConditional" _ => option_map choose_CConditional (decode_CConditional k d)
    | DRecord "CPlaceVersion" _ => option_map choose_CPlaceVersion (decode_CPlaceVersion k d)
    | DRecord "CPlaceRef" _ => option_map choose_CPlaceRef (decode_CPlaceRef k d)
    | DRecord "CLoop" _ => option_map choose_CLoop (decode_CLoop k d)
    | DRecord "CIterate" _ => option_map choose_CIterate (decode_CIterate k d)
    | DRecord "CProjection" _ => option_map choose_CProjection (decode_CProjection k d)
    | DRecord "CElement" _ => option_map choose_CElement (decode_CElement k d)
    | DRecord "CFormalEquality" _ => option_map choose_CFormalEquality (decode_CFormalEquality k d)
    | DRecord "CUniversal" _ => option_map choose_CUniversal (decode_CUniversal k d)
    | DRecord "CImplication" _ => option_map choose_CImplication (decode_CImplication k d)
    | DRecord "CConnective" _ => option_map choose_CConnective (decode_CConnective k d)
    | DRecord "CReturnState" _ => option_map choose_CReturnState (decode_CReturnState k d)
    | DRecord "CUnknownVersion" _ => option_map choose_CUnknownVersion (decode_CUnknownVersion k d)
    | DRecord "CElementBound" _ => option_map choose_CElementBound (decode_CElementBound k d)
    | DRecord "CPathContradiction" _ => option_map choose_CPathContradiction (decode_CPathContradiction k d)
    | DRecord "CCaseSplit" _ => option_map choose_CCaseSplit (decode_CCaseSplit k d)
    | DRecord "CCaseBinder" _ => option_map choose_CCaseBinder (decode_CCaseBinder k d)
    | DRecord "CUnsafeRegion" _ => option_map choose_CUnsafeRegion (decode_CUnsafeRegion k d)
    | DRecord "CMinus" _ => option_map choose_CMinus (decode_CMinus k d)
    | DRecord "CConversion" _ => option_map choose_CConversion (decode_CConversion k d)
    | DRecord "CAggregate" _ => option_map choose_CAggregate (decode_CAggregate k d)
    | DRecord "CExceptionalExit" _ => option_map choose_CExceptionalExit (decode_CExceptionalExit k d)
    | DRecord "CExceptionalEdge" _ => option_map choose_CExceptionalEdge (decode_CExceptionalEdge k d)
    | DRecord "CUnsupported" _ => option_map choose_CUnsupported (decode_CUnsupported k d)
    | DRecord "CExistential" _ => option_map choose_CExistential (decode_CExistential k d)
    | DRecord "CInitializedRead" _ => option_map choose_CInitializedRead (decode_CInitializedRead k d)
    | DRecord "CEntryValue" _ => option_map choose_CEntryValue (decode_CEntryValue k d)
    | DRecord "CFloating" _ => option_map choose_CFloating (decode_CFloating k d)
    | _ => None
    end
  end
with decode_CFloating (fuel : nat) (d : datum) {struct fuel} : option data_CFloating :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CFloating" [d0; d1; d2] =>
        f_op <- decode_N d0 ;;
        f_bits <- decode_N d1 ;;
        f_operands <- (list_of (decode_CExpr k)) d2 ;;
        Some (make_CFloating f_op f_bits f_operands)
    | _ => None
    end
  end
with decode_CFormalEquality (fuel : nat) (d : datum) {struct fuel} : option data_CFormalEquality :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CFormalEquality" [d0; d1] =>
        f_operand_type <- (decode_CType k) d0 ;;
        f_operands <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CFormalEquality f_operand_type f_operands)
    | _ => None
    end
  end
with decode_CImplication (fuel : nat) (d : datum) {struct fuel} : option data_CImplication :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CImplication" [d0] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        Some (make_CImplication f_operands)
    | _ => None
    end
  end
with decode_CInitializedRead (fuel : nat) (d : datum) {struct fuel} : option data_CInitializedRead :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CInitializedRead" [d0; d1] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        f_site <- decode_N d1 ;;
        Some (make_CInitializedRead f_operands f_site)
    | _ => None
    end
  end
with decode_CIterate (fuel : nat) (d : datum) {struct fuel} : option data_CIterate :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CIterate" [d0; d1] =>
        f_loop <- decode_N d0 ;;
        f_operands <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CIterate f_loop f_operands)
    | _ => None
    end
  end
with decode_CLoop (fuel : nat) (d : datum) {struct fuel} : option data_CLoop :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CLoop" [d0; d1; d2; d3; d4; d5] =>
        f_loop <- decode_N d0 ;;
        f_heads <- (list_of decode_N) d1 ;;
        f_places <- (list_of (decode_CPlace k)) d2 ;;
        f_invariants <- decode_N d3 ;;
        f_measures <- decode_N d4 ;;
        f_operands <- (list_of (decode_CExpr k)) d5 ;;
        Some (make_CLoop f_loop f_heads f_places f_invariants f_measures f_operands)
    | _ => None
    end
  end
with decode_CMinus (fuel : nat) (d : datum) {struct fuel} : option data_CMinus :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CMinus" [d0] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        Some (make_CMinus f_operands)
    | _ => None
    end
  end
with decode_CNegation (fuel : nat) (d : datum) {struct fuel} : option data_CNegation :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CNegation" [d0] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        Some (make_CNegation f_operands)
    | _ => None
    end
  end
with decode_CPathContradiction (fuel : nat) (d : datum) {struct fuel} : option data_CPathContradiction :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CPathContradiction" [d0; d1] =>
        f_marker <- bytes d0 ;;
        f_operands <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CPathContradiction f_marker f_operands)
    | _ => None
    end
  end
with decode_CPlaceVersion (fuel : nat) (d : datum) {struct fuel} : option data_CPlaceVersion :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CPlaceVersion" [d0; d1; d2; d3] =>
        f_version <- decode_N d0 ;;
        f_place <- (decode_CPlace k) d1 ;;
        f_operands <- (list_of (decode_CExpr k)) d2 ;;
        f_declared <- (decode_CType k) d3 ;;
        Some (make_CPlaceVersion f_version f_place f_operands f_declared)
    | _ => None
    end
  end
with decode_CProjection (fuel : nat) (d : datum) {struct fuel} : option data_CProjection :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CProjection" [d0; d1] =>
        f_index <- decode_N d0 ;;
        f_operands <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CProjection f_index f_operands)
    | _ => None
    end
  end
with decode_CReturnState (fuel : nat) (d : datum) {struct fuel} : option data_CReturnState :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CReturnState" [d0] =>
        f_operands <- (list_of (decode_CExpr k)) d0 ;;
        Some (make_CReturnState f_operands)
    | _ => None
    end
  end
with decode_CUniversal (fuel : nat) (d : datum) {struct fuel} : option data_CUniversal :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CUniversal" [d0; d1] =>
        f_binders <- (list_of (decode_CType k)) d0 ;;
        f_body <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CUniversal f_binders f_body)
    | _ => None
    end
  end
with decode_CUnknownVersion (fuel : nat) (d : datum) {struct fuel} : option data_CUnknownVersion :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CUnknownVersion" [d0; d1; d2; d3; d4] =>
        f_version <- decode_N d0 ;;
        f_place <- (decode_CPlace k) d1 ;;
        f_value_type <- (decode_CType k) d2 ;;
        f_operands <- (list_of (decode_CExpr k)) d3 ;;
        f_confined <- boolean d4 ;;
        Some (make_CUnknownVersion f_version f_place f_value_type f_operands f_confined)
    | _ => None
    end
  end
with decode_CUnsafeRegion (fuel : nat) (d : datum) {struct fuel} : option data_CUnsafeRegion :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CUnsafeRegion" [d0; d1] =>
        f_marker <- bytes d0 ;;
        f_operands <- (list_of (decode_CExpr k)) d1 ;;
        Some (make_CUnsafeRegion f_marker f_operands)
    | _ => None
    end
  end
.

Fixpoint encode_CAggregate (fuel : nat) (x : data_CAggregate) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CAggregate f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CAggregate" [d0])
    end
  end
with encode_CBinary (fuel : nat) (x : data_CBinary) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CBinary f_op f_operands =>
        d0 <- encode_N f_op ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CBinary" [d0; d1])
    end
  end
with encode_CCall (fuel : nat) (x : data_CCall) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CCall f_callee_usr f_callee_name f_arguments f_effects f_library f_validation f_default_argument f_dispatch f_formal_membership f_dependent_equality =>
        d0 <- encode_string f_callee_usr ;;
        d1 <- encode_string f_callee_name ;;
        d2 <- (encode_sequence (encode_CExpr k)) f_arguments ;;
        d3 <- (encode_sequence (encode_CCallEffect k)) f_effects ;;
        d4 <- (encode_optional (encode_LibraryCall k)) f_library ;;
        d5 <- (encode_optional encode_string) f_validation ;;
        d6 <- encode_string f_default_argument ;;
        d7 <- (encode_sequence encode_string) f_dispatch ;;
        d8 <- (encode_optional encode_string) f_formal_membership ;;
        d9 <- encode_bool f_dependent_equality ;;
        Some (DRecord "CCall" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9])
    end
  end
with encode_CCaseSplit (fuel : nat) (x : data_CCaseSplit) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CCaseSplit f_marker f_arms f_operands =>
        d0 <- encode_string f_marker ;;
        d1 <- (encode_sequence (encode_CCaseArm k)) f_arms ;;
        d2 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CCaseSplit" [d0; d1; d2])
    end
  end
with encode_CConditional (fuel : nat) (x : data_CConditional) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CConditional f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CConditional" [d0])
    end
  end
with encode_CConnective (fuel : nat) (x : data_CConnective) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CConnective f_kind f_operands =>
        d0 <- encode_N f_kind ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CConnective" [d0; d1])
    end
  end
with encode_CConversion (fuel : nat) (x : data_CConversion) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CConversion f_operands f_written f_stored f_enumerated =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        d1 <- encode_bool f_written ;;
        d2 <- encode_bool f_stored ;;
        d3 <- encode_bool f_enumerated ;;
        Some (DRecord "CConversion" [d0; d1; d2; d3])
    end
  end
with encode_CElement (fuel : nat) (x : data_CElement) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CElement f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CElement" [d0])
    end
  end
with encode_CElementBound (fuel : nat) (x : data_CElementBound) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CElementBound f_extent f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_extent ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CElementBound" [d0; d1])
    end
  end
with encode_CEntryValue (fuel : nat) (x : data_CEntryValue) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CEntryValue f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CEntryValue" [d0])
    end
  end
with encode_CExceptionalEdge (fuel : nat) (x : data_CExceptionalEdge) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CExceptionalEdge f_sites f_operands =>
        d0 <- (encode_sequence (encode_CThrowingSite k)) f_sites ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CExceptionalEdge" [d0; d1])
    end
  end
with encode_CExceptionalExit (fuel : nat) (x : data_CExceptionalExit) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CExceptionalExit f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CExceptionalExit" [d0])
    end
  end
with encode_CExistential (fuel : nat) (x : data_CExistential) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CExistential f_binders f_body =>
        d0 <- (encode_sequence (encode_CType k)) f_binders ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_body ;;
        Some (DRecord "CExistential" [d0; d1])
    end
  end
with encode_CExpr (fuel : nat) (x : data_CExpr) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CExpr f_f_type f_location f_node =>
        d0 <- (encode_CType k) f_f_type ;;
        d1 <- (encode_Location k) f_location ;;
        d2 <- (encode_CExprNode k) f_node ;;
        Some (DRecord "CExpr" [d0; d1; d2])
    end
  end
with encode_CExprNode (fuel : nat) (x : data_CExprNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_CParameterRef a => encode_CParameterRef k a
    | choose_CIntLiteral a => encode_CIntLiteral k a
    | choose_CCall a => encode_CCall k a
    | choose_CBinary a => encode_CBinary k a
    | choose_CNegation a => encode_CNegation k a
    | choose_CConditional a => encode_CConditional k a
    | choose_CPlaceVersion a => encode_CPlaceVersion k a
    | choose_CPlaceRef a => encode_CPlaceRef k a
    | choose_CLoop a => encode_CLoop k a
    | choose_CIterate a => encode_CIterate k a
    | choose_CProjection a => encode_CProjection k a
    | choose_CElement a => encode_CElement k a
    | choose_CFormalEquality a => encode_CFormalEquality k a
    | choose_CUniversal a => encode_CUniversal k a
    | choose_CImplication a => encode_CImplication k a
    | choose_CConnective a => encode_CConnective k a
    | choose_CReturnState a => encode_CReturnState k a
    | choose_CUnknownVersion a => encode_CUnknownVersion k a
    | choose_CElementBound a => encode_CElementBound k a
    | choose_CPathContradiction a => encode_CPathContradiction k a
    | choose_CCaseSplit a => encode_CCaseSplit k a
    | choose_CCaseBinder a => encode_CCaseBinder k a
    | choose_CUnsafeRegion a => encode_CUnsafeRegion k a
    | choose_CMinus a => encode_CMinus k a
    | choose_CConversion a => encode_CConversion k a
    | choose_CAggregate a => encode_CAggregate k a
    | choose_CExceptionalExit a => encode_CExceptionalExit k a
    | choose_CExceptionalEdge a => encode_CExceptionalEdge k a
    | choose_CUnsupported a => encode_CUnsupported k a
    | choose_CExistential a => encode_CExistential k a
    | choose_CInitializedRead a => encode_CInitializedRead k a
    | choose_CEntryValue a => encode_CEntryValue k a
    | choose_CFloating a => encode_CFloating k a
    end
  end
with encode_CFloating (fuel : nat) (x : data_CFloating) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CFloating f_op f_bits f_operands =>
        d0 <- encode_N f_op ;;
        d1 <- encode_N f_bits ;;
        d2 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CFloating" [d0; d1; d2])
    end
  end
with encode_CFormalEquality (fuel : nat) (x : data_CFormalEquality) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CFormalEquality f_operand_type f_operands =>
        d0 <- (encode_CType k) f_operand_type ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CFormalEquality" [d0; d1])
    end
  end
with encode_CImplication (fuel : nat) (x : data_CImplication) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CImplication f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CImplication" [d0])
    end
  end
with encode_CInitializedRead (fuel : nat) (x : data_CInitializedRead) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CInitializedRead f_operands f_site =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        d1 <- encode_N f_site ;;
        Some (DRecord "CInitializedRead" [d0; d1])
    end
  end
with encode_CIterate (fuel : nat) (x : data_CIterate) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CIterate f_loop f_operands =>
        d0 <- encode_N f_loop ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CIterate" [d0; d1])
    end
  end
with encode_CLoop (fuel : nat) (x : data_CLoop) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CLoop f_loop f_heads f_places f_invariants f_measures f_operands =>
        d0 <- encode_N f_loop ;;
        d1 <- (encode_sequence encode_N) f_heads ;;
        d2 <- (encode_sequence (encode_CPlace k)) f_places ;;
        d3 <- encode_N f_invariants ;;
        d4 <- encode_N f_measures ;;
        d5 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CLoop" [d0; d1; d2; d3; d4; d5])
    end
  end
with encode_CMinus (fuel : nat) (x : data_CMinus) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CMinus f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CMinus" [d0])
    end
  end
with encode_CNegation (fuel : nat) (x : data_CNegation) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CNegation f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CNegation" [d0])
    end
  end
with encode_CPathContradiction (fuel : nat) (x : data_CPathContradiction) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CPathContradiction f_marker f_operands =>
        d0 <- encode_string f_marker ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CPathContradiction" [d0; d1])
    end
  end
with encode_CPlaceVersion (fuel : nat) (x : data_CPlaceVersion) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CPlaceVersion f_version f_place f_operands f_declared =>
        d0 <- encode_N f_version ;;
        d1 <- (encode_CPlace k) f_place ;;
        d2 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        d3 <- (encode_CType k) f_declared ;;
        Some (DRecord "CPlaceVersion" [d0; d1; d2; d3])
    end
  end
with encode_CProjection (fuel : nat) (x : data_CProjection) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CProjection f_index f_operands =>
        d0 <- encode_N f_index ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CProjection" [d0; d1])
    end
  end
with encode_CReturnState (fuel : nat) (x : data_CReturnState) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CReturnState f_operands =>
        d0 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CReturnState" [d0])
    end
  end
with encode_CUniversal (fuel : nat) (x : data_CUniversal) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CUniversal f_binders f_body =>
        d0 <- (encode_sequence (encode_CType k)) f_binders ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_body ;;
        Some (DRecord "CUniversal" [d0; d1])
    end
  end
with encode_CUnknownVersion (fuel : nat) (x : data_CUnknownVersion) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CUnknownVersion f_version f_place f_value_type f_operands f_confined =>
        d0 <- encode_N f_version ;;
        d1 <- (encode_CPlace k) f_place ;;
        d2 <- (encode_CType k) f_value_type ;;
        d3 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        d4 <- encode_bool f_confined ;;
        Some (DRecord "CUnknownVersion" [d0; d1; d2; d3; d4])
    end
  end
with encode_CUnsafeRegion (fuel : nat) (x : data_CUnsafeRegion) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CUnsafeRegion f_marker f_operands =>
        d0 <- encode_string f_marker ;;
        d1 <- (encode_sequence (encode_CExpr k)) f_operands ;;
        Some (DRecord "CUnsafeRegion" [d0; d1])
    end
  end
.

Fixpoint decode_CCapability (fuel : nat) (d : datum) {struct fuel} : option data_CCapability :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CCapability" [d0; d1; d2; d3; d4] =>
        f_kind <- decode_N d0 ;;
        f_pointer <- (decode_CPlace k) d1 ;;
        f_extent <- (list_of (decode_CExpr k)) d2 ;;
        f_nullable <- boolean d3 ;;
        f_location <- (decode_Location k) d4 ;;
        Some (make_CCapability f_kind f_pointer f_extent f_nullable f_location)
    | _ => None
    end
  end
.

Fixpoint encode_CCapability (fuel : nat) (x : data_CCapability) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CCapability f_kind f_pointer f_extent f_nullable f_location =>
        d0 <- encode_N f_kind ;;
        d1 <- (encode_CPlace k) f_pointer ;;
        d2 <- (encode_sequence (encode_CExpr k)) f_extent ;;
        d3 <- encode_bool f_nullable ;;
        d4 <- (encode_Location k) f_location ;;
        Some (DRecord "CCapability" [d0; d1; d2; d3; d4])
    end
  end
.

Fixpoint decode_CParameter (fuel : nat) (d : datum) {struct fuel} : option data_CParameter :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CParameter" [d0; d1; d2] =>
        f_name <- bytes d0 ;;
        f_f_type <- (decode_CType k) d1 ;;
        f_passing <- decode_N d2 ;;
        Some (make_CParameter f_name f_f_type f_passing)
    | _ => None
    end
  end
.

Fixpoint encode_CParameter (fuel : nat) (x : data_CParameter) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CParameter f_name f_f_type f_passing =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_CType k) f_f_type ;;
        d2 <- encode_N f_passing ;;
        Some (DRecord "CParameter" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CTemplateArgument (fuel : nat) (d : datum) {struct fuel} : option data_CTemplateArgument :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CTemplateArgument" [d0; d1; d2] =>
        f_kind <- decode_N d0 ;;
        f_integral <- integer d1 ;;
        f_spelling <- bytes d2 ;;
        Some (make_CTemplateArgument f_kind f_integral f_spelling)
    | _ => None
    end
  end
.

Fixpoint encode_CTemplateArgument (fuel : nat) (x : data_CTemplateArgument) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CTemplateArgument f_kind f_integral f_spelling =>
        d0 <- encode_N f_kind ;;
        d1 <- encode_Z f_integral ;;
        d2 <- encode_string f_spelling ;;
        Some (DRecord "CTemplateArgument" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CDiagnostic (fuel : nat) (d : datum) {struct fuel} : option data_CDiagnostic :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CDiagnostic" [d0; d1; d2; d3] =>
        f_severity <- decode_N d0 ;;
        f_category <- decode_N d1 ;;
        f_message <- bytes d2 ;;
        f_location <- (decode_Location k) d3 ;;
        Some (make_CDiagnostic f_severity f_category f_message f_location)
    | _ => None
    end
  end
.

Fixpoint encode_CDiagnostic (fuel : nat) (x : data_CDiagnostic) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CDiagnostic f_severity f_category f_message f_location =>
        d0 <- encode_N f_severity ;;
        d1 <- encode_N f_category ;;
        d2 <- encode_string f_message ;;
        d3 <- (encode_Location k) f_location ;;
        Some (DRecord "CDiagnostic" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_COverride (fuel : nat) (d : datum) {struct fuel} : option data_COverride :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "COverride" [d0; d1; d2; d3] =>
        f_usr <- bytes d0 ;;
        f_qualified_name <- bytes d1 ;;
        f_location <- (decode_Location k) d2 ;;
        f_overridden <- (list_of bytes) d3 ;;
        Some (make_COverride f_usr f_qualified_name f_location f_overridden)
    | _ => None
    end
  end
.

Fixpoint encode_COverride (fuel : nat) (x : data_COverride) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_COverride f_usr f_qualified_name f_location f_overridden =>
        d0 <- encode_string f_usr ;;
        d1 <- encode_string f_qualified_name ;;
        d2 <- (encode_Location k) f_location ;;
        d3 <- (encode_sequence encode_string) f_overridden ;;
        Some (DRecord "COverride" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_CDispatch (fuel : nat) (d : datum) {struct fuel} : option data_CDispatch :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CDispatch" [d0; d1; d2; d3] =>
        f_f_abstract <- boolean d0 ;;
        f_overridden <- (list_of bytes) d1 ;;
        f_receiver <- decode_N d2 ;;
        f_receiver_maps <- (list_of (optional (list_of decode_N))) d3 ;;
        Some (make_CDispatch f_f_abstract f_overridden f_receiver f_receiver_maps)
    | _ => None
    end
  end
.

Fixpoint encode_CDispatch (fuel : nat) (x : data_CDispatch) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CDispatch f_f_abstract f_overridden f_receiver f_receiver_maps =>
        d0 <- encode_bool f_f_abstract ;;
        d1 <- (encode_sequence encode_string) f_overridden ;;
        d2 <- encode_N f_receiver ;;
        d3 <- (encode_sequence (encode_optional (encode_sequence encode_N))) f_receiver_maps ;;
        Some (DRecord "CDispatch" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_CExposedCall (fuel : nat) (d : datum) {struct fuel} : option data_CExposedCall :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CExposedCall" [d0; d1; d2; d3; d4; d5; d6] =>
        f_callee_usr <- bytes d0 ;;
        f_callee <- bytes d1 ;;
        f_local <- bytes d2 ;;
        f_location <- (decode_Location k) d3 ;;
        f_construct <- bytes d4 ;;
        f_try_line <- decode_N d5 ;;
        f_initialized <- bytes d6 ;;
        Some (make_CExposedCall f_callee_usr f_callee f_local f_location f_construct f_try_line f_initialized)
    | _ => None
    end
  end
.

Fixpoint encode_CExposedCall (fuel : nat) (x : data_CExposedCall) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CExposedCall f_callee_usr f_callee f_local f_location f_construct f_try_line f_initialized =>
        d0 <- encode_string f_callee_usr ;;
        d1 <- encode_string f_callee ;;
        d2 <- encode_string f_local ;;
        d3 <- (encode_Location k) f_location ;;
        d4 <- encode_string f_construct ;;
        d5 <- encode_N f_try_line ;;
        d6 <- encode_string f_initialized ;;
        Some (DRecord "CExposedCall" [d0; d1; d2; d3; d4; d5; d6])
    end
  end
.

Fixpoint decode_CGhostCall (fuel : nat) (d : datum) {struct fuel} : option data_CGhostCall :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CGhostCall" [d0; d1; d2; d3] =>
        f_callee_usr <- bytes d0 ;;
        f_callee <- bytes d1 ;;
        f_ghost <- bytes d2 ;;
        f_location <- (decode_Location k) d3 ;;
        Some (make_CGhostCall f_callee_usr f_callee f_ghost f_location)
    | _ => None
    end
  end
.

Fixpoint encode_CGhostCall (fuel : nat) (x : data_CGhostCall) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CGhostCall f_callee_usr f_callee f_ghost f_location =>
        d0 <- encode_string f_callee_usr ;;
        d1 <- encode_string f_callee ;;
        d2 <- encode_string f_ghost ;;
        d3 <- (encode_Location k) f_location ;;
        Some (DRecord "CGhostCall" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_CGhostError (fuel : nat) (d : datum) {struct fuel} : option data_CGhostError :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CGhostError" [d0; d1; d2] =>
        f_message <- bytes d0 ;;
        f_note <- bytes d1 ;;
        f_location <- (decode_Location k) d2 ;;
        Some (make_CGhostError f_message f_note f_location)
    | _ => None
    end
  end
.

Fixpoint encode_CGhostError (fuel : nat) (x : data_CGhostError) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CGhostError f_message f_note f_location =>
        d0 <- encode_string f_message ;;
        d1 <- encode_string f_note ;;
        d2 <- (encode_Location k) f_location ;;
        Some (DRecord "CGhostError" [d0; d1; d2])
    end
  end
.

Fixpoint decode_CSplitSubject (fuel : nat) (d : datum) {struct fuel} : option data_CSplitSubject :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CSplitSubject" [d0; d1] =>
        f_marker <- bytes d0 ;;
        f_f_type <- (decode_CType k) d1 ;;
        Some (make_CSplitSubject f_marker f_f_type)
    | _ => None
    end
  end
.

Fixpoint encode_CSplitSubject (fuel : nat) (x : data_CSplitSubject) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CSplitSubject f_marker f_f_type =>
        d0 <- encode_string f_marker ;;
        d1 <- (encode_CType k) f_f_type ;;
        Some (DRecord "CSplitSubject" [d0; d1])
    end
  end
.

Fixpoint decode_CFunction (fuel : nat) (d : datum) {struct fuel} : option data_CFunction :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CFunction" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15; d16; d17; d18; d19; d20; d21; d22; d23; d24; d25; d26; d27; d28; d29; d30; d31; d32; d33; d34; d35; d36] =>
        f_usr <- bytes d0 ;;
        f_name <- bytes d1 ;;
        f_qualified_name <- bytes d2 ;;
        f_parameters <- (list_of (decode_CParameter k)) d3 ;;
        f_result <- (decode_CType k) d4 ;;
        f_location <- (decode_Location k) d5 ;;
        f_has_body <- boolean d6 ;;
        f_analysis_offset <- decode_N d7 ;;
        f_external_linkage <- boolean d8 ;;
        f_linkage_name <- bytes d9 ;;
        f_vague_linkage <- boolean d10 ;;
        f_primary_usr <- bytes d11 ;;
        f_template_arguments <- (list_of (decode_CTemplateArgument k)) d12 ;;
        f_returned_value <- (optional (decode_CExpr k)) d13 ;;
        f_capabilities <- (list_of (decode_CCapability k)) d14 ;;
        f_body_rejection <- (optional bytes) d15 ;;
        f_written_effect <- (optional bytes) d16 ;;
        f_hidden_state <- (optional bytes) d17 ;;
        f_member_rejection <- (optional bytes) d18 ;;
        f_dispatch <- (optional (decode_CDispatch k)) d19 ;;
        f_constructed <- (optional decode_N) d20 ;;
        f_object_premises <- (list_of (decode_CExpr k)) d21 ;;
        f_destructed <- (optional decode_N) d22 ;;
        f_exposed_calls <- (list_of (decode_CExposedCall k)) d23 ;;
        f_unsafe_throwing <- (list_of (decode_CExposedCall k)) d24 ;;
        f_throwing_sites <- (list_of (decode_CExposedCall k)) d25 ;;
        f_initialized_members <- (list_of boolean) d26 ;;
        f_loop_invariants <- (list_of bytes) d27 ;;
        f_path_contradictions <- (list_of bytes) d28 ;;
        f_path_splits <- (list_of (decode_CSplitSubject k)) d29 ;;
        f_unsafe_regions <- (list_of bytes) d30 ;;
        f_ghost_errors <- (list_of (decode_CGhostError k)) d31 ;;
        f_ghost_calls <- (list_of (decode_CGhostCall k)) d32 ;;
        f_library_models <- (list_of decode_N) d33 ;;
        f_resource_program <- boolean d34 ;;
        f_resource_refusal <- boolean d35 ;;
        f_abi_snapshot <- (optional (list_of bytes)) d36 ;;
        Some (make_CFunction f_usr f_name f_qualified_name f_parameters f_result f_location f_has_body f_analysis_offset f_external_linkage f_linkage_name f_vague_linkage f_primary_usr f_template_arguments f_returned_value f_capabilities f_body_rejection f_written_effect f_hidden_state f_member_rejection f_dispatch f_constructed f_object_premises f_destructed f_exposed_calls f_unsafe_throwing f_throwing_sites f_initialized_members f_loop_invariants f_path_contradictions f_path_splits f_unsafe_regions f_ghost_errors f_ghost_calls f_library_models f_resource_program f_resource_refusal f_abi_snapshot)
    | _ => None
    end
  end
.

Fixpoint encode_CFunction (fuel : nat) (x : data_CFunction) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CFunction f_usr f_name f_qualified_name f_parameters f_result f_location f_has_body f_analysis_offset f_external_linkage f_linkage_name f_vague_linkage f_primary_usr f_template_arguments f_returned_value f_capabilities f_body_rejection f_written_effect f_hidden_state f_member_rejection f_dispatch f_constructed f_object_premises f_destructed f_exposed_calls f_unsafe_throwing f_throwing_sites f_initialized_members f_loop_invariants f_path_contradictions f_path_splits f_unsafe_regions f_ghost_errors f_ghost_calls f_library_models f_resource_program f_resource_refusal f_abi_snapshot =>
        d0 <- encode_string f_usr ;;
        d1 <- encode_string f_name ;;
        d2 <- encode_string f_qualified_name ;;
        d3 <- (encode_sequence (encode_CParameter k)) f_parameters ;;
        d4 <- (encode_CType k) f_result ;;
        d5 <- (encode_Location k) f_location ;;
        d6 <- encode_bool f_has_body ;;
        d7 <- encode_N f_analysis_offset ;;
        d8 <- encode_bool f_external_linkage ;;
        d9 <- encode_string f_linkage_name ;;
        d10 <- encode_bool f_vague_linkage ;;
        d11 <- encode_string f_primary_usr ;;
        d12 <- (encode_sequence (encode_CTemplateArgument k)) f_template_arguments ;;
        d13 <- (encode_optional (encode_CExpr k)) f_returned_value ;;
        d14 <- (encode_sequence (encode_CCapability k)) f_capabilities ;;
        d15 <- (encode_optional encode_string) f_body_rejection ;;
        d16 <- (encode_optional encode_string) f_written_effect ;;
        d17 <- (encode_optional encode_string) f_hidden_state ;;
        d18 <- (encode_optional encode_string) f_member_rejection ;;
        d19 <- (encode_optional (encode_CDispatch k)) f_dispatch ;;
        d20 <- (encode_optional encode_N) f_constructed ;;
        d21 <- (encode_sequence (encode_CExpr k)) f_object_premises ;;
        d22 <- (encode_optional encode_N) f_destructed ;;
        d23 <- (encode_sequence (encode_CExposedCall k)) f_exposed_calls ;;
        d24 <- (encode_sequence (encode_CExposedCall k)) f_unsafe_throwing ;;
        d25 <- (encode_sequence (encode_CExposedCall k)) f_throwing_sites ;;
        d26 <- (encode_sequence encode_bool) f_initialized_members ;;
        d27 <- (encode_sequence encode_string) f_loop_invariants ;;
        d28 <- (encode_sequence encode_string) f_path_contradictions ;;
        d29 <- (encode_sequence (encode_CSplitSubject k)) f_path_splits ;;
        d30 <- (encode_sequence encode_string) f_unsafe_regions ;;
        d31 <- (encode_sequence (encode_CGhostError k)) f_ghost_errors ;;
        d32 <- (encode_sequence (encode_CGhostCall k)) f_ghost_calls ;;
        d33 <- (encode_sequence encode_N) f_library_models ;;
        d34 <- encode_bool f_resource_program ;;
        d35 <- encode_bool f_resource_refusal ;;
        d36 <- (encode_optional (encode_sequence encode_string)) f_abi_snapshot ;;
        Some (DRecord "CFunction" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15; d16; d17; d18; d19; d20; d21; d22; d23; d24; d25; d26; d27; d28; d29; d30; d31; d32; d33; d34; d35; d36])
    end
  end
.

Fixpoint decode_CTranslationUnit (fuel : nat) (d : datum) {struct fuel} : option data_CTranslationUnit :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "CTranslationUnit" [d0; d1; d2; d3; d4; d5] =>
        f_functions <- (list_of (decode_CFunction k)) d0 ;;
        f_overrides <- (list_of (decode_COverride k)) d1 ;;
        f_diagnostics <- (list_of (decode_CDiagnostic k)) d2 ;;
        f_has_errors <- boolean d3 ;;
        f_target <- bytes d4 ;;
        f_abi_runtime_digest <- bytes d5 ;;
        Some (make_CTranslationUnit f_functions f_overrides f_diagnostics f_has_errors f_target f_abi_runtime_digest)
    | _ => None
    end
  end
.

Fixpoint encode_CTranslationUnit (fuel : nat) (x : data_CTranslationUnit) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_CTranslationUnit f_functions f_overrides f_diagnostics f_has_errors f_target f_abi_runtime_digest =>
        d0 <- (encode_sequence (encode_CFunction k)) f_functions ;;
        d1 <- (encode_sequence (encode_COverride k)) f_overrides ;;
        d2 <- (encode_sequence (encode_CDiagnostic k)) f_diagnostics ;;
        d3 <- encode_bool f_has_errors ;;
        d4 <- encode_string f_target ;;
        d5 <- encode_string f_abi_runtime_digest ;;
        Some (DRecord "CTranslationUnit" [d0; d1; d2; d3; d4; d5])
    end
  end
.

Fixpoint decode_ByteSpan (fuel : nat) (d : datum) {struct fuel} : option data_ByteSpan :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "ByteSpan" [d0; d1] =>
        f_offset <- decode_N d0 ;;
        f_length <- decode_N d1 ;;
        Some (make_ByteSpan f_offset f_length)
    | _ => None
    end
  end
.

Fixpoint encode_ByteSpan (fuel : nat) (x : data_ByteSpan) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_ByteSpan f_offset f_length =>
        d0 <- encode_N f_offset ;;
        d1 <- encode_N f_length ;;
        Some (DRecord "ByteSpan" [d0; d1])
    end
  end
.

Fixpoint decode_Range (fuel : nat) (d : datum) {struct fuel} : option data_Range :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "Range" [d0; d1] =>
        f_begin <- (decode_Location k) d0 ;;
        f_span <- (decode_ByteSpan k) d1 ;;
        Some (make_Range f_begin f_span)
    | _ => None
    end
  end
.

Fixpoint encode_Range (fuel : nat) (x : data_Range) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_Range f_begin f_span =>
        d0 <- (encode_Location k) f_begin ;;
        d1 <- (encode_ByteSpan k) f_span ;;
        Some (DRecord "Range" [d0; d1])
    end
  end
.

Fixpoint decode_VInt (fuel : nat) (d : datum) {struct fuel} : option data_VInt :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VInt" [d0; d1] =>
        f_width <- decode_N d0 ;;
        f_is_signed <- boolean d1 ;;
        Some (make_VInt f_width f_is_signed)
    | _ => None
    end
  end
.

Fixpoint encode_VInt (fuel : nat) (x : data_VInt) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VInt f_width f_is_signed =>
        d0 <- encode_N f_width ;;
        d1 <- encode_bool f_is_signed ;;
        Some (DRecord "VInt" [d0; d1])
    end
  end
.

Fixpoint decode_VBool (fuel : nat) (d : datum) {struct fuel} : option data_VBool :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VBool" [] =>
        Some (make_VBool)
    | _ => None
    end
  end
.

Fixpoint encode_VBool (fuel : nat) (x : data_VBool) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VBool =>
        Some (DRecord "VBool" [])
    end
  end
.

Fixpoint decode_VProp (fuel : nat) (d : datum) {struct fuel} : option data_VProp :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VProp" [] =>
        Some (make_VProp)
    | _ => None
    end
  end
.

Fixpoint encode_VProp (fuel : nat) (x : data_VProp) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VProp =>
        Some (DRecord "VProp" [])
    end
  end
.

Fixpoint decode_VVoid (fuel : nat) (d : datum) {struct fuel} : option data_VVoid :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VVoid" [] =>
        Some (make_VVoid)
    | _ => None
    end
  end
.

Fixpoint encode_VVoid (fuel : nat) (x : data_VVoid) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VVoid =>
        Some (DRecord "VVoid" [])
    end
  end
.

Fixpoint decode_VFloat (fuel : nat) (d : datum) {struct fuel} : option data_VFloat :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VFloat" [d0] =>
        f_width <- decode_N d0 ;;
        Some (make_VFloat f_width)
    | _ => None
    end
  end
.

Fixpoint encode_VFloat (fuel : nat) (x : data_VFloat) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VFloat f_width =>
        d0 <- encode_N f_width ;;
        Some (DRecord "VFloat" [d0])
    end
  end
.

Fixpoint decode_VRefinement (fuel : nat) (d : datum) {struct fuel} : option data_VRefinement :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VRefinement" [d0; d1; d2; d3] =>
        f_name <- bytes d0 ;;
        f_arguments <- (list_of integer) d1 ;;
        f_f_identity <- bytes d2 ;;
        bindings <- decode_bindings f_arguments d3 ;;
        Some (make_VRefinement f_name f_arguments f_f_identity bindings)
    | _ => None
    end
  end
.

Fixpoint encode_VRefinement (fuel : nat) (x : data_VRefinement) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VRefinement f_name f_arguments f_f_identity bindings =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_sequence encode_Z) f_arguments ;;
        d2 <- encode_string f_f_identity ;;
        d3 <- encode_sequence encode_BoundIndex bindings ;;
        Some (DRecord "VRefinement" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_VEnumerator (fuel : nat) (d : datum) {struct fuel} : option data_VEnumerator :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VEnumerator" [d0; d1] =>
        f_name <- bytes d0 ;;
        f_value <- integer d1 ;;
        Some (make_VEnumerator f_name f_value)
    | _ => None
    end
  end
.

Fixpoint encode_VEnumerator (fuel : nat) (x : data_VEnumerator) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VEnumerator f_name f_value =>
        d0 <- encode_string f_name ;;
        d1 <- encode_Z f_value ;;
        Some (DRecord "VEnumerator" [d0; d1])
    end
  end
.

Fixpoint decode_VRepresentation (fuel : nat) (d : datum) {struct fuel} : option data_VRepresentation :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VRepresentation" [d0; d1; d2; d3; d4; d5] =>
        f_f_identity <- bytes d0 ;;
        f_name <- bytes d1 ;;
        f_enumerators <- (list_of (decode_VEnumerator k)) d2 ;;
        f_kind <- decode_N d3 ;;
        f_components <- (list_of (decode_Component k)) d4 ;;
        f_rejection <- bytes d5 ;;
        Some (make_VRepresentation f_f_identity f_name f_enumerators f_kind f_components f_rejection)
    | _ => None
    end
  end
.

Fixpoint encode_VRepresentation (fuel : nat) (x : data_VRepresentation) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VRepresentation f_f_identity f_name f_enumerators f_kind f_components f_rejection =>
        d0 <- encode_string f_f_identity ;;
        d1 <- encode_string f_name ;;
        d2 <- (encode_sequence (encode_VEnumerator k)) f_enumerators ;;
        d3 <- encode_N f_kind ;;
        d4 <- (encode_sequence (encode_Component k)) f_components ;;
        d5 <- encode_string f_rejection ;;
        Some (DRecord "VRepresentation" [d0; d1; d2; d3; d4; d5])
    end
  end
.

Fixpoint decode_VType (fuel : nat) (d : datum) {struct fuel} : option data_VType :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VType" [d0; d1; d2] =>
        f_node <- (decode_VTypeNode k) d0 ;;
        f_refinements <- (list_of (decode_VRefinement k)) d1 ;;
        f_representation <- (decode_VRepresentation k) d2 ;;
        Some (make_VType f_node f_refinements f_representation)
    | _ => None
    end
  end
with decode_VTypeNode (fuel : nat) (d : datum) {struct fuel} : option data_VTypeNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VInt" _ => option_map choose_VInt (decode_VInt k d)
    | DRecord "VBool" _ => option_map choose_VBool (decode_VBool k d)
    | DRecord "VProp" _ => option_map choose_VProp (decode_VProp k d)
    | DRecord "VVoid" _ => option_map choose_VVoid (decode_VVoid k d)
    | DRecord "VFloat" _ => option_map choose_VFloat (decode_VFloat k d)
    | DRecord "VValue" _ => option_map choose_VValue (decode_VValue k d)
    | _ => None
    end
  end
with decode_VValue (fuel : nat) (d : datum) {struct fuel} : option data_VValue :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VValue" [d0] =>
        f_projections <- (list_of (decode_VType k)) d0 ;;
        Some (make_VValue f_projections)
    | _ => None
    end
  end
.

Fixpoint encode_VType (fuel : nat) (x : data_VType) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VType f_node f_refinements f_representation =>
        d0 <- (encode_VTypeNode k) f_node ;;
        d1 <- (encode_sequence (encode_VRefinement k)) f_refinements ;;
        d2 <- (encode_VRepresentation k) f_representation ;;
        Some (DRecord "VType" [d0; d1; d2])
    end
  end
with encode_VTypeNode (fuel : nat) (x : data_VTypeNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_VInt a => encode_VInt k a
    | choose_VBool a => encode_VBool k a
    | choose_VProp a => encode_VProp k a
    | choose_VVoid a => encode_VVoid k a
    | choose_VFloat a => encode_VFloat k a
    | choose_VValue a => encode_VValue k a
    end
  end
with encode_VValue (fuel : nat) (x : data_VValue) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VValue f_projections =>
        d0 <- (encode_sequence (encode_VType k)) f_projections ;;
        Some (DRecord "VValue" [d0])
    end
  end
.

Fixpoint decode_VPlaceRoot (fuel : nat) (d : datum) {struct fuel} : option data_VPlaceRoot :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VPlaceRoot" [d0; d1; d2] =>
        f_kind <- decode_N d0 ;;
        f_id <- decode_N d1 ;;
        f_version <- decode_N d2 ;;
        Some (make_VPlaceRoot f_kind f_id f_version)
    | _ => None
    end
  end
.

Fixpoint encode_VPlaceRoot (fuel : nat) (x : data_VPlaceRoot) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VPlaceRoot f_kind f_id f_version =>
        d0 <- encode_N f_kind ;;
        d1 <- encode_N f_id ;;
        d2 <- encode_N f_version ;;
        Some (DRecord "VPlaceRoot" [d0; d1; d2])
    end
  end
.

Fixpoint decode_VPlaceStep (fuel : nat) (d : datum) {struct fuel} : option data_VPlaceStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VPlaceStep" [d0; d1; d2] =>
        f_kind <- decode_N d0 ;;
        f_index <- decode_N d1 ;;
        f_symbol <- decode_N d2 ;;
        Some (make_VPlaceStep f_kind f_index f_symbol)
    | _ => None
    end
  end
.

Fixpoint encode_VPlaceStep (fuel : nat) (x : data_VPlaceStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VPlaceStep f_kind f_index f_symbol =>
        d0 <- encode_N f_kind ;;
        d1 <- encode_N f_index ;;
        d2 <- encode_N f_symbol ;;
        Some (DRecord "VPlaceStep" [d0; d1; d2])
    end
  end
.

Fixpoint decode_VPlace (fuel : nat) (d : datum) {struct fuel} : option data_VPlace :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VPlace" [d0; d1; d2] =>
        f_root <- (decode_VPlaceRoot k) d0 ;;
        f_path <- (list_of (decode_VPlaceStep k)) d1 ;;
        f_spelling <- bytes d2 ;;
        Some (make_VPlace f_root f_path f_spelling)
    | _ => None
    end
  end
.

Fixpoint encode_VPlace (fuel : nat) (x : data_VPlace) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VPlace f_root f_path f_spelling =>
        d0 <- (encode_VPlaceRoot k) f_root ;;
        d1 <- (encode_sequence (encode_VPlaceStep k)) f_path ;;
        d2 <- encode_string f_spelling ;;
        Some (DRecord "VPlace" [d0; d1; d2])
    end
  end
.

Fixpoint decode_VParameter (fuel : nat) (d : datum) {struct fuel} : option data_VParameter :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VParameter" [d0; d1; d2] =>
        f_name <- bytes d0 ;;
        f_f_type <- (decode_VType k) d1 ;;
        f_passing <- decode_N d2 ;;
        Some (make_VParameter f_name f_f_type f_passing)
    | _ => None
    end
  end
.

Fixpoint encode_VParameter (fuel : nat) (x : data_VParameter) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VParameter f_name f_f_type f_passing =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_VType k) f_f_type ;;
        d2 <- encode_N f_passing ;;
        Some (DRecord "VParameter" [d0; d1; d2])
    end
  end
.

Fixpoint decode_VParameterRef (fuel : nat) (d : datum) {struct fuel} : option data_VParameterRef :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VParameterRef" [d0; d1] =>
        f_parameter <- decode_N d0 ;;
        f_name <- bytes d1 ;;
        Some (make_VParameterRef f_parameter f_name)
    | _ => None
    end
  end
.

Fixpoint encode_VParameterRef (fuel : nat) (x : data_VParameterRef) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VParameterRef f_parameter f_name =>
        d0 <- encode_N f_parameter ;;
        d1 <- encode_string f_name ;;
        Some (DRecord "VParameterRef" [d0; d1])
    end
  end
.

Fixpoint decode_VIntLiteral (fuel : nat) (d : datum) {struct fuel} : option data_VIntLiteral :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VIntLiteral" [d0] =>
        f_value <- integer d0 ;;
        Some (make_VIntLiteral f_value)
    | _ => None
    end
  end
.

Fixpoint encode_VIntLiteral (fuel : nat) (x : data_VIntLiteral) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VIntLiteral f_value =>
        d0 <- encode_Z f_value ;;
        Some (DRecord "VIntLiteral" [d0])
    end
  end
.

Fixpoint decode_VCallEffect (fuel : nat) (d : datum) {struct fuel} : option data_VCallEffect :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VCallEffect" [d0; d1; d2] =>
        f_argument <- decode_N d0 ;;
        f_version <- decode_N d1 ;;
        f_declared <- (decode_VType k) d2 ;;
        Some (make_VCallEffect f_argument f_version f_declared)
    | _ => None
    end
  end
.

Fixpoint encode_VCallEffect (fuel : nat) (x : data_VCallEffect) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VCallEffect f_argument f_version f_declared =>
        d0 <- encode_N f_argument ;;
        d1 <- encode_N f_version ;;
        d2 <- (encode_VType k) f_declared ;;
        Some (DRecord "VCallEffect" [d0; d1; d2])
    end
  end
.

Fixpoint decode_VCaseArm (fuel : nat) (d : datum) {struct fuel} : option data_VCaseArm :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VCaseArm" [d0; d1; d2] =>
        f_descriptor <- (optional decode_N) d0 ;;
        f_label <- bytes d1 ;;
        f_location <- (decode_Location k) d2 ;;
        Some (make_VCaseArm f_descriptor f_label f_location)
    | _ => None
    end
  end
.

Fixpoint encode_VCaseArm (fuel : nat) (x : data_VCaseArm) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VCaseArm f_descriptor f_label f_location =>
        d0 <- (encode_optional encode_N) f_descriptor ;;
        d1 <- encode_string f_label ;;
        d2 <- (encode_Location k) f_location ;;
        Some (DRecord "VCaseArm" [d0; d1; d2])
    end
  end
.

Fixpoint decode_VPlaceRef (fuel : nat) (d : datum) {struct fuel} : option data_VPlaceRef :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VPlaceRef" [d0; d1] =>
        f_version <- decode_N d0 ;;
        f_place <- (decode_VPlace k) d1 ;;
        Some (make_VPlaceRef f_version f_place)
    | _ => None
    end
  end
.

Fixpoint encode_VPlaceRef (fuel : nat) (x : data_VPlaceRef) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VPlaceRef f_version f_place =>
        d0 <- encode_N f_version ;;
        d1 <- (encode_VPlace k) f_place ;;
        Some (DRecord "VPlaceRef" [d0; d1])
    end
  end
.

Fixpoint decode_VAggregate (fuel : nat) (d : datum) {struct fuel} : option data_VAggregate :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VAggregate" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VAggregate f_operands)
    | _ => None
    end
  end
with decode_VBinary (fuel : nat) (d : datum) {struct fuel} : option data_VBinary :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VBinary" [d0; d1; d2] =>
        f_op <- decode_N d0 ;;
        f_operands <- (list_of (decode_VExpr k)) d1 ;;
        f_every_operand <- boolean d2 ;;
        Some (make_VBinary f_op f_operands f_every_operand)
    | _ => None
    end
  end
with decode_VCall (fuel : nat) (d : datum) {struct fuel} : option data_VCall :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VCall" [d0; d1; d2; d3; d4; d5; d6; d7; d8] =>
        f_callee_usr <- bytes d0 ;;
        f_callee_name <- bytes d1 ;;
        f_arguments <- (list_of (decode_VExpr k)) d2 ;;
        f_effects <- (list_of (decode_VCallEffect k)) d3 ;;
        f_library <- (optional (decode_LibraryCall k)) d4 ;;
        f_validation <- (optional bytes) d5 ;;
        f_dispatch <- (list_of bytes) d6 ;;
        f_formal_membership <- (optional bytes) d7 ;;
        f_dependent_equality <- boolean d8 ;;
        Some (make_VCall f_callee_usr f_callee_name f_arguments f_effects f_library f_validation f_dispatch f_formal_membership f_dependent_equality)
    | _ => None
    end
  end
with decode_VCaseSplit (fuel : nat) (d : datum) {struct fuel} : option data_VCaseSplit :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VCaseSplit" [d0; d1; d2; d3; d4] =>
        f_product <- boolean d0 ;;
        f_residual <- boolean d1 ;;
        f_discriminators <- decode_N d2 ;;
        f_arms <- (list_of (decode_VCaseArm k)) d3 ;;
        f_operands <- (list_of (decode_VExpr k)) d4 ;;
        Some (make_VCaseSplit f_product f_residual f_discriminators f_arms f_operands)
    | _ => None
    end
  end
with decode_VConditional (fuel : nat) (d : datum) {struct fuel} : option data_VConditional :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VConditional" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VConditional f_operands)
    | _ => None
    end
  end
with decode_VConnective (fuel : nat) (d : datum) {struct fuel} : option data_VConnective :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VConnective" [d0; d1] =>
        f_kind <- decode_N d0 ;;
        f_operands <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VConnective f_kind f_operands)
    | _ => None
    end
  end
with decode_VConversion (fuel : nat) (d : datum) {struct fuel} : option data_VConversion :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VConversion" [d0; d1; d2; d3] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        f_written <- boolean d1 ;;
        f_stored <- boolean d2 ;;
        f_enumerated <- boolean d3 ;;
        Some (make_VConversion f_operands f_written f_stored f_enumerated)
    | _ => None
    end
  end
with decode_VElement (fuel : nat) (d : datum) {struct fuel} : option data_VElement :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VElement" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VElement f_operands)
    | _ => None
    end
  end
with decode_VElementBound (fuel : nat) (d : datum) {struct fuel} : option data_VElementBound :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VElementBound" [d0; d1] =>
        f_extent <- (list_of (decode_VExpr k)) d0 ;;
        f_operands <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VElementBound f_extent f_operands)
    | _ => None
    end
  end
with decode_VEntryValue (fuel : nat) (d : datum) {struct fuel} : option data_VEntryValue :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VEntryValue" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VEntryValue f_operands)
    | _ => None
    end
  end
with decode_VExceptionalEdge (fuel : nat) (d : datum) {struct fuel} : option data_VExceptionalEdge :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VExceptionalEdge" [d0] =>
        f_operands <- continuations (decode_VExpr k) d0 ;;
        Some (make_VExceptionalEdge f_operands)
    | _ => None
    end
  end
with decode_VExceptionalExit (fuel : nat) (d : datum) {struct fuel} : option data_VExceptionalExit :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VExceptionalExit" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VExceptionalExit f_operands)
    | _ => None
    end
  end
with decode_VExistential (fuel : nat) (d : datum) {struct fuel} : option data_VExistential :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VExistential" [d0; d1] =>
        f_binders <- (list_of (decode_VType k)) d0 ;;
        f_body <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VExistential f_binders f_body)
    | _ => None
    end
  end
with decode_VExpr (fuel : nat) (d : datum) {struct fuel} : option data_VExpr :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VExpr" [d0; d1; d2; d3] =>
        f_id_value <- decode_N d0 ;;
        f_f_type <- (decode_VType k) d1 ;;
        f_provenance_range <- (decode_Range k) d2 ;;
        f_node <- (decode_VExprNode k) d3 ;;
        Some (make_VExpr f_id_value f_f_type f_provenance_range f_node)
    | _ => None
    end
  end
with decode_VExprNode (fuel : nat) (d : datum) {struct fuel} : option data_VExprNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VParameterRef" _ => option_map choose_VParameterRef (decode_VParameterRef k d)
    | DRecord "VIntLiteral" _ => option_map choose_VIntLiteral (decode_VIntLiteral k d)
    | DRecord "VCall" _ => option_map choose_VCall (decode_VCall k d)
    | DRecord "VBinary" _ => option_map choose_VBinary (decode_VBinary k d)
    | DRecord "VNegation" _ => option_map choose_VNegation (decode_VNegation k d)
    | DRecord "VConditional" _ => option_map choose_VConditional (decode_VConditional k d)
    | DRecord "VPlaceVersion" _ => option_map choose_VPlaceVersion (decode_VPlaceVersion k d)
    | DRecord "VPlaceRef" _ => option_map choose_VPlaceRef (decode_VPlaceRef k d)
    | DRecord "VLoop" _ => option_map choose_VLoop (decode_VLoop k d)
    | DRecord "VIterate" _ => option_map choose_VIterate (decode_VIterate k d)
    | DRecord "VProjection" _ => option_map choose_VProjection (decode_VProjection k d)
    | DRecord "VElement" _ => option_map choose_VElement (decode_VElement k d)
    | DRecord "VFormalEquality" _ => option_map choose_VFormalEquality (decode_VFormalEquality k d)
    | DRecord "VUniversal" _ => option_map choose_VUniversal (decode_VUniversal k d)
    | DRecord "VImplication" _ => option_map choose_VImplication (decode_VImplication k d)
    | DRecord "VConnective" _ => option_map choose_VConnective (decode_VConnective k d)
    | DRecord "VReturnState" _ => option_map choose_VReturnState (decode_VReturnState k d)
    | DRecord "VUnknownVersion" _ => option_map choose_VUnknownVersion (decode_VUnknownVersion k d)
    | DRecord "VElementBound" _ => option_map choose_VElementBound (decode_VElementBound k d)
    | DRecord "VPathContradiction" _ => option_map choose_VPathContradiction (decode_VPathContradiction k d)
    | DRecord "VCaseSplit" _ => option_map choose_VCaseSplit (decode_VCaseSplit k d)
    | DRecord "VUnsafeRegion" _ => option_map choose_VUnsafeRegion (decode_VUnsafeRegion k d)
    | DRecord "VMinus" _ => option_map choose_VMinus (decode_VMinus k d)
    | DRecord "VConversion" _ => option_map choose_VConversion (decode_VConversion k d)
    | DRecord "VAggregate" _ => option_map choose_VAggregate (decode_VAggregate k d)
    | DRecord "VExceptionalExit" _ => option_map choose_VExceptionalExit (decode_VExceptionalExit k d)
    | DRecord "VExceptionalEdge" _ => option_map choose_VExceptionalEdge (decode_VExceptionalEdge k d)
    | DRecord "VExistential" _ => option_map choose_VExistential (decode_VExistential k d)
    | DRecord "VInitializedRead" _ => option_map choose_VInitializedRead (decode_VInitializedRead k d)
    | DRecord "VEntryValue" _ => option_map choose_VEntryValue (decode_VEntryValue k d)
    | DRecord "VFloating" _ => option_map choose_VFloating (decode_VFloating k d)
    | _ => None
    end
  end
with decode_VFloating (fuel : nat) (d : datum) {struct fuel} : option data_VFloating :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VFloating" [d0; d1; d2] =>
        f_op <- decode_N d0 ;;
        f_bits <- decode_N d1 ;;
        f_operands <- (list_of (decode_VExpr k)) d2 ;;
        Some (make_VFloating f_op f_bits f_operands)
    | _ => None
    end
  end
with decode_VFormalEquality (fuel : nat) (d : datum) {struct fuel} : option data_VFormalEquality :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VFormalEquality" [d0; d1] =>
        f_operand_type <- (decode_VType k) d0 ;;
        f_operands <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VFormalEquality f_operand_type f_operands)
    | _ => None
    end
  end
with decode_VImplication (fuel : nat) (d : datum) {struct fuel} : option data_VImplication :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VImplication" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VImplication f_operands)
    | _ => None
    end
  end
with decode_VInitializedRead (fuel : nat) (d : datum) {struct fuel} : option data_VInitializedRead :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VInitializedRead" [d0; d1] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        f_site <- decode_N d1 ;;
        Some (make_VInitializedRead f_operands f_site)
    | _ => None
    end
  end
with decode_VIterate (fuel : nat) (d : datum) {struct fuel} : option data_VIterate :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VIterate" [d0; d1] =>
        f_loop <- decode_N d0 ;;
        f_operands <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VIterate f_loop f_operands)
    | _ => None
    end
  end
with decode_VLoop (fuel : nat) (d : datum) {struct fuel} : option data_VLoop :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VLoop" [d0; d1; d2; d3; d4; d5] =>
        f_loop <- decode_N d0 ;;
        f_heads <- (list_of decode_N) d1 ;;
        f_places <- (list_of (decode_VPlace k)) d2 ;;
        f_invariants <- decode_N d3 ;;
        f_measures <- decode_N d4 ;;
        f_operands <- (list_of (decode_VExpr k)) d5 ;;
        Some (make_VLoop f_loop f_heads f_places f_invariants f_measures f_operands)
    | _ => None
    end
  end
with decode_VMinus (fuel : nat) (d : datum) {struct fuel} : option data_VMinus :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VMinus" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VMinus f_operands)
    | _ => None
    end
  end
with decode_VNegation (fuel : nat) (d : datum) {struct fuel} : option data_VNegation :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VNegation" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VNegation f_operands)
    | _ => None
    end
  end
with decode_VPathContradiction (fuel : nat) (d : datum) {struct fuel} : option data_VPathContradiction :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VPathContradiction" [d0; d1; d2; d3] =>
        f_f_proof <- (optional decode_N) d0 ;;
        f_evidence <- bytes d1 ;;
        f_operands <- (list_of (decode_VExpr k)) d2 ;;
        f_omitted <- (optional bytes) d3 ;;
        Some (make_VPathContradiction f_f_proof f_evidence f_operands f_omitted)
    | _ => None
    end
  end
with decode_VPlaceVersion (fuel : nat) (d : datum) {struct fuel} : option data_VPlaceVersion :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VPlaceVersion" [d0; d1; d2; d3] =>
        f_version <- decode_N d0 ;;
        f_place <- (decode_VPlace k) d1 ;;
        f_operands <- (list_of (decode_VExpr k)) d2 ;;
        f_declared <- (decode_VType k) d3 ;;
        Some (make_VPlaceVersion f_version f_place f_operands f_declared)
    | _ => None
    end
  end
with decode_VProjection (fuel : nat) (d : datum) {struct fuel} : option data_VProjection :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VProjection" [d0; d1] =>
        f_index <- decode_N d0 ;;
        f_operands <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VProjection f_index f_operands)
    | _ => None
    end
  end
with decode_VReturnState (fuel : nat) (d : datum) {struct fuel} : option data_VReturnState :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VReturnState" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VReturnState f_operands)
    | _ => None
    end
  end
with decode_VUniversal (fuel : nat) (d : datum) {struct fuel} : option data_VUniversal :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VUniversal" [d0; d1] =>
        f_binders <- (list_of (decode_VType k)) d0 ;;
        f_body <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VUniversal f_binders f_body)
    | _ => None
    end
  end
with decode_VUnknownVersion (fuel : nat) (d : datum) {struct fuel} : option data_VUnknownVersion :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VUnknownVersion" [d0; d1; d2; d3; d4] =>
        f_version <- decode_N d0 ;;
        f_place <- (decode_VPlace k) d1 ;;
        f_value_type <- (decode_VType k) d2 ;;
        f_operands <- (list_of (decode_VExpr k)) d3 ;;
        f_confined <- boolean d4 ;;
        Some (make_VUnknownVersion f_version f_place f_value_type f_operands f_confined)
    | _ => None
    end
  end
with decode_VUnsafeRegion (fuel : nat) (d : datum) {struct fuel} : option data_VUnsafeRegion :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VUnsafeRegion" [d0] =>
        f_operands <- (list_of (decode_VExpr k)) d0 ;;
        Some (make_VUnsafeRegion f_operands)
    | _ => None
    end
  end
.

Fixpoint encode_VAggregate (fuel : nat) (x : data_VAggregate) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VAggregate f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VAggregate" [d0])
    end
  end
with encode_VBinary (fuel : nat) (x : data_VBinary) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VBinary f_op f_operands f_every_operand =>
        d0 <- encode_N f_op ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        d2 <- encode_bool f_every_operand ;;
        Some (DRecord "VBinary" [d0; d1; d2])
    end
  end
with encode_VCall (fuel : nat) (x : data_VCall) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VCall f_callee_usr f_callee_name f_arguments f_effects f_library f_validation f_dispatch f_formal_membership f_dependent_equality =>
        d0 <- encode_string f_callee_usr ;;
        d1 <- encode_string f_callee_name ;;
        d2 <- (encode_sequence (encode_VExpr k)) f_arguments ;;
        d3 <- (encode_sequence (encode_VCallEffect k)) f_effects ;;
        d4 <- (encode_optional (encode_LibraryCall k)) f_library ;;
        d5 <- (encode_optional encode_string) f_validation ;;
        d6 <- (encode_sequence encode_string) f_dispatch ;;
        d7 <- (encode_optional encode_string) f_formal_membership ;;
        d8 <- encode_bool f_dependent_equality ;;
        Some (DRecord "VCall" [d0; d1; d2; d3; d4; d5; d6; d7; d8])
    end
  end
with encode_VCaseSplit (fuel : nat) (x : data_VCaseSplit) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VCaseSplit f_product f_residual f_discriminators f_arms f_operands =>
        d0 <- encode_bool f_product ;;
        d1 <- encode_bool f_residual ;;
        d2 <- encode_N f_discriminators ;;
        d3 <- (encode_sequence (encode_VCaseArm k)) f_arms ;;
        d4 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VCaseSplit" [d0; d1; d2; d3; d4])
    end
  end
with encode_VConditional (fuel : nat) (x : data_VConditional) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VConditional f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VConditional" [d0])
    end
  end
with encode_VConnective (fuel : nat) (x : data_VConnective) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VConnective f_kind f_operands =>
        d0 <- encode_N f_kind ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VConnective" [d0; d1])
    end
  end
with encode_VConversion (fuel : nat) (x : data_VConversion) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VConversion f_operands f_written f_stored f_enumerated =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        d1 <- encode_bool f_written ;;
        d2 <- encode_bool f_stored ;;
        d3 <- encode_bool f_enumerated ;;
        Some (DRecord "VConversion" [d0; d1; d2; d3])
    end
  end
with encode_VElement (fuel : nat) (x : data_VElement) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VElement f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VElement" [d0])
    end
  end
with encode_VElementBound (fuel : nat) (x : data_VElementBound) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VElementBound f_extent f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_extent ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VElementBound" [d0; d1])
    end
  end
with encode_VEntryValue (fuel : nat) (x : data_VEntryValue) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VEntryValue f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VEntryValue" [d0])
    end
  end
with encode_VExceptionalEdge (fuel : nat) (x : data_VExceptionalEdge) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VExceptionalEdge f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VExceptionalEdge" [d0])
    end
  end
with encode_VExceptionalExit (fuel : nat) (x : data_VExceptionalExit) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VExceptionalExit f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VExceptionalExit" [d0])
    end
  end
with encode_VExistential (fuel : nat) (x : data_VExistential) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VExistential f_binders f_body =>
        d0 <- (encode_sequence (encode_VType k)) f_binders ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_body ;;
        Some (DRecord "VExistential" [d0; d1])
    end
  end
with encode_VExpr (fuel : nat) (x : data_VExpr) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VExpr f_id_value f_f_type f_provenance_range f_node =>
        d0 <- encode_N f_id_value ;;
        d1 <- (encode_VType k) f_f_type ;;
        d2 <- (encode_Range k) f_provenance_range ;;
        d3 <- (encode_VExprNode k) f_node ;;
        Some (DRecord "VExpr" [d0; d1; d2; d3])
    end
  end
with encode_VExprNode (fuel : nat) (x : data_VExprNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_VParameterRef a => encode_VParameterRef k a
    | choose_VIntLiteral a => encode_VIntLiteral k a
    | choose_VCall a => encode_VCall k a
    | choose_VBinary a => encode_VBinary k a
    | choose_VNegation a => encode_VNegation k a
    | choose_VConditional a => encode_VConditional k a
    | choose_VPlaceVersion a => encode_VPlaceVersion k a
    | choose_VPlaceRef a => encode_VPlaceRef k a
    | choose_VLoop a => encode_VLoop k a
    | choose_VIterate a => encode_VIterate k a
    | choose_VProjection a => encode_VProjection k a
    | choose_VElement a => encode_VElement k a
    | choose_VFormalEquality a => encode_VFormalEquality k a
    | choose_VUniversal a => encode_VUniversal k a
    | choose_VImplication a => encode_VImplication k a
    | choose_VConnective a => encode_VConnective k a
    | choose_VReturnState a => encode_VReturnState k a
    | choose_VUnknownVersion a => encode_VUnknownVersion k a
    | choose_VElementBound a => encode_VElementBound k a
    | choose_VPathContradiction a => encode_VPathContradiction k a
    | choose_VCaseSplit a => encode_VCaseSplit k a
    | choose_VUnsafeRegion a => encode_VUnsafeRegion k a
    | choose_VMinus a => encode_VMinus k a
    | choose_VConversion a => encode_VConversion k a
    | choose_VAggregate a => encode_VAggregate k a
    | choose_VExceptionalExit a => encode_VExceptionalExit k a
    | choose_VExceptionalEdge a => encode_VExceptionalEdge k a
    | choose_VExistential a => encode_VExistential k a
    | choose_VInitializedRead a => encode_VInitializedRead k a
    | choose_VEntryValue a => encode_VEntryValue k a
    | choose_VFloating a => encode_VFloating k a
    end
  end
with encode_VFloating (fuel : nat) (x : data_VFloating) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VFloating f_op f_bits f_operands =>
        d0 <- encode_N f_op ;;
        d1 <- encode_N f_bits ;;
        d2 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VFloating" [d0; d1; d2])
    end
  end
with encode_VFormalEquality (fuel : nat) (x : data_VFormalEquality) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VFormalEquality f_operand_type f_operands =>
        d0 <- (encode_VType k) f_operand_type ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VFormalEquality" [d0; d1])
    end
  end
with encode_VImplication (fuel : nat) (x : data_VImplication) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VImplication f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VImplication" [d0])
    end
  end
with encode_VInitializedRead (fuel : nat) (x : data_VInitializedRead) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VInitializedRead f_operands f_site =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        d1 <- encode_N f_site ;;
        Some (DRecord "VInitializedRead" [d0; d1])
    end
  end
with encode_VIterate (fuel : nat) (x : data_VIterate) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VIterate f_loop f_operands =>
        d0 <- encode_N f_loop ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VIterate" [d0; d1])
    end
  end
with encode_VLoop (fuel : nat) (x : data_VLoop) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VLoop f_loop f_heads f_places f_invariants f_measures f_operands =>
        d0 <- encode_N f_loop ;;
        d1 <- (encode_sequence encode_N) f_heads ;;
        d2 <- (encode_sequence (encode_VPlace k)) f_places ;;
        d3 <- encode_N f_invariants ;;
        d4 <- encode_N f_measures ;;
        d5 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VLoop" [d0; d1; d2; d3; d4; d5])
    end
  end
with encode_VMinus (fuel : nat) (x : data_VMinus) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VMinus f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VMinus" [d0])
    end
  end
with encode_VNegation (fuel : nat) (x : data_VNegation) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VNegation f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VNegation" [d0])
    end
  end
with encode_VPathContradiction (fuel : nat) (x : data_VPathContradiction) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VPathContradiction f_f_proof f_evidence f_operands f_omitted =>
        d0 <- (encode_optional encode_N) f_f_proof ;;
        d1 <- encode_string f_evidence ;;
        d2 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        d3 <- (encode_optional encode_string) f_omitted ;;
        Some (DRecord "VPathContradiction" [d0; d1; d2; d3])
    end
  end
with encode_VPlaceVersion (fuel : nat) (x : data_VPlaceVersion) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VPlaceVersion f_version f_place f_operands f_declared =>
        d0 <- encode_N f_version ;;
        d1 <- (encode_VPlace k) f_place ;;
        d2 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        d3 <- (encode_VType k) f_declared ;;
        Some (DRecord "VPlaceVersion" [d0; d1; d2; d3])
    end
  end
with encode_VProjection (fuel : nat) (x : data_VProjection) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VProjection f_index f_operands =>
        d0 <- encode_N f_index ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VProjection" [d0; d1])
    end
  end
with encode_VReturnState (fuel : nat) (x : data_VReturnState) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VReturnState f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VReturnState" [d0])
    end
  end
with encode_VUniversal (fuel : nat) (x : data_VUniversal) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VUniversal f_binders f_body =>
        d0 <- (encode_sequence (encode_VType k)) f_binders ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_body ;;
        Some (DRecord "VUniversal" [d0; d1])
    end
  end
with encode_VUnknownVersion (fuel : nat) (x : data_VUnknownVersion) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VUnknownVersion f_version f_place f_value_type f_operands f_confined =>
        d0 <- encode_N f_version ;;
        d1 <- (encode_VPlace k) f_place ;;
        d2 <- (encode_VType k) f_value_type ;;
        d3 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        d4 <- encode_bool f_confined ;;
        Some (DRecord "VUnknownVersion" [d0; d1; d2; d3; d4])
    end
  end
with encode_VUnsafeRegion (fuel : nat) (x : data_VUnsafeRegion) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VUnsafeRegion f_operands =>
        d0 <- (encode_sequence (encode_VExpr k)) f_operands ;;
        Some (DRecord "VUnsafeRegion" [d0])
    end
  end
.

Fixpoint decode_VCapability (fuel : nat) (d : datum) {struct fuel} : option data_VCapability :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VCapability" [d0; d1; d2; d3; d4; d5; d6] =>
        f_kind <- decode_N d0 ;;
        f_origin <- decode_N d1 ;;
        f_place <- (decode_VPlace k) d2 ;;
        f_extent <- (list_of (decode_VExpr k)) d3 ;;
        f_nullable <- boolean d4 ;;
        f_location <- (decode_Location k) d5 ;;
        f_trusted_law <- bytes d6 ;;
        Some (make_VCapability f_kind f_origin f_place f_extent f_nullable f_location f_trusted_law)
    | _ => None
    end
  end
.

Fixpoint encode_VCapability (fuel : nat) (x : data_VCapability) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VCapability f_kind f_origin f_place f_extent f_nullable f_location f_trusted_law =>
        d0 <- encode_N f_kind ;;
        d1 <- encode_N f_origin ;;
        d2 <- (encode_VPlace k) f_place ;;
        d3 <- (encode_sequence (encode_VExpr k)) f_extent ;;
        d4 <- encode_bool f_nullable ;;
        d5 <- (encode_Location k) f_location ;;
        d6 <- encode_string f_trusted_law ;;
        Some (DRecord "VCapability" [d0; d1; d2; d3; d4; d5; d6])
    end
  end
.

Fixpoint decode_VContract (fuel : nat) (d : datum) {struct fuel} : option data_VContract :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VContract" [d0; d1; d2; d3; d4; d5] =>
        f_preconditions <- (list_of (decode_VExpr k)) d0 ;;
        f_capabilities <- (list_of (decode_VCapability k)) d1 ;;
        f_postcondition <- (decode_VExpr k) d2 ;;
        f_range <- (decode_Range k) d3 ;;
        f_measures <- (list_of (decode_VExpr k)) d4 ;;
        f_measure_range <- (decode_Range k) d5 ;;
        Some (make_VContract f_preconditions f_capabilities f_postcondition f_range f_measures f_measure_range)
    | _ => None
    end
  end
.

Fixpoint encode_VContract (fuel : nat) (x : data_VContract) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VContract f_preconditions f_capabilities f_postcondition f_range f_measures f_measure_range =>
        d0 <- (encode_sequence (encode_VExpr k)) f_preconditions ;;
        d1 <- (encode_sequence (encode_VCapability k)) f_capabilities ;;
        d2 <- (encode_VExpr k) f_postcondition ;;
        d3 <- (encode_Range k) f_range ;;
        d4 <- (encode_sequence (encode_VExpr k)) f_measures ;;
        d5 <- (encode_Range k) f_measure_range ;;
        Some (DRecord "VContract" [d0; d1; d2; d3; d4; d5])
    end
  end
.

Fixpoint decode_VDispatch (fuel : nat) (d : datum) {struct fuel} : option data_VDispatch :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VDispatch" [d0; d1; d2; d3] =>
        f_f_abstract <- boolean d0 ;;
        f_overridden <- (list_of bytes) d1 ;;
        f_receiver <- decode_N d2 ;;
        f_receiver_maps <- (list_of (optional (list_of decode_N))) d3 ;;
        Some (make_VDispatch f_f_abstract f_overridden f_receiver f_receiver_maps)
    | _ => None
    end
  end
.

Fixpoint encode_VDispatch (fuel : nat) (x : data_VDispatch) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VDispatch f_f_abstract f_overridden f_receiver f_receiver_maps =>
        d0 <- encode_bool f_f_abstract ;;
        d1 <- (encode_sequence encode_string) f_overridden ;;
        d2 <- encode_N f_receiver ;;
        d3 <- (encode_sequence (encode_optional (encode_sequence encode_N))) f_receiver_maps ;;
        Some (DRecord "VDispatch" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_VFunction (fuel : nat) (d : datum) {struct fuel} : option data_VFunction :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VFunction" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15; d16; d17] =>
        f_id_value <- decode_N d0 ;;
        f_symbol_usr <- bytes d1 ;;
        f_qualified_name <- bytes d2 ;;
        f_parameters <- (list_of (decode_VParameter k)) d3 ;;
        f_result <- (decode_VType k) d4 ;;
        f_purity <- decode_N d5 ;;
        f_contract <- (optional (decode_VContract k)) d6 ;;
        f_redeclared_contracts <- (list_of (decode_VContract k)) d7 ;;
        f_returned_value <- (optional (decode_VExpr k)) d8 ;;
        f_f_definition <- (optional (decode_VExpr k)) d9 ;;
        f_dispatch <- (optional (decode_VDispatch k)) d10 ;;
        f_constructed <- (optional decode_N) d11 ;;
        f_object_premises <- (list_of (decode_VExpr k)) d12 ;;
        f_defined_elsewhere <- boolean d13 ;;
        f_external_linkage <- boolean d14 ;;
        f_linkage_name <- bytes d15 ;;
        f_library_models <- (list_of decode_N) d16 ;;
        f_range <- (decode_Range k) d17 ;;
        Some (make_VFunction f_id_value f_symbol_usr f_qualified_name f_parameters f_result f_purity f_contract f_redeclared_contracts f_returned_value f_f_definition f_dispatch f_constructed f_object_premises f_defined_elsewhere f_external_linkage f_linkage_name f_library_models f_range)
    | _ => None
    end
  end
.

Fixpoint encode_VFunction (fuel : nat) (x : data_VFunction) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VFunction f_id_value f_symbol_usr f_qualified_name f_parameters f_result f_purity f_contract f_redeclared_contracts f_returned_value f_f_definition f_dispatch f_constructed f_object_premises f_defined_elsewhere f_external_linkage f_linkage_name f_library_models f_range =>
        d0 <- encode_N f_id_value ;;
        d1 <- encode_string f_symbol_usr ;;
        d2 <- encode_string f_qualified_name ;;
        d3 <- (encode_sequence (encode_VParameter k)) f_parameters ;;
        d4 <- (encode_VType k) f_result ;;
        d5 <- encode_N f_purity ;;
        d6 <- (encode_optional (encode_VContract k)) f_contract ;;
        d7 <- (encode_sequence (encode_VContract k)) f_redeclared_contracts ;;
        d8 <- (encode_optional (encode_VExpr k)) f_returned_value ;;
        d9 <- (encode_optional (encode_VExpr k)) f_f_definition ;;
        d10 <- (encode_optional (encode_VDispatch k)) f_dispatch ;;
        d11 <- (encode_optional encode_N) f_constructed ;;
        d12 <- (encode_sequence (encode_VExpr k)) f_object_premises ;;
        d13 <- encode_bool f_defined_elsewhere ;;
        d14 <- encode_bool f_external_linkage ;;
        d15 <- encode_string f_linkage_name ;;
        d16 <- (encode_sequence encode_N) f_library_models ;;
        d17 <- (encode_Range k) f_range ;;
        Some (DRecord "VFunction" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15; d16; d17])
    end
  end
.

Fixpoint decode_VLaw (fuel : nat) (d : datum) {struct fuel} : option data_VLaw :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VLaw" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9] =>
        f_id_value <- decode_N d0 ;;
        f_name <- bytes d1 ;;
        f_parameters <- (list_of (decode_VParameter k)) d2 ;;
        f_proposition <- (decode_VExpr k) d3 ;;
        f_premise <- (optional (decode_VExpr k)) d4 ;;
        f_range <- (decode_Range k) d5 ;;
        f_proposition_range <- (decode_Range k) d6 ;;
        f_premise_range <- (decode_Range k) d7 ;;
        f_trusted <- boolean d8 ;;
        f_dependent_parameters <- (list_of (decode_VExpr k)) d9 ;;
        Some (make_VLaw f_id_value f_name f_parameters f_proposition f_premise f_range f_proposition_range f_premise_range f_trusted f_dependent_parameters)
    | _ => None
    end
  end
.

Fixpoint encode_VLaw (fuel : nat) (x : data_VLaw) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VLaw f_id_value f_name f_parameters f_proposition f_premise f_range f_proposition_range f_premise_range f_trusted f_dependent_parameters =>
        d0 <- encode_N f_id_value ;;
        d1 <- encode_string f_name ;;
        d2 <- (encode_sequence (encode_VParameter k)) f_parameters ;;
        d3 <- (encode_VExpr k) f_proposition ;;
        d4 <- (encode_optional (encode_VExpr k)) f_premise ;;
        d5 <- (encode_Range k) f_range ;;
        d6 <- (encode_Range k) f_proposition_range ;;
        d7 <- (encode_Range k) f_premise_range ;;
        d8 <- encode_bool f_trusted ;;
        d9 <- (encode_sequence (encode_VExpr k)) f_dependent_parameters ;;
        Some (DRecord "VLaw" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9])
    end
  end
.

Fixpoint decode_VMemoryAssumption (fuel : nat) (d : datum) {struct fuel} : option data_VMemoryAssumption :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VMemoryAssumption" [d0; d1; d2; d3; d4; d5] =>
        f_name <- bytes d0 ;;
        f_parameters <- (list_of (decode_VParameter k)) d1 ;;
        f_premise <- (optional (decode_VExpr k)) d2 ;;
        f_capabilities <- (list_of (decode_VCapability k)) d3 ;;
        f_range <- (decode_Range k) d4 ;;
        f_dependent_parameters <- (list_of (decode_VExpr k)) d5 ;;
        Some (make_VMemoryAssumption f_name f_parameters f_premise f_capabilities f_range f_dependent_parameters)
    | _ => None
    end
  end
.

Fixpoint encode_VMemoryAssumption (fuel : nat) (x : data_VMemoryAssumption) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VMemoryAssumption f_name f_parameters f_premise f_capabilities f_range f_dependent_parameters =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_sequence (encode_VParameter k)) f_parameters ;;
        d2 <- (encode_optional (encode_VExpr k)) f_premise ;;
        d3 <- (encode_sequence (encode_VCapability k)) f_capabilities ;;
        d4 <- (encode_Range k) f_range ;;
        d5 <- (encode_sequence (encode_VExpr k)) f_dependent_parameters ;;
        Some (DRecord "VMemoryAssumption" [d0; d1; d2; d3; d4; d5])
    end
  end
.

Fixpoint decode_VProofRef (fuel : nat) (d : datum) {struct fuel} : option data_VProofRef :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VProofRef" [d0] =>
        f_proof_value <- decode_N d0 ;;
        Some (make_VProofRef f_proof_value)
    | _ => None
    end
  end
.

Fixpoint encode_VProofRef (fuel : nat) (x : data_VProofRef) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VProofRef f_proof_value =>
        d0 <- encode_N f_proof_value ;;
        Some (DRecord "VProofRef" [d0])
    end
  end
.

Fixpoint decode_VHypothesisRef (fuel : nat) (d : datum) {struct fuel} : option data_VHypothesisRef :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VHypothesisRef" [d0] =>
        f_assumption <- decode_N d0 ;;
        Some (make_VHypothesisRef f_assumption)
    | _ => None
    end
  end
.

Fixpoint encode_VHypothesisRef (fuel : nat) (x : data_VHypothesisRef) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VHypothesisRef f_assumption =>
        d0 <- encode_N f_assumption ;;
        Some (DRecord "VHypothesisRef" [d0])
    end
  end
.

Fixpoint decode_VTrustedLawRef (fuel : nat) (d : datum) {struct fuel} : option data_VTrustedLawRef :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VTrustedLawRef" [d0] =>
        f_law_value <- decode_N d0 ;;
        Some (make_VTrustedLawRef f_law_value)
    | _ => None
    end
  end
.

Fixpoint encode_VTrustedLawRef (fuel : nat) (x : data_VTrustedLawRef) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VTrustedLawRef f_law_value =>
        d0 <- encode_N f_law_value ;;
        Some (DRecord "VTrustedLawRef" [d0])
    end
  end
.

Fixpoint decode_VLawRef (fuel : nat) (d : datum) {struct fuel} : option data_VLawRef :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VLawRef" [d0] =>
        f_law_value <- decode_N d0 ;;
        Some (make_VLawRef f_law_value)
    | _ => None
    end
  end
.

Fixpoint encode_VLawRef (fuel : nat) (x : data_VLawRef) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VLawRef f_law_value =>
        d0 <- encode_N f_law_value ;;
        Some (DRecord "VLawRef" [d0])
    end
  end
.

Fixpoint decode_VRefNode (fuel : nat) (d : datum) {struct fuel} : option data_VRefNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VProofRef" _ => option_map choose_VProofRef (decode_VProofRef k d)
    | DRecord "VHypothesisRef" _ => option_map choose_VHypothesisRef (decode_VHypothesisRef k d)
    | DRecord "VTrustedLawRef" _ => option_map choose_VTrustedLawRef (decode_VTrustedLawRef k d)
    | DRecord "VLawRef" _ => option_map choose_VLawRef (decode_VLawRef k d)
    | _ => None
    end
  end
.

Fixpoint encode_VRefNode (fuel : nat) (x : data_VRefNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_VProofRef a => encode_VProofRef k a
    | choose_VHypothesisRef a => encode_VHypothesisRef k a
    | choose_VTrustedLawRef a => encode_VTrustedLawRef k a
    | choose_VLawRef a => encode_VLawRef k a
    end
  end
.

Fixpoint decode_VReference (fuel : nat) (d : datum) {struct fuel} : option data_VReference :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VReference" [d0; d1] =>
        f_node <- (decode_VRefNode k) d0 ;;
        f_name <- bytes d1 ;;
        Some (make_VReference f_node f_name)
    | _ => None
    end
  end
.

Fixpoint encode_VReference (fuel : nat) (x : data_VReference) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VReference f_node f_name =>
        d0 <- (encode_VRefNode k) f_node ;;
        d1 <- encode_string f_name ;;
        Some (DRecord "VReference" [d0; d1])
    end
  end
.

Fixpoint decode_VReflStep (fuel : nat) (d : datum) {struct fuel} : option data_VReflStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VReflStep" [] =>
        Some (make_VReflStep)
    | _ => None
    end
  end
.

Fixpoint encode_VReflStep (fuel : nat) (x : data_VReflStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VReflStep =>
        Some (DRecord "VReflStep" [])
    end
  end
.

Fixpoint decode_VExactStep (fuel : nat) (d : datum) {struct fuel} : option data_VExactStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VExactStep" [d0; d1] =>
        f_evidence <- (decode_VReference k) d0 ;;
        f_arguments <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VExactStep f_evidence f_arguments)
    | _ => None
    end
  end
.

Fixpoint encode_VExactStep (fuel : nat) (x : data_VExactStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VExactStep f_evidence f_arguments =>
        d0 <- (encode_VReference k) f_evidence ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_arguments ;;
        Some (DRecord "VExactStep" [d0; d1])
    end
  end
.

Fixpoint decode_VApplyStep (fuel : nat) (d : datum) {struct fuel} : option data_VApplyStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VApplyStep" [d0; d1] =>
        f_evidence <- (decode_VReference k) d0 ;;
        f_arguments <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VApplyStep f_evidence f_arguments)
    | _ => None
    end
  end
.

Fixpoint encode_VApplyStep (fuel : nat) (x : data_VApplyStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VApplyStep f_evidence f_arguments =>
        d0 <- (encode_VReference k) f_evidence ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_arguments ;;
        Some (DRecord "VApplyStep" [d0; d1])
    end
  end
.

Fixpoint decode_VAssumeStep (fuel : nat) (d : datum) {struct fuel} : option data_VAssumeStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VAssumeStep" [d0; d1] =>
        f_name <- bytes d0 ;;
        f_proposition <- (decode_VExpr k) d1 ;;
        Some (make_VAssumeStep f_name f_proposition)
    | _ => None
    end
  end
.

Fixpoint encode_VAssumeStep (fuel : nat) (x : data_VAssumeStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VAssumeStep f_name f_proposition =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_VExpr k) f_proposition ;;
        Some (DRecord "VAssumeStep" [d0; d1])
    end
  end
.

Fixpoint decode_VRewriteStep (fuel : nat) (d : datum) {struct fuel} : option data_VRewriteStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VRewriteStep" [d0; d1] =>
        f_evidence <- (decode_VReference k) d0 ;;
        f_arguments <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VRewriteStep f_evidence f_arguments)
    | _ => None
    end
  end
.

Fixpoint encode_VRewriteStep (fuel : nat) (x : data_VRewriteStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VRewriteStep f_evidence f_arguments =>
        d0 <- (encode_VReference k) f_evidence ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_arguments ;;
        Some (DRecord "VRewriteStep" [d0; d1])
    end
  end
.

Fixpoint decode_VContradictionStep (fuel : nat) (d : datum) {struct fuel} : option data_VContradictionStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VContradictionStep" [d0; d1] =>
        f_evidence <- (decode_VReference k) d0 ;;
        f_arguments <- (list_of (decode_VExpr k)) d1 ;;
        Some (make_VContradictionStep f_evidence f_arguments)
    | _ => None
    end
  end
.

Fixpoint encode_VContradictionStep (fuel : nat) (x : data_VContradictionStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VContradictionStep f_evidence f_arguments =>
        d0 <- (encode_VReference k) f_evidence ;;
        d1 <- (encode_sequence (encode_VExpr k)) f_arguments ;;
        Some (DRecord "VContradictionStep" [d0; d1])
    end
  end
.

Fixpoint decode_VCasesStep (fuel : nat) (d : datum) {struct fuel} : option data_VCasesStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VCasesStep" [d0; d1] =>
        f_subject <- (decode_VExpr k) d0 ;;
        f_arms <- (list_of (decode_VProofCaseArm k)) d1 ;;
        Some (make_VCasesStep f_subject f_arms)
    | _ => None
    end
  end
with decode_VInductionStep (fuel : nat) (d : datum) {struct fuel} : option data_VInductionStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VInductionStep" [d0; d1; d2; d3; d4; d5; d6; d7] =>
        f_level <- decode_N d0 ;;
        f_subject <- bytes d1 ;;
        f_f_type <- (decode_VType k) d2 ;;
        f_automatic <- boolean d3 ;;
        f_zero <- (list_of (decode_VProofStep k)) d4 ;;
        f_successor <- (list_of (decode_VProofStep k)) d5 ;;
        f_zero_location <- (decode_Location k) d6 ;;
        f_successor_location <- (decode_Location k) d7 ;;
        Some (make_VInductionStep f_level f_subject f_f_type f_automatic f_zero f_successor f_zero_location f_successor_location)
    | _ => None
    end
  end
with decode_VLetStep (fuel : nat) (d : datum) {struct fuel} : option data_VLetStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VLetStep" [d0; d1; d2; d3; d4] =>
        f_name <- bytes d0 ;;
        f_proposition <- (decode_VExpr k) d1 ;;
        f_evidence <- (optional (decode_VReference k)) d2 ;;
        f_arguments <- (list_of (decode_VExpr k)) d3 ;;
        f_body <- (list_of (decode_VProofStep k)) d4 ;;
        Some (make_VLetStep f_name f_proposition f_evidence f_arguments f_body)
    | _ => None
    end
  end
with decode_VProductStep (fuel : nat) (d : datum) {struct fuel} : option data_VProductStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VProductStep" [d0; d1] =>
        f_subject <- (decode_VExpr k) d0 ;;
        f_steps <- (list_of (decode_VProofStep k)) d1 ;;
        Some (make_VProductStep f_subject f_steps)
    | _ => None
    end
  end
with decode_VProofCaseArm (fuel : nat) (d : datum) {struct fuel} : option data_VProofCaseArm :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VProofCaseArm" [d0; d1; d2; d3; d4] =>
        f_descriptor <- (optional decode_N) d0 ;;
        f_label <- bytes d1 ;;
        f_omitted <- boolean d2 ;;
        f_steps <- (list_of (decode_VProofStep k)) d3 ;;
        f_location <- (decode_Location k) d4 ;;
        Some (make_VProofCaseArm f_descriptor f_label f_omitted f_steps f_location)
    | _ => None
    end
  end
with decode_VProofStep (fuel : nat) (d : datum) {struct fuel} : option data_VProofStep :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VProofStep" [d0; d1] =>
        f_node <- (decode_VStepNode k) d0 ;;
        f_location <- (decode_Location k) d1 ;;
        Some (make_VProofStep f_node f_location)
    | _ => None
    end
  end
with decode_VStepNode (fuel : nat) (d : datum) {struct fuel} : option data_VStepNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VReflStep" _ => option_map choose_VReflStep (decode_VReflStep k d)
    | DRecord "VExactStep" _ => option_map choose_VExactStep (decode_VExactStep k d)
    | DRecord "VApplyStep" _ => option_map choose_VApplyStep (decode_VApplyStep k d)
    | DRecord "VAssumeStep" _ => option_map choose_VAssumeStep (decode_VAssumeStep k d)
    | DRecord "VRewriteStep" _ => option_map choose_VRewriteStep (decode_VRewriteStep k d)
    | DRecord "VContradictionStep" _ => option_map choose_VContradictionStep (decode_VContradictionStep k d)
    | DRecord "VCasesStep" _ => option_map choose_VCasesStep (decode_VCasesStep k d)
    | DRecord "VProductStep" _ => option_map choose_VProductStep (decode_VProductStep k d)
    | DRecord "VInductionStep" _ => option_map choose_VInductionStep (decode_VInductionStep k d)
    | DRecord "VLetStep" _ => option_map choose_VLetStep (decode_VLetStep k d)
    | _ => None
    end
  end
.

Fixpoint encode_VCasesStep (fuel : nat) (x : data_VCasesStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VCasesStep f_subject f_arms =>
        d0 <- (encode_VExpr k) f_subject ;;
        d1 <- (encode_sequence (encode_VProofCaseArm k)) f_arms ;;
        Some (DRecord "VCasesStep" [d0; d1])
    end
  end
with encode_VInductionStep (fuel : nat) (x : data_VInductionStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VInductionStep f_level f_subject f_f_type f_automatic f_zero f_successor f_zero_location f_successor_location =>
        d0 <- encode_N f_level ;;
        d1 <- encode_string f_subject ;;
        d2 <- (encode_VType k) f_f_type ;;
        d3 <- encode_bool f_automatic ;;
        d4 <- (encode_sequence (encode_VProofStep k)) f_zero ;;
        d5 <- (encode_sequence (encode_VProofStep k)) f_successor ;;
        d6 <- (encode_Location k) f_zero_location ;;
        d7 <- (encode_Location k) f_successor_location ;;
        Some (DRecord "VInductionStep" [d0; d1; d2; d3; d4; d5; d6; d7])
    end
  end
with encode_VLetStep (fuel : nat) (x : data_VLetStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VLetStep f_name f_proposition f_evidence f_arguments f_body =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_VExpr k) f_proposition ;;
        d2 <- (encode_optional (encode_VReference k)) f_evidence ;;
        d3 <- (encode_sequence (encode_VExpr k)) f_arguments ;;
        d4 <- (encode_sequence (encode_VProofStep k)) f_body ;;
        Some (DRecord "VLetStep" [d0; d1; d2; d3; d4])
    end
  end
with encode_VProductStep (fuel : nat) (x : data_VProductStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VProductStep f_subject f_steps =>
        d0 <- (encode_VExpr k) f_subject ;;
        d1 <- (encode_sequence (encode_VProofStep k)) f_steps ;;
        Some (DRecord "VProductStep" [d0; d1])
    end
  end
with encode_VProofCaseArm (fuel : nat) (x : data_VProofCaseArm) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VProofCaseArm f_descriptor f_label f_omitted f_steps f_location =>
        d0 <- (encode_optional encode_N) f_descriptor ;;
        d1 <- encode_string f_label ;;
        d2 <- encode_bool f_omitted ;;
        d3 <- (encode_sequence (encode_VProofStep k)) f_steps ;;
        d4 <- (encode_Location k) f_location ;;
        Some (DRecord "VProofCaseArm" [d0; d1; d2; d3; d4])
    end
  end
with encode_VProofStep (fuel : nat) (x : data_VProofStep) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VProofStep f_node f_location =>
        d0 <- (encode_VStepNode k) f_node ;;
        d1 <- (encode_Location k) f_location ;;
        Some (DRecord "VProofStep" [d0; d1])
    end
  end
with encode_VStepNode (fuel : nat) (x : data_VStepNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_VReflStep a => encode_VReflStep k a
    | choose_VExactStep a => encode_VExactStep k a
    | choose_VApplyStep a => encode_VApplyStep k a
    | choose_VAssumeStep a => encode_VAssumeStep k a
    | choose_VRewriteStep a => encode_VRewriteStep k a
    | choose_VContradictionStep a => encode_VContradictionStep k a
    | choose_VCasesStep a => encode_VCasesStep k a
    | choose_VProductStep a => encode_VProductStep k a
    | choose_VInductionStep a => encode_VInductionStep k a
    | choose_VLetStep a => encode_VLetStep k a
    end
  end
.

Fixpoint decode_VProof (fuel : nat) (d : datum) {struct fuel} : option data_VProof :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VProof" [d0; d1; d2; d3; d4; d5; d6; d7] =>
        f_id_value <- decode_N d0 ;;
        f_name <- bytes d1 ;;
        f_law <- (optional decode_N) d2 ;;
        f_parameters <- (list_of (decode_VParameter k)) d3 ;;
        f_proposition <- (decode_VExpr k) d4 ;;
        f_steps <- (list_of (decode_VProofStep k)) d5 ;;
        f_range <- (decode_Range k) d6 ;;
        f_dependent_parameters <- (list_of (decode_VExpr k)) d7 ;;
        Some (make_VProof f_id_value f_name f_law f_parameters f_proposition f_steps f_range f_dependent_parameters)
    | _ => None
    end
  end
.

Fixpoint encode_VProof (fuel : nat) (x : data_VProof) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VProof f_id_value f_name f_law f_parameters f_proposition f_steps f_range f_dependent_parameters =>
        d0 <- encode_N f_id_value ;;
        d1 <- encode_string f_name ;;
        d2 <- (encode_optional encode_N) f_law ;;
        d3 <- (encode_sequence (encode_VParameter k)) f_parameters ;;
        d4 <- (encode_VExpr k) f_proposition ;;
        d5 <- (encode_sequence (encode_VProofStep k)) f_steps ;;
        d6 <- (encode_Range k) f_range ;;
        d7 <- (encode_sequence (encode_VExpr k)) f_dependent_parameters ;;
        Some (DRecord "VProof" [d0; d1; d2; d3; d4; d5; d6; d7])
    end
  end
.

Fixpoint decode_VRefinementDecl (fuel : nat) (d : datum) {struct fuel} : option data_VRefinementDecl :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VRefinementDecl" [d0; d1; d2; d3; d4; d5; d6] =>
        f_name <- bytes d0 ;;
        f_base <- (decode_VType k) d1 ;;
        f_indices <- (list_of (decode_VParameter k)) d2 ;;
        f_predicate <- (decode_VExpr k) d3 ;;
        f_range <- (decode_Range k) d4 ;;
        f_predicate_range <- (decode_Range k) d5 ;;
        f_f_identity <- bytes d6 ;;
        Some (make_VRefinementDecl f_name f_base f_indices f_predicate f_range f_predicate_range f_f_identity)
    | _ => None
    end
  end
.

Fixpoint encode_VRefinementDecl (fuel : nat) (x : data_VRefinementDecl) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VRefinementDecl f_name f_base f_indices f_predicate f_range f_predicate_range f_f_identity =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_VType k) f_base ;;
        d2 <- (encode_sequence (encode_VParameter k)) f_indices ;;
        d3 <- (encode_VExpr k) f_predicate ;;
        d4 <- (encode_Range k) f_range ;;
        d5 <- (encode_Range k) f_predicate_range ;;
        d6 <- encode_string f_f_identity ;;
        Some (DRecord "VRefinementDecl" [d0; d1; d2; d3; d4; d5; d6])
    end
  end
.

Fixpoint decode_VModule (fuel : nat) (d : datum) {struct fuel} : option data_VModule :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "VModule" [d0; d1; d2; d3; d4] =>
        f_functions <- (list_of (decode_VFunction k)) d0 ;;
        f_laws <- (list_of (decode_VLaw k)) d1 ;;
        f_memory_assumptions <- (list_of (decode_VMemoryAssumption k)) d2 ;;
        f_proofs <- (list_of (decode_VProof k)) d3 ;;
        f_refinements <- (list_of (decode_VRefinementDecl k)) d4 ;;
        Some (make_VModule f_functions f_laws f_memory_assumptions f_proofs f_refinements)
    | _ => None
    end
  end
.

Fixpoint encode_VModule (fuel : nat) (x : data_VModule) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_VModule f_functions f_laws f_memory_assumptions f_proofs f_refinements =>
        d0 <- (encode_sequence (encode_VFunction k)) f_functions ;;
        d1 <- (encode_sequence (encode_VLaw k)) f_laws ;;
        d2 <- (encode_sequence (encode_VMemoryAssumption k)) f_memory_assumptions ;;
        d3 <- (encode_sequence (encode_VProof k)) f_proofs ;;
        d4 <- (encode_sequence (encode_VRefinementDecl k)) f_refinements ;;
        Some (DRecord "VModule" [d0; d1; d2; d3; d4])
    end
  end
.

Fixpoint decode_KIntType (fuel : nat) (d : datum) {struct fuel} : option data_KIntType :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KIntType" [d0; d1] =>
        f_width <- decode_N d0 ;;
        f_signedness <- decode_N d1 ;;
        Some (make_KIntType f_width f_signedness)
    | _ => None
    end
  end
.

Fixpoint encode_KIntType (fuel : nat) (x : data_KIntType) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KIntType f_width f_signedness =>
        d0 <- encode_N f_width ;;
        d1 <- encode_N f_signedness ;;
        Some (DRecord "KIntType" [d0; d1])
    end
  end
.

Fixpoint decode_KFloatType (fuel : nat) (d : datum) {struct fuel} : option data_KFloatType :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KFloatType" [d0] =>
        f_format <- decode_N d0 ;;
        Some (make_KFloatType f_format)
    | _ => None
    end
  end
.

Fixpoint encode_KFloatType (fuel : nat) (x : data_KFloatType) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KFloatType f_format =>
        d0 <- encode_N f_format ;;
        Some (DRecord "KFloatType" [d0])
    end
  end
.

Fixpoint decode_KIndexedType (fuel : nat) (d : datum) {struct fuel} : option data_KIndexedType :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KIndexedType" [d0; d1] =>
        f_element <- (list_of (decode_KType k)) d0 ;;
        f_extent <- integer d1 ;;
        Some (make_KIndexedType f_element f_extent)
    | _ => None
    end
  end
with decode_KType (fuel : nat) (d : datum) {struct fuel} : option data_KType :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KType" [d0] =>
        f_node <- (decode_KTypeNode k) d0 ;;
        Some (make_KType f_node)
    | _ => None
    end
  end
with decode_KTypeNode (fuel : nat) (d : datum) {struct fuel} : option data_KTypeNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KIntType" _ => option_map choose_KIntType (decode_KIntType k d)
    | DRecord "KValueType" _ => option_map choose_KValueType (decode_KValueType k d)
    | DRecord "KIndexedType" _ => option_map choose_KIndexedType (decode_KIndexedType k d)
    | DRecord "KFloatType" _ => option_map choose_KFloatType (decode_KFloatType k d)
    | _ => None
    end
  end
with decode_KValueType (fuel : nat) (d : datum) {struct fuel} : option data_KValueType :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KValueType" [d0; d1] =>
        f_f_identity <- bytes d0 ;;
        f_projections <- (list_of (decode_KType k)) d1 ;;
        Some (make_KValueType f_f_identity f_projections)
    | _ => None
    end
  end
.

Fixpoint encode_KIndexedType (fuel : nat) (x : data_KIndexedType) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KIndexedType f_element f_extent =>
        d0 <- (encode_sequence (encode_KType k)) f_element ;;
        d1 <- encode_Z f_extent ;;
        Some (DRecord "KIndexedType" [d0; d1])
    end
  end
with encode_KType (fuel : nat) (x : data_KType) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KType f_node =>
        d0 <- (encode_KTypeNode k) f_node ;;
        Some (DRecord "KType" [d0])
    end
  end
with encode_KTypeNode (fuel : nat) (x : data_KTypeNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_KIntType a => encode_KIntType k a
    | choose_KValueType a => encode_KValueType k a
    | choose_KIndexedType a => encode_KIndexedType k a
    | choose_KFloatType a => encode_KFloatType k a
    end
  end
with encode_KValueType (fuel : nat) (x : data_KValueType) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KValueType f_f_identity f_projections =>
        d0 <- encode_string f_f_identity ;;
        d1 <- (encode_sequence (encode_KType k)) f_projections ;;
        Some (DRecord "KValueType" [d0; d1])
    end
  end
.

Fixpoint decode_KVar (fuel : nat) (d : datum) {struct fuel} : option data_KVar :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KVar" [d0] =>
        f_index_value <- decode_N d0 ;;
        Some (make_KVar f_index_value)
    | _ => None
    end
  end
.

Fixpoint encode_KVar (fuel : nat) (x : data_KVar) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KVar f_index_value =>
        d0 <- encode_N f_index_value ;;
        Some (DRecord "KVar" [d0])
    end
  end
.

Fixpoint decode_KLiteral (fuel : nat) (d : datum) {struct fuel} : option data_KLiteral :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KLiteral" [d0; d1] =>
        f_f_type <- (decode_KIntType k) d0 ;;
        f_value <- integer d1 ;;
        Some (make_KLiteral f_f_type f_value)
    | _ => None
    end
  end
.

Fixpoint encode_KLiteral (fuel : nat) (x : data_KLiteral) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KLiteral f_f_type f_value =>
        d0 <- (encode_KIntType k) f_f_type ;;
        d1 <- encode_Z f_value ;;
        Some (DRecord "KLiteral" [d0; d1])
    end
  end
.

Fixpoint decode_KFloatLiteral (fuel : nat) (d : datum) {struct fuel} : option data_KFloatLiteral :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KFloatLiteral" [d0; d1] =>
        f_format <- decode_N d0 ;;
        f_bits <- decode_N d1 ;;
        Some (make_KFloatLiteral f_format f_bits)
    | _ => None
    end
  end
.

Fixpoint encode_KFloatLiteral (fuel : nat) (x : data_KFloatLiteral) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KFloatLiteral f_format f_bits =>
        d0 <- encode_N f_format ;;
        d1 <- encode_N f_bits ;;
        Some (DRecord "KFloatLiteral" [d0; d1])
    end
  end
.

Fixpoint decode_KCall (fuel : nat) (d : datum) {struct fuel} : option data_KCall :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KCall" [d0; d1] =>
        f_callee_value <- decode_N d0 ;;
        f_arguments <- (list_of (decode_KTerm k)) d1 ;;
        Some (make_KCall f_callee_value f_arguments)
    | _ => None
    end
  end
with decode_KElement (fuel : nat) (d : datum) {struct fuel} : option data_KElement :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KElement" [d0; d1] =>
        f_domain <- (decode_KType k) d0 ;;
        f_arguments <- (list_of (decode_KTerm k)) d1 ;;
        Some (make_KElement f_domain f_arguments)
    | _ => None
    end
  end
with decode_KFloatPrim (fuel : nat) (d : datum) {struct fuel} : option data_KFloatPrim :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KFloatPrim" [d0; d1; d2] =>
        f_op <- decode_N d0 ;;
        f_f_type <- (decode_KType k) d1 ;;
        f_arguments <- (list_of (decode_KTerm k)) d2 ;;
        Some (make_KFloatPrim f_op f_f_type f_arguments)
    | _ => None
    end
  end
with decode_KPrim (fuel : nat) (d : datum) {struct fuel} : option data_KPrim :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KPrim" [d0; d1; d2] =>
        f_op <- decode_N d0 ;;
        f_f_type <- (decode_KIntType k) d1 ;;
        f_arguments <- (list_of (decode_KTerm k)) d2 ;;
        Some (make_KPrim f_op f_f_type f_arguments)
    | _ => None
    end
  end
with decode_KProjection (fuel : nat) (d : datum) {struct fuel} : option data_KProjection :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KProjection" [d0; d1; d2] =>
        f_domain <- (decode_KType k) d0 ;;
        f_index <- decode_N d1 ;;
        f_arguments <- (list_of (decode_KTerm k)) d2 ;;
        Some (make_KProjection f_domain f_index f_arguments)
    | _ => None
    end
  end
with decode_KTerm (fuel : nat) (d : datum) {struct fuel} : option data_KTerm :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KTerm" [d0] =>
        f_node <- (decode_KTermNode k) d0 ;;
        Some (make_KTerm f_node)
    | _ => None
    end
  end
with decode_KTermNode (fuel : nat) (d : datum) {struct fuel} : option data_KTermNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KVar" _ => option_map choose_KVar (decode_KVar k d)
    | DRecord "KLiteral" _ => option_map choose_KLiteral (decode_KLiteral k d)
    | DRecord "KCall" _ => option_map choose_KCall (decode_KCall k d)
    | DRecord "KPrim" _ => option_map choose_KPrim (decode_KPrim k d)
    | DRecord "KProjection" _ => option_map choose_KProjection (decode_KProjection k d)
    | DRecord "KElement" _ => option_map choose_KElement (decode_KElement k d)
    | DRecord "KFloatLiteral" _ => option_map choose_KFloatLiteral (decode_KFloatLiteral k d)
    | DRecord "KFloatPrim" _ => option_map choose_KFloatPrim (decode_KFloatPrim k d)
    | _ => None
    end
  end
.

Fixpoint encode_KCall (fuel : nat) (x : data_KCall) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KCall f_callee_value f_arguments =>
        d0 <- encode_N f_callee_value ;;
        d1 <- (encode_sequence (encode_KTerm k)) f_arguments ;;
        Some (DRecord "KCall" [d0; d1])
    end
  end
with encode_KElement (fuel : nat) (x : data_KElement) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KElement f_domain f_arguments =>
        d0 <- (encode_KType k) f_domain ;;
        d1 <- (encode_sequence (encode_KTerm k)) f_arguments ;;
        Some (DRecord "KElement" [d0; d1])
    end
  end
with encode_KFloatPrim (fuel : nat) (x : data_KFloatPrim) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KFloatPrim f_op f_f_type f_arguments =>
        d0 <- encode_N f_op ;;
        d1 <- (encode_KType k) f_f_type ;;
        d2 <- (encode_sequence (encode_KTerm k)) f_arguments ;;
        Some (DRecord "KFloatPrim" [d0; d1; d2])
    end
  end
with encode_KPrim (fuel : nat) (x : data_KPrim) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KPrim f_op f_f_type f_arguments =>
        d0 <- encode_N f_op ;;
        d1 <- (encode_KIntType k) f_f_type ;;
        d2 <- (encode_sequence (encode_KTerm k)) f_arguments ;;
        Some (DRecord "KPrim" [d0; d1; d2])
    end
  end
with encode_KProjection (fuel : nat) (x : data_KProjection) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KProjection f_domain f_index f_arguments =>
        d0 <- (encode_KType k) f_domain ;;
        d1 <- encode_N f_index ;;
        d2 <- (encode_sequence (encode_KTerm k)) f_arguments ;;
        Some (DRecord "KProjection" [d0; d1; d2])
    end
  end
with encode_KTerm (fuel : nat) (x : data_KTerm) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KTerm f_node =>
        d0 <- (encode_KTermNode k) f_node ;;
        Some (DRecord "KTerm" [d0])
    end
  end
with encode_KTermNode (fuel : nat) (x : data_KTermNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_KVar a => encode_KVar k a
    | choose_KLiteral a => encode_KLiteral k a
    | choose_KCall a => encode_KCall k a
    | choose_KPrim a => encode_KPrim k a
    | choose_KProjection a => encode_KProjection k a
    | choose_KElement a => encode_KElement k a
    | choose_KFloatLiteral a => encode_KFloatLiteral k a
    | choose_KFloatPrim a => encode_KFloatPrim k a
    end
  end
.

Fixpoint decode_KEq (fuel : nat) (d : datum) {struct fuel} : option data_KEq :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KEq" [d0; d1; d2] =>
        f_f_type <- (decode_KType k) d0 ;;
        f_lhs <- (decode_KTerm k) d1 ;;
        f_rhs <- (decode_KTerm k) d2 ;;
        Some (make_KEq f_f_type f_lhs f_rhs)
    | _ => None
    end
  end
.

Fixpoint encode_KEq (fuel : nat) (x : data_KEq) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KEq f_f_type f_lhs f_rhs =>
        d0 <- (encode_KType k) f_f_type ;;
        d1 <- (encode_KTerm k) f_lhs ;;
        d2 <- (encode_KTerm k) f_rhs ;;
        Some (DRecord "KEq" [d0; d1; d2])
    end
  end
.

Fixpoint decode_KFalsity (fuel : nat) (d : datum) {struct fuel} : option data_KFalsity :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KFalsity" [] =>
        Some (make_KFalsity)
    | _ => None
    end
  end
.

Fixpoint encode_KFalsity (fuel : nat) (x : data_KFalsity) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KFalsity =>
        Some (DRecord "KFalsity" [])
    end
  end
.

Fixpoint decode_KAnd (fuel : nat) (d : datum) {struct fuel} : option data_KAnd :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KAnd" [d0; d1] =>
        f_left <- (decode_KProp k) d0 ;;
        f_right <- (decode_KProp k) d1 ;;
        Some (make_KAnd f_left f_right)
    | _ => None
    end
  end
with decode_KExists (fuel : nat) (d : datum) {struct fuel} : option data_KExists :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KExists" [d0; d1] =>
        f_binder <- (decode_KType k) d0 ;;
        f_body <- (decode_KProp k) d1 ;;
        Some (make_KExists f_binder f_body)
    | _ => None
    end
  end
with decode_KForall (fuel : nat) (d : datum) {struct fuel} : option data_KForall :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KForall" [d0; d1] =>
        f_binder <- (decode_KType k) d0 ;;
        f_body <- (decode_KProp k) d1 ;;
        Some (make_KForall f_binder f_body)
    | _ => None
    end
  end
with decode_KImplies (fuel : nat) (d : datum) {struct fuel} : option data_KImplies :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KImplies" [d0; d1] =>
        f_premise <- (decode_KProp k) d0 ;;
        f_conclusion <- (decode_KProp k) d1 ;;
        Some (make_KImplies f_premise f_conclusion)
    | _ => None
    end
  end
with decode_KOr (fuel : nat) (d : datum) {struct fuel} : option data_KOr :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KOr" [d0; d1] =>
        f_left <- (decode_KProp k) d0 ;;
        f_right <- (decode_KProp k) d1 ;;
        Some (make_KOr f_left f_right)
    | _ => None
    end
  end
with decode_KProp (fuel : nat) (d : datum) {struct fuel} : option data_KProp :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KProp" [d0] =>
        f_node <- (decode_KPropNode k) d0 ;;
        Some (make_KProp f_node)
    | _ => None
    end
  end
with decode_KPropNode (fuel : nat) (d : datum) {struct fuel} : option data_KPropNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KEq" _ => option_map choose_KEq (decode_KEq k d)
    | DRecord "KForall" _ => option_map choose_KForall (decode_KForall k d)
    | DRecord "KImplies" _ => option_map choose_KImplies (decode_KImplies k d)
    | DRecord "KAnd" _ => option_map choose_KAnd (decode_KAnd k d)
    | DRecord "KOr" _ => option_map choose_KOr (decode_KOr k d)
    | DRecord "KFalsity" _ => option_map choose_KFalsity (decode_KFalsity k d)
    | DRecord "KExists" _ => option_map choose_KExists (decode_KExists k d)
    | _ => None
    end
  end
.

Fixpoint encode_KAnd (fuel : nat) (x : data_KAnd) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KAnd f_left f_right =>
        d0 <- (encode_KProp k) f_left ;;
        d1 <- (encode_KProp k) f_right ;;
        Some (DRecord "KAnd" [d0; d1])
    end
  end
with encode_KExists (fuel : nat) (x : data_KExists) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KExists f_binder f_body =>
        d0 <- (encode_KType k) f_binder ;;
        d1 <- (encode_KProp k) f_body ;;
        Some (DRecord "KExists" [d0; d1])
    end
  end
with encode_KForall (fuel : nat) (x : data_KForall) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KForall f_binder f_body =>
        d0 <- (encode_KType k) f_binder ;;
        d1 <- (encode_KProp k) f_body ;;
        Some (DRecord "KForall" [d0; d1])
    end
  end
with encode_KImplies (fuel : nat) (x : data_KImplies) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KImplies f_premise f_conclusion =>
        d0 <- (encode_KProp k) f_premise ;;
        d1 <- (encode_KProp k) f_conclusion ;;
        Some (DRecord "KImplies" [d0; d1])
    end
  end
with encode_KOr (fuel : nat) (x : data_KOr) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KOr f_left f_right =>
        d0 <- (encode_KProp k) f_left ;;
        d1 <- (encode_KProp k) f_right ;;
        Some (DRecord "KOr" [d0; d1])
    end
  end
with encode_KProp (fuel : nat) (x : data_KProp) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KProp f_node =>
        d0 <- (encode_KPropNode k) f_node ;;
        Some (DRecord "KProp" [d0])
    end
  end
with encode_KPropNode (fuel : nat) (x : data_KPropNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_KEq a => encode_KEq k a
    | choose_KForall a => encode_KForall k a
    | choose_KImplies a => encode_KImplies k a
    | choose_KAnd a => encode_KAnd k a
    | choose_KOr a => encode_KOr k a
    | choose_KFalsity a => encode_KFalsity k a
    | choose_KExists a => encode_KExists k a
    end
  end
.

Fixpoint decode_Coefficient (fuel : nat) (d : datum) {struct fuel} : option data_Coefficient :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "Coefficient" [d0; d1] =>
        f_first <- decode_N d0 ;;
        f_second <- integer d1 ;;
        Some (make_Coefficient f_first f_second)
    | _ => None
    end
  end
.

Fixpoint encode_Coefficient (fuel : nat) (x : data_Coefficient) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_Coefficient f_first f_second =>
        d0 <- encode_N f_first ;;
        d1 <- encode_Z f_second ;;
        Some (DRecord "Coefficient" [d0; d1])
    end
  end
.

Fixpoint decode_KFarkas (fuel : nat) (d : datum) {struct fuel} : option data_KFarkas :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KFarkas" [d0] =>
        f_multipliers <- (list_of (decode_Coefficient k)) d0 ;;
        Some (make_KFarkas f_multipliers)
    | _ => None
    end
  end
.

Fixpoint encode_KFarkas (fuel : nat) (x : data_KFarkas) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KFarkas f_multipliers =>
        d0 <- (encode_sequence (encode_Coefficient k)) f_multipliers ;;
        Some (DRecord "KFarkas" [d0])
    end
  end
.

Fixpoint decode_KCertNode (fuel : nat) (d : datum) {struct fuel} : option data_KCertNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KFarkas" _ => option_map choose_KFarkas (decode_KFarkas k d)
    | DRecord "KSplit" _ => option_map choose_KSplit (decode_KSplit k d)
    | DRecord "KDisjunctionCases" _ => option_map choose_KDisjunctionCases (decode_KDisjunctionCases k d)
    | _ => None
    end
  end
with decode_KCertificate (fuel : nat) (d : datum) {struct fuel} : option data_KCertificate :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KCertificate" [d0] =>
        f_node <- (decode_KCertNode k) d0 ;;
        Some (make_KCertificate f_node)
    | _ => None
    end
  end
with decode_KDisjunctionCases (fuel : nat) (d : datum) {struct fuel} : option data_KDisjunctionCases :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KDisjunctionCases" [d0; d1; d2] =>
        f_disjunction <- decode_N d0 ;;
        f_first <- (decode_KCertificate k) d1 ;;
        f_second <- (decode_KCertificate k) d2 ;;
        Some (make_KDisjunctionCases f_disjunction f_first f_second)
    | _ => None
    end
  end
with decode_KSplit (fuel : nat) (d : datum) {struct fuel} : option data_KSplit :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KSplit" [d0; d1; d2; d3] =>
        f_terms <- (list_of (decode_Coefficient k)) d0 ;;
        f_constant <- integer d1 ;;
        f_at_most_zero <- (decode_KCertificate k) d2 ;;
        f_at_least_one <- (decode_KCertificate k) d3 ;;
        Some (make_KSplit f_terms f_constant f_at_most_zero f_at_least_one)
    | _ => None
    end
  end
.

Fixpoint encode_KCertNode (fuel : nat) (x : data_KCertNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_KFarkas a => encode_KFarkas k a
    | choose_KSplit a => encode_KSplit k a
    | choose_KDisjunctionCases a => encode_KDisjunctionCases k a
    end
  end
with encode_KCertificate (fuel : nat) (x : data_KCertificate) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KCertificate f_node =>
        d0 <- (encode_KCertNode k) f_node ;;
        Some (DRecord "KCertificate" [d0])
    end
  end
with encode_KDisjunctionCases (fuel : nat) (x : data_KDisjunctionCases) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KDisjunctionCases f_disjunction f_first f_second =>
        d0 <- encode_N f_disjunction ;;
        d1 <- (encode_KCertificate k) f_first ;;
        d2 <- (encode_KCertificate k) f_second ;;
        Some (DRecord "KDisjunctionCases" [d0; d1; d2])
    end
  end
with encode_KSplit (fuel : nat) (x : data_KSplit) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KSplit f_terms f_constant f_at_most_zero f_at_least_one =>
        d0 <- (encode_sequence (encode_Coefficient k)) f_terms ;;
        d1 <- encode_Z f_constant ;;
        d2 <- (encode_KCertificate k) f_at_most_zero ;;
        d3 <- (encode_KCertificate k) f_at_least_one ;;
        Some (DRecord "KSplit" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_KRefl (fuel : nat) (d : datum) {struct fuel} : option data_KRefl :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KRefl" [] =>
        Some (make_KRefl)
    | _ => None
    end
  end
.

Fixpoint encode_KRefl (fuel : nat) (x : data_KRefl) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KRefl =>
        Some (DRecord "KRefl" [])
    end
  end
.

Fixpoint decode_KFloatFact (fuel : nat) (d : datum) {struct fuel} : option data_KFloatFact :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KFloatFact" [d0; d1] =>
        f_row <- decode_N d0 ;;
        f_types <- (list_of (decode_KType k)) d1 ;;
        Some (make_KFloatFact f_row f_types)
    | _ => None
    end
  end
.

Fixpoint encode_KFloatFact (fuel : nat) (x : data_KFloatFact) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KFloatFact f_row f_types =>
        d0 <- encode_N f_row ;;
        d1 <- (encode_sequence (encode_KType k)) f_types ;;
        Some (DRecord "KFloatFact" [d0; d1])
    end
  end
.

Fixpoint decode_KHyp (fuel : nat) (d : datum) {struct fuel} : option data_KHyp :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KHyp" [d0] =>
        f_index_value <- decode_N d0 ;;
        Some (make_KHyp f_index_value)
    | _ => None
    end
  end
.

Fixpoint encode_KHyp (fuel : nat) (x : data_KHyp) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KHyp f_index_value =>
        d0 <- encode_N f_index_value ;;
        Some (DRecord "KHyp" [d0])
    end
  end
.

Fixpoint decode_KIntFact (fuel : nat) (d : datum) {struct fuel} : option data_KIntFact :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KIntFact" [d0; d1] =>
        f_row <- decode_N d0 ;;
        f_types <- (list_of (decode_KType k)) d1 ;;
        Some (make_KIntFact f_row f_types)
    | _ => None
    end
  end
.

Fixpoint encode_KIntFact (fuel : nat) (x : data_KIntFact) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KIntFact f_row f_types =>
        d0 <- encode_N f_row ;;
        d1 <- (encode_sequence (encode_KType k)) f_types ;;
        Some (DRecord "KIntFact" [d0; d1])
    end
  end
.

Fixpoint decode_KAllE (fuel : nat) (d : datum) {struct fuel} : option data_KAllE :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KAllE" [d0; d1; d2] =>
        f_quantified <- (decode_KProp k) d0 ;;
        f_evidence <- (decode_KProof k) d1 ;;
        f_argument <- (decode_KTerm k) d2 ;;
        Some (make_KAllE f_quantified f_evidence f_argument)
    | _ => None
    end
  end
with decode_KAllI (fuel : nat) (d : datum) {struct fuel} : option data_KAllI :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KAllI" [d0; d1] =>
        f_binder <- (decode_KType k) d0 ;;
        f_body <- (decode_KProof k) d1 ;;
        Some (make_KAllI f_binder f_body)
    | _ => None
    end
  end
with decode_KAndE (fuel : nat) (d : datum) {struct fuel} : option data_KAndE :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KAndE" [d0; d1; d2] =>
        f_conjunction <- (decode_KProp k) d0 ;;
        f_evidence <- (decode_KProof k) d1 ;;
        f_right <- boolean d2 ;;
        Some (make_KAndE f_conjunction f_evidence f_right)
    | _ => None
    end
  end
with decode_KAndI (fuel : nat) (d : datum) {struct fuel} : option data_KAndI :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KAndI" [d0; d1] =>
        f_left <- (decode_KProof k) d0 ;;
        f_right <- (decode_KProof k) d1 ;;
        Some (make_KAndI f_left f_right)
    | _ => None
    end
  end
with decode_KArithmeticFact (fuel : nat) (d : datum) {struct fuel} : option data_KArithmeticFact :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KArithmeticFact" [d0; d1] =>
        f_proposition <- (decode_KProp k) d0 ;;
        f_evidence <- (decode_KProof k) d1 ;;
        Some (make_KArithmeticFact f_proposition f_evidence)
    | _ => None
    end
  end
with decode_KCondE (fuel : nat) (d : datum) {struct fuel} : option data_KCondE :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KCondE" [d0; d1; d2; d3; d4; d5; d6] =>
        f_f_type <- (decode_KType k) d0 ;;
        f_condition <- (decode_KTerm k) d1 ;;
        f_when_true <- (decode_KTerm k) d2 ;;
        f_when_false <- (decode_KTerm k) d3 ;;
        f_motive <- (decode_KProp k) d4 ;;
        f_true_case <- (decode_KProof k) d5 ;;
        f_false_case <- (decode_KProof k) d6 ;;
        Some (make_KCondE f_f_type f_condition f_when_true f_when_false f_motive f_true_case f_false_case)
    | _ => None
    end
  end
with decode_KEqE (fuel : nat) (d : datum) {struct fuel} : option data_KEqE :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KEqE" [d0; d1; d2; d3; d4; d5] =>
        f_f_type <- (decode_KType k) d0 ;;
        f_lhs <- (decode_KTerm k) d1 ;;
        f_rhs <- (decode_KTerm k) d2 ;;
        f_motive <- (decode_KProp k) d3 ;;
        f_equality <- (decode_KProof k) d4 ;;
        f_evidence <- (decode_KProof k) d5 ;;
        Some (make_KEqE f_f_type f_lhs f_rhs f_motive f_equality f_evidence)
    | _ => None
    end
  end
with decode_KExE (fuel : nat) (d : datum) {struct fuel} : option data_KExE :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KExE" [d0; d1; d2] =>
        f_existential <- (decode_KProp k) d0 ;;
        f_evidence <- (decode_KProof k) d1 ;;
        f_consequence <- (decode_KProof k) d2 ;;
        Some (make_KExE f_existential f_evidence f_consequence)
    | _ => None
    end
  end
with decode_KExI (fuel : nat) (d : datum) {struct fuel} : option data_KExI :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KExI" [d0; d1; d2; d3] =>
        f_binder <- (decode_KType k) d0 ;;
        f_witness <- (decode_KTerm k) d1 ;;
        f_body <- (decode_KProp k) d2 ;;
        f_evidence <- (decode_KProof k) d3 ;;
        Some (make_KExI f_binder f_witness f_body f_evidence)
    | _ => None
    end
  end
with decode_KFalseE (fuel : nat) (d : datum) {struct fuel} : option data_KFalseE :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KFalseE" [d0] =>
        f_evidence <- (decode_KProof k) d0 ;;
        Some (make_KFalseE f_evidence)
    | _ => None
    end
  end
with decode_KImpE (fuel : nat) (d : datum) {struct fuel} : option data_KImpE :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KImpE" [d0; d1; d2] =>
        f_implication <- (decode_KProp k) d0 ;;
        f_evidence <- (decode_KProof k) d1 ;;
        f_premise <- (decode_KProof k) d2 ;;
        Some (make_KImpE f_implication f_evidence f_premise)
    | _ => None
    end
  end
with decode_KImpI (fuel : nat) (d : datum) {struct fuel} : option data_KImpI :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KImpI" [d0; d1] =>
        f_premise <- (decode_KProp k) d0 ;;
        f_body <- (decode_KProof k) d1 ;;
        Some (make_KImpI f_premise f_body)
    | _ => None
    end
  end
with decode_KInd (fuel : nat) (d : datum) {struct fuel} : option data_KInd :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KInd" [d0; d1; d2] =>
        f_binder <- (decode_KType k) d0 ;;
        f_base <- (decode_KProof k) d1 ;;
        f_step <- (decode_KProof k) d2 ;;
        Some (make_KInd f_binder f_base f_step)
    | _ => None
    end
  end
with decode_KLinear (fuel : nat) (d : datum) {struct fuel} : option data_KLinear :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KLinear" [d0; d1] =>
        f_facts <- (list_of (decode_KArithmeticFact k)) d0 ;;
        f_certificate <- (decode_KCertificate k) d1 ;;
        Some (make_KLinear f_facts f_certificate)
    | _ => None
    end
  end
with decode_KOrE (fuel : nat) (d : datum) {struct fuel} : option data_KOrE :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KOrE" [d0; d1; d2; d3] =>
        f_disjunction <- (decode_KProp k) d0 ;;
        f_evidence <- (decode_KProof k) d1 ;;
        f_left_case <- (decode_KProof k) d2 ;;
        f_right_case <- (decode_KProof k) d3 ;;
        Some (make_KOrE f_disjunction f_evidence f_left_case f_right_case)
    | _ => None
    end
  end
with decode_KOrI (fuel : nat) (d : datum) {struct fuel} : option data_KOrI :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KOrI" [d0; d1] =>
        f_evidence <- (decode_KProof k) d0 ;;
        f_right <- boolean d1 ;;
        Some (make_KOrI f_evidence f_right)
    | _ => None
    end
  end
with decode_KProof (fuel : nat) (d : datum) {struct fuel} : option data_KProof :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KProof" [d0] =>
        f_node <- (decode_KProofNode k) d0 ;;
        Some (make_KProof f_node)
    | _ => None
    end
  end
with decode_KProofNode (fuel : nat) (d : datum) {struct fuel} : option data_KProofNode :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KRefl" _ => option_map choose_KRefl (decode_KRefl k d)
    | DRecord "KAllI" _ => option_map choose_KAllI (decode_KAllI k d)
    | DRecord "KAllE" _ => option_map choose_KAllE (decode_KAllE k d)
    | DRecord "KHyp" _ => option_map choose_KHyp (decode_KHyp k d)
    | DRecord "KImpI" _ => option_map choose_KImpI (decode_KImpI k d)
    | DRecord "KImpE" _ => option_map choose_KImpE (decode_KImpE k d)
    | DRecord "KEqE" _ => option_map choose_KEqE (decode_KEqE k d)
    | DRecord "KCondE" _ => option_map choose_KCondE (decode_KCondE k d)
    | DRecord "KLinear" _ => option_map choose_KLinear (decode_KLinear k d)
    | DRecord "KAndI" _ => option_map choose_KAndI (decode_KAndI k d)
    | DRecord "KAndE" _ => option_map choose_KAndE (decode_KAndE k d)
    | DRecord "KOrI" _ => option_map choose_KOrI (decode_KOrI k d)
    | DRecord "KOrE" _ => option_map choose_KOrE (decode_KOrE k d)
    | DRecord "KFalseE" _ => option_map choose_KFalseE (decode_KFalseE k d)
    | DRecord "KInd" _ => option_map choose_KInd (decode_KInd k d)
    | DRecord "KExI" _ => option_map choose_KExI (decode_KExI k d)
    | DRecord "KExE" _ => option_map choose_KExE (decode_KExE k d)
    | DRecord "KFloatFact" _ => option_map choose_KFloatFact (decode_KFloatFact k d)
    | DRecord "KIntFact" _ => option_map choose_KIntFact (decode_KIntFact k d)
    | _ => None
    end
  end
.

Fixpoint encode_KAllE (fuel : nat) (x : data_KAllE) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KAllE f_quantified f_evidence f_argument =>
        d0 <- (encode_KProp k) f_quantified ;;
        d1 <- (encode_KProof k) f_evidence ;;
        d2 <- (encode_KTerm k) f_argument ;;
        Some (DRecord "KAllE" [d0; d1; d2])
    end
  end
with encode_KAllI (fuel : nat) (x : data_KAllI) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KAllI f_binder f_body =>
        d0 <- (encode_KType k) f_binder ;;
        d1 <- (encode_KProof k) f_body ;;
        Some (DRecord "KAllI" [d0; d1])
    end
  end
with encode_KAndE (fuel : nat) (x : data_KAndE) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KAndE f_conjunction f_evidence f_right =>
        d0 <- (encode_KProp k) f_conjunction ;;
        d1 <- (encode_KProof k) f_evidence ;;
        d2 <- encode_bool f_right ;;
        Some (DRecord "KAndE" [d0; d1; d2])
    end
  end
with encode_KAndI (fuel : nat) (x : data_KAndI) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KAndI f_left f_right =>
        d0 <- (encode_KProof k) f_left ;;
        d1 <- (encode_KProof k) f_right ;;
        Some (DRecord "KAndI" [d0; d1])
    end
  end
with encode_KArithmeticFact (fuel : nat) (x : data_KArithmeticFact) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KArithmeticFact f_proposition f_evidence =>
        d0 <- (encode_KProp k) f_proposition ;;
        d1 <- (encode_KProof k) f_evidence ;;
        Some (DRecord "KArithmeticFact" [d0; d1])
    end
  end
with encode_KCondE (fuel : nat) (x : data_KCondE) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KCondE f_f_type f_condition f_when_true f_when_false f_motive f_true_case f_false_case =>
        d0 <- (encode_KType k) f_f_type ;;
        d1 <- (encode_KTerm k) f_condition ;;
        d2 <- (encode_KTerm k) f_when_true ;;
        d3 <- (encode_KTerm k) f_when_false ;;
        d4 <- (encode_KProp k) f_motive ;;
        d5 <- (encode_KProof k) f_true_case ;;
        d6 <- (encode_KProof k) f_false_case ;;
        Some (DRecord "KCondE" [d0; d1; d2; d3; d4; d5; d6])
    end
  end
with encode_KEqE (fuel : nat) (x : data_KEqE) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KEqE f_f_type f_lhs f_rhs f_motive f_equality f_evidence =>
        d0 <- (encode_KType k) f_f_type ;;
        d1 <- (encode_KTerm k) f_lhs ;;
        d2 <- (encode_KTerm k) f_rhs ;;
        d3 <- (encode_KProp k) f_motive ;;
        d4 <- (encode_KProof k) f_equality ;;
        d5 <- (encode_KProof k) f_evidence ;;
        Some (DRecord "KEqE" [d0; d1; d2; d3; d4; d5])
    end
  end
with encode_KExE (fuel : nat) (x : data_KExE) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KExE f_existential f_evidence f_consequence =>
        d0 <- (encode_KProp k) f_existential ;;
        d1 <- (encode_KProof k) f_evidence ;;
        d2 <- (encode_KProof k) f_consequence ;;
        Some (DRecord "KExE" [d0; d1; d2])
    end
  end
with encode_KExI (fuel : nat) (x : data_KExI) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KExI f_binder f_witness f_body f_evidence =>
        d0 <- (encode_KType k) f_binder ;;
        d1 <- (encode_KTerm k) f_witness ;;
        d2 <- (encode_KProp k) f_body ;;
        d3 <- (encode_KProof k) f_evidence ;;
        Some (DRecord "KExI" [d0; d1; d2; d3])
    end
  end
with encode_KFalseE (fuel : nat) (x : data_KFalseE) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KFalseE f_evidence =>
        d0 <- (encode_KProof k) f_evidence ;;
        Some (DRecord "KFalseE" [d0])
    end
  end
with encode_KImpE (fuel : nat) (x : data_KImpE) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KImpE f_implication f_evidence f_premise =>
        d0 <- (encode_KProp k) f_implication ;;
        d1 <- (encode_KProof k) f_evidence ;;
        d2 <- (encode_KProof k) f_premise ;;
        Some (DRecord "KImpE" [d0; d1; d2])
    end
  end
with encode_KImpI (fuel : nat) (x : data_KImpI) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KImpI f_premise f_body =>
        d0 <- (encode_KProp k) f_premise ;;
        d1 <- (encode_KProof k) f_body ;;
        Some (DRecord "KImpI" [d0; d1])
    end
  end
with encode_KInd (fuel : nat) (x : data_KInd) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KInd f_binder f_base f_step =>
        d0 <- (encode_KType k) f_binder ;;
        d1 <- (encode_KProof k) f_base ;;
        d2 <- (encode_KProof k) f_step ;;
        Some (DRecord "KInd" [d0; d1; d2])
    end
  end
with encode_KLinear (fuel : nat) (x : data_KLinear) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KLinear f_facts f_certificate =>
        d0 <- (encode_sequence (encode_KArithmeticFact k)) f_facts ;;
        d1 <- (encode_KCertificate k) f_certificate ;;
        Some (DRecord "KLinear" [d0; d1])
    end
  end
with encode_KOrE (fuel : nat) (x : data_KOrE) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KOrE f_disjunction f_evidence f_left_case f_right_case =>
        d0 <- (encode_KProp k) f_disjunction ;;
        d1 <- (encode_KProof k) f_evidence ;;
        d2 <- (encode_KProof k) f_left_case ;;
        d3 <- (encode_KProof k) f_right_case ;;
        Some (DRecord "KOrE" [d0; d1; d2; d3])
    end
  end
with encode_KOrI (fuel : nat) (x : data_KOrI) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KOrI f_evidence f_right =>
        d0 <- (encode_KProof k) f_evidence ;;
        d1 <- encode_bool f_right ;;
        Some (DRecord "KOrI" [d0; d1])
    end
  end
with encode_KProof (fuel : nat) (x : data_KProof) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KProof f_node =>
        d0 <- (encode_KProofNode k) f_node ;;
        Some (DRecord "KProof" [d0])
    end
  end
with encode_KProofNode (fuel : nat) (x : data_KProofNode) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | choose_KRefl a => encode_KRefl k a
    | choose_KAllI a => encode_KAllI k a
    | choose_KAllE a => encode_KAllE k a
    | choose_KHyp a => encode_KHyp k a
    | choose_KImpI a => encode_KImpI k a
    | choose_KImpE a => encode_KImpE k a
    | choose_KEqE a => encode_KEqE k a
    | choose_KCondE a => encode_KCondE k a
    | choose_KLinear a => encode_KLinear k a
    | choose_KAndI a => encode_KAndI k a
    | choose_KAndE a => encode_KAndE k a
    | choose_KOrI a => encode_KOrI k a
    | choose_KOrE a => encode_KOrE k a
    | choose_KFalseE a => encode_KFalseE k a
    | choose_KInd a => encode_KInd k a
    | choose_KExI a => encode_KExI k a
    | choose_KExE a => encode_KExE k a
    | choose_KFloatFact a => encode_KFloatFact k a
    | choose_KIntFact a => encode_KIntFact k a
    end
  end
.

Fixpoint decode_KDefinition (fuel : nat) (d : datum) {struct fuel} : option data_KDefinition :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "KDefinition" [d0; d1; d2; d3; d4] =>
        f_id_value <- decode_N d0 ;;
        f_name <- bytes d1 ;;
        f_parameters <- (list_of (decode_KType k)) d2 ;;
        f_result <- (decode_KType k) d3 ;;
        f_body <- (decode_KTerm k) d4 ;;
        Some (make_KDefinition f_id_value f_name f_parameters f_result f_body)
    | _ => None
    end
  end
.

Fixpoint encode_KDefinition (fuel : nat) (x : data_KDefinition) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_KDefinition f_id_value f_name f_parameters f_result f_body =>
        d0 <- encode_N f_id_value ;;
        d1 <- encode_string f_name ;;
        d2 <- (encode_sequence (encode_KType k)) f_parameters ;;
        d3 <- (encode_KType k) f_result ;;
        d4 <- (encode_KTerm k) f_body ;;
        Some (DRecord "KDefinition" [d0; d1; d2; d3; d4])
    end
  end
.

Fixpoint decode_OPremise (fuel : nat) (d : datum) {struct fuel} : option data_OPremise :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OPremise" [d0; d1; d2; d3; d4; d5] =>
        f_law_value <- decode_N d0 ;;
        f_name <- bytes d1 ;;
        f_identity_digest <- bytes d2 ;;
        f_location <- (decode_Location k) d3 ;;
        f_proposition <- (decode_KProp k) d4 ;;
        f_direct <- boolean d5 ;;
        Some (make_OPremise f_law_value f_name f_identity_digest f_location f_proposition f_direct)
    | _ => None
    end
  end
.

Fixpoint encode_OPremise (fuel : nat) (x : data_OPremise) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OPremise f_law_value f_name f_identity_digest f_location f_proposition f_direct =>
        d0 <- encode_N f_law_value ;;
        d1 <- encode_string f_name ;;
        d2 <- encode_string f_identity_digest ;;
        d3 <- (encode_Location k) f_location ;;
        d4 <- (encode_KProp k) f_proposition ;;
        d5 <- encode_bool f_direct ;;
        Some (DRecord "OPremise" [d0; d1; d2; d3; d4; d5])
    end
  end
.

Fixpoint decode_OProofUse (fuel : nat) (d : datum) {struct fuel} : option data_OProofUse :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OProofUse" [d0; d1] =>
        f_name <- bytes d0 ;;
        f_location <- (decode_Location k) d1 ;;
        Some (make_OProofUse f_name f_location)
    | _ => None
    end
  end
.

Fixpoint encode_OProofUse (fuel : nat) (x : data_OProofUse) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OProofUse f_name f_location =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_Location k) f_location ;;
        Some (DRecord "OProofUse" [d0; d1])
    end
  end
.

Fixpoint decode_OLawUse (fuel : nat) (d : datum) {struct fuel} : option data_OLawUse :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OLawUse" [d0; d1] =>
        f_name <- bytes d0 ;;
        f_location <- (decode_Location k) d1 ;;
        Some (make_OLawUse f_name f_location)
    | _ => None
    end
  end
.

Fixpoint encode_OLawUse (fuel : nat) (x : data_OLawUse) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OLawUse f_name f_location =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_Location k) f_location ;;
        Some (DRecord "OLawUse" [d0; d1])
    end
  end
.

Definition decode_OUse (fuel : nat) (d : datum) : option data_OUse :=
  match d with
  | DRecord "OProofUse" _ => option_map choose_OProofUse (decode_OProofUse fuel d)
  | DRecord "OLawUse" _ => option_map choose_OLawUse (decode_OLawUse fuel d)
  | _ => None
  end.

Definition encode_OUse (fuel : nat) (x : data_OUse) : option datum :=
  match x with
  | choose_OProofUse a => encode_OProofUse fuel a
  | choose_OLawUse a => encode_OLawUse fuel a
  end.

Definition decode_ORecordedLaw (fuel : nat) (d : datum) : option data_ORecordedLaw :=
  match fuel, d with
  | S k, DRecord "ORecordedLaw" [d0; d1; d2; d3] =>
      law <- decode_N d0 ;;
      source <- bytes d1 ;;
      assumptions <- list_of (decode_OPremise k) d2 ;;
      term <- decode_KProof k d3 ;;
      Some (make_ORecordedLaw law source assumptions term)
  | _, _ => None
  end.

Definition encode_ORecordedLaw (fuel : nat) (x : data_ORecordedLaw) : option datum :=
  match fuel, x with
  | S k, make_ORecordedLaw law source assumptions term =>
      d0 <- encode_N law ;;
      d1 <- encode_string source ;;
      d2 <- encode_sequence (encode_OPremise k) assumptions ;;
      d3 <- encode_KProof k term ;;
      Some (DRecord "ORecordedLaw" [d0; d1; d2; d3])
  | O, _ => None
  end.

Fixpoint decode_OObligation (fuel : nat) (d : datum) {struct fuel} : option data_OObligation :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OObligation" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13] =>
        f_id_digest <- bytes d0 ;;
        f_origin <- decode_N d1 ;;
        f_subject <- bytes d2 ;;
        f_law <- (optional decode_N) d3 ;;
        f_f_proof <- (optional decode_N) d4 ;;
        f_trusted <- boolean d5 ;;
        f_goal <- (decode_KProp k) d6 ;;
        f_range <- (decode_Range k) d7 ;;
        f_evidence <- (optional (decode_KProof k)) d8 ;;
        f_assumptions <- (list_of (decode_OPremise k)) d9 ;;
        f_uses <- (list_of (decode_OUse k)) d10 ;;
        f_refusal <- (optional bytes) d11 ;;
        f_explanation <- (list_of bytes) d12 ;;
        f_binder_names <- (list_of bytes) d13 ;;
        Some (make_OObligation f_id_digest f_origin f_subject f_law f_f_proof f_trusted f_goal f_range f_evidence f_assumptions f_uses f_refusal f_explanation f_binder_names)
    | _ => None
    end
  end
.

Fixpoint encode_OObligation (fuel : nat) (x : data_OObligation) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OObligation f_id_digest f_origin f_subject f_law f_f_proof f_trusted f_goal f_range f_evidence f_assumptions f_uses f_refusal f_explanation f_binder_names =>
        d0 <- encode_string f_id_digest ;;
        d1 <- encode_N f_origin ;;
        d2 <- encode_string f_subject ;;
        d3 <- (encode_optional encode_N) f_law ;;
        d4 <- (encode_optional encode_N) f_f_proof ;;
        d5 <- encode_bool f_trusted ;;
        d6 <- (encode_KProp k) f_goal ;;
        d7 <- (encode_Range k) f_range ;;
        d8 <- (encode_optional (encode_KProof k)) f_evidence ;;
        d9 <- (encode_sequence (encode_OPremise k)) f_assumptions ;;
        d10 <- (encode_sequence (encode_OUse k)) f_uses ;;
        d11 <- (encode_optional encode_string) f_refusal ;;
        d12 <- (encode_sequence encode_string) f_explanation ;;
        d13 <- (encode_sequence encode_string) f_binder_names ;;
        Some (DRecord "OObligation" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13])
    end
  end
.

Fixpoint decode_OPathClaim (fuel : nat) (d : datum) {struct fuel} : option data_OPathClaim :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OPathClaim" [d0; d1; d2; d3; d4; d5] =>
        f_obligation <- decode_N d0 ;;
        f_f_proof <- (optional decode_N) d1 ;;
        f_evidence <- bytes d2 ;;
        f_arguments <- (list_of (decode_KTerm k)) d3 ;;
        f_argument_types <- (list_of (decode_KType k)) d4 ;;
        f_location <- (decode_Location k) d5 ;;
        Some (make_OPathClaim f_obligation f_f_proof f_evidence f_arguments f_argument_types f_location)
    | _ => None
    end
  end
.

Fixpoint encode_OPathClaim (fuel : nat) (x : data_OPathClaim) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OPathClaim f_obligation f_f_proof f_evidence f_arguments f_argument_types f_location =>
        d0 <- encode_N f_obligation ;;
        d1 <- (encode_optional encode_N) f_f_proof ;;
        d2 <- encode_string f_evidence ;;
        d3 <- (encode_sequence (encode_KTerm k)) f_arguments ;;
        d4 <- (encode_sequence (encode_KType k)) f_argument_types ;;
        d5 <- (encode_Location k) f_location ;;
        Some (DRecord "OPathClaim" [d0; d1; d2; d3; d4; d5])
    end
  end
.

Fixpoint decode_OWrittenProof (fuel : nat) (d : datum) {struct fuel} : option data_OWrittenProof :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OWrittenProof" [d0; d1; d2; d3; d4; d5; d6; d7; d8] =>
        f_id_value <- decode_N d0 ;;
        f_name <- bytes d1 ;;
        f_law <- (optional decode_N) d2 ;;
        f_goal <- (decode_KProp k) d3 ;;
        f_closes_law <- boolean d4 ;;
        f_assumptions <- (list_of (decode_OPremise k)) d5 ;;
        f_uses <- (list_of (decode_OUse k)) d6 ;;
        f_term <- (decode_KProof k) d7 ;;
        f_range <- (decode_Range k) d8 ;;
        Some (make_OWrittenProof f_id_value f_name f_law f_goal f_closes_law f_assumptions f_uses f_term f_range)
    | _ => None
    end
  end
.

Fixpoint encode_OWrittenProof (fuel : nat) (x : data_OWrittenProof) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OWrittenProof f_id_value f_name f_law f_goal f_closes_law f_assumptions f_uses f_term f_range =>
        d0 <- encode_N f_id_value ;;
        d1 <- encode_string f_name ;;
        d2 <- (encode_optional encode_N) f_law ;;
        d3 <- (encode_KProp k) f_goal ;;
        d4 <- encode_bool f_closes_law ;;
        d5 <- (encode_sequence (encode_OPremise k)) f_assumptions ;;
        d6 <- (encode_sequence (encode_OUse k)) f_uses ;;
        d7 <- (encode_KProof k) f_term ;;
        d8 <- (encode_Range k) f_range ;;
        Some (DRecord "OWrittenProof" [d0; d1; d2; d3; d4; d5; d6; d7; d8])
    end
  end
.

Fixpoint decode_ORefinement (fuel : nat) (d : datum) {struct fuel} : option data_ORefinement :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "ORefinement" [d0; d1; d2; d3; d4; d5; d6; d7] =>
        f_name <- bytes d0 ;;
        f_parameters <- (list_of (decode_KType k)) d1 ;;
        f_predicate <- (decode_KProp k) d2 ;;
        f_f_identity <- bytes d3 ;;
        f_statement <- bytes d4 ;;
        f_unvalidatable <- (optional bytes) d5 ;;
        f_index_requirements <- (optional (decode_KProp k)) d6 ;;
        f_verification_carrier <- (optional (decode_VType k)) d7 ;;
        Some (make_ORefinement f_name f_parameters f_predicate f_f_identity f_statement f_unvalidatable f_index_requirements f_verification_carrier)
    | _ => None
    end
  end
.

Fixpoint encode_ORefinement (fuel : nat) (x : data_ORefinement) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_ORefinement f_name f_parameters f_predicate f_f_identity f_statement f_unvalidatable f_index_requirements f_verification_carrier =>
        d0 <- encode_string f_name ;;
        d1 <- (encode_sequence (encode_KType k)) f_parameters ;;
        d2 <- (encode_KProp k) f_predicate ;;
        d3 <- encode_string f_f_identity ;;
        d4 <- encode_string f_statement ;;
        d5 <- (encode_optional encode_string) f_unvalidatable ;;
        d6 <- (encode_optional (encode_KProp k)) f_index_requirements ;;
        d7 <- (encode_optional (encode_VType k)) f_verification_carrier ;;
        Some (DRecord "ORefinement" [d0; d1; d2; d3; d4; d5; d6; d7])
    end
  end
.

Fixpoint decode_OMemoryAssumption (fuel : nat) (d : datum) {struct fuel} : option data_OMemoryAssumption :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OMemoryAssumption" [d0; d1; d2; d3] =>
        f_name <- bytes d0 ;;
        f_identity_digest <- bytes d1 ;;
        f_location <- (decode_Location k) d2 ;;
        f_statement <- bytes d3 ;;
        Some (make_OMemoryAssumption f_name f_identity_digest f_location f_statement)
    | _ => None
    end
  end
.

Fixpoint encode_OMemoryAssumption (fuel : nat) (x : data_OMemoryAssumption) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OMemoryAssumption f_name f_identity_digest f_location f_statement =>
        d0 <- encode_string f_name ;;
        d1 <- encode_string f_identity_digest ;;
        d2 <- (encode_Location k) f_location ;;
        d3 <- encode_string f_statement ;;
        Some (DRecord "OMemoryAssumption" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_OGuarded (fuel : nat) (d : datum) {struct fuel} : option data_OGuarded :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OGuarded" [d0; d1; d2; d3; d4; d5; d6] =>
        f_function <- bytes d0 ;;
        f_name <- bytes d1 ;;
        f_definition_value <- decode_N d2 ;;
        f_parameters <- (list_of (decode_KType k)) d3 ;;
        f_precondition <- (decode_KProp k) d4 ;;
        f_statement <- bytes d5 ;;
        f_characterized <- boolean d6 ;;
        Some (make_OGuarded f_function f_name f_definition_value f_parameters f_precondition f_statement f_characterized)
    | _ => None
    end
  end
.

Fixpoint encode_OGuarded (fuel : nat) (x : data_OGuarded) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OGuarded f_function f_name f_definition_value f_parameters f_precondition f_statement f_characterized =>
        d0 <- encode_string f_function ;;
        d1 <- encode_string f_name ;;
        d2 <- encode_N f_definition_value ;;
        d3 <- (encode_sequence (encode_KType k)) f_parameters ;;
        d4 <- (encode_KProp k) f_precondition ;;
        d5 <- encode_string f_statement ;;
        d6 <- encode_bool f_characterized ;;
        Some (DRecord "OGuarded" [d0; d1; d2; d3; d4; d5; d6])
    end
  end
.

Fixpoint decode_OCharacterization (fuel : nat) (d : datum) {struct fuel} : option data_OCharacterization :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OCharacterization" [d0; d1] =>
        f_function <- bytes d0 ;;
        f_contract <- decode_N d1 ;;
        Some (make_OCharacterization f_function f_contract)
    | _ => None
    end
  end
.

Fixpoint encode_OCharacterization (fuel : nat) (x : data_OCharacterization) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OCharacterization f_function f_contract =>
        d0 <- encode_string f_function ;;
        d1 <- encode_N f_contract ;;
        Some (DRecord "OCharacterization" [d0; d1])
    end
  end
.

Fixpoint decode_OObservedWritten (fuel : nat) (d : datum) {struct fuel} : option data_OObservedWritten :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OObservedWritten" [d0; d1; d2] =>
        f_definitions <- (list_of (decode_KDefinition k)) d0 ;;
        f_f_proof <- (decode_OWrittenProof k) d1 ;;
        f_accepted <- boolean d2 ;;
        Some (make_OObservedWritten f_definitions f_f_proof f_accepted)
    | _ => None
    end
  end
.

Fixpoint encode_OObservedWritten (fuel : nat) (x : data_OObservedWritten) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OObservedWritten f_definitions f_f_proof f_accepted =>
        d0 <- (encode_sequence (encode_KDefinition k)) f_definitions ;;
        d1 <- (encode_OWrittenProof k) f_f_proof ;;
        d2 <- encode_bool f_accepted ;;
        Some (DRecord "OObservedWritten" [d0; d1; d2])
    end
  end
.

Fixpoint decode_OObservedAuxiliary (fuel : nat) (d : datum) {struct fuel} : option data_OObservedAuxiliary :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OObservedAuxiliary" [d0; d1; d2; d3; d4; d5] =>
        f_definitions <- (list_of (decode_KDefinition k)) d0 ;;
        f_origin <- bytes d1 ;;
        f_goal <- (decode_KProp k) d2 ;;
        f_f_proof <- (decode_KProof k) d3 ;;
        f_location <- (decode_Location k) d4 ;;
        f_accepted <- boolean d5 ;;
        Some (make_OObservedAuxiliary f_definitions f_origin f_goal f_f_proof f_location f_accepted)
    | _ => None
    end
  end
.

Fixpoint encode_OObservedAuxiliary (fuel : nat) (x : data_OObservedAuxiliary) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OObservedAuxiliary f_definitions f_origin f_goal f_f_proof f_location f_accepted =>
        d0 <- (encode_sequence (encode_KDefinition k)) f_definitions ;;
        d1 <- encode_string f_origin ;;
        d2 <- (encode_KProp k) f_goal ;;
        d3 <- (encode_KProof k) f_f_proof ;;
        d4 <- (encode_Location k) f_location ;;
        d5 <- encode_bool f_accepted ;;
        Some (DRecord "OObservedAuxiliary" [d0; d1; d2; d3; d4; d5])
    end
  end
.

Fixpoint decode_OValidation (fuel : nat) (d : datum) {struct fuel} : option data_OValidation :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OValidation" [d0; d1; d2] =>
        f_refinement <- bytes d0 ;;
        f_predicate <- bytes d1 ;;
        f_location <- (decode_Location k) d2 ;;
        Some (make_OValidation f_refinement f_predicate f_location)
    | _ => None
    end
  end
.

Fixpoint encode_OValidation (fuel : nat) (x : data_OValidation) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OValidation f_refinement f_predicate f_location =>
        d0 <- encode_string f_refinement ;;
        d1 <- encode_string f_predicate ;;
        d2 <- (encode_Location k) f_location ;;
        Some (DRecord "OValidation" [d0; d1; d2])
    end
  end
.

Fixpoint decode_OCallPrecondition (fuel : nat) (d : datum) {struct fuel} : option data_OCallPrecondition :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OCallPrecondition" [d0; d1] =>
        f_obligation <- decode_N d0 ;;
        f_reasoning_goal <- (decode_KProp k) d1 ;;
        Some (make_OCallPrecondition f_obligation f_reasoning_goal)
    | _ => None
    end
  end
.

Fixpoint encode_OCallPrecondition (fuel : nat) (x : data_OCallPrecondition) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OCallPrecondition f_obligation f_reasoning_goal =>
        d0 <- encode_N f_obligation ;;
        d1 <- (encode_KProp k) f_reasoning_goal ;;
        Some (DRecord "OCallPrecondition" [d0; d1])
    end
  end
.

Fixpoint decode_OCall (fuel : nat) (d : datum) {struct fuel} : option data_OCall :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OCall" [d0; d1; d2; d3; d4; d5; d6; d7] =>
        f_callee_value <- decode_N d0 ;;
        f_callee_name <- bytes d1 ;;
        f_arguments <- (list_of (decode_KTerm k)) d2 ;;
        f_value <- (decode_KTerm k) d3 ;;
        f_result <- (decode_KType k) d4 ;;
        f_postcondition <- (decode_KProp k) d5 ;;
        f_preconditions <- (list_of (decode_OCallPrecondition k)) d6 ;;
        f_conditions <- decode_N d7 ;;
        Some (make_OCall f_callee_value f_callee_name f_arguments f_value f_result f_postcondition f_preconditions f_conditions)
    | _ => None
    end
  end
.

Fixpoint encode_OCall (fuel : nat) (x : data_OCall) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OCall f_callee_value f_callee_name f_arguments f_value f_result f_postcondition f_preconditions f_conditions =>
        d0 <- encode_N f_callee_value ;;
        d1 <- encode_string f_callee_name ;;
        d2 <- (encode_sequence (encode_KTerm k)) f_arguments ;;
        d3 <- (encode_KTerm k) f_value ;;
        d4 <- (encode_KType k) f_result ;;
        d5 <- (encode_KProp k) f_postcondition ;;
        d6 <- (encode_sequence (encode_OCallPrecondition k)) f_preconditions ;;
        d7 <- encode_N f_conditions ;;
        Some (DRecord "OCall" [d0; d1; d2; d3; d4; d5; d6; d7])
    end
  end
.

Fixpoint decode_OPathCondition (fuel : nat) (d : datum) {struct fuel} : option data_OPathCondition :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OPathCondition" [d0; d1; d2] =>
        f_actual <- (decode_KProp k) d0 ;;
        f_f_abstract <- (decode_KProp k) d1 ;;
        f_calls <- decode_N d2 ;;
        Some (make_OPathCondition f_actual f_f_abstract f_calls)
    | _ => None
    end
  end
.

Fixpoint encode_OPathCondition (fuel : nat) (x : data_OPathCondition) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OPathCondition f_actual f_f_abstract f_calls =>
        d0 <- (encode_KProp k) f_actual ;;
        d1 <- (encode_KProp k) f_f_abstract ;;
        d2 <- encode_N f_calls ;;
        Some (DRecord "OPathCondition" [d0; d1; d2])
    end
  end
.

Fixpoint decode_OReturnPath (fuel : nat) (d : datum) {struct fuel} : option data_OReturnPath :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OReturnPath" [d0; d1; d2; d3; d4] =>
        f_conditions <- (list_of (decode_OPathCondition k)) d0 ;;
        f_calls <- (list_of (decode_OCall k)) d1 ;;
        f_returned_value <- (decode_KTerm k) d2 ;;
        f_obligation <- decode_N d3 ;;
        f_reasoning_goal <- (decode_KProp k) d4 ;;
        Some (make_OReturnPath f_conditions f_calls f_returned_value f_obligation f_reasoning_goal)
    | _ => None
    end
  end
.

Fixpoint encode_OReturnPath (fuel : nat) (x : data_OReturnPath) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OReturnPath f_conditions f_calls f_returned_value f_obligation f_reasoning_goal =>
        d0 <- (encode_sequence (encode_OPathCondition k)) f_conditions ;;
        d1 <- (encode_sequence (encode_OCall k)) f_calls ;;
        d2 <- (encode_KTerm k) f_returned_value ;;
        d3 <- encode_N f_obligation ;;
        d4 <- (encode_KProp k) f_reasoning_goal ;;
        Some (DRecord "OReturnPath" [d0; d1; d2; d3; d4])
    end
  end
.

Fixpoint decode_OCondition (fuel : nat) (d : datum) {struct fuel} : option data_OCondition :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OCondition" [d0; d1] =>
        f_obligation <- decode_N d0 ;;
        f_callees <- (list_of decode_N) d1 ;;
        Some (make_OCondition f_obligation f_callees)
    | _ => None
    end
  end
.

Fixpoint encode_OCondition (fuel : nat) (x : data_OCondition) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OCondition f_obligation f_callees =>
        d0 <- encode_N f_obligation ;;
        d1 <- (encode_sequence encode_N) f_callees ;;
        Some (DRecord "OCondition" [d0; d1])
    end
  end
.

Fixpoint decode_OLibrary (fuel : nat) (d : datum) {struct fuel} : option data_OLibrary :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OLibrary" [d0; d1; d2; d3; d4; d5; d6] =>
        f_symbol <- bytes d0 ;;
        f_name <- bytes d1 ;;
        f_library <- (decode_LibraryCall k) d2 ;;
        f_parameters <- (list_of (decode_KType k)) d3 ;;
        f_result <- (decode_KType k) d4 ;;
        f_preconditions <- (list_of (decode_KProp k)) d5 ;;
        f_postcondition <- (optional (decode_KProp k)) d6 ;;
        Some (make_OLibrary f_symbol f_name f_library f_parameters f_result f_preconditions f_postcondition)
    | _ => None
    end
  end
.

Fixpoint encode_OLibrary (fuel : nat) (x : data_OLibrary) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OLibrary f_symbol f_name f_library f_parameters f_result f_preconditions f_postcondition =>
        d0 <- encode_string f_symbol ;;
        d1 <- encode_string f_name ;;
        d2 <- (encode_LibraryCall k) f_library ;;
        d3 <- (encode_sequence (encode_KType k)) f_parameters ;;
        d4 <- (encode_KType k) f_result ;;
        d5 <- (encode_sequence (encode_KProp k)) f_preconditions ;;
        d6 <- (encode_optional (encode_KProp k)) f_postcondition ;;
        Some (DRecord "OLibrary" [d0; d1; d2; d3; d4; d5; d6])
    end
  end
.

Fixpoint decode_OApplication (fuel : nat) (d : datum) {struct fuel} : option data_OApplication :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OApplication" [d0; d1; d2] =>
        f_callee <- decode_N d0 ;;
        f_result <- (decode_KType k) d1 ;;
        f_arguments <- (list_of (decode_KTerm k)) d2 ;;
        Some (make_OApplication f_callee f_result f_arguments)
    | _ => None
    end
  end
.

Fixpoint encode_OApplication (fuel : nat) (x : data_OApplication) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OApplication f_callee f_result f_arguments =>
        d0 <- encode_N f_callee ;;
        d1 <- (encode_KType k) f_result ;;
        d2 <- (encode_sequence (encode_KTerm k)) f_arguments ;;
        Some (DRecord "OApplication" [d0; d1; d2])
    end
  end
.

Fixpoint decode_OApplications (fuel : nat) (d : datum) {struct fuel} : option data_OApplications :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OApplications" [d0; d1] =>
        f_applied <- (list_of (decode_OApplication k)) d0 ;;
        f_premises <- decode_N d1 ;;
        Some (make_OApplications f_applied f_premises)
    | _ => None
    end
  end
.

Fixpoint encode_OApplications (fuel : nat) (x : data_OApplications) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OApplications f_applied f_premises =>
        d0 <- (encode_sequence (encode_OApplication k)) f_applied ;;
        d1 <- encode_N f_premises ;;
        Some (DRecord "OApplications" [d0; d1])
    end
  end
.

Fixpoint decode_APremise (fuel : nat) (d : datum) {struct fuel} : option data_APremise :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "APremise" [d0; d1; d2; d3] =>
        f_f_identity <- bytes d0 ;;
        f_name <- bytes d1 ;;
        f_file <- bytes d2 ;;
        f_line <- decode_N d3 ;;
        Some (make_APremise f_f_identity f_name f_file f_line)
    | _ => None
    end
  end
.

Fixpoint encode_APremise (fuel : nat) (x : data_APremise) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_APremise f_f_identity f_name f_file f_line =>
        d0 <- encode_string f_f_identity ;;
        d1 <- encode_string f_name ;;
        d2 <- encode_string f_file ;;
        d3 <- encode_N f_line ;;
        Some (DRecord "APremise" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_AModel (fuel : nat) (d : datum) {struct fuel} : option data_AModel :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "AModel" [d0; d1] =>
        f_f_identity <- bytes d0 ;;
        f_name <- bytes d1 ;;
        Some (make_AModel f_f_identity f_name)
    | _ => None
    end
  end
.

Fixpoint encode_AModel (fuel : nat) (x : data_AModel) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_AModel f_f_identity f_name =>
        d0 <- encode_string f_f_identity ;;
        d1 <- encode_string f_name ;;
        Some (DRecord "AModel" [d0; d1])
    end
  end
.

Fixpoint decode_AUnsafe (fuel : nat) (d : datum) {struct fuel} : option data_AUnsafe :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "AUnsafe" [d0; d1; d2] =>
        f_file <- bytes d0 ;;
        f_line <- decode_N d1 ;;
        f_column <- decode_N d2 ;;
        Some (make_AUnsafe f_file f_line f_column)
    | _ => None
    end
  end
.

Fixpoint encode_AUnsafe (fuel : nat) (x : data_AUnsafe) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_AUnsafe f_file f_line f_column =>
        d0 <- encode_string f_file ;;
        d1 <- encode_N f_line ;;
        d2 <- encode_N f_column ;;
        Some (DRecord "AUnsafe" [d0; d1; d2])
    end
  end
.

Fixpoint decode_ARuntimeCheck (fuel : nat) (d : datum) {struct fuel} : option data_ARuntimeCheck :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "ARuntimeCheck" [d0; d1; d2; d3; d4] =>
        f_file <- bytes d0 ;;
        f_line <- decode_N d1 ;;
        f_column <- decode_N d2 ;;
        f_refinement <- bytes d3 ;;
        f_predicate <- bytes d4 ;;
        Some (make_ARuntimeCheck f_file f_line f_column f_refinement f_predicate)
    | _ => None
    end
  end
.

Fixpoint encode_ARuntimeCheck (fuel : nat) (x : data_ARuntimeCheck) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_ARuntimeCheck f_file f_line f_column f_refinement f_predicate =>
        d0 <- encode_string f_file ;;
        d1 <- encode_N f_line ;;
        d2 <- encode_N f_column ;;
        d3 <- encode_string f_refinement ;;
        d4 <- encode_string f_predicate ;;
        Some (DRecord "ARuntimeCheck" [d0; d1; d2; d3; d4])
    end
  end
.

Fixpoint decode_ADependency (fuel : nat) (d : datum) {struct fuel} : option data_ADependency :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "ADependency" [d0; d1] =>
        f_symbol <- bytes d0 ;;
        f_entry <- bytes d1 ;;
        Some (make_ADependency f_symbol f_entry)
    | _ => None
    end
  end
.

Fixpoint encode_ADependency (fuel : nat) (x : data_ADependency) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_ADependency f_symbol f_entry =>
        d0 <- encode_string f_symbol ;;
        d1 <- encode_string f_entry ;;
        Some (DRecord "ADependency" [d0; d1])
    end
  end
.

Fixpoint decode_AEntry (fuel : nat) (d : datum) {struct fuel} : option data_AEntry :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "AEntry" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12] =>
        f_symbol <- bytes d0 ;;
        f_name <- bytes d1 ;;
        f_statement <- bytes d2 ;;
        f_contract <- bytes d3 ;;
        f_correctness <- decode_N d4 ;;
        f_linkage <- bytes d5 ;;
        f_object <- bytes d6 ;;
        f_exported <- boolean d7 ;;
        f_premises <- (list_of (decode_APremise k)) d8 ;;
        f_models <- (list_of (decode_AModel k)) d9 ;;
        f_unsafe <- (list_of (decode_AUnsafe k)) d10 ;;
        f_runtime <- (list_of (decode_ARuntimeCheck k)) d11 ;;
        f_depends <- (list_of (decode_ADependency k)) d12 ;;
        Some (make_AEntry f_symbol f_name f_statement f_contract f_correctness f_linkage f_object f_exported f_premises f_models f_unsafe f_runtime f_depends)
    | _ => None
    end
  end
.

Fixpoint encode_AEntry (fuel : nat) (x : data_AEntry) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_AEntry f_symbol f_name f_statement f_contract f_correctness f_linkage f_object f_exported f_premises f_models f_unsafe f_runtime f_depends =>
        d0 <- encode_string f_symbol ;;
        d1 <- encode_string f_name ;;
        d2 <- encode_string f_statement ;;
        d3 <- encode_string f_contract ;;
        d4 <- encode_N f_correctness ;;
        d5 <- encode_string f_linkage ;;
        d6 <- encode_string f_object ;;
        d7 <- encode_bool f_exported ;;
        d8 <- (encode_sequence (encode_APremise k)) f_premises ;;
        d9 <- (encode_sequence (encode_AModel k)) f_models ;;
        d10 <- (encode_sequence (encode_AUnsafe k)) f_unsafe ;;
        d11 <- (encode_sequence (encode_ARuntimeCheck k)) f_runtime ;;
        d12 <- (encode_sequence (encode_ADependency k)) f_depends ;;
        Some (DRecord "AEntry" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12])
    end
  end
.

Fixpoint decode_OImportedContract (fuel : nat) (d : datum) {struct fuel} : option data_OImportedContract :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OImportedContract" [d0; d1; d2; d3; d4; d5; d6] =>
        f_origin <- bytes d0 ;;
        f_entry <- bytes d1 ;;
        f_premises <- (list_of (decode_APremise k)) d2 ;;
        f_models <- (list_of (decode_AModel k)) d3 ;;
        f_unsafe <- (list_of (decode_AUnsafe k)) d4 ;;
        f_depends <- (list_of (decode_ADependency k)) d5 ;;
        f_runtime <- (list_of (decode_ARuntimeCheck k)) d6 ;;
        Some (make_OImportedContract f_origin f_entry f_premises f_models f_unsafe f_depends f_runtime)
    | _ => None
    end
  end
.

Fixpoint encode_OImportedContract (fuel : nat) (x : data_OImportedContract) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OImportedContract f_origin f_entry f_premises f_models f_unsafe f_depends f_runtime =>
        d0 <- encode_string f_origin ;;
        d1 <- encode_string f_entry ;;
        d2 <- (encode_sequence (encode_APremise k)) f_premises ;;
        d3 <- (encode_sequence (encode_AModel k)) f_models ;;
        d4 <- (encode_sequence (encode_AUnsafe k)) f_unsafe ;;
        d5 <- (encode_sequence (encode_ADependency k)) f_depends ;;
        d6 <- (encode_sequence (encode_ARuntimeCheck k)) f_runtime ;;
        Some (DRecord "OImportedContract" [d0; d1; d2; d3; d4; d5; d6])
    end
  end
.

Fixpoint decode_OContract (fuel : nat) (d : datum) {struct fuel} : option data_OContract :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OContract" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15; d16; d17; d18; d19; d20; d21; d22; d23; d24; d25; d26; d27; d28; d29; d30; d31; d32] =>
        f_name <- bytes d0 ;;
        f_symbol <- bytes d1 ;;
        f_description <- bytes d2 ;;
        f_imported <- (optional (decode_OImportedContract k)) d3 ;;
        f_parameters <- (list_of (decode_KType k)) d4 ;;
        f_preconditions <- (list_of (decode_KProp k)) d5 ;;
        f_postcondition <- (decode_KProp k) d6 ;;
        f_owed_at_return <- (decode_KProp k) d7 ;;
        f_precondition_applications <- (list_of (decode_OApplications k)) d8 ;;
        f_postcondition_applications <- (decode_OApplications k) d9 ;;
        f_result <- (decode_KType k) d10 ;;
        f_returned_value <- (decode_KTerm k) d11 ;;
        f_named_value <- (decode_KTerm k) d12 ;;
        f_theorem <- (decode_KProp k) d13 ;;
        f_paths <- (list_of (decode_OReturnPath k)) d14 ;;
        f_obligation <- decode_N d15 ;;
        f_conditions <- (list_of (decode_OCondition k)) d16 ;;
        f_unsafe_regions <- (list_of (decode_Location k)) d17 ;;
        f_unmeasured_loops <- (list_of (decode_Location k)) d18 ;;
        f_partial_callees <- (list_of decode_N) d19 ;;
        f_recursion <- (list_of decode_N) d20 ;;
        f_library_models <- (list_of decode_N) d21 ;;
        f_validations <- (list_of (decode_OValidation k)) d22 ;;
        f_function_value <- decode_N d23 ;;
        f_entry_values <- boolean d24 ;;
        f_floating <- boolean d25 ;;
        f_partial <- boolean d26 ;;
        f_total <- boolean d27 ;;
        f_f_abstract <- boolean d28 ;;
        f_returns <- boolean d29 ;;
        f_f_identity <- bytes d30 ;;
        f_statement <- (optional bytes) d31 ;;
        f_interface_statement <- (optional bytes) d32 ;;
        Some (make_OContract f_name f_symbol f_description f_imported f_parameters f_preconditions f_postcondition f_owed_at_return f_precondition_applications f_postcondition_applications f_result f_returned_value f_named_value f_theorem f_paths f_obligation f_conditions f_unsafe_regions f_unmeasured_loops f_partial_callees f_recursion f_library_models f_validations f_function_value f_entry_values f_floating f_partial f_total f_f_abstract f_returns f_f_identity f_statement f_interface_statement)
    | _ => None
    end
  end
.

Fixpoint encode_OContract (fuel : nat) (x : data_OContract) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OContract f_name f_symbol f_description f_imported f_parameters f_preconditions f_postcondition f_owed_at_return f_precondition_applications f_postcondition_applications f_result f_returned_value f_named_value f_theorem f_paths f_obligation f_conditions f_unsafe_regions f_unmeasured_loops f_partial_callees f_recursion f_library_models f_validations f_function_value f_entry_values f_floating f_partial f_total f_f_abstract f_returns f_f_identity f_statement f_interface_statement =>
        d0 <- encode_string f_name ;;
        d1 <- encode_string f_symbol ;;
        d2 <- encode_string f_description ;;
        d3 <- (encode_optional (encode_OImportedContract k)) f_imported ;;
        d4 <- (encode_sequence (encode_KType k)) f_parameters ;;
        d5 <- (encode_sequence (encode_KProp k)) f_preconditions ;;
        d6 <- (encode_KProp k) f_postcondition ;;
        d7 <- (encode_KProp k) f_owed_at_return ;;
        d8 <- (encode_sequence (encode_OApplications k)) f_precondition_applications ;;
        d9 <- (encode_OApplications k) f_postcondition_applications ;;
        d10 <- (encode_KType k) f_result ;;
        d11 <- (encode_KTerm k) f_returned_value ;;
        d12 <- (encode_KTerm k) f_named_value ;;
        d13 <- (encode_KProp k) f_theorem ;;
        d14 <- (encode_sequence (encode_OReturnPath k)) f_paths ;;
        d15 <- encode_N f_obligation ;;
        d16 <- (encode_sequence (encode_OCondition k)) f_conditions ;;
        d17 <- (encode_sequence (encode_Location k)) f_unsafe_regions ;;
        d18 <- (encode_sequence (encode_Location k)) f_unmeasured_loops ;;
        d19 <- (encode_sequence encode_N) f_partial_callees ;;
        d20 <- (encode_sequence encode_N) f_recursion ;;
        d21 <- (encode_sequence encode_N) f_library_models ;;
        d22 <- (encode_sequence (encode_OValidation k)) f_validations ;;
        d23 <- encode_N f_function_value ;;
        d24 <- encode_bool f_entry_values ;;
        d25 <- encode_bool f_floating ;;
        d26 <- encode_bool f_partial ;;
        d27 <- encode_bool f_total ;;
        d28 <- encode_bool f_f_abstract ;;
        d29 <- encode_bool f_returns ;;
        d30 <- encode_string f_f_identity ;;
        d31 <- (encode_optional encode_string) f_statement ;;
        d32 <- (encode_optional encode_string) f_interface_statement ;;
        Some (DRecord "OContract" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15; d16; d17; d18; d19; d20; d21; d22; d23; d24; d25; d26; d27; d28; d29; d30; d31; d32])
    end
  end
.

Fixpoint decode_StringPair (fuel : nat) (d : datum) {struct fuel} : option data_StringPair :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "StringPair" [d0; d1] =>
        f_first <- bytes d0 ;;
        f_second <- bytes d1 ;;
        Some (make_StringPair f_first f_second)
    | _ => None
    end
  end
.

Fixpoint encode_StringPair (fuel : nat) (x : data_StringPair) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_StringPair f_first f_second =>
        d0 <- encode_string f_first ;;
        d1 <- encode_string f_second ;;
        Some (DRecord "StringPair" [d0; d1])
    end
  end
.

Fixpoint decode_OProgram (fuel : nat) (d : datum) {struct fuel} : option data_OProgram :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OProgram" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15] =>
        f_context_definitions <- (list_of (decode_KDefinition k)) d0 ;;
        f_obligations <- (list_of (decode_OObligation k)) d1 ;;
        f_guarded <- (list_of (decode_OGuarded k)) d2 ;;
        f_shaped <- (list_of bytes) d3 ;;
        f_characterized <- (list_of (decode_OCharacterization k)) d4 ;;
        f_characterized_preconditions <- (list_of (decode_OGuarded k)) d5 ;;
        f_uncharacterized <- (list_of (decode_StringPair k)) d6 ;;
        f_memory_assumptions <- (list_of (decode_OMemoryAssumption k)) d7 ;;
        f_proofs <- (list_of (decode_OWrittenProof k)) d8 ;;
        f_contracts <- (list_of (decode_OContract k)) d9 ;;
        f_refinements <- (list_of (decode_ORefinement k)) d10 ;;
        f_library <- (list_of (decode_OLibrary k)) d11 ;;
        f_path_claims <- (list_of (decode_OPathClaim k)) d12 ;;
        f_refused_proofs <- (list_of decode_N) d13 ;;
        f_replay_written_checks <- (list_of (decode_OObservedWritten k)) d14 ;;
        f_replay_auxiliary_checks <- (list_of (decode_OObservedAuxiliary k)) d15 ;;
        Some (make_OProgram f_context_definitions f_obligations f_guarded f_shaped f_characterized f_characterized_preconditions f_uncharacterized f_memory_assumptions f_proofs f_contracts f_refinements f_library f_path_claims f_refused_proofs f_replay_written_checks f_replay_auxiliary_checks)
    | _ => None
    end
  end
.

Fixpoint encode_OProgram (fuel : nat) (x : data_OProgram) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OProgram f_context_definitions f_obligations f_guarded f_shaped f_characterized f_characterized_preconditions f_uncharacterized f_memory_assumptions f_proofs f_contracts f_refinements f_library f_path_claims f_refused_proofs f_replay_written_checks f_replay_auxiliary_checks =>
        d0 <- (encode_sequence (encode_KDefinition k)) f_context_definitions ;;
        d1 <- (encode_sequence (encode_OObligation k)) f_obligations ;;
        d2 <- (encode_sequence (encode_OGuarded k)) f_guarded ;;
        d3 <- (encode_sequence encode_string) f_shaped ;;
        d4 <- (encode_sequence (encode_OCharacterization k)) f_characterized ;;
        d5 <- (encode_sequence (encode_OGuarded k)) f_characterized_preconditions ;;
        d6 <- (encode_sequence (encode_StringPair k)) f_uncharacterized ;;
        d7 <- (encode_sequence (encode_OMemoryAssumption k)) f_memory_assumptions ;;
        d8 <- (encode_sequence (encode_OWrittenProof k)) f_proofs ;;
        d9 <- (encode_sequence (encode_OContract k)) f_contracts ;;
        d10 <- (encode_sequence (encode_ORefinement k)) f_refinements ;;
        d11 <- (encode_sequence (encode_OLibrary k)) f_library ;;
        d12 <- (encode_sequence (encode_OPathClaim k)) f_path_claims ;;
        d13 <- (encode_sequence encode_N) f_refused_proofs ;;
        d14 <- (encode_sequence (encode_OObservedWritten k)) f_replay_written_checks ;;
        d15 <- (encode_sequence (encode_OObservedAuxiliary k)) f_replay_auxiliary_checks ;;
        Some (DRecord "OProgram" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15])
    end
  end
.

Definition decode_OProgramWithRecordedLaws (fuel : nat) (d : datum) : option data_OProgramWithRecordedLaws :=
  match fuel, CompilationSnapshotSchema.program_parts d with
  | S k, Some (common, r :: rs) =>
      program <- decode_OProgram fuel common ;;
      first <- decode_ORecordedLaw k r ;;
      rest <- decode_list (decode_ORecordedLaw k) rs ;;
      Some (make_OProgramWithRecordedLaws program first rest)
  | _, _ => None
  end.

Definition encode_OProgramWithRecordedLaws (fuel : nat) (x : data_OProgramWithRecordedLaws) : option datum :=
  match fuel, x with
  | S k, make_OProgramWithRecordedLaws program r rs =>
      common <- encode_OProgram fuel program ;;
      laws <- encode_sequence (encode_ORecordedLaw k) (r :: rs) ;;
      match common with
      | DRecord "OProgram" fs => Some (DRecord "OProgramWithRecordedLaws" (fs ++ [laws])%list)
      | _ => None
      end
  | O, _ => None
  end.

Definition decode_OProgramNode (fuel : nat) (d : datum) : option data_OProgramNode :=
  match d with
  | DRecord "OProgram" _ => option_map choose_OProgram (decode_OProgram fuel d)
  | DRecord "OProgramWithRecordedLaws" _ =>
      option_map choose_OProgramWithRecordedLaws (decode_OProgramWithRecordedLaws fuel d)
  | _ => None
  end.

Definition encode_OProgramNode (fuel : nat) (x : data_OProgramNode) : option datum :=
  match x with
  | choose_OProgram p => encode_OProgram fuel p
  | choose_OProgramWithRecordedLaws p => encode_OProgramWithRecordedLaws fuel p
  end.

Fixpoint decode_OVerdict (fuel : nat) (d : datum) {struct fuel} : option data_OVerdict :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OVerdict" [d0; d1; d2] =>
        f_status <- decode_N d0 ;;
        f_reason <- bytes d1 ;;
        f_premises <- (list_of (decode_OPremise k)) d2 ;;
        Some (make_OVerdict f_status f_reason f_premises)
    | _ => None
    end
  end
.

Fixpoint encode_OVerdict (fuel : nat) (x : data_OVerdict) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OVerdict f_status f_reason f_premises =>
        d0 <- encode_N f_status ;;
        d1 <- encode_string f_reason ;;
        d2 <- (encode_sequence (encode_OPremise k)) f_premises ;;
        Some (DRecord "OVerdict" [d0; d1; d2])
    end
  end
.

Fixpoint decode_OResult (fuel : nat) (d : datum) {struct fuel} : option data_OResult :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OResult" [d0; d1; d2; d3] =>
        f_obligation <- (decode_OObligation k) d0 ;;
        f_verdict <- (decode_OVerdict k) d1 ;;
        f_strategy <- bytes d2 ;;
        f_counterexample <- bytes d3 ;;
        Some (make_OResult f_obligation f_verdict f_strategy f_counterexample)
    | _ => None
    end
  end
.

Fixpoint encode_OResult (fuel : nat) (x : data_OResult) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OResult f_obligation f_verdict f_strategy f_counterexample =>
        d0 <- (encode_OObligation k) f_obligation ;;
        d1 <- (encode_OVerdict k) f_verdict ;;
        d2 <- encode_string f_strategy ;;
        d3 <- encode_string f_counterexample ;;
        Some (DRecord "OResult" [d0; d1; d2; d3])
    end
  end
.

Fixpoint decode_OUnsafeDependency (fuel : nat) (d : datum) {struct fuel} : option data_OUnsafeDependency :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OUnsafeDependency" [d0; d1] =>
        f_location <- (decode_Location k) d0 ;;
        f_direct <- boolean d1 ;;
        Some (make_OUnsafeDependency f_location f_direct)
    | _ => None
    end
  end
.

Fixpoint encode_OUnsafeDependency (fuel : nat) (x : data_OUnsafeDependency) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OUnsafeDependency f_location f_direct =>
        d0 <- (encode_Location k) f_location ;;
        d1 <- encode_bool f_direct ;;
        Some (DRecord "OUnsafeDependency" [d0; d1])
    end
  end
.

Fixpoint decode_ORuntimeCheck (fuel : nat) (d : datum) {struct fuel} : option data_ORuntimeCheck :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "ORuntimeCheck" [d0; d1; d2; d3; d4] =>
        f_location <- (decode_Location k) d0 ;;
        f_refinement <- bytes d1 ;;
        f_predicate <- bytes d2 ;;
        f_function <- bytes d3 ;;
        f_direct <- boolean d4 ;;
        Some (make_ORuntimeCheck f_location f_refinement f_predicate f_function f_direct)
    | _ => None
    end
  end
.

Fixpoint encode_ORuntimeCheck (fuel : nat) (x : data_ORuntimeCheck) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_ORuntimeCheck f_location f_refinement f_predicate f_function f_direct =>
        d0 <- (encode_Location k) f_location ;;
        d1 <- encode_string f_refinement ;;
        d2 <- encode_string f_predicate ;;
        d3 <- encode_string f_function ;;
        d4 <- encode_bool f_direct ;;
        Some (DRecord "ORuntimeCheck" [d0; d1; d2; d3; d4])
    end
  end
.

Fixpoint decode_OImportedDependency (fuel : nat) (d : datum) {struct fuel} : option data_OImportedDependency :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OImportedDependency" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10] =>
        f_name <- bytes d0 ;;
        f_symbol <- bytes d1 ;;
        f_origin <- bytes d2 ;;
        f_entry <- bytes d3 ;;
        f_total <- boolean d4 ;;
        f_premises <- (list_of (decode_APremise k)) d5 ;;
        f_models <- (list_of (decode_AModel k)) d6 ;;
        f_unsafe <- (list_of (decode_AUnsafe k)) d7 ;;
        f_depends <- (list_of (decode_ADependency k)) d8 ;;
        f_direct <- boolean d9 ;;
        f_runtime <- (list_of (decode_ARuntimeCheck k)) d10 ;;
        Some (make_OImportedDependency f_name f_symbol f_origin f_entry f_total f_premises f_models f_unsafe f_depends f_direct f_runtime)
    | _ => None
    end
  end
.

Fixpoint encode_OImportedDependency (fuel : nat) (x : data_OImportedDependency) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OImportedDependency f_name f_symbol f_origin f_entry f_total f_premises f_models f_unsafe f_depends f_direct f_runtime =>
        d0 <- encode_string f_name ;;
        d1 <- encode_string f_symbol ;;
        d2 <- encode_string f_origin ;;
        d3 <- encode_string f_entry ;;
        d4 <- encode_bool f_total ;;
        d5 <- (encode_sequence (encode_APremise k)) f_premises ;;
        d6 <- (encode_sequence (encode_AModel k)) f_models ;;
        d7 <- (encode_sequence (encode_AUnsafe k)) f_unsafe ;;
        d8 <- (encode_sequence (encode_ADependency k)) f_depends ;;
        d9 <- encode_bool f_direct ;;
        d10 <- (encode_sequence (encode_ARuntimeCheck k)) f_runtime ;;
        Some (DRecord "OImportedDependency" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10])
    end
  end
.

Fixpoint decode_OLibraryDependency (fuel : nat) (d : datum) {struct fuel} : option data_OLibraryDependency :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OLibraryDependency" [d0; d1] =>
        f_model <- decode_N d0 ;;
        f_direct <- boolean d1 ;;
        Some (make_OLibraryDependency f_model f_direct)
    | _ => None
    end
  end
.

Fixpoint encode_OLibraryDependency (fuel : nat) (x : data_OLibraryDependency) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OLibraryDependency f_model f_direct =>
        d0 <- encode_N f_model ;;
        d1 <- encode_bool f_direct ;;
        Some (DRecord "OLibraryDependency" [d0; d1])
    end
  end
.

Fixpoint decode_OClaimUse (fuel : nat) (d : datum) {struct fuel} : option data_OClaimUse :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OClaimUse" [d0; d1; d2] =>
        f_kind <- decode_N d0 ;;
        f_name <- bytes d1 ;;
        f_location <- (decode_Location k) d2 ;;
        Some (make_OClaimUse f_kind f_name f_location)
    | _ => None
    end
  end
.

Fixpoint encode_OClaimUse (fuel : nat) (x : data_OClaimUse) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OClaimUse f_kind f_name f_location =>
        d0 <- encode_N f_kind ;;
        d1 <- encode_string f_name ;;
        d2 <- (encode_Location k) f_location ;;
        Some (DRecord "OClaimUse" [d0; d1; d2])
    end
  end
.

Fixpoint decode_OClaimClosure (fuel : nat) (d : datum) {struct fuel} : option data_OClaimClosure :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OClaimClosure" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13] =>
        f_kind <- decode_N d0 ;;
        f_subject <- bytes d1 ;;
        f_location <- (decode_Location k) d2 ;;
        f_identity_digest <- bytes d3 ;;
        f_premises <- (list_of (decode_OPremise k)) d4 ;;
        f_unsafe <- (list_of (decode_OUnsafeDependency k)) d5 ;;
        f_total <- boolean d6 ;;
        f_imported <- (list_of (decode_OImportedDependency k)) d7 ;;
        f_symbol <- bytes d8 ;;
        f_library <- (list_of (decode_OLibraryDependency k)) d9 ;;
        f_runtime <- (list_of (decode_ORuntimeCheck k)) d10 ;;
        f_uses <- (list_of (decode_OClaimUse k)) d11 ;;
        f_vacuous <- boolean d12 ;;
        f_floating_environment <- (optional boolean) d13 ;;
        Some (make_OClaimClosure f_kind f_subject f_location f_identity_digest f_premises f_unsafe f_total f_imported f_symbol f_library f_runtime f_uses f_vacuous f_floating_environment)
    | _ => None
    end
  end
.

Fixpoint encode_OClaimClosure (fuel : nat) (x : data_OClaimClosure) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OClaimClosure f_kind f_subject f_location f_identity_digest f_premises f_unsafe f_total f_imported f_symbol f_library f_runtime f_uses f_vacuous f_floating_environment =>
        d0 <- encode_N f_kind ;;
        d1 <- encode_string f_subject ;;
        d2 <- (encode_Location k) f_location ;;
        d3 <- encode_string f_identity_digest ;;
        d4 <- (encode_sequence (encode_OPremise k)) f_premises ;;
        d5 <- (encode_sequence (encode_OUnsafeDependency k)) f_unsafe ;;
        d6 <- encode_bool f_total ;;
        d7 <- (encode_sequence (encode_OImportedDependency k)) f_imported ;;
        d8 <- encode_string f_symbol ;;
        d9 <- (encode_sequence (encode_OLibraryDependency k)) f_library ;;
        d10 <- (encode_sequence (encode_ORuntimeCheck k)) f_runtime ;;
        d11 <- (encode_sequence (encode_OClaimUse k)) f_uses ;;
        d12 <- encode_bool f_vacuous ;;
        d13 <- (encode_optional encode_bool) f_floating_environment ;;
        Some (DRecord "OClaimClosure" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13])
    end
  end
.

Fixpoint decode_OTrustClosure (fuel : nat) (d : datum) {struct fuel} : option data_OTrustClosure :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "OTrustClosure" [d0; d1; d2; d3; d4; d5] =>
        f_claims <- (list_of (decode_OClaimClosure k)) d0 ;;
        f_assumptions <- (list_of (decode_OPremise k)) d1 ;;
        f_memory_assumptions <- (list_of (decode_OMemoryAssumption k)) d2 ;;
        f_imports <- (list_of (decode_OImportedDependency k)) d3 ;;
        f_runtime_sites <- (list_of (decode_ORuntimeCheck k)) d4 ;;
        f_faults <- (list_of bytes) d5 ;;
        Some (make_OTrustClosure f_claims f_assumptions f_memory_assumptions f_imports f_runtime_sites f_faults)
    | _ => None
    end
  end
.

Fixpoint encode_OTrustClosure (fuel : nat) (x : data_OTrustClosure) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_OTrustClosure f_claims f_assumptions f_memory_assumptions f_imports f_runtime_sites f_faults =>
        d0 <- (encode_sequence (encode_OClaimClosure k)) f_claims ;;
        d1 <- (encode_sequence (encode_OPremise k)) f_assumptions ;;
        d2 <- (encode_sequence (encode_OMemoryAssumption k)) f_memory_assumptions ;;
        d3 <- (encode_sequence (encode_OImportedDependency k)) f_imports ;;
        d4 <- (encode_sequence (encode_ORuntimeCheck k)) f_runtime_sites ;;
        d5 <- (encode_sequence encode_string) f_faults ;;
        Some (DRecord "OTrustClosure" [d0; d1; d2; d3; d4; d5])
    end
  end
.

Fixpoint decode_ErasureReport (fuel : nat) (d : datum) {struct fuel} : option data_ErasureReport :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "ErasureReport" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9] =>
        f_erased_spans <- decode_N d0 ;;
        f_erased_bytes <- decode_N d1 ;;
        f_lowered_spans <- decode_N d2 ;;
        f_lowered_bytes <- decode_N d3 ;;
        f_only_deletions <- boolean d4 ;;
        f_spans_erased <- boolean d5 ;;
        f_directives_kept <- boolean d6 ;;
        f_lines_preserved <- boolean d7 ;;
        f_columns_preserved <- boolean d8 ;;
        f_lowerings_canonical <- boolean d9 ;;
        Some (make_ErasureReport f_erased_spans f_erased_bytes f_lowered_spans f_lowered_bytes f_only_deletions f_spans_erased f_directives_kept f_lines_preserved f_columns_preserved f_lowerings_canonical)
    | _ => None
    end
  end
.

Fixpoint encode_ErasureReport (fuel : nat) (x : data_ErasureReport) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_ErasureReport f_erased_spans f_erased_bytes f_lowered_spans f_lowered_bytes f_only_deletions f_spans_erased f_directives_kept f_lines_preserved f_columns_preserved f_lowerings_canonical =>
        d0 <- encode_N f_erased_spans ;;
        d1 <- encode_N f_erased_bytes ;;
        d2 <- encode_N f_lowered_spans ;;
        d3 <- encode_N f_lowered_bytes ;;
        d4 <- encode_bool f_only_deletions ;;
        d5 <- encode_bool f_spans_erased ;;
        d6 <- encode_bool f_directives_kept ;;
        d7 <- encode_bool f_lines_preserved ;;
        d8 <- encode_bool f_columns_preserved ;;
        d9 <- encode_bool f_lowerings_canonical ;;
        Some (DRecord "ErasureReport" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9])
    end
  end
.

Fixpoint decode_AbiPair (fuel : nat) (d : datum) {struct fuel} : option data_AbiPair :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "AbiPair" [d0; d1; d2; d3; d4] =>
        f_symbol <- bytes d0 ;;
        f_analysis_linkage <- bytes d1 ;;
        f_runtime_linkage <- bytes d2 ;;
        f_analysis <- (list_of bytes) d3 ;;
        f_runtime <- (list_of bytes) d4 ;;
        Some (make_AbiPair f_symbol f_analysis_linkage f_runtime_linkage f_analysis f_runtime)
    | _ => None
    end
  end
.

Fixpoint encode_AbiPair (fuel : nat) (x : data_AbiPair) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_AbiPair f_symbol f_analysis_linkage f_runtime_linkage f_analysis f_runtime =>
        d0 <- encode_string f_symbol ;;
        d1 <- encode_string f_analysis_linkage ;;
        d2 <- encode_string f_runtime_linkage ;;
        d3 <- (encode_sequence encode_string) f_analysis ;;
        d4 <- (encode_sequence encode_string) f_runtime ;;
        Some (DRecord "AbiPair" [d0; d1; d2; d3; d4])
    end
  end
.

Fixpoint decode_RuntimeLowering (fuel : nat) (d : datum) {struct fuel} : option data_RuntimeLowering :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "RuntimeLowering" [d0; d1] =>
        f_span <- (decode_ByteSpan k) d0 ;;
        f_text <- bytes d1 ;;
        Some (make_RuntimeLowering f_span f_text)
    | _ => None
    end
  end
.

Fixpoint encode_RuntimeLowering (fuel : nat) (x : data_RuntimeLowering) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_RuntimeLowering f_span f_text =>
        d0 <- (encode_ByteSpan k) f_span ;;
        d1 <- encode_string f_text ;;
        Some (DRecord "RuntimeLowering" [d0; d1])
    end
  end
.

Fixpoint decode_ErasurePlan (fuel : nat) (d : datum) {struct fuel} : option data_ErasurePlan :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "ErasurePlan" [d0; d1; d2] =>
        f_erased <- (list_of (decode_ByteSpan k)) d0 ;;
        f_directives <- (list_of (decode_ByteSpan k)) d1 ;;
        f_lowerings <- (list_of (decode_RuntimeLowering k)) d2 ;;
        Some (make_ErasurePlan f_erased f_directives f_lowerings)
    | _ => None
    end
  end
.

Fixpoint encode_ErasurePlan (fuel : nat) (x : data_ErasurePlan) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_ErasurePlan f_erased f_directives f_lowerings =>
        d0 <- (encode_sequence (encode_ByteSpan k)) f_erased ;;
        d1 <- (encode_sequence (encode_ByteSpan k)) f_directives ;;
        d2 <- (encode_sequence (encode_RuntimeLowering k)) f_lowerings ;;
        Some (DRecord "ErasurePlan" [d0; d1; d2])
    end
  end
.

Fixpoint decode_Compilation (fuel : nat) (d : datum) {struct fuel} : option data_Compilation :=
  match fuel with
  | O => None
  | S k =>
    match d with
    | DRecord "Compilation" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15; d16; d17; d18; d19; d20; d21; d22; d23; d24; d25; d26; d27] =>
        f_version <- decode_N d0 ;;
        f_source_path <- bytes d1 ;;
        f_target <- bytes d2 ;;
        f_arguments <- (list_of bytes) d3 ;;
        f_source <- bytes d4 ;;
        f_analysis <- bytes d5 ;;
        f_runtime <- bytes d6 ;;
        f_f_module <- (decode_VModule k) d7 ;;
        f_program <- (decode_OProgramNode k) d8 ;;
        f_results <- (list_of (decode_OResult k)) d9 ;;
        f_accepted <- (list_of (optional (decode_KProof k))) d10 ;;
        f_closure <- (decode_OTrustClosure k) d11 ;;
        f_exports <- (list_of (decode_AEntry k)) d12 ;;
        f_abi <- (list_of (decode_AbiPair k)) d13 ;;
        f_erasure <- (decode_ErasureReport k) d14 ;;
        f_inventory <- bytes d15 ;;
        f_evidence <- bytes d16 ;;
        f_kernel_version <- bytes d17 ;;
        f_formal_version <- bytes d18 ;;
        f_clang <- bytes d19 ;;
        f_analysis_arguments <- (list_of bytes) d20 ;;
        f_language <- decode_N d21 ;;
        f_profile <- decode_N d22 ;;
        f_erasure_plan <- (decode_ErasurePlan k) d23 ;;
        f_resolved_ast <- (decode_CTranslationUnit k) d24 ;;
        f_contract_probes <- (list_of (list_of bytes)) d25 ;;
        f_law_probes <- (list_of (list_of bytes)) d26 ;;
        f_proof_probes <- (list_of (list_of bytes)) d27 ;;
        Some (make_Compilation f_version f_source_path f_target f_arguments f_source f_analysis f_runtime f_f_module f_program f_results f_accepted f_closure f_exports f_abi f_erasure f_inventory f_evidence f_kernel_version f_formal_version f_clang f_analysis_arguments f_language f_profile f_erasure_plan f_resolved_ast f_contract_probes f_law_probes f_proof_probes)
    | _ => None
    end
  end
.

Fixpoint encode_Compilation (fuel : nat) (x : data_Compilation) {struct fuel} : option datum :=
  match fuel with
  | O => None
  | S k =>
    match x with
    | make_Compilation f_version f_source_path f_target f_arguments f_source f_analysis f_runtime f_f_module f_program f_results f_accepted f_closure f_exports f_abi f_erasure f_inventory f_evidence f_kernel_version f_formal_version f_clang f_analysis_arguments f_language f_profile f_erasure_plan f_resolved_ast f_contract_probes f_law_probes f_proof_probes =>
        d0 <- encode_N f_version ;;
        d1 <- encode_string f_source_path ;;
        d2 <- encode_string f_target ;;
        d3 <- (encode_sequence encode_string) f_arguments ;;
        d4 <- encode_string f_source ;;
        d5 <- encode_string f_analysis ;;
        d6 <- encode_string f_runtime ;;
        d7 <- (encode_VModule k) f_f_module ;;
        d8 <- (encode_OProgramNode k) f_program ;;
        d9 <- (encode_sequence (encode_OResult k)) f_results ;;
        d10 <- (encode_sequence (encode_optional (encode_KProof k))) f_accepted ;;
        d11 <- (encode_OTrustClosure k) f_closure ;;
        d12 <- (encode_sequence (encode_AEntry k)) f_exports ;;
        d13 <- (encode_sequence (encode_AbiPair k)) f_abi ;;
        d14 <- (encode_ErasureReport k) f_erasure ;;
        d15 <- encode_string f_inventory ;;
        d16 <- encode_string f_evidence ;;
        d17 <- encode_string f_kernel_version ;;
        d18 <- encode_string f_formal_version ;;
        d19 <- encode_string f_clang ;;
        d20 <- (encode_sequence encode_string) f_analysis_arguments ;;
        d21 <- encode_N f_language ;;
        d22 <- encode_N f_profile ;;
        d23 <- (encode_ErasurePlan k) f_erasure_plan ;;
        d24 <- (encode_CTranslationUnit k) f_resolved_ast ;;
        d25 <- (encode_sequence (encode_sequence encode_string)) f_contract_probes ;;
        d26 <- (encode_sequence (encode_sequence encode_string)) f_law_probes ;;
        d27 <- (encode_sequence (encode_sequence encode_string)) f_proof_probes ;;
        Some (DRecord "Compilation" [d0; d1; d2; d3; d4; d5; d6; d7; d8; d9; d10; d11; d12; d13; d14; d15; d16; d17; d18; d19; d20; d21; d22; d23; d24; d25; d26; d27])
    end
  end
.

End CompilationTypedCodec.
