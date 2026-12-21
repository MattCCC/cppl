(* Recover the input trees from equality of the four observed values.
   No typing, acceptance or well-formedness premise is needed here. *)
From Stdlib Require Import List ZArith.
From CppL Require Import Syntax Certificate NativeTypeAdmission NativeExecution
  NativeCxxValue NativeCxxMachine NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelEvidence NativeObligations NativeKernelArgumentOwners.
Import ListNotations.
Local Open Scope nat_scope.

Lemma unique_map : forall A B (f : A -> B) xs ys,
  Forall (fun x => forall y, f x = f y -> x = y) xs ->
  map f xs = map f ys -> xs = ys.
Proof.
  intros A B f xs ys H. revert ys.
  induction H as [|x xs H All IH];intros [|y ys] Eq;try discriminate;[reflexivity|].
  injection Eq as E Tail. now rewrite (H y E),(IH ys Tail).
Qed.

Ltac recover_fields Eq :=
  first [reflexivity | discriminate Eq | injection Eq; intros; f_equal].

Lemma type_identity : forall T U, enc_type_node T = enc_type_node U -> T = U.
Proof.
  induction T using raw_type_ind'; intros [] Eq;cbn [enc_type_node enc_int] in Eq;
    recover_fields Eq;auto using Nat2Z.inj.
  all: eapply unique_map;[|eassumption];
    eapply Forall_impl;[|eassumption];intros x IH y Same;injection Same as E;exact (IH _ E).
Qed.

Lemma term_identity : forall t u, enc_term_node t = enc_term_node u -> t = u.
Proof.
  induction t using native_term_ind'; intros [] Eq;cbn [enc_term_node enc_int enc_type] in Eq;
    recover_fields Eq;auto using Nat2Z.inj,type_identity.
  all: eapply unique_map;[|eassumption];
    eapply Forall_impl;[|eassumption];intros x IH y Same;injection Same as E;exact (IH _ E).
Qed.

Lemma prop_identity : forall p q, enc_prop_node p = enc_prop_node q -> p = q.
Proof.
  induction p;intros [] Eq;cbn [enc_prop_node box enc_prop enc_term enc_type] in Eq;
    recover_fields Eq;auto using type_identity,term_identity.
Qed.

Lemma row_identity : forall kind x y, enc_row kind x = enc_row kind y -> x = y.
Proof. intros kind [i a] [j b] Eq. injection Eq as E F. now rewrite (Nat2Z.inj _ _ E),F. Qed.

Lemma certificate_identity : forall a b,
  enc_certificate_node a = enc_certificate_node b -> a = b.
Proof.
  induction a;intros [] Eq;cbn [enc_certificate_node box] in Eq;
    recover_fields Eq;auto using Nat2Z.inj.
  all: eapply unique_map;[|eassumption];apply Forall_forall;intros x _;apply row_identity.
Qed.

Lemma flag_identity : forall a b, Z.b2z a = Z.b2z b -> a = b.
Proof. intros [] [];cbn;congruence. Qed.

Lemma evidence_identity : forall a b, enc_evid_node a = enc_evid_node b -> a = b.
Proof.
  induction a using native_evid_ind';intros [] Eq;
    cbn [enc_evid_node box enc_certificate enc_type enc_prop enc_term] in Eq;
    recover_fields Eq;auto using Nat2Z.inj,type_identity,term_identity,prop_identity,certificate_identity,flag_identity.
  all: eapply unique_map;[|eassumption].
  { eapply Forall_impl;[|eassumption]. intros [p e] IH [q f] Same.
    injection Same as P E. f_equal;[exact (prop_identity _ _ P)|exact (IH _ E)]. }
  all: apply Forall_forall;intros x _ y Same;injection Same as E;exact (type_identity _ _ E).
Qed.

Lemma definition_identity : forall d e, enc_definition d = enc_definition e -> d = e.
Proof.
  intros [i s ps T b] [j t qs U c] Eq.
  injection Eq as Id Name Args Result Body. f_equal.
  - now apply Nat2Z.inj.
  - exact Name.
  - eapply unique_map;[|exact Args]. apply Forall_forall. intros x _ y Same.
    apply native_ty_injective. injection Same as E. exact (type_identity _ _ E).
  - apply native_ty_injective. exact (type_identity _ _ Result).
  - apply native_term_injective. exact (term_identity _ _ Body).
Qed.

Lemma limits_identity : forall L K, enc_limits L = enc_limits K -> L = K.
Proof. intros [] [] Eq. injection Eq. intros. f_equal;auto using Nat2Z.inj. Qed.

Definition inputs_of c := (definitions c,revision c,goal c,evidence c,limits c).
Definition encoded_inputs c :=
  (enc_context (definitions c) (revision c),enc_prop (goal c),
   enc_evid (evidence c),enc_limits (limits c)).

Theorem encoded_inputs_unique : forall c d,
  encoded_inputs c = encoded_inputs d -> inputs_of c = inputs_of d.
Proof.
  intros c d Eq. unfold encoded_inputs in Eq.
  pose proof (f_equal (@snd _ _) Eq) as Limits.
  apply (f_equal (@fst _ _)) in Eq. cbn [fst] in Eq. cbn [snd] in Limits.
  injection Eq as Ds Rev Goal Evidence.
  assert (Defs : definitions c = definitions d).
  { eapply unique_map;[|exact Ds]. apply Forall_forall. intros x _;apply definition_identity. }
  unfold inputs_of. now rewrite Defs,Rev,(prop_identity _ _ Goal),(evidence_identity _ _ Evidence),
    (limits_identity _ _ Limits).
Qed.

Definition read_inputs c s :=
  match read (context_argument c) 0 s, read (goal_argument c) 0 s,
        read (evidence_argument c) 0 s, read (limits_argument c) 0 s with
  | Some (Returned _ a),Some (Returned _ b),Some (Returned _ k),Some (Returned _ l) =>
      Some (a,b,k,l)
  | _,_,_,_ => None
  end.

Lemma inputs_read : forall c s, supplied c -> memory s = memory (before c) ->
  read_inputs c s = Some (encoded_inputs c).
Proof.
  intros c s [_ [A [B [K [L _]]]]] Same.
  assert (Keep : forall r v, argument_is (before c) v r -> read r 0 s = Some (Returned s v)).
  { intros [w|p|p] v At;specialize (At 0);cbn [read load ret] in At |- *.
    - now injection At as ->.
    - unfold load in At |- *. rewrite Same. destruct (fetch (memory (before c)) p) as [[]|];now inversion At.
    - unfold load in At |- *. rewrite Same. destruct (fetch (memory (before c)) p) as [[]|];now inversion At. }
  unfold read_inputs. rewrite (Keep _ _ A),(Keep _ _ B),(Keep _ _ K),(Keep _ _ L).
  reflexivity.
Qed.

Theorem observed_inputs_unique : forall c d s u, supplied c -> supplied d ->
  memory s = memory (before c) -> memory u = memory (before d) ->
  read_inputs c s = read_inputs d u -> inputs_of c = inputs_of d.
Proof.
  intros * C D S U Eq. rewrite (inputs_read _ _ C S),(inputs_read _ _ D U) in Eq.
  apply encoded_inputs_unique. exact (f_equal (fun o => match o with
    | Some v => v | None => encoded_inputs c end) Eq).
Qed.
