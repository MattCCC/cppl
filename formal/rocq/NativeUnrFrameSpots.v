(* A slot used as an object by a member denotes an element or one of its
   subobjects. Peeking at the allocation itself reads its extent and type. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope bprog_scope.

Fixpoint object (l : spot) : Prop :=
  match l with
  | Auto _ | Raw _ => True
  | Seen q => object q
  | Slot p => match NativeCxxValue.path p with PIdx _ :: _ => True | _ => False end
  end.
Definition item r := match r with HLoc l | HMove l => object l | HVal _ => True end.
Definition flow c := match c with HReturn r => item r | _ => True end.
Fixpoint legal (c : bcommand) : Prop :=
  match c with
  | BLoad l k => object l /\ forall v, legal (k v)
  | BPeek _ k | BClaim _ _ k => forall v, legal (k v)
  | BWrite _ l _ k => object l /\ legal k
  | BFree _ _ k | BAcquire _ k | BStart _ k | BLeave k => legal k
  | BBegin _ k => forall p, legal (k p)
  | BEnter f k => saved f /\ legal k
  | BLoop turn k => legal turn /\ forall x, flow x -> legal (k x)
  | BTurn (Some x) => flow x
  | BCall _ _ rs k => Forall item rs /\ forall r, item r -> legal (k r)
  | BReturn r => item r
  | _ => True
  end
with saved (f : bframe) : Prop :=
  match f with
  | BHandler h => forall ex, match h ex with Some c => legal c | None => True end
  | BTurns turn k => legal turn /\ forall x, flow x -> legal (k x)
  | BCaller k => forall r, item r -> legal (k r)
  | _ => True
  end.

Definition within {A} (P : A -> Prop) (m : bprog A) :=
  forall k, (forall v, P v -> legal (k v)) -> legal (m k).
Definition any {A} (_ : A) := True.

Lemma chain : forall A B (P : A -> Prop) (Q : B -> Prop) m f,
  within P m -> (forall v, P v -> within Q (f v)) -> within Q (sequel m f).
Proof. intros * Step Next k K. apply Step. intros v H. exact (Next v H _ K). Qed.
Lemma pure : forall A (P : A -> Prop) v, P v -> within P (done v).
Proof. intros * H k K. exact (K v H). Qed.
Lemma blocked : forall A (P : A -> Prop) op, within P (fault op).
Proof. intros * k K. exact I. Qed.
Lemma raises : forall A (P : A -> Prop) ex, within P (throw ex).
Proof. intros * k K. exact I. Qed.
Lemma supplied : forall A op (v : option A), within any (given op v).
Proof. intros * k K. destruct v; [apply K|]; exact I. Qed.
Lemma loads : forall l, object l -> within any (load l).
Proof. intros * H k K. split; [assumption|intro; apply K; exact I]. Qed.
Lemma peeks : forall l, within any (peek l).
Proof. intros * k K v. apply K. exact I. Qed.
Lemma stores : forall b l v, object l -> within any (store b l v).
Proof. intros * H k K. split; [assumption|apply K; exact I]. Qed.
Lemma acquires : forall ds, within any (acquire ds).
Proof. intros * k K. apply K. exact I. Qed.
Lemma calls : forall t j args, Forall item args -> within item (call t j args).
Proof. intros * H k K. split; assumption. Qed.
Lemma reads : forall r, item r -> within any (read r).
Proof. intros [v|l|l] H; [apply pure; exact I|apply loads|apply loads]; exact H. Qed.

(* Keep intermediate results typed by the first program in a sequence. *)
Ltac link := eapply chain; [|intros ? ?].
Ltac primitive :=
  lazymatch goal with
  | |- within _ (sequel _ _) => link
  | |- within _ (fault _) => apply blocked
  | |- within _ (throw _) => apply raises
  | |- within _ (done _) => apply pure
  | |- within _ (given _ _) => apply supplied
  | |- within _ (peek _) => apply peeks
  | |- within _ (load _) => apply loads
  | |- within _ (read _) => apply reads
  | |- within _ (store _ _ _) => apply stores
  | |- within _ (acquire _) => apply acquires
  | |- within _ (call _ _ _) => apply calls
  | |- within _ (match ?v with _ => _ end) => destruct v
  | |- any _ => exact I
  | |- item (HVal _) => exact I
  | |- item (HLoc _) => cbn [item]
  | |- item (HMove _) => cbn [item]
  | |- object (Auto _) => exact I
  | |- object (Raw _) => exact I
  | |- flow (HReturn _) => cbn [flow]
  end.
Ltac elementary := repeat first [assumption | primitive].

Lemma copies : forall v, within any (copy v).
Proof. intro. unfold copy. elementary. Qed.
Lemma obtains : forall r, item r -> within any (obtain r).
Proof.
  intros [v|l|l] H; cbn [obtain]; elementary; apply copies.
Qed.
Lemma owns : forall r, item r -> within any (obtain_own r).
Proof.
  intros [v|l|l] H; cbn [obtain_own]; elementary; apply copies.
Qed.

Lemma initializes : forall L t v, within any (initialize L t v).
Proof. intros. unfold initialize. elementary; apply copies. Qed.
Lemma converts : forall L t r, item r -> within any (into L t r).
Proof.
  intros * H. destruct t; cbn [into]; try (link; [apply obtains; exact H|apply initializes]); destruct r; cbn [into];
    first [apply blocked | link; [apply obtains; exact H|apply initializes]].
Qed.
Lemma converts_owned : forall L t r, item r -> within any (into_own L t r).
Proof. intros * H. unfold into_own. link; [apply owns; exact H|apply initializes]. Qed.
Lemma updates : forall L l v, object l -> within any (store_converted L l v).
Proof. intros * H. unfold store_converted. elementary. Qed.
Lemma assigns : forall L l r, object l -> item r -> within item (assign_to L l r).
Proof.
  intros * H G. unfold assign_to. link; [apply owns; exact G|]. elementary; apply updates; exact H.
Qed.
Lemma tests : forall r, item r -> within any (truth r).
Proof. intros * H. unfold truth, truthy. elementary. Qed.
Lemma equal : forall x y, within any (equality x y).
Proof. intros. unfold equality, same_pointer. elementary. Qed.
Lemma binary_safe : forall op x y, within any (binary op x y).
Proof.
  intros. assert (Both : forall op, within any
    (match x, y with VInt k a, VInt l b => integer (arith op k a l b) | _, _ => fault Integer end)).
  { intro. unfold integer. elementary. }
  destruct op; cbn [binary]; first [apply Both | apply blocked | link; [apply equal|apply pure; exact I]].
Qed.
Lemma length_safe : forall a, within any (block_length a).
Proof. intro. unfold block_length. elementary. Qed.
Lemma offsets : forall p z, within any (offset p z).
Proof. intros. unfold offset. elementary; apply length_safe. Qed.
Lemma combines : forall op x y, within any (combine op x y).
Proof. intros. destruct op; cbn [combine]; try apply binary_safe. elementary; first [apply binary_safe|apply offsets]. Qed.
Lemma compounds : forall L op l r, object l -> item r -> within item (compound L op l r).
Proof.
  intros * H G. unfold compound. elementary; first [apply binary_safe|apply updates; exact H].
Qed.
Lemma casts : forall t v, within any (cast t v).
Proof. intros. unfold cast. elementary. Qed.
Lemma limits : forall t, within any (limit_max t).
Proof. intros. unfold limit_max. elementary. Qed.
Lemma compares : forall x y, within any (cmp_less x y).
Proof. intros. unfold cmp_less. elementary. Qed.
Lemma points : forall p, within (fun q => object (Slot q)) (pointed p).
Proof.
  intro. unfold pointed. elementary; first [apply length_safe|exact I].
Qed.
Ltac storage_step := first [apply offsets | apply points | apply length_safe | apply converts; assumption].
Lemma indexes : forall r j, item r -> item j -> within item (element r j).
Proof. intros * R J. unfold element. repeat first [assumption|primitive|storage_step]. Qed.
Lemma constructs : forall L p r, item r -> within any (construct_at L p r).
Proof. intros * H. unfold construct_at. repeat first [assumption|primitive|storage_step]. Qed.
Lemma destroys : forall p, within any (destroy_at p).
Proof. intro. unfold destroy_at. repeat first [assumption|primitive|storage_step]. Qed.
Lemma spans : forall p n, within any (span_of p n).
Proof. intros. unfold span_of. elementary; apply length_safe. Qed.
Lemma allocates : forall t v, within any (storage t v).
Proof. intros. unfold storage. elementary. all: intros k K x; apply K; exact I. Qed.
Lemma releases : forall p n, within any (deallocate p n).
Proof. intros. unfold deallocate. elementary. all: intros k K; apply K; exact I. Qed.
Lemma arm : forall rule how m, within item m -> within item (take_arm rule how m).
Proof.
  intros rule how m H.
  assert (Settle : forall r, item r -> within item
    (match how, r with
     | CopyNone, _ | CopyUnknown, HVal _ => done r
     | CopyValue, _ => v <- obtain r ; done (HVal v)
     | CopyUnknown, _ => fault Construct end)).
  { intros r R. destruct how; try (apply pure; exact R); try (link; [apply obtains; exact R|apply pure; exact I]).
    destruct r; elementary. }
  destruct rule; cbn [take_arm]; try apply blocked; try (apply pure; exact I).
  - destruct how; first [exact H|link; [exact H|apply Settle; assumption]].
  - link; [exact H|]. elementary.
  - link; [exact H|]. eapply chain with (P:=any); [match goal with |- within _ (match ?r with _ => _ end) =>
      destruct r; first [apply peeks|apply pure; exact I] end|intros ? ?].
    match goal with |- within _ (match ?v with _ => _ end) => destruct v end;
      first [apply blocked|apply Settle; assumption].
Qed.
