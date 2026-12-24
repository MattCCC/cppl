(* What std::make_unique<T>(x) asks the platform for: the storage of one T.
   Where T is written, that is T. In box.hpp the T is the parameter of the
   class, which has no name in the machine; there the object x says its type.
   So the two constructors of Box that make an object, run from their text,
   ask for an object of that type, as the copy of the whole value does
   (NativeCxxMachine.copy_needs). One name for the objects of every T would be
   one request for objects of different sizes. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelBoxes.
From CppL Require NativeUnrLibrary.
Module L := NativeUnrLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* Where T is written nothing is looked at, neither by the evaluator nor by
   the machine that runs in turns: the storage of a T, then the object. *)
Lemma make_unique_written : forall refuse layout t r, t <> RAny ->
  make_unique refuse layout t r = (acquire refuse [Object t] ;; v <- into refuse layout t r ; ret (VUniq (Some v))).
Proof. intros refuse layout t r N. destruct t; try reflexivity. contradiction N; reflexivity. Qed.
Lemma make_unique_written_in_turns : forall layout t r, t <> RAny ->
  L.make_unique layout t r =
    L.sequel (L.acquire [Object t]) (fun _ => L.sequel (L.into layout t r) (fun v => L.done (VUniq (Some v)))).
Proof. intros layout t r N. destruct t; try reflexivity. contradiction N; reflexivity. Qed.

(* The type the storage is asked for. The run is the one with that name in
   the place of T: the look at x takes nothing from x before the storage is
   there, and makes no run undefined. *)
Definition made_type (t : rty) (M : heap) (r : rv) : rty := match t with RAny => type_at M r | _ => t end.
Lemma make_unique_named : forall refuse layout t r d s,
  make_unique refuse layout t r d s =
  (acquire refuse [Object (made_type t (memory s) r)] ;; v <- into refuse layout t r ; ret (VUniq (Some v))) d s.
Proof. intros refuse layout t r d s. destruct t; reflexivity. Qed.
Theorem make_unique_refused : forall refuse layout t r d s e,
  serve refuse (next s) 0 [Object (made_type t (memory s) r)] = Some e ->
  make_unique refuse layout t r d s = Some (Raised (State (memory s) (S (next s))) e).
Proof. intros refuse layout t r d s e R. rewrite make_unique_named. unfold chain, acquire. rewrite R. reflexivity. Qed.
Theorem make_unique_undefined : forall refuse layout t r d s,
  make_unique refuse layout t r d s = Some Undefined ->
  into refuse layout t r d (State (memory s) (S (next s))) = Some Undefined.
Proof.
  intros refuse layout t r d s. rewrite make_unique_named. unfold chain, acquire, ret.
  destruct (serve refuse (next s) 0 _); [discriminate|]. destruct (into refuse layout t r d _) as [[]|]; congruence.
Qed.

(* A run that ends as the platform answers. *)
Lemma wp_answered : forall refuse ds (Q : state -> unit -> Prop) (E : state -> exception_kind -> Prop) M n,
  match serve refuse n 0 ds with Some e => E (State M (S n)) e | None => Q (State M (S n)) tt end ->
  wp (acquire refuse ds) Q E (State M n).
Proof.
  intros refuse ds Q E M n H. destruct (serve refuse n 0 ds) as [e|] eqn:R.
  - apply (wp_now_raises _ _ (State M (S n)) e); [|exact H]. intros d. unfold acquire. cbn [next memory]. rewrite R. reflexivity.
  - apply (wp_now _ _ (State M (S n)) tt); [|exact H]. intros d. unfold acquire. cbn [next memory]. rewrite R. reflexivity.
Qed.
Lemma wp_copied : forall refuse v (Q : state -> value -> Prop) (E : state -> exception_kind -> Prop) M n, copying v = CopyOk ->
  (if owns_storage v
   then match serve refuse n 0 (copy_needs v) with Some e => E (State M (S n)) e | None => Q (State M (S n)) v end
   else Q (State M n) v) -> wp (copy refuse v) Q E (State M n).
Proof.
  intros refuse v Q E M n C H. unfold copy. rewrite C. destruct (owns_storage v); [|apply wp_ret, H].
  apply wp_chain, wp_answered. destruct (serve refuse n 0 (copy_needs v)); [exact H | apply wp_ret, H].
Qed.
Lemma ends_of : forall A (m : exec A) s o,
  wp m (fun t a => o = Returned t a) (fun t e => o = Raised t e) s -> ends m s o.
Proof. intros A m s o [o' [R H]]. destruct o'; try contradiction; subst o; exact R. Qed.

(* An object that has a value: a braced list is none. *)
Definition one_object (v : value) : bool := match v with VMoved | VUninit _ | VInit _ => false | _ => true end.
Lemma object_proper : forall v, one_object v = true -> proper v = true.
Proof. intros v O. destruct v; first [reflexivity | discriminate O]. Qed.
Lemma initialize_object : forall refuse layout v, one_object v = true -> initialize refuse layout RAny v = ret v.
Proof. intros refuse layout v O. destruct v; first [reflexivity | discriminate O]. Qed.
Lemma type_here : forall a g v M, type_at ((a, Cell g v) :: M) (RMove (at_cell a)) = object_type v.
Proof. intros a g v M. unfold type_at, at_cell. rewrite fetch_here. reflexivity. Qed.
Lemma type_there : forall M q v, fetch M q = Some v -> type_at M (RLoc q) = object_type v.
Proof. intros M q v F. unfold type_at. rewrite F. reflexivity. Qed.
(* To the next question to the platform. *)
Ltac walk O :=
  repeat lazymatch goal with
  | |- wp (acquire _ _) _ _ _ => fail
  | |- wp (copy _ _) _ _ _ => fail
  | |- wp (initialize ?r ?l RAny ?v) _ _ _ => rewrite (initialize_object r l v O)
  | |- wp (kernel _ _ _) _ _ _ => enter
  | |- _ => step
  end.

(* Box(T value): the storage of an object of the type of the value. The two
   cells before are the box that is made and the parameter. *)
Theorem box_made : forall refuse v M n, one_object v = true ->
  ends (kernel refuse (here "Box::constructor" 0) [RVal v]) (State M n)
    match serve refuse (S (S n)) 0 [Object (object_type v)] with
    | Some e => Raised (State M (S (S (S n)))) e
    | None => Returned (State M (S (S (S n)))) (RVal (box v))
    end.
Proof.
  intros refuse v M n O. pose proof (object_proper v O) as P. apply ends_of. enter. walk O. rewrite type_here. apply wp_answered.
  destruct (serve refuse (S (S n)) 0 _) as [e|]; [walk O; reflexivity|]. walk O. destruct (is_scalar v); walk O; reflexivity.
Qed.

(* Box(const Box& other): the same for the object in the other box, and then
   what the copy of that object asks for: together and in this order the needs
   of a copy of the whole box. *)
Theorem box_needs : forall v, copy_needs (box v) = Object (object_type v) :: copy_needs v.
Proof.
  intros v. unfold copy_needs.
  change (copy_demands (box v)) with (and_then (and_then ([Object (object_type v)], true) (copy_demands v)) ([], true)).
  unfold and_then. cbn [fst snd app]. destruct (snd (copy_demands v)); cbn [fst app]; [rewrite app_nil_r|]; reflexivity.
Qed.
Theorem box_copied : forall refuse p v M n, fetch M p = Some (box v) -> below n M -> one_object v = true -> copying v = CopyOk ->
  ends (kernel refuse (here "Box::constructor" 1) [RLoc p]) (State M n)
    match serve refuse (S n) 0 [Object (object_type v)] with
    | Some e => Raised (State M (S (S n))) e
    | None =>
        if owns_storage v then
          match serve refuse (S (S n)) 0 (copy_needs v) with
          | Some e => Raised (State M (S (S (S n)))) e
          | None => Returned (State M (S (S (S n)))) (RVal (box v))
          end
        else Returned (State M (S (S n))) (RVal (box v))
    end.
Proof.
  intros refuse p v M n F B O C. pose proof (object_proper v O) as P. apply ends_of. enter. walk O.
  match goal with F0 : fetch M ?q = Some v |- _ => erewrite type_there; [| cbn [memory]; fetch_tac] end. apply wp_answered.
  destruct (serve refuse (S n) 0 _) as [e|]; [walk O; reflexivity|]. walk O. apply (wp_copied _ _ _ _ _ _ C).
  destruct (owns_storage v); [destruct (serve refuse (S (S n)) 0 (copy_needs v))|]; walk O; reflexivity.
Qed.

(* A platform on which what has no name takes 32 octets and every other
   object 16, and which refuses each request of a given size. *)
Definition sized (t : rty) : Z := match t with RAny => 32 | _ => 16 end.
Definition refusing (bad : Z) : platform.
Proof.
  refine {| object_size := sized; object_alignment := fun _ => 16%Z;
     row_size := fun _ _ => 64%Z; row_alignment := fun _ _ => 16%Z; shared_size := 32%Z; shared_alignment := 16%Z;
     max_size := fun t => (difference_max / sized t)%Z; text_limit := (difference_max - 1)%Z; inline_text := 15%Z;
     spare := fun _ => 0%Z; grown := fun _ wanted => (2 * wanted)%Z; buffer := fun _ => false;
     refuses := fun _ _ r => Z.eqb (bytes r) bad; turn := fun n => n |}; intros;
    first [exists 4%Z; split; [lia | reflexivity] | exists 1%Z; reflexivity | exists 2%Z; reflexivity
      | (destruct t; vm_compute; intuition discriminate)
      | (destruct t; first [exists 1%Z; reflexivity | exists 2%Z; reflexivity])
      | (destruct k, v; vm_compute; intuition discriminate)
      | vm_compute; intuition discriminate].
Defined.
Definition holding (v : value) : state := State [(0, Cell 0 v)] 1.
Definition falsity : value := enc_of_prop PFalse.
Definition refused {A} (o : option (outcome state A)) : bool :=
  match o with Some (Raised _ AllocationFailure) => true | _ => false end.
(* Both constructors ask for the 16 octets of a Proposition, as the copy of
   the whole box does, and none of them for the 32 of what has no name. *)
Theorem box_asks_for_its_object :
  forall bad, In bad [16; 32]%Z ->
    refused (kernel (refusing bad) (here "Box::constructor" 0) [RLoc (at_cell 0)] 12 (holding falsity)) = Z.eqb bad 16 /\
    refused (kernel (refusing bad) (here "Box::constructor" 1) [RLoc (at_cell 0)] 12 (holding (box falsity))) = Z.eqb bad 16 /\
    refused (copy (refusing bad) (box falsity) 12 (holding (box falsity))) = Z.eqb bad 16.
Proof. intros bad [<-|[<-|[]]]; vm_compute; repeat split. Qed.
