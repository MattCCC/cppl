(* The abstract member runs to its return or first exception without
   entering another call. For a held receiver only the receiver can
   be written. An argument used as an index must not be a vector. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrBufferJoin NativeUnrBufferCalls NativeUnrBufferInput NativeUnrBufferStack
  NativeUnrBufferClosures NativeUnrBufferProtection NativeUnrBufferActive.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered captured).

Section Tag.
Variable accepts : positive -> Prop.

Fixpoint confined (a : nat) (c : command) : Prop :=
  match c with
  | Load p k =>
      (root p = a /\ O.whole p /\ forall cl xs, accepts cl -> confined a (k (VVec (RClass cl) xs))) \/
      ((O.whole p -> forall cl xs, k (VVec (RClass cl) xs) = Stuck Library) /\
        forall v, confined a (k v))
  | Write true p (VVec (RClass cl) _) k => root p = a /\ O.whole p /\ accepts cl /\ confined a k
  | Acquire _ k => confined a k
  | Part _ _ k => forall q, confined a (k q)
  | Return _ | Raise _ | Stuck _ => True
  | _ => False
  end.

Lemma copied : forall a v k, confined a (k v) -> confined a (L.copy v k).
Proof.
  intros a v k C. unfold L.copy, L.sequel.
  destruct (copying v); [destruct (owns_storage v); exact C|exact I|exact I].
Qed.

Lemma into_class : forall a layout cl r k, safe_operand r ->
  (forall v, confined a (k v)) -> confined a (L.into layout (RClass cl) r k).
Proof.
  intros a layout cl r k Safe Next.
  assert (Init : forall v, confined a (L.initialize layout (RClass cl) v k)).
  { intros v. cbn [L.initialize]. destruct (coerce _ _ _ _); [apply Next|exact I]. }
  destruct r as [v|q|q]; [apply Init| |contradiction].
  right. split; [intros W; contradiction|]. intro v. apply copied. exact (Init v).
Qed.

Lemma indexed : forall p r, O.whole p ->
  confined (root p) (Text.index_any kernel_layout (functors kernel_tables) (RLoc p) r Return).
Proof.
  intros p r W. left. split; [reflexivity|]. split; [exact W|]. intros cl xs Allow.
  assert (Read : forall v, confined (root p) (L.subscript (RLoc p) v Return)).
  { intro v. unfold L.subscript, L.sequel. destruct (index_value v) as [n|]; [|exact I].
    left. split; [reflexivity|]. split; [exact W|]. intros d ys _.
    destruct (Nat.ltb n (List.length ys)); [intro q; exact I|exact I]. }
  destruct r as [v|q|q]; [apply Read| |]; right; split; [intros; reflexivity|exact Read|intros; reflexivity|exact Read].
Qed.

Definition operands_of m (args : list rv) :=
  match args with
  | [r] => (m = MPushBack -> safe_operand r) /\ (m = MReserve -> exists v, r = RVal v)
  | _ => True
  end.

Lemma method_confined : forall la p m args, O.whole p ->
  In m [MSize; MClear; MPopBack; MReserve; MPushBack] -> operands_of m args ->
  confined (root p) (L.call_method la m (RLoc p) args Return).
Proof.
  intros la p m args W [<-|[<-|[<-|[<-|[<-|[]]]]]] Guard;
    destruct args as [|r [|b rest]]; cbn [L.call_method]; try exact I.
  - left. split; [reflexivity|]. split; [exact W|]. intros. exact I.
  - left. split; [reflexivity|]. split; [exact W|]. intros cl xs Allow. exact (conj eq_refl (conj W (conj Allow I))).
  - left. split; [reflexivity|]. split; [exact W|]. intros cl [|x xs] Allow; [exact I|exact (conj eq_refl (conj W (conj Allow I)))].
  - destruct (proj2 Guard eq_refl) as [v ->]. left. split; [reflexivity|]. split; [exact W|].
    intros cl xs Allow. destruct v; try exact I. exact (conj eq_refl (conj W (conj Allow I))).
  - left. split; [reflexivity|]. split; [exact W|]. intros cl xs Allow.
    apply (into_class _ la cl r); [exact (proj1 Guard eq_refl)|].
    intro. exact (conj eq_refl (conj W (conj Allow I))).
Qed.

Lemma on_method : forall j mk name p args, mark_at marks j = Some mk ->
  mark_role mk = Method name -> O.whole p ->
  (forall r, args = [r] -> name = "push_back" -> safe_operand r) ->
  (forall r, args = [r] -> name = "reserve" -> exists v, r = RVal v) ->
  confined (root p) (Text.library_method kernel_layout (functors kernel_tables) name (RLoc p) args Return).
Proof.
  intros j mk name p args Mk Role W Push Size.
  apply marked_in in Mk. unfold mark_table in Mk. cbn [In] in Mk.
  repeat (destruct Mk as [Mk|Mk]; [injection Mk as <- <- | ]); try contradiction;
    cbn [mark_role] in Role; try discriminate; injection Role as <-.
  all: lazymatch goal with |- confined _ (Text.library_method ?la ?us ?m _ _ _) =>
    let k := eval vm_compute in (assoc m library_methods) in
    lazymatch k with
    | Some ?k => change (confined (root p) (L.call_method la k (RLoc p) args Return));
        apply method_confined; [exact W|cbn [In]; tauto|];
        destruct args as [|r [|b rest]]; try exact I;
        split; intros Eq; try discriminate; first [apply (Push r eq_refl eq_refl)|apply (Size r eq_refl eq_refl)]
    | None => exact I
    end end.
Qed.

Theorem confined_entry : forall i G sigma j p args k K s, owed i ->
  led i G (sigma,Running (Invoke j (RLoc p :: args) k) K s) ->
  mark_member marks j = true -> O.whole p ->
  confined (root p) (enter j (RLoc p :: args)).
Proof.
  intros i G sigma j p args k K s Ow Run Member W.
  unfold mark_member in Member.
  destruct (mark_at marks j) as [mk|] eqn:Mk; [|discriminate].
  rewrite (entered_member j mk _ Mk). unfold Text.member_program.
  destruct (mark_role mk) eqn:Role; [discriminate Member|..].
  - destruct args; exact I.
  - destruct (chosen _ _ _ _); [|exact I]. destruct (Pos.eqb _ _); [|exact I].
    apply (on_method j mk); [exact Mk|exact Role|exact W| |].
    + intros r -> ->. exact (reachable_push _ _ _ _ _ _ _ _ _ _ Ow Run Mk Role).
    + intros r -> ->. pose proof (reserve_number _ _ Mk Role) as ->.
      destruct (reserve_observed _ _ _ _ _ _ _ Ow Run) as
        (q & v & Read & b & recv & m & Field & N & Eq).
      injection Eq as _ ->. eexists. reflexivity.
  - destruct args as [|r [|b rest]]; [exact I|apply indexed; exact W|exact I].
  - destruct args; [|exact I]. left. split; [reflexivity|]. split; [exact W|].
    intros cl xs _ q. exact I.
Qed.

End Tag.
