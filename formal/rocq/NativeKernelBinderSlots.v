(* Assign only the counters consumed by the stack. Preserve the base
   allocator at every gap, including calls between siblings. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferStart NativeKernelValidationSpace NativeKernelBinderTraversal NativeKernelBinderWindows
  NativeKernelValidationClock NativeKernelBinderTimed NativeKernelBinderIntervals.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition entries := list (nat * list event).
Fixpoint assigned (f : schedule) (xs : entries) : Prop :=
  match xs with
  | [] => True
  | (i, es) :: rest => covers f i es /\ assigned f rest
  end.

Inductive sparse (E : platform) : nat -> nat -> nat -> nat -> entries -> Prop :=
| no_requests n a b : a <= b -> sparse E n n a b []
| at_counter n m z size cap a i b es xs :
    a <= i -> copy_schedule E binders size cap n m es ->
    sparse E m z (i + length es) b xs ->
    sparse E n z a b ((i, es) :: xs).

Fixpoint place_events (i : nat) (es : list event) (base : schedule) : schedule :=
  match es with
  | [] => base
  | e :: tail => fun k => if Nat.eqb k i then e else place_events (S i) tail base k
  end.

Fixpoint arrange (xs : entries) (base : schedule) : schedule :=
  match xs with
  | [] => base
  | (i, es) :: rest => place_events i es (arrange rest base)
  end.

Lemma leaves_outside : forall es i base k,
  k < i \/ i + length es <= k -> place_events i es base k = base k.
Proof.
  induction es as [|e es IH]; intros i base k Far; [reflexivity|].
  cbn [length] in Far. cbn [place_events]. rewrite (proj2 (Nat.eqb_neq k i)) by lia.
  apply IH. lia.
Qed.

Lemma covers_agree : forall es i f g,
  (forall k, i <= k < i + length es -> g k = f k) ->
  covers f i es -> covers g i es.
Proof.
  induction es as [|e es IH]; intros i f g Eq Run; [exact I|].
  cbn [length] in Eq. destruct Run as [First Rest]. split.
  - rewrite Eq by lia. exact First.
  - eapply IH; [|exact Rest]. intros k Bound. apply Eq. lia.
Qed.

Lemma placed : forall es i base, covers (place_events i es base) i es.
Proof.
  induction es as [|e es IH]; intros i base; [exact I|]. split.
  - cbn [place_events]. now rewrite Nat.eqb_refl.
  - eapply covers_agree; [|exact (IH (S i) base)]. intros k Bound.
    cbn [place_events]. now rewrite (proj2 (Nat.eqb_neq k i)) by lia.
Qed.

Lemma assigned_later : forall E n m a b xs, sparse E n m a b xs ->
  forall f g, (forall k, a <= k -> g k = f k) -> assigned f xs -> assigned g xs.
Proof.
  intros E n m a b xs Plan. induction Plan; intros f g Eq Done; [exact I|].
  destruct Done as [Line Rest]. split.
  - eapply covers_agree; [|exact Line]. intros. apply Eq. lia.
  - eapply IHPlan; [|exact Rest]. intros. apply Eq. lia.
Qed.

Theorem arrange_assigns : forall E n m a b xs, sparse E n m a b xs ->
  forall base, assigned (arrange xs base) xs.
Proof.
  intros E n m a b xs Plan. induction Plan; intros base; [exact I|]. split.
  - apply placed.
  - eapply assigned_later; [exact Plan| |exact (IHPlan base)].
    intros k Bound. apply leaves_outside. auto.
Qed.

Definition untouched (xs : entries) k :=
  forall i es, In (i, es) xs -> k < i \/ i + length es <= k.

Theorem arrange_gap : forall xs base k, untouched xs k -> arrange xs base k = base k.
Proof.
  induction xs as [|[i es] rest IH]; intros base k Gap; [reflexivity|].
  cbn [arrange]. rewrite leaves_outside by (apply Gap; now left).
  apply IH. intros j js At. apply Gap. now right.
Qed.

Lemma sparse_earlier : forall E n m a b xs, sparse E n m a b xs ->
  forall k, k <= a -> sparse E n m k b xs.
Proof.
  intros E n m a b xs Plan k Bound. inversion Plan; subst.
  - constructor. lia.
  - eapply at_counter; [|eassumption|eassumption]. lia.
Qed.
