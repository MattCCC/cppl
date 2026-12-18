(* A path to a quantifier inside another object retains the generation
   of its root. The root must remain live as the binder stack grows. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition subplace p (suffix : list NativeCxxValue.step) :=
  Place (root p) (version p) (path p ++ suffix).
Definition binder p := subplace p [PField F_node; PAlt 1; PField F_binder].
Definition body p := subplace p [PField F_node; PAlt 1; PField F_body; PField F_own; POwn].

Lemma read_subplace : forall M p v suffix,
  fetch M p = Some v -> fetch M (subplace p suffix) = path_get suffix v.
Proof.
  intros M p v suffix Read. unfold subplace, fetch, current in *.
  cbn [root version path]. destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (match version p with Some g => Nat.eqb g (generation c) | None => true end);
    [now rewrite path_get_app, Read|discriminate].
Qed.

Lemma read_layer : forall M p T Q, fetch M p = Some (enc_of_prop (PAll T Q)) ->
  fetch M (binder p) = Some (enc_ty T) /\ fetch M (body p) = Some (enc_of_prop Q).
Proof.
  intros M p T Q Read. unfold binder, body. rewrite !(read_subplace _ _ _ _ Read). split; reflexivity.
Qed.

Definition rooted_object M p :=
  root p <> 0 /\ exists g c fs, lookup (root p) M = Some (Cell g (VObj c fs)).

Lemma keep_object : forall E M n V m pl pa G H cl ca p N,
  together E (State M n) (State V m) (stacks pl pa G H cl ca) ->
  rooted_object M p -> confined M n 0 N ->
  rooted_object N p /\ lookup (root p) N = lookup (root p) M.
Proof.
  intros E M n V m pl pa G H cl ca p N [Rep _] [Ne [g [c [fs L]]]]
    [old [current [Owner [_ [_ Keep]]]]].
  assert (Away : old <> Some (root p)).
  { intros ->. destruct (Rep 0 (Buffer pl binders (types_of G) cl) eq_refl) as [_ [[d Live] _]].
    pose proof (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ Live) Owner) as Eq. subst d.
    destruct (holds_storage _ _ _ _ _ _ _ Live) as [_ [h Data]].
    cbn [memory] in Data. unfold slots in Data. congruence. }
  specialize (Keep _ _ L Ne Away). split.
  - split; [exact Ne|]. now exists g, c, fs.
  - congruence.
Qed.

Definition apart_cells pl pa V W :=
  forall z, z <> pl -> z <> pa -> lookup z W = lookup z V.

Lemma apart_from : forall pl pa G H cl ca V W,
  preserved (stacks pl pa G H cl ca) V W -> apart_cells pl pa V W.
Proof.
  intros pl pa G H cl ca V W K z L A. apply K.
  intros [|[|[|i]]] b Eq; try discriminate; injection Eq as <-; assumption.
Qed.

Lemma apart_preserved : forall pl pa G H V W,
  apart_cells pl pa V W -> preserved (initial_stacks pl pa G H) V W.
Proof.
  intros pl pa G H V W K z Z. apply K.
  - exact (Z 0 (Buffer pl binders (types_of G) (length G)) eq_refl).
  - exact (Z 2 (Buffer pa hypotheses (assumptions_of H) (length H)) eq_refl).
Qed.

Lemma apart_trans : forall pl pa V W U,
  apart_cells pl pa V W -> apart_cells pl pa W U -> apart_cells pl pa V U.
Proof.
  intros pl pa V W U First Next z L A. now rewrite (Next _ L A), (First _ L A).
Qed.

Lemma kept_capacity : forall E pl pa T G H cl ca s u,
  together E s u (extended (stacks pl pa G H cl ca) 0 pl binders (types_of G) cl (enc_ty T)) ->
  together E s u (stacks pl pa (T :: G) H (Nat.max cl (S (length G))) ca).
Proof.
  intros E pl pa T G H cl ca s u [Rep Sep].
  assert (Eq : forall i,
    extended (stacks pl pa G H cl ca) 0 pl binders (types_of G) cl (enc_ty T) i =
    stacks pl pa (T :: G) H (Nat.max cl (S (length G))) ca i).
  { intros [|i]; [|reflexivity]. unfold extended, replace_buffer, stacks, types_of.
    rewrite locals_push, length_map, length_rev. reflexivity. }
  split.
  - intros i v A. apply Rep. now rewrite Eq.
  - intros i v j w A B Ne. apply (Sep i v j w); [now rewrite Eq|now rewrite Eq|exact Ne].
Qed.

Lemma stack_length : forall E pl pa G H cl ca s u,
  together E s u (stacks pl pa G H cl ca) -> length G <= cl.
Proof.
  intros E pl pa G H cl ca s u [Rep _].
  destruct (Rep 0 (Buffer pl binders (types_of G) cl) eq_refl) as [_ [[d Live] _]].
  pose proof (holds_size _ _ _ _ _ _ _ Live) as Bound.
  change (length (types_of G) <= cl) in Bound.
  unfold types_of in Bound. now rewrite length_map, length_rev in Bound.
Qed.

Fixpoint quantified (ts : list ty) (Q : prop) :=
  match ts with [] => Q | T :: rest => PAll T (quantified rest Q) end.
Fixpoint innermost (ts : list ty) p :=
  match ts with [] => p | _ :: rest => innermost rest (body p) end.
Fixpoint enter_layers (call : place -> exec rv) (ts : list ty) p : exec unit :=
  match ts with
  | [] => ret tt
  | _ :: rest => chain (call (binder p)) (fun _ => enter_layers call rest (body p))
  end.

Definition scope_after (ts G : list ty) := rev ts ++ G.
Definition capacity_after ts G cl := Nat.max cl (length (scope_after ts G)).

Lemma scope_cons : forall T ts G, scope_after (T :: ts) G = scope_after ts (T :: G).
Proof. intros. unfold scope_after. cbn [rev]. rewrite <- app_assoc. reflexivity. Qed.

Lemma capacity_cons : forall T ts G cl,
  capacity_after (T :: ts) G cl = capacity_after ts (T :: G) (Nat.max cl (S (length G))).
Proof.
  intros. unfold capacity_after. rewrite scope_cons.
  unfold scope_after. rewrite length_app. cbn [length]. lia.
Qed.

(* Each group of events belongs to a single actual call. A spare slot
   consumes no source allocation, so a group need not advance the source
   counter. A request to grow always precedes the element's own request. *)
Inductive layer_events E : nat -> nat -> nat -> nat -> nat -> list event -> Prop :=
| no_requests n cap start : layer_events E n cap 0 start start []
| more_requests n cap k start mid stop es fs :
    copy_schedule E binders n cap start mid es ->
    layer_events E (S n) (Nat.max cap (S n)) k mid stop fs ->
    layer_events E n cap (S k) start stop (es ++ fs).

Lemma layer_bounds : forall E n cap k start stop es,
  layer_events E n cap k start stop es -> start <= stop /\ k <= length es.
Proof.
  intros E n cap k start stop es Trace. induction Trace as [|n cap k start mid stop es fs P T IH].
  - cbn; lia.
  - destruct P as [i [j [tail [-> [B [L [Time _]]]]]]].
    pose proof (chronological_bounds _ _ _ Time) as U. destruct IH as [M Count].
    split; [lia|]. cbn [app length]. apply le_n_S.
    eapply Nat.le_trans; [exact Count|]. rewrite length_app. apply Nat.le_add_l.
Qed.
