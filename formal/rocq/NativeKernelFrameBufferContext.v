(* Layout of the two stacks used by check_under. The checker addresses
   come from proof_state. The source heap uses two distinct objects and
   storage only for nonempty stacks. Both lists are oldest first. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition binders := RClass C_Type.
Definition hypotheses := RClass C_Assumption.
Definition types_of G := map enc_ty (rev G).
Definition assumptions_of H := map enc_assumption (rev H).

Definition stacks pl pa G H cl ca : buffers :=
  fun i => match i with
  | 0 => Some (Buffer pl binders (types_of G) cl)
  | 2 => Some (Buffer pa hypotheses (assumptions_of H) ca)
  | _ => None
  end.

Definition backing (xs : list value) (b : nat) :=
  match xs with [] => None | _ => Some b end.
Definition array_cells t xs b : heap :=
  match xs with
  | [] => []
  | _ => [(b, Cell 0 (slots t xs (length xs)))]
  end.
Definition two_stacks xs ys : heap :=
  (0, Cell 0 (frame (backing xs 1) (length xs) (length xs))) ::
  (2, Cell 0 (frame (backing ys 3) (length ys) (length ys))) ::
  (array_cells binders xs 1 ++ array_cells hypotheses ys 3).

Definition stack_heap G H := two_stacks (types_of G) (assumptions_of H).
Definition initial_stacks pl pa G H := stacks pl pa G H (length G) (length H).
Definition fits_storage E t n := (Z.of_nat n * object_size E t <= difference_max)%Z.

Lemma stacks_below : forall G H, below 4 (stack_heap G H).
Proof.
  intros G H. unfold stack_heap, two_stacks. destruct (types_of G), (assumptions_of H);
    cbn [array_cells app]; repeat (apply below_cons; [|lia]); apply below_nil.
Qed.

Lemma stack_fits : forall E t n,
  fits_storage E t n -> (Z.of_nat n <= max_frame (object_size E t))%Z.
Proof.
  intros E t n Fit. eapply Z.le_trans; [|apply frame_limit].
  eapply Z.le_trans; [|apply max_size_largest].
  apply Z.div_le_lower_bound; [apply object_positive|]. rewrite Z.mul_comm. exact Fit.
Qed.

Lemma stack_values : forall G H,
  Forall (settled kernel_layout binders) (types_of G) /\
  Forall (settled kernel_layout hypotheses) (assumptions_of H).
Proof.
  intros G H. split; apply Forall_forall; intros x I; apply in_map_iff in I;
    destruct I as [v [<- _]]; unfold settled; repeat split; try discriminate; reflexivity.
Qed.

Lemma stack_owners : forall E G H,
  fits_storage E binders (length G) -> fits_storage E hypotheses (length H) ->
  holds binders (object_size E binders) (stack_heap G H) 0
    (backing (types_of G) 1) (types_of G) (length G) /\
  holds hypotheses (object_size E hypotheses) (stack_heap G H) 2
    (backing (assumptions_of H) 3) (assumptions_of H) (length H).
Proof.
  intros E G H FitL FitA. destruct (stack_values G H) as [L A].
  assert (Len : length (types_of G) = length G) by (unfold types_of; now rewrite length_map, length_rev).
  assert (Count : length (assumptions_of H) = length H) by (unfold assumptions_of; now rewrite length_map, length_rev).
  unfold stack_heap. split; constructor.
  - rewrite <- Len. now exists 0.
  - lia.
  - now apply stack_fits.
  - exact L.
  - rewrite <- Len. destruct (types_of G); [reflexivity|]. split; [discriminate|now exists 0].
  - rewrite <- Count. now exists 0.
  - lia.
  - now apply stack_fits.
  - exact A.
  - rewrite <- Count. destruct (assumptions_of H); [reflexivity|].
    split; [discriminate|]. destruct (types_of G); now exists 0.
Qed.

Lemma stack_representation : forall E ds L G H pc pd pl pa V m,
  proof_state ds L G H pc pd pl pa V m ->
  fits_storage E binders (length G) -> fits_storage E hypotheses (length H) ->
  together E (State (stack_heap G H) 4) (State V m) (initial_stacks pl pa G H).
Proof.
  intros E ds L G H pc pd pl pa V m [_ [_ [_ [_ [Ne [Loc [Prem _]]]]]]] BL BA.
  destruct (stack_owners E G H BL BA) as [Left Right].
  assert (S : separate (stack_heap G H) 0 2).
  { intros z P Q.
    pose proof (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ Left) P) as X.
    pose proof (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ Right) Q) as Y.
    unfold backing in X, Y. destruct (types_of G), (assumptions_of H); congruence. }
  split.
  - intros [|[|[|i]]] b Eq; try discriminate; injection Eq as <-.
    + split; [exact BL|]. split; [eexists; exact Left|exact Loc].
    + split; [exact BA|]. split; [eexists; exact Right|exact Prem].
  - intros [|[|[|i]]] b [|[|[|j]]] d I J Diff; try discriminate; try contradiction;
      injection I as <-; injection J as <-.
    + exact (conj Ne S).
    + exact (conj (not_eq_sym Ne) (separate_swap _ _ _ S)).
Qed.

Lemma outside_stacks : forall pl pa G H z, z <> pl -> z <> pa ->
  outside (initial_stacks pl pa G H) z.
Proof.
  intros pl pa G H z L A [|[|[|i]]] b Eq; try discriminate; injection Eq as <-; assumption.
Qed.

Lemma still_given : forall pl pa G H V W,
  preserved (initial_stacks pl pa G H) V W ->
  forall r v, away r pl pa -> gives V r v -> gives W r v.
Proof.
  intros pl pa G H V W Keep [x|p|p] v Away Given; [exact Given| |exact Given].
  cbn [gives]. unfold fetch. destruct Away as [L A].
  now rewrite (Keep _ (outside_stacks _ _ _ _ _ L A)).
Qed.

(* Transfer the proof_state used by the checker to the new heap. Values
   pointed to by the caller, including subobjects, use the same generations. *)
Theorem resume_state : forall E ds L G H pc pd pl pa V m s W l G' H' cl ca,
  proof_state ds L G H pc pd pl pa V m -> m <= l ->
  preserved (initial_stacks pl pa G H) V W ->
  together E s (State W l) (stacks pl pa G' H' cl ca) ->
  every ty_fits G' -> every premise_fits H' ->
  proof_state ds L G' H' pc pd pl pa W l.
Proof.
  intros E ds L G H pc pd pl pa V m s W l G' H' cl ca
    [B [[Ctx [rev C]] [[Lim D] [Depth [Ne [[gl LL] [[ga AA] [_ [_ [_ [_ [Pc Pd]]]]]]]]]]]]
    Later Keep [Rep _] TG TH.
  destruct (Rep 0 (Buffer pl binders (types_of G') cl) eq_refl) as [_ [[x HX] LX]].
  destruct (Rep 2 (Buffer pa hypotheses (assumptions_of H') ca) eq_refl) as [_ [[y HY] LY]].
  pose proof (still_given _ _ _ _ _ _ Keep) as K.
  split.
  - intros z v Z. destruct (Nat.eq_dec z pl) as [->|Left].
    + specialize (B _ _ LL). lia.
    + destruct (Nat.eq_dec z pa) as [->|Right].
      * specialize (B _ _ AA). lia.
      * rewrite (Keep _ (outside_stacks _ _ _ _ _ Left Right)) in Z.
        specialize (B _ _ Z). lia.
  - split; [split; [exact Ctx|exists rev; exact (K _ _ Pc C)]|].
    split; [split; [exact Lim|exact (K _ _ Pd D)]|].
    split; [exact Depth|]. split; [exact Ne|]. split; [exact LX|]. split; [exact LY|].
    split; [exact TG|]. split.
    + pose proof (holds_size _ _ _ _ _ _ _ HX) as Size.
      pose proof (holds_max _ _ _ _ _ _ _ HX) as Max.
      pose proof (max_frame_word _ (element_width E binders)) as Bound.
      change (length (types_of G') <= cl) in Size.
      change (Z.of_nat cl <= max_frame (object_size E binders))%Z in Max.
      unfold types_of in Size. rewrite length_map, length_rev in Size. unfold fits_size. lia.
    + split; [exact TH|]. split; [|exact (conj Pc Pd)].
      pose proof (holds_size _ _ _ _ _ _ _ HY) as Size.
      pose proof (holds_max _ _ _ _ _ _ _ HY) as Max.
      pose proof (max_frame_word _ (element_width E hypotheses)) as Bound.
      change (length (assumptions_of H') <= ca) in Size.
      change (Z.of_nat ca <= max_frame (object_size E hypotheses))%Z in Max.
      unfold assumptions_of in Size. rewrite length_map, length_rev in Size. unfold fits_size. lia.
Qed.
