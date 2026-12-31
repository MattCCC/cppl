(* The six Context operations, on arbitrary lists of definitions and
   any revision. No fit or allocation-success premise is needed here. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelTreeCopies NativeKernelValues
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialLibrary
  NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores
  NativeUnrSpecialCode NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove
  NativeUnrSpecialGive NativeUnrSpecialBoxAssign NativeUnrSpecialCapability.
From CppL Require NativeUnrBufferContracts.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* An inline encoding uses no block in the special-member machine. A
   vector may still request storage, and its copy can still throw. *)
Definition inline (v : value) : Prop :=
  plain_tables v /\ forall points M w A, stands points M v w A <-> w = v /\ A = [].

Lemma inline_plain : forall v, plainly v -> inline v.
Proof.
  intros v H. destruct v as [ | | | | | | | | | | | |[p|]| | | | | | | | ]; try contradiction H;
    (split; [exact I|intros; reflexivity]).
Qed.
Lemma inline_alt : forall i v, inline v -> inline (VAlt i v).
Proof.
  intros i v [P V]. split; [exact P|]. intros points M w A. split.
  - intros S. destruct (lies_of_alternative _ _ _ _ _ _ (stands_lies _ _ _ _ _ S)) as (x & -> & X).
    apply lies_stands in X. apply V in X as [-> ->]. split; reflexivity.
  - intros [-> ->]. split; [reflexivity|]. apply V. split; reflexivity.
Qed.
Lemma inline_vector : forall t vs, Forall inline vs -> inline (VVec t vs).
Proof.
  intros t vs H. split.
  - change (plain_elements vs). induction H as [|v vs [P S] H IH]; [exact I|exact (conj P IH)].
  - intros points M w A. split.
    + destruct w as [ | | | |u ws| | | | | | | | | | | | | | | | ]; try (intros Bad; contradiction Bad).
      rewrite stands_vector. intros [<- S]. revert ws A S.
      induction H as [|v vs [_ V] H IH]; intros [|x xs] A S; cbn [stand_all] in S; try contradiction S.
      * exact (conj eq_refl S).
      * destruct S as (B & C & -> & Hx & S). apply V in Hx as [-> ->].
        destruct (IH _ _ S) as [E ->]. injection E as ->. split; reflexivity.
    + intros [-> ->]. rewrite stands_vector. split; [reflexivity|].
      induction H as [|v vs [_ V] H IH]; [reflexivity|].
      exists [], []. split; [reflexivity|]. split; [apply V; split; reflexivity|exact IH].
Qed.

Lemma inline_object : forall c fs, c <> C_Box -> declared c fs ->
    Forall (fun f => inline (snd f)) fs -> inline (VObj c fs).
Proof.
  intros c fs N D H. split.
  - change (plain_members fs). clear D. induction H as [|[f v] fs [P S] H IH]; [exact I|exact (conj P IH)].
  - intros points M w A. split.
    + destruct w as [ | | |d gs| | | | | | | | | | | | | | | | | ]; try (intros Bad; contradiction Bad).
      rewrite (stands_object _ _ _ _ _ _ _ N). intros [<- [_ S]]. clear D. revert gs A S.
      induction H as [|[f v] fs [_ V] H IH]; intros [|[g x] xs] A S; cbn [stand_members] in S; try contradiction S.
      * exact (conj eq_refl S).
      * destruct S as (<- & B & C & -> & Hx & S). cbn [snd] in V. apply V in Hx as [-> ->].
        destruct (IH _ _ S) as [E ->]. injection E as ->. split; reflexivity.
    + intros [-> ->]. rewrite (stands_object _ _ _ _ _ _ _ N). split; [reflexivity|split; [exact D|]].
      clear D. induction H as [|[f v] fs [_ V] H IH]; [reflexivity|].
      split; [reflexivity|]. exists [], []. split; [reflexivity|]. split; [apply V; split; reflexivity|exact IH].
Qed.

Lemma inline_map : forall A (f : A -> value) t xs,
  Forall (fun a => inline (f a)) xs -> inline (VVec t (map f xs)).
Proof.
  intros A f t xs H. apply inline_vector. induction H; constructor; assumption.
Qed.
Ltac distinct_names :=
  cbn [map fst]; repeat (constructor; [cbn [In]; intuition discriminate|]); constructor.
Ltac ordinary_fields :=
  unfold declared; split; [distinct_names|split; discriminate].
Ltac encoded_parts :=
  first [assumption | apply inline_plain; exact I |
    lazymatch goal with
    | |- inline (VAlt _ _) => apply inline_alt; encoded_parts
    | |- inline (VObj _ _) =>
      apply inline_object; [discriminate|ordinary_fields|];
      repeat (constructor; [cbn [snd]; encoded_parts|]); constructor
    | |- inline (VVec _ (map _ _)) => apply inline_map; assumption
    | |- inline (VVec _ _) => apply inline_vector; repeat (constructor; [encoded_parts|]); constructor
    | |- inline (enc_int _ _) => unfold enc_int; encoded_parts
    end].

Lemma inline_type : forall T, inline (enc_ty T).
Proof.
  induction T using ty_ind';
    rewrite ?enc_ty_value, ?enc_ty_indexed, ?enc_ty_int, ?enc_ty_float; encoded_parts.
Qed.
Lemma inline_term : forall t, inline (enc_of_term t).
Proof.
  induction t using term_ind';
    rewrite ?enc_term_var, ?enc_term_lit, ?enc_term_call, ?enc_term_prim, ?enc_term_proj,
      ?enc_term_elem, ?enc_term_flit, ?enc_term_fprim;
    try match goal with D : ty |- _ => pose proof (inline_type D) end; encoded_parts.
Qed.
Lemma inline_definition : forall d, inline (enc_definition d).
Proof.
  intros d. unfold enc_definition. pose proof (inline_type (def_result d)).
  pose proof (inline_term (def_body d)).
  assert (F : Forall (fun T => inline (enc_ty T)) (def_parameters d)).
  { apply Forall_forall. intros x _. apply inline_type. }
  encoded_parts.
Qed.
Theorem inline_context : forall ds r, inline (enc_context ds r).
Proof.
  intros ds r. unfold enc_context. apply inline_object; [discriminate| |].
  - split; [distinct_names|]. split; [discriminate|]. intros _. eexists _, _. reflexivity.
  - constructor; [|constructor; [apply inline_plain; exact I|constructor]].
    apply inline_map, Forall_forall. intros d _. apply inline_definition.
Qed.

Lemma intact_definition : forall d, copying (enc_definition d) = CopyOk.
Proof.
  intros d. unfold enc_definition.
  copy_with ltac:(first [apply intact_type|apply intact_term|
    apply intact_vector, Forall_forall; intros x _; apply intact_type]).
Qed.
Lemma intact_context : forall ds r, copying (enc_context ds r) = CopyOk.
Proof.
  intros ds r. unfold enc_context.
  copy_with ltac:(apply intact_vector, Forall_forall; intros x _; apply intact_definition).
Qed.
Lemma inline_stands : forall v, inline v -> forall points M, stands points M v v [].
Proof. intros v [_ S] points M. apply S. split; reflexivity. Qed.

(* Observe actual calls at the caller's continuation. *)
Lemma member_called : forall E i args h Q, is_special i = true ->
  twp E kernel_special (member_run false i args) h Q ->
  twp E kernel_special (call false of_any i args) h Q.
Proof.
  intros E i args h Q Sp W k K. unfold call. eapply special_called; [exact Sp|exact W|].
  intros ns t x H. apply reach_here. exists t, x. rewrite app_nil_r. split; [reflexivity|exact H].
Qed.

Theorem context_moves : forall E h l m ds r ds' r',
  settled_at h l (enc_context ds r) -> settled_at h m (enc_context ds' r') ->
  apart l m -> numbered h ->
  twp E kernel_special (call false of_any 45%positive [HMove m]) h
    (fun ns t x => ns = [] /\ x = Normal (HVal (enc_context ds' r')) /\ leaves m (enc_context [] None) h t) /\
  twp E kernel_special (call false of_any 46%positive [HLoc l; HMove m]) h
    (fun ns t x => ns = [] /\ x = Normal (HLoc l) /\ exchanged l (enc_context ds' r') m (enc_context [] None) [] h t).
Proof.
  intros E h l m ds r ds' r' Sl Sm Ap Nu.
  pose proof (inline_stands _ (inline_context ds r) eq (memory (blocks h))) as S.
  split; apply member_called; try reflexivity.
  - exact (context_moved E false of_any h m (map enc_definition ds') r' Sm).
  - exact (context_given E false of_any eq h l m (enc_context ds r)
      (map enc_definition ds) r (map enc_definition ds') r' [] (stands_lies _ _ _ _ _ S)
      (NoDup_nil _) Nu Sl Sm (apart_distinct _ _ _ _ _ Sl Sm Ap) (aside_nil l) (aside_nil m)).
Qed.

Lemma context_self : forall E h l ds r, settled_at h l (enc_context ds r) ->
  let kept := fun ns t x => ns = [] /\ aged h t /\ x = Normal (HLoc l) in
  twp E kernel_special (call false of_any 44%positive [HLoc l; HLoc l]) h kept /\
  twp E kernel_special (call false of_any 46%positive [HLoc l; HMove l]) h kept.
Proof.
  intros E h l ds r S kept. split; apply member_called; try reflexivity;
    eapply self_goal_holds; [exact S|left; split; reflexivity|exact S|right; split; reflexivity].
Qed.

Lemma no_new_blocks : forall h t, enlarged 0 h t -> blocks t = blocks h.
Proof.
  intros [c a [b n] op q] [d f [g m] j i] [Size ([|x xs] & F & M)]; [|discriminate F].
  cbn [blocks next memory app] in *. rewrite Nat.add_0_r in Size. subst. reflexivity.
Qed.

Lemma copy_refusal : forall E s es ns t c v w e,
  truns E kernel_special s es ns t -> ns = spelled E c v -> copying v = CopyOk ->
  gives E c v w = Thrown e -> caused E es e.
Proof.
  intros E s es ns t c v w e Run Sp Ok G.
  unfold gives, NativeUnrBufferContracts.copy_gives in G. unfold spelled in Sp.
  destruct (NativeUnrBufferContracts.copy_asks v); [|discriminate G].
  destruct (serve E c 0 (copy_needs v)) as [u|] eqn:No; [injection G as ->|rewrite Ok in G; discriminate G].
  rewrite <- serve_in_turn in No. unfold answer in No.
  destruct (rev (in_turn E c 0 (copy_needs v))) as [|[| | | |op q ds a|] rest] eqn:R; try discriminate No.
  assert (I : In (Claimed op q ds a) ns).
  { rewrite Sp. right. apply in_rev. rewrite R. left. reflexivity. }
  pose proof (proj1 (Forall_forall _ _) (truns_answered _ _ _ _ _ _ Run) _ I) as Paid.
  exists op, q, ds. split.
  - assert (In (op,q,ds) (flat_map question es)) as Q.
    { rewrite (truns_questions _ _ _ _ _ _ Run). apply in_flat_map.
      exists (Claimed op q ds a). split; [exact I|left; reflexivity]. }
    apply in_flat_map in Q as (x & X & A). destruct x; cbn [question In] in A; try contradiction A.
    destruct A as [Eq|[]]. injection Eq as -> -> ->. exact X.
  - rewrite <- No. symmetry. exact Paid.
Qed.

(* The defaulted constructor calls 43. The returned Context is identical
   down to the shared revision. A failure is backed by an actual event. *)
Theorem context_copied : forall E h m ds r k K d,
  settled_at h m (enc_context ds r) -> numbered h ->
  let v := enc_context ds r in
  exists es t x,
    truns E kernel_special (TRunning (prepare_context m k) K h) es
      (spelled E (next (client h)) v) (lands k K t x) /\ Forall defined es /\
    rested h t /\ memory (blocks t) = memory (blocks h) /\
    NativeCxxMachine.copy E v d (client h) = Some
      match x with Normal w => Returned (client t) w | Thrown e => Raised (client t) e end /\
    match x with Normal w => w = v /\ blocks t = blocks h | Thrown e => caused E es e end.
Proof.
  intros E h m ds r k K d Sm Nu v. pose proof (inline_context ds r) as I.
  pose proof (intact_context ds r) as Ok.
  assert (C : copying v <> CopyMoved) by (unfold v; rewrite Ok; discriminate).
  pose proof (stands_lies _ _ _ _ _ (inline_stands v I eq (memory (blocks h)))) as L.
  destruct (context_prepared E eq h m v v [] Sm L Nu C (proj1 I) k K)
    as (es & ns & y & Run & Def & t & x & -> & Sp & Clock & R & End).
  exists es, t, x. rewrite <- Sp. split; [exact Run|]. split; [exact Def|]. split; [exact R|].
  rewrite (library_copy _ _ _ _ C), <- Clock, <- (proj1 R).
  replace (State (memory (client t)) (next (client t))) with (client t) by (destruct (client t); reflexivity).
  destruct x as [w|e].
  - destruct End as (G & _ & _ & New & S). rewrite G.
    pose proof (no_new_blocks _ _ New) as B. apply lies_stands in S.
    destruct (proj1 (proj2 I _ _ _ _) S) as [-> _]. rewrite B. repeat split.
  - destruct End as [G [B _]]. rewrite G. split; [exact B|]. split; [reflexivity|].
    exact (copy_refusal _ _ _ _ _ _ _ _ _ Run Sp Ok G).
Qed.

Lemma raw_cell : forall h a g v, lookup a (memory (client h)) = Some (Cell g v) ->
  settled_at h (Raw (at_cell a)) v.
Proof.
  intros h a g v L. split; [exact (fetch_cell _ _ _ _ L)|]. repeat split.
Qed.
Lemma raw_other : forall a b, a <> b -> untouched (Raw (at_cell a)) (Raw (at_cell b)).
Proof.
  intros a b Ne flag h u t A. rewrite assign_is in A.
  eapply putting_other; [exact A|reflexivity|reflexivity|right; left; exact Ne].
Qed.

Lemma raw_write : forall a g o v h t, lookup a (memory (client h)) = Some (Cell g o) ->
    put_at (Raw (at_cell a)) v h t ->
    blocks t = blocks h /\ autos t = autos h /\ exists n, memory (client t) = update a (Cell (n + g) v) (memory (client h)).
Proof.
  intros a g o v h t L Put. apply put_at_is in Put as [n P]; [|reflexivity].
  destruct (putting_some _ _ _ _ _ P) as (M & R & ->).
  change (rewritten n (at_cell a) v (memory (client h)) = Some M) in R.
  rewrite (rewritten_intro n (at_cell a) v (memory (client h)) g o v L eq_refl eq_refl) in R.
  injection R as <-. split; [reflexivity|]. split; [reflexivity|exists n; reflexivity].
Qed.

(* The definition list and its revision are installed together, only if
   the copy succeeded. The source and every other caller cell survive. *)
Definition assigned_at E h a ga ds' r' m k K : Prop :=
  let v := enc_context ds' r' in let c := next (client h) in
  let l := Raw (at_cell a) in
  exists es t x,
    truns E kernel_special (TRunning (TCall false of_any 44%positive [HLoc l; HLoc m] k) K h)
      es (spelled E c v) (lands k K t x) /\ Forall defined es /\
    next (client t) = NativeUnrBufferContracts.copy_clock c v /\
    memory (blocks t) = memory (blocks h) /\ memory (autos t) = memory (autos h) /\
    match gives E c v v with
    | Normal _ => x = Normal (HLoc l) /\ exists n, memory (client t) =
        update a (Cell (n + ga) v) (memory (client h))
    | Thrown e => x = Thrown e /\ memory (client t) = memory (client h) /\ caused E es e
    end.

Theorem context_assigned_at : forall E h a ga ds r ds' r' m k K,
  lookup a (memory (client h)) = Some (Cell ga (enc_context ds r)) ->
  settled_at h m (enc_context ds' r') ->
  apart (Raw (at_cell a)) m -> numbered h ->
  assigned_at E h a ga ds' r' m k K.
Proof.
  intros E h a ga ds r ds' r' m k K La Sm Ap Nu. cbv beta delta [assigned_at]. intros v c l.
  pose proof (inline_context ds' r') as I. pose proof (intact_context ds' r') as Ok.
  assert (C : copying v <> CopyMoved) by (unfold v; rewrite Ok; discriminate).
  assert (Ak : alike (enc_context ds r) v) by (repeat split).
  pose proof (capability_assign_goal_holds eq E h l m C_Context 44%positive
    (enc_context ds r) (enc_context ds r) [] (context_members (map enc_definition ds') r') v []
    (or_intror eq_refl) eq_refl (raw_cell _ _ _ _ La) Sm Ap (aside_nil l) (aside_nil m)
    (inline_stands _ (inline_context ds r) eq _) (inline_stands _ I eq _) Ak (NoDup_nil _) Nu C (proj1 I)) as W.
  destruct (member_called E 44%positive _ _ _ eq_refl W k K)
    as (es & ns & y & Run & Def & t & x & -> & Sp & Clock & As & End).
  change (ns = spelled E c v) in Sp. change (ends_as x (gives E c v v)) in End.
  exists es, t, x. rewrite <- Sp. split; [exact Run|]. split; [exact Def|]. split; [exact Clock|].
  destruct (gives E c v v) as [z|e] eqn:G.
  - destruct End as [u ->]. destruct As as (-> & w & t1 & t2 & New & R & P & R' & Blocks & S).
    destruct (proj1 (proj2 I _ _ _ _) S) as [-> _].
    rewrite without_nil in Blocks. destruct R as (M & A & _). destruct R' as (M' & A' & _).
    rewrite <- M in La.
    destruct (raw_write _ _ _ _ _ _ La P) as [B [At [n Write]]].
    split; [rewrite Blocks, B; exact (f_equal memory (no_new_blocks _ _ New))|].
    split; [rewrite A', At; exact A|]. split; [reflexivity|]. exists n. rewrite M', Write, M. reflexivity.
  - cbn [ends_as] in End. subst x. destruct As as [[B _] [M [A _]]].
    exact (conj B (conj A (conj eq_refl (conj M (copy_refusal _ _ _ _ _ _ _ _ _ Run Sp Ok G))))).
Qed.

Theorem context_assigned : forall E h a b ga gb ds r ds' r' k K,
  lookup a (memory (client h)) = Some (Cell ga (enc_context ds r)) ->
  lookup b (memory (client h)) = Some (Cell gb (enc_context ds' r')) ->
  a <> b -> numbered h ->
  let v := enc_context ds' r' in let c := next (client h) in
  let l := Raw (at_cell a) in let m := Raw (at_cell b) in
  exists es t x,
    truns E kernel_special (TRunning (TCall false of_any 44%positive [HLoc l; HLoc m] k) K h)
      es (spelled E c v) (lands k K t x) /\ Forall defined es /\
    next (client t) = NativeUnrBufferContracts.copy_clock c v /\
    memory (blocks t) = memory (blocks h) /\ memory (autos t) = memory (autos h) /\
    match gives E c v v with
    | Normal _ => x = Normal (HLoc l) /\ exists n, memory (client t) =
        update a (Cell (n + ga) v) (memory (client h))
    | Thrown e => x = Thrown e /\ memory (client t) = memory (client h) /\ caused E es e
    end.
Proof.
  intros E h a b ga gb ds r ds' r' k K La Lb Ne Nu.
  eapply (context_assigned_at E h a ga ds r ds' r' (Raw (at_cell b)) k K);
    [exact La|exact (raw_cell _ _ _ _ Lb)|split; apply raw_other; congruence|exact Nu].
Qed.
