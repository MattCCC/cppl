(* The body after operator[]. Both machines read the right operand from
   the live donor *after* possible growth. Test the stored Wide only on
   success. In particular a wrapped zero cannot trigger an erase. *)
From Stdlib Require Import List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd.
Import ListNotations.
Local Open Scope nat_scope.

Local Open Scope exec_scope.

Definition read_wide (p : place) : exec Z :=
  x <- load p ; match x with VInt (KI 128) z => ret z | _ => undefined end.

Definition finish_delta p (erase : exec rv) (ok : rv) : exec bool :=
  match ok with
  | RVal (VInt KBool b) =>
      if Z.eqb b 0 then ret false else
      x <- read_wide p ; if Z.eqb x 0 then erase ;; ret true else ret true
  | _ => undefined
  end.

Definition change_entry E p q erase :=
  y <- read_wide q ; ok <- run_subtract E p y ; finish_delta p erase ok.

Definition erase_entry E a z :=
  table_run E (RInt (KU 32)) (RInt (KI 128)) natural_order tb_erase
    [RLoc (at_cell a); RLoc (node_key z)].

Definition erase_index c v := map_erase kernel_layout natural_order (at_cell c) (V_index v).

Lemma completed_chain : forall A B (op : exec A) (f : A -> exec B) s t x out,
  ends op s (Returned t x) -> ends (f x) t out -> ends (chain op f) s out.
Proof.
  intros A B op f s t x out [i P] [j Q]. exists (i+j).
  intros k H. unfold chain. rewrite P by lia. apply Q. lia.
Qed.

Lemma loaded_wide : forall s p x, fetch (memory s) p = Some (wide x) ->
  ends (read_wide p) s (Returned s x).
Proof.
  intros s p x Read. exists 0. intros k _. unfold read_wide, chain, load.
  rewrite Read. reflexivity.
Qed.

Lemma changed : forall E p q erase s t u y ok done,
  fetch (memory s) q = Some (wide y) ->
  ends (run_subtract E p y) s (Returned t ok) ->
  ends (finish_delta p erase ok) t (Returned u done) ->
  ends (change_entry E p q erase) s (Returned u done).
Proof.
  intros. eapply completed_chain; [now apply loaded_wide with (x := y)|].
  eapply completed_chain; eassumption.
Qed.

Lemma keep_delta : forall p erase s x,
  fetch (memory s) p = Some (wide x) -> (x =? 0)%Z = false ->
  ends (finish_delta p erase (RVal (VBool true))) s (Returned s true).
Proof.
  intros p erase s x Read Nonzero.
  cbn [finish_delta VBool Z.b2z Z.eqb].
  eapply completed_chain; [exact (loaded_wide _ _ _ Read)|].
  rewrite Nonzero. exists 0. reflexivity.
Qed.

Lemma remove_delta : forall p erase s t r,
  fetch (memory s) p = Some (wide 0) -> ends erase s (Returned t r) ->
  ends (finish_delta p erase (RVal (VBool true))) s (Returned t true).
Proof.
  intros p erase s t r Read End. cbn [finish_delta VBool Z.b2z Z.eqb].
  eapply completed_chain; [exact (loaded_wide _ _ _ Read)|].
  eapply completed_chain; [exact End|]. exists 0. reflexivity.
Qed.

Lemma replace_middle : forall A (l r : list A) x y,
  replace_at (length l) y (l ++ x :: r) = l ++ y :: r.
Proof.
  intros A l. induction l; intros; [reflexivity|]. cbn [length app].
  change (a :: replace_at (length l) y (l ++ x :: r) = a :: l ++ y :: r). now rewrite IHl.
Qed.

Lemma donor_reads : forall E f a c b d g h t u s w i z v y,
  term_pair E f a c b d g h t u s w ->
  nth_error (cells u) i = Some z -> nth_error (rows u) i = Some (V_index v,wide y) ->
  fetch (memory s) (node_key z) = Some (V_index v) /\
  fetch (memory s) (node_mapped z) = Some (wide y) /\
  fetch (memory w) (mapped_place d h i) = Some (wide y) /\
  In (node_key z,V_index v) (borrowed_keys u).
Proof.
  intros E f a c b d g h t u s w i z v y [_ [_ [_ [_ [U _ _ Map]]]]] C R.
  destruct (mapped_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ U C Map) as (k & value & Row & Left & Right).
  rewrite R in Row. injection Row as <- <-.
  split; [exact (row_key _ _ _ _ _ (table_nodes _ _ _ _ _ U) C R)|].
  split; [exact Left|]. split; [exact Right|].
  destruct (key_sequence u) as [P Q].
  pose proof (nth_error_map (@fst place value) i (borrowed_keys u)) as X.
  pose proof (nth_error_map (@snd place value) i (borrowed_keys u)) as Y.
  rewrite P, nth_error_map, C in X. rewrite Q, nth_error_map, R in Y.
  destruct (nth_error (borrowed_keys u) i) as [[q x]|] eqn:Arg; [|discriminate].
  injection X as ->. injection Y as ->. exact (nth_error_In _ _ Arg).
Qed.

Lemma erase_bound : forall E f a c b d g h t u M n V m z v xs ys,
  term_pair E f a c b d g h t u (State M n) (State V m) -> below m V ->
  In (node_key z,V_index v) (borrowed_keys u) ->
  rows t = xs ++ (V_index v,wide 0) :: ys ->
  wp (erase_index c v) (fun w _ => below (next w) (memory w)) (fun _ _ => False) (State V m).
Proof.
  intros E f a c b d g h t u M n V m z v xs ys
    [AB [_ [Live [[T _ _ Map] [U _ _ _]]]]] BV InU Rows.
  pose proof (owner_apart E _ _ _ _ _ _ _ _ _ T U (ex_intro _ f Live) AB) as Apart.
  pose proof (borrowed_external _ _ _ _ _ _ _ _ U Apart scalar_key) as Keys.
  apply Forall_forall with (x := (node_key z,V_index v)) in Keys; [|exact InU].
  destruct Keys as (_ & _ & D & Key).
  pose proof (position_locate _ _ _ _ _ 0 (State V m) index_order D (table_keys _ _ _ _ _ T)) as P.
  destruct (locate _ _ _ _) as [j found].
  eapply erase_rows; [exact Map|exact Key|exact P|].
  destruct found; [now apply NativeCxxHeapLogic.below_update|exact BV].
Qed.

Definition after_entry E a c b d h u R v y (s w : state) (done : bool) :=
  below (next w) (memory w) /\ exists f g t,
    term_pair E f a c b d g h t u s w /\
    if done then rows t = enc_terms (subtract_row v y R) /\ rows_fit (subtract_row v y R)
    else exists x, nth_error (opened_rows R v) (below_count v R) = Some (v,x) /\
      in_kind (KI 128) (x-y) = false /\
      rows t = enc_terms (replace_at (below_count v R) (v,convert (KI 128) (x-y)) (opened_rows R v)).

Lemma opened_fit : forall R v, rows_fit R -> fits_index v -> rows_fit (opened_rows R v).
Proof.
  intros R v Fit Iv. unfold opened_rows. destruct (has_key v R); [exact Fit|].
  apply every_insert; [exact Fit|]. split; [exact Iv|].
  cbn [snd]. unfold fits_wide. lia.
Qed.

Theorem subtract_entry : forall E a c b d h u R v s w p q i z y,
  ready_entry E a c b d h u R v s (RLoc p) w (RLoc q) ->
  increasing R -> rows_fit R -> fits_index v -> fits_wide y ->
  nth_error (cells u) i = Some z -> nth_error (rows u) i = Some (V_index v,wide y) ->
  exists s' w' done,
    ends (change_entry E p (node_mapped z) (erase_entry E a z)) s (Returned s' done) /\
    ends (change_entry E q (mapped_place d h i) (erase_index c v)) w (Returned w' done) /\
    next s < next s' /\ next w' = S (S (next w)) /\ after_entry E a c b d h u R v y s' w' done.
Proof.
  intros E a c b d h u R v [M n] [V m] p q i z y
    (f & g & t & r & P & Q & At & Rows & Bound & Pair) Inc Fit Iv Y C Donor.
  injection P as ->. injection Q as ->.
  destruct (donor_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair C Donor)
    as (_ & Read & Val & Borrow).
  destruct (old_entry R v Inc) as (x & X & Sub).
  assert (Row : nth_error (rows t) (below_count v R) = Some (V_index v,wide x)).
  { rewrite Rows. exact (nth_terms _ _ _ X). }
  pose proof (paired_subtract E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y
    Pair Bound At Row (proj2 (wide_in_kind _) Y)) as Step.
  destruct Step as [[[M' n'] ok| | |] [Source Post]]; try contradiction.
  destruct Post as [Clock [-> [[ [V' m'] ok'| | |] [Checker Post]]]]; try contradiction.
  destruct Post as [Time [-> [BV [t' [xs [ys [Cells [Size [Old [New NewPair]]]]]]]]]].
  cbn [next memory] in Clock, Time, BV. subst n' m'.
  assert (Replace : forall e, xs ++ (V_index v,wide e) :: ys =
    enc_terms (replace_at (below_count v R) (v,e) (opened_rows R v))).
  { intros e. rewrite <- replace_terms, <- Rows, Old, <- Size. symmetry. apply replace_middle. }
  assert (Now : nth_error (cells t') (below_count v R) = Some r) by now rewrite Cells.
  pose proof NewPair as [_ [_ [_ [[T _ _ Map] _]]]].
  destruct (mapped_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ T Now Map)
    as (k & value & J & Stored & Written).
  rewrite New, <- Size, nth_error_app2, Nat.sub_diag in J by lia.
  injection J as <- <-.
  destruct (in_kind (KI 128) (x-y)) eqn:Ok.
  2: { exists (State M' (S (S n))), (State V' (S (S m))), false.
       split; [eapply changed; [exact Read|exact Source|exists 0; reflexivity]|].
       split; [eapply changed; [exact Val|exact Checker|exists 0; reflexivity]|].
       split; [cbn [next]; lia|]. split; [reflexivity|].
       split; [exact BV|]. exists f,g,t'. split; [exact NewPair|].
       exists x. split; [exact X|]. split; [exact Ok|]. rewrite New. apply Replace. }
  rewrite (convert_in_kind _ _ Ok) in New, Stored, Written.
  assert (Updated : rows_fit (replace_at (below_count v R) (v,(x-y)%Z) (opened_rows R v))).
  { apply every_replace; [now apply opened_fit|]. split; [exact Iv|exact (proj1 (wide_in_kind _) Ok)]. }
  specialize (Sub y). destruct (Z.eqb (x-y) 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. rewrite Zero in New, Stored, Written, Updated, Sub.
    pose proof (erase_zero E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      index_steady index_order scalar_key NewPair Borrow New) as Erase.
    destruct Erase as [[s retS| | |] [Run Post]]; try contradiction.
    destruct Post as [Later [_ Check]].
    pose proof (erase_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NewPair BV Borrow New) as Safe.
    destruct (both_results _ _ _ _ _ Check Safe) as [[w retW| | |] [RunW Post]]; try contradiction.
    destruct Post as [[Time [_ [_ [last [_ [Last Final]]]]]] Bw].
    exists s,w,true.
    split; [eapply changed; [exact Read|exact Source|eapply remove_delta; eassumption]|].
    split; [eapply changed; [exact Val|exact Checker|eapply remove_delta; eassumption]|].
    split; [cbn [next] in *; lia|]. split; [exact Time|].
    split; [exact Bw|]. exists f,(S g),last. split; [exact Final|].
    rewrite Sub. split; [|now apply every_remove].
    rewrite Last, <- remove_terms, <- Replace, <- Size. symmetry. apply remove_at_mid.
  - exists (State M' (S (S n))), (State V' (S (S m))), true.
    split; [eapply changed; [exact Read|exact Source|eapply keep_delta; eassumption]|].
    split; [eapply changed; [exact Val|exact Checker|eapply keep_delta; eassumption]|].
    split; [cbn [next]; lia|]. split; [reflexivity|].
    split; [exact BV|]. exists f,g,t'. split; [exact NewPair|].
    rewrite Sub. split; [rewrite New; apply Replace|exact Updated].
Qed.
