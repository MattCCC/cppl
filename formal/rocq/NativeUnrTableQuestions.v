(* Locate the next real question of find or insertion. The member
   contracts suffice to recover its row and the unchanged client clock.
   The host still relates the two stores at suspension. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableSource
  NativeUnrTableLogic NativeUnrTableTree NativeUnrTableSites NativeUnrMachine NativeUnrLibrary
  NativeUnrTableSearch NativeUnrTableCompared NativeUnrSpecialSource NativeUnrTableDispatch
  NativeUnrTableInsertCalls NativeUnrTableCallbacks.
From CppL Require NativeCxxHeap.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Before the first question the physical member has consumed no client
   clock digits. The same holds between consecutive questions. *)
Definition table_clock (x : tconfig) : option nat :=
  match x with TRunning _ _ h | TUnwound _ _ h => Some (next (client h)) | _ => None end.

Lemma assigned_clock : forall b h l v h', spot_assign b h l v = Some h' ->
  next (client h') = next (client h).
Proof.
  intros b h l v h'. induction l; cbn [spot_assign]; [| | |exact IHl].
  all: destruct (assign _ _ _ _); [intros S; injection S as <-; reflexivity|discriminate].
Qed.

Lemma popped_clock : forall a h h', popped a h = Some h' -> next (client h') = next (client h).
Proof.
  intros a h h'. unfold popped. destruct (release _ _); [intros S; injection S as <-; reflexivity|discriminate].
Qed.
Lemma dropped_clock : forall a h h', dropped a h = Some h' -> next (client h') = next (client h).
Proof.
  intros a h h'. unfold dropped. destruct (NativeCxxHeap.remove_cell _ _); [intros S; injection S as <-; reflexivity|discriminate].
Qed.

Lemma step_clock : forall E enter x e y c, tstep E enter x = Some (e,y) ->
  tnoted E x = [] -> table_clock y = Some c -> table_clock x = Some c.
Proof.
  intros E enter [cmd K h|u K h|o] e y c S Quiet Clock;
    [destruct cmd; cbn [tstep tperform] in S; try discriminate S; try discriminate Quiet
    |cbn [tstep] in S; unfold tunwind in S |discriminate].
  all: repeat match type of S with
       | Some (match ?z with _ => _ end) = _ => destruct z eqn:?
       | Some (_, match ?z with _ => _ end) = _ => destruct z eqn:?
       | Some (if ?z then _ else _) = _ => destruct z eqn:?
       end; injection S as <- <-; try discriminate Clock; try exact Clock.
  all: cbn [table_clock] in Clock |- *; first
    [rewrite <- (assigned_clock _ _ _ _ _ ltac:(eassumption))
    |rewrite <- (popped_clock _ _ _ ltac:(eassumption))
    |rewrite <- (dropped_clock _ _ _ ltac:(eassumption))]; exact Clock.
Qed.

Lemma run_clock : forall E enter x es ns y c, truns E enter x es ns y ->
  ns = [] -> table_clock y = Some c -> table_clock x = Some c.
Proof.
  intros E enter x es ns y c Run. induction Run as [x|x e y es ns z Step _ IH]; [intros _ H; exact H|].
  intros Empty Fin. apply app_eq_nil in Empty as [Quiet Rest].
  exact (step_clock _ _ _ _ _ _ Step Quiet (IH Rest Fin)).
Qed.

(* Every Asked mark belongs to a row of the very tree the caller owns.
   Earlier marks are comparisons only. A grant or refusal at the end of
   an insertion therefore cannot be mistaken for an earlier operation. *)
Definition addresses (ks : spot) (t : tree) (ms : list mark) : Prop :=
  forall pre a b x y bit tail, ms = pre ++ Asked a b x y bit :: tail ->
    notes_of pre = [] /\ exists z, poses ks (cells t) a b z.

Lemma addresses_empty : forall ks t, addresses ks t [].
Proof. intros ks t [|u pre] a b x y bit tail H; discriminate H. Qed.

Lemma addresses_one : forall ks t m, (match m with Asked _ _ _ _ _ => False | _ => True end) ->
  addresses ks t [m].
Proof.
  intros ks t m Nm [|u [|v pre]] a b x y bit tail H; try discriminate H.
  injection H as -> _. contradiction.
Qed.

Lemma addresses_answers : forall ks t ms qs, Forall2 (answered ks (cells t)) ms qs ->
  forall rest, addresses ks t rest -> addresses ks t (ms ++ rest).
Proof.
  intros ks t ms qs Ans. induction Ans as [|m z ms qs (a & b & x & y & -> & Rank) _ IH].
  - exact (fun rest Valid => Valid).
  - intros rest Valid [|u pre] a' b' x' y' bit tail H.
    + injection H as <- <- _ _ _ _. split; [reflexivity|]. exists (fst z). exact Rank.
    + injection H as <- E. exact (IH rest Valid pre a' b' x' y' bit tail E).
Qed.

Lemma addresses_script : forall ks t ms qs last, script ks (cells t) ms qs last -> addresses ks t ms.
Proof.
  intros ks t ms qs [[z e]|] Script.
  - destruct Script as (ms0 & a & b & -> & Ans & _).
    exact (addresses_answers _ _ _ _ Ans _ (addresses_one _ _ (Refused a b e) I)).
  - rewrite <- (app_nil_r ms). exact (addresses_answers _ _ _ _ Script _ (addresses_empty _ _)).
Qed.

Lemma addresses_later : forall ks t m ms, addresses ks t (m :: ms) -> addresses ks t ms.
Proof.
  intros ks t m ms Valid pre a b x y bit tail ->.
  destruct (Valid (m :: pre) a b x y bit tail eq_refl) as (Empty & Rank).
  split; [|exact Rank].
  destruct m; [discriminate Empty|exact Empty |exact Empty].
Qed.

Definition covers_rows (ks : spot) (t : tree) (R : list mark -> tconfig -> Prop) :=
  forall ms y, R ms y -> addresses ks t ms.

Lemma covers_later : forall ks t R m, covers_rows ks t R -> covers_rows ks t (fun ms => R (m :: ms)).
Proof. intros ks t R m All ms y End. exact (addresses_later _ _ _ _ (All _ _ End)). Qed.

Lemma insert_covers : forall E T A n B m op j ks X cq gq t key v ret K,
  covers_rows ks t (insert_stop E T A n B m op j ks X cq gq t key v ret K).
Proof.
  intros E T A n B m op j ks X cq gq t key v ret K ms y Stop.
  destruct Stop as [ms i a C n2 D _ _|ms e C n2 F _ _|ms i C n2 e D _ _ _|ms i C J1 n2 k1 K1 D _ _ _ _ _].
  - destruct (descent_walks _ _ _ _ _ _ D) as (qs & b & Ans & _).
    exact (addresses_script ks t ms qs None Ans).
  - destruct (refused_walks _ _ _ _ _ F) as (ms0 & a & b & qs & z & bs & -> & Ans & _).
    exact (addresses_answers _ _ _ _ Ans _ (addresses_one _ _ (Refused a b e) I)).
  - destruct (descent_walks _ _ _ _ _ _ D) as (qs & b & Ans & _).
    eapply addresses_answers; [exact Ans|]. apply addresses_one. exact I.
  - destruct (descent_walks _ _ _ _ _ _ D) as (qs & b & Ans & _).
    eapply addresses_answers; [exact Ans|]. apply addresses_one. exact I.
Qed.

Lemma opens_has_result : forall E enter T x R, opens E enter T x R -> exists ms y, R ms y.
Proof.
  intros E enter T x R Run.
  induction Run as [x R Done|x e y R _ _ _ IH|o a b k K h R _ _ Yes _ _|a b k K h c x y R _ _ _ _ _ _ IH].
  - exists [],x. exact Done.
  - destruct IH as (ms & z & H). exists (noting (tnoted E x) ++ ms),z. exact H.
  - destruct (Yes (client h) true) as (ms & z & H). exists (Asked a b (spot_fetch h a) (spot_fetch h b) true :: ms),z. exact H.
  - destruct IH as (ms & z & H).
    exists (Asked a b (Some (VInt c x)) (Some (VInt c y)) (Z.ltb x y) :: ms),z. exact H.
Qed.

(* The continuation after a TAsk still carries the original postcondition
   with the answer prepended. No assumption on which answer it gives is
   needed to identify the two spots before dispatch. *)
Definition next_question E T x (R : list mark -> tconfig -> Prop) ks t : Prop :=
  exists es ns y, truns E kernel_special x es ns y /\ Forall defined es /\
    (R (noting ns) y \/
     exists a b k K h z, y = TRunning (TAsk C_TypedTermOrder (HLoc a) (HLoc b) k) K h /\
       ns = [] /\ table_clock x = Some (next (client h)) /\ poses ks (cells t) a b z /\
       (forall M p q g, NativeUnrTableCallbacks.table_keys T h ks t M p q g -> comparison_reply E T h a b k K ks t M p q g z R) /\
       (forall r, covers_rows ks t (fun ms => R (reply_mark h a b r :: ms)))).

Theorem next_rank : forall E T x R ks t,
  i_order T = Some C_TypedTermOrder -> opens E kernel_special T x R ->
  covers_rows ks t R -> next_question E T x R ks t.
Proof.
  intros E T x R ks t Order Run Covered.
  destruct (opens_next _ _ _ _ _ Run ltac:(rewrite Order; discriminate)) as (es & ns & y & Steps & Def & Exit).
  exists es,ns,y. split; [exact Steps|]. split; [exact Def|].
  destruct Exit as [Done|(o & a & b & k & K & h & Is & -> & Yes & No)]; [left; exact Done|].
  rewrite Order in Is. injection Is as <-.
  destruct (opens_has_result _ _ _ _ _ (Yes (client h) true)) as (ms & y & Finish).
  destruct (Covered _ _ Finish (noting ns) _ _ _ _ true ms eq_refl) as (Quiet & z & Rank).
  rewrite notes_of_noting in Quiet. subst ns. right. exists a,b,k,K,h,z.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact (run_clock _ _ _ _ _ _ _ Steps eq_refl eq_refl)|].
  split; [exact Rank|]. split.
  - intros M p q g Data. exact (compare_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ R Data Rank Yes No).
  - intros r. exact (covers_later _ _ _ _ Covered).
Qed.

(* Keep every clause of the supplied member postcondition. The argument
   of this definition only identifies the exact caller and result. *)
Definition next_of {E T x R} (_ : opens E kernel_special T x R) ks t :=
  next_question E T x R ks t.

Theorem find_next : forall E T C A n B m op j cq gq t ks (X : option value -> Prop)
  (Order : i_order T = Some C_TypedTermOrder) (Map : table_in B cq gq t) (Out : outer n ks)
  (Accept : forall C', X (spot_fetch (HStore C' (State A n) (State B m) op j) ks)) k K,
  next_of (find_called E T C_TypedTermOrder C A n B m op j cq gq t ks X Order Map Out Accept k K) ks t.
Proof.
  intros E T C A n B m op j cq gq t ks X Order Map Out Accept k K.
  apply next_rank; [exact Order | exact (find_called _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Order Map Out Accept k K)|].
  intros ms y (h & r & _ & _ & _ & _ & qs & last & Script & _).
  exact (addresses_script _ _ _ _ _ Script).
Qed.

Theorem insert_next : forall E T x A n B m op j ks X cq gq t key v ret K,
  i_order T = Some C_TypedTermOrder ->
  opens E kernel_special T x (insert_stop E T A n B m op j ks X cq gq t key v ret K) ->
  next_question E T x (insert_stop E T A n B m op j ks X cq gq t key v ret K) ks t.
Proof.
  intros E T x A n B m op j ks X cq gq t key v ret K Order Run.
  exact (next_rank _ _ _ _ _ _ Order Run (insert_covers _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
Qed.
