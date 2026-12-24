(* What waits in the vectors of the guard (RFC 0069).

   `check` and `Context::define` visit their arguments before anything is
   checked. What is still to be visited waits in vectors of
   pointers, one for each kind of tree, and a loop takes one variant from them
   at each turn. This module says what such a store holds (`Waiting`): the
   vectors are the cells a, a + 1, ... above the caller's store M, each
   pointer shows in M the object of a tree with or without gaps
   (NativeKernelOpenObjects), `answer` is what the walks of the specification
   say of everything that waits, and `weight` counts its variants. A function
   of the guard is specified by `does`: it changes the vectors only, it may
   fail to get storage for one, and its result is related to what waits after
   it. `wp_push` is `push_back` and `wp_turn` one turn of the loop: it takes a
   tree from a vector and visits it, and the weight is one less after it.
   Nothing here assumes that the loop ends. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands
  NativeCxxSemantics NativeCxxEquations NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelDepth NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelBoxes NativeKernelOpenObjects.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The variants of a tree: one for each node, none for an empty Box. *)
Fixpoint variants_type (T : any_type) : nat :=
  match T with
  | RawIndexed _ ts | RawValue _ ts => S (list_sum (map variants_type ts))
  | _ => 1
  end.
Fixpoint variants_term (t : any_term) : nat :=
  match t with
  | AnyCall _ ts | AnyPrim _ _ _ ts => S (list_sum (map variants_term ts))
  | AnyProj D _ ts | AnyElem D ts | AnyFPrim _ D ts => S (variants_type D + list_sum (map variants_term ts))
  | _ => 1
  end.
Fixpoint variants_prop (P : any_prop) : nat :=
  let boxed o := match o with Some Q => variants_prop Q | None => 0 end in
  match P with
  | AnyEq T a b => S (variants_type T + variants_term a + variants_term b)
  | AnyAll T Q | AnyEx T Q => S (variants_type T + boxed Q)
  | AnyImp A B | AnyAnd A B | AnyOr A B => S (boxed A + boxed B)
  | AnyFalse | NoProp => 1
  end.
Fixpoint variants_certificate (k : any_certificate) : nat :=
  let boxed o := match o with Some held => variants_certificate held | None => 0 end in
  match k with
  | AnySplit _ _ a b | AnyCases _ a b => S (boxed a + boxed b)
  | _ => 1
  end.
Fixpoint variants_evid (e : any_evid) : nat :=
  let boxed o := match o with Some held => variants_evid held | None => 0 end in
  let stated o := match o with Some P => variants_prop P | None => 0 end in
  match e with
  | AnyRefl | AnyHyp _ | NoEvid => 1
  | AnyAllI T a => S (variants_type T + boxed a)
  | AnyAllE P a t => S (stated P + boxed a + variants_term t)
  | AnyImpI P a => S (stated P + boxed a)
  | AnyImpE P a b => S (stated P + boxed a + boxed b)
  | AnyAndI a b => S (boxed a + boxed b)
  | AnyAndE P a _ => S (stated P + boxed a)
  | AnyOrI a _ => S (boxed a)
  | AnyOrE P a b c => S (stated P + boxed a + boxed b + boxed c)
  | AnyFalseE a => S (boxed a)
  | AnyInd T a b => S (variants_type T + boxed a + boxed b)
  | AnyExI T t P a => S (variants_type T + variants_term t + stated P + boxed a)
  | AnyExE P a b => S (stated P + boxed a + boxed b)
  | AnyEqE T x y C a b => S (variants_type T + variants_term x + variants_term y + stated C + boxed a + boxed b)
  | AnyCond T c t f M a b =>
      S (variants_type T + variants_term c + variants_term t + variants_term f + stated M + boxed a + boxed b)
  | AnyLin fs k => S (list_sum (map (fun f => variants_prop (fst f) + boxed (snd f)) fs) + variants_certificate k)
  | AnyFloat _ ts | AnyInt _ ts => S (list_sum (map variants_type ts))
  end.

(* What waits in a vector: a tree of the kind of that vector. The kinds are in
   the order in which `check` declares its vectors. *)
Inductive item : Type :=
| IType (T : any_type) | ITerm (t : any_term) | ICertificate (k : any_certificate) | IProp (P : any_prop) | IEvid (e : any_evid).
Definition item_kind (x : item) : nat :=
  match x with IType _ => 0 | ITerm _ => 1 | ICertificate _ => 2 | IProp _ => 3 | IEvid _ => 4 end.
Definition item_object (x : item) : value :=
  match x with
  | IType T => enc_any_type T | ITerm t => enc_any_term t | ICertificate k => enc_any_certificate k
  | IProp P => enc_any_prop P | IEvid e => enc_any_evid e
  end.
Definition item_walk (x : item) : bool :=
  match x with
  | IType T => walk_type T | ITerm t => walk_term t | ICertificate k => walk_certificate k
  | IProp P => walk_prop P | IEvid e => walk_evid e
  end.
Definition item_size (x : item) : nat :=
  match x with
  | IType T => variants_type T | ITerm t => variants_term t | ICertificate k => variants_certificate k
  | IProp P => variants_prop P | IEvid e => variants_evid e
  end.

(* Everything that waits, by vector: what the walks answer of all of it, and
   its variants. *)
Definition waiting := nat -> list item.
Definition put (j : nat) (xs : list item) (W : waiting) : waiting := fun i => if Nat.eqb i j then xs else W i.
Definition answer (W : waiting) : bool := forallb (fun j => forallb item_walk (W j)) (seq 0 5).
Definition weight (W : waiting) : nat := list_sum (map (fun j => list_sum (map item_size (W j))) (seq 0 5)).
Lemma answer_more : forall W W' j x, j < 5 -> W' j = W j ++ [x] -> (forall i, i <> j -> W' i = W i) -> answer W' = answer W && item_walk x.
Proof.
  intros W W' j x L H E. unfold answer. cbn [seq forallb].
  destruct j as [|[|[|[|[|j]]]]]; [| | | | |lia]; rewrite H, ?(E 0), ?(E 1), ?(E 2), ?(E 3), ?(E 4) by lia; rewrite forallb_app; cbn [forallb];
    repeat match goal with |- context [forallb ?f ?l] => destruct (forallb f l) end; destruct (item_walk x); reflexivity.
Qed.
Lemma weight_more : forall W W' j x, j < 5 -> W' j = W j ++ [x] -> (forall i, i <> j -> W' i = W i) -> weight W' = weight W + item_size x.
Proof.
  intros W W' j x L H E. unfold weight. cbn [seq map list_sum fold_right].
  destruct j as [|[|[|[|[|j]]]]]; [| | | | |lia]; rewrite H, ?(E 0), ?(E 1), ?(E 2), ?(E 3), ?(E 4) by lia; rewrite map_app, list_sum_app;
    cbn [map list_sum fold_right]; lia.
Qed.
Lemma nothing_waits : forall W, (forall j, j < 5 -> W j = []) -> answer W = true /\ weight W = 0.
Proof.
  intros W H. unfold answer, weight. cbn [seq map forallb list_sum fold_right]. rewrite (H 0), (H 1), (H 2), (H 3), (H 4) by lia.
  split; reflexivity.
Qed.

(* Stores: a cell that is not there, and a cell under others. *)
Lemma update_absent : forall (N : heap) n b c, below n N -> n <= b -> update b c N = N.
Proof.
  induction N as [|[z e] N IH]; intros n b c B L; [reflexivity|]. cbn [update].
  assert (z < n) by (apply (B z e); cbn [lookup]; rewrite Nat.eqb_refl; reflexivity).
  rewrite (proj2 (Nat.eqb_neq b z)) by lia. rewrite (IH n b c); [reflexivity | | exact L].
  intros x d F. destruct (Nat.eqb x z) eqn:Ez; [apply (B x e) | apply (B x d)]; cbn [lookup]; rewrite Ez; [reflexivity | exact F].
Qed.
Lemma lookup_under : forall (T K : heap) x c, lookup x K = Some c -> exists d, lookup x (T ++ K) = Some d.
Proof.
  intros T K x c F. induction T as [|[y e] T IH]; [exists c; exact F|]. cbn [app lookup].
  destruct (Nat.eqb x y); [exists e; reflexivity | exact IH].
Qed.

Section Vectors.
(* The vectors are the cells a, a + 1, ... of a store that holds the caller's
   store M below them; `count` of them: five in `check`, two in `define`. *)
Variables (count : nat) (M : heap) (a : nat).
Hypothesis Few : count <= 5.
Hypothesis Low : below a M.

Definition pointers (ps : list place) : value := VVec RPtr (map (fun p => VPtr (Some p)) ps).
Definition waits (K : heap) (j : nat) (xs : list item) : Prop :=
  exists g ps, lookup (j + a) K = Some (Cell g (pointers ps)) /\ fits_size (List.length ps) /\
    Forall2 (fun p x => fetch M p = Some (item_object x) /\ item_kind x = j) ps xs.
Definition inside (W : waiting) (K : heap) : Prop :=
  extends M K /\ (forall j, j < count -> waits K j (W j)) /\ (forall j, count <= j -> W j = []).
Definition Waiting (ans : bool) (wt : nat) (K : heap) : Prop := exists W, inside W K /\ answer W = ans /\ weight W = wt.

(* A store that differs from K in the vectors only. *)
Inductive kept (K : heap) : heap -> Prop :=
| kept_same : kept K K
| kept_put : forall K' j c, kept K K' -> j < count -> kept K (update (j + a) c K').
Lemma kept_trans : forall K K' K'', kept K K' -> kept K' K'' -> kept K K''.
Proof. intros K K' K'' H G. induction G; [exact H | apply kept_put; assumption]. Qed.
Lemma lookup_update_else : forall b x c (K : heap), b <> x -> lookup b (update x c K) = lookup b K.
Proof.
  intros b x c K N. induction K as [|[y d] K IH]; [reflexivity|]. cbn [update]. destruct (Nat.eqb x y) eqn:E; cbn [lookup].
  - apply Nat.eqb_eq in E. subst y. rewrite (proj2 (Nat.eqb_neq b x) N). reflexivity.
  - rewrite IH. reflexivity.
Qed.
Lemma kept_extends : forall K K', kept K K' -> extends M K -> extends M K'.
Proof.
  intros K K' H X. induction H as [|K' j c H IH L]; [exact X|]. intros x d F.
  rewrite lookup_update_else; [exact (IH x d F) | pose proof (Low x d F); lia].
Qed.
Lemma kept_below : forall K K' n, kept K K' -> below n K -> below n K'.
Proof. intros K K' n H B. induction H; [exact B | apply below_update; assumption]. Qed.
Lemma kept_cons : forall x e K K', kept ((x, e) :: K) K' -> a + count <= x -> exists K'', K' = (x, e) :: K'' /\ kept K K''.
Proof.
  intros x e K K' H L. induction H as [|K' j c H IH Lj].
  - exists K. split; [reflexivity | apply kept_same].
  - destruct IH as (K'' & -> & G). exists (update (j + a) c K''). split; [apply update_cons; lia | apply kept_put; assumption].
Qed.
(* The vectors over M alone: M is as it was, and so are their places. *)
Lemma update_over : forall (cs : heap) b c, a <= b -> update b c (cs ++ M) = update b c cs ++ M.
Proof.
  intros cs b c L. induction cs as [|[y d] cs IH]; cbn [app update]; [exact (update_absent M a b c Low L)|].
  destruct (Nat.eqb b y); [reflexivity | rewrite IH; reflexivity].
Qed.
Lemma kept_over : forall (cs : heap) K', kept (cs ++ M) K' -> exists cs', K' = cs' ++ M /\ map fst cs' = map fst cs.
Proof.
  intros cs K' H. induction H as [|K' j c H IH L]; [exists cs; split; reflexivity|].
  destruct IH as (cs' & -> & Ec). exists (update (j + a) c cs'). split; [apply update_over; lia|].
  rewrite <- Ec. clear. induction cs' as [|[y d] cs' IH]; [reflexivity|]. cbn [update].
  destruct (Nat.eqb (j + a) y); cbn [map fst]; [reflexivity | rewrite IH; reflexivity].
Qed.

(* The cells above the vectors: the objects of the functions that are running. *)
Definition above (T : heap) (n : nat) : Prop := Forall (fun c => a + count <= fst c /\ fst c < n) T.
Lemma lookup_above : forall T n (K : heap) b, above T n -> b < a + count -> lookup b (T ++ K) = lookup b K.
Proof.
  intros T n K b H L. induction H as [|[x e] T [Hx _] H IH]; [reflexivity|]. cbn [app lookup fst] in *.
  rewrite (proj2 (Nat.eqb_neq b x)) by lia. exact IH.
Qed.
Lemma update_above : forall T n (K : heap) b c, above T n -> b < a + count -> update b c (T ++ K) = T ++ update b c K.
Proof.
  intros T n K b c H L. induction H as [|[x e] T [Hx _] H IH]; [reflexivity|]. cbn [app fst] in *.
  rewrite update_cons by lia. rewrite IH. reflexivity.
Qed.
Lemma kept_above : forall T n K K', above T n -> kept (T ++ K) K' -> exists K'', K' = T ++ K'' /\ kept K K''.
Proof.
  intros T n K K' H. revert K'. induction H as [|[x e] T [Hx _] H IH]; intros K' G; [exists K'; split; [reflexivity | exact G]|].
  cbn [app fst] in *. apply kept_cons in G; [|exact Hx]. destruct G as (K1 & -> & G). destruct (IH _ G) as (K2 & -> & G2).
  exists K2. split; [reflexivity | exact G2].
Qed.
Lemma below_above : forall T n (K : heap), above T n -> below n K -> below n (T ++ K).
Proof. intros T n K H B. induction H as [|[x e] T [_ Hx] H IH]; [exact B | cbn [app fst] in *; apply below_cons; [exact IH | exact Hx]]. Qed.
Lemma below_under : forall (T : heap) n (K : heap), below n (T ++ K) -> below n K.
Proof. intros T n K B x c F. destruct (lookup_under T K x c F) as [d G]. exact (B x d G). Qed.

(* What waits is read below a + count only. *)
Lemma inside_same : forall W (K K' : heap), (forall b, b < a + count -> lookup b K' = lookup b K) -> inside W K -> inside W K'.
Proof.
  intros W K K' S (X & Q & Z). split; [|split; [|exact Z]].
  - intros x d F. rewrite S; [exact (X x d F) | pose proof (Low x d F); lia].
  - intros j L. destruct (Q j L) as (g & ps & F & R). exists g, ps. split; [rewrite S; [exact F | lia] | exact R].
Qed.
Lemma Waiting_same : forall ans wt (K K' : heap), (forall b, b < a + count -> lookup b K' = lookup b K) -> Waiting ans wt K -> Waiting ans wt K'.
Proof. intros ans wt K K' S (W & I & A). exists W. split; [exact (inside_same W K K' S I) | exact A]. Qed.
Lemma Waiting_extends : forall ans wt K, Waiting ans wt K -> extends M K.
Proof. intros ans wt K (W & (X & _) & _). exact X. Qed.
(* One vector holds other trees: the others and the caller's store stand. *)
Lemma inside_put : forall W K j g v ps xs c,
  inside W K -> j < count -> lookup (j + a) K = Some (Cell g v) -> fits_size (List.length ps) ->
  Forall2 (fun p x => fetch M p = Some (item_object x) /\ item_kind x = j) ps xs ->
  inside (put j xs W) (update (j + a) (Cell c (pointers ps)) K).
Proof.
  intros W K j g v ps xs c (X & Qs & Z) L F Sz R. split; [|split].
  - intros y d Fy. rewrite lookup_update_else; [exact (X y d Fy) | pose proof (Low y d Fy); lia].
  - intros i Li. destruct (Nat.eq_dec i j) as [->|N].
    + exists c, ps. split; [exact (update_same _ _ _ _ F) | split; [exact Sz | unfold put; rewrite Nat.eqb_refl; exact R]].
    + destruct (Qs i Li) as (g' & ps' & F1 & R1). exists g', ps'. split; [rewrite lookup_update_else by lia; exact F1|].
      unfold put. rewrite (proj2 (Nat.eqb_neq i j) N). exact R1.
  - intros i Li. unfold put. rewrite (proj2 (Nat.eqb_neq i j)) by lia. apply Z, Li.
Qed.
(* The vectors when they are declared. *)
Lemma Waiting_nothing : forall K, extends M K -> (forall j, j < count -> lookup (j + a) K = Some (Cell 0 (VVec RPtr []))) -> Waiting true 0 K.
Proof.
  intros K X F. exists (fun _ => []). split; [|exact (nothing_waits _ (fun _ _ => eq_refl))].
  split; [exact X | split; [|reflexivity]]. intros j L. exists 0, []. split; [exact (F j L) | split; [|constructor]].
  unfold fits_size. cbn [List.length]. lia.
Qed.
(* Nothing waits where the weight is none. *)
Lemma item_has_variants : forall x, 0 < item_size x.
Proof. intros [T|t|k|P|e]; [destruct T | destruct t | destruct k | destruct P | destruct e]; cbn; lia. Qed.

(* What a function of the guard does, at a store T ++ K whose cells T are those
   of the functions that called it: it changes the vectors only, something
   waits before and after, and R relates its result to what waits after. It
   may fail to get storage. *)
Definition does (m : exec rv) (ans : bool) (wt : nat) (R : rv -> bool -> nat -> Prop) : Prop :=
  forall T K n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
    Waiting ans wt K -> below n K -> above T n -> a + count <= n ->
    (forall K' n' r ans' wt', kept K K' -> n <= n' -> below n' K' -> Waiting ans' wt' K' -> R r ans' wt' -> Q (State (T ++ K') n') r) ->
    (forall K' n' e, kept K K' -> n <= n' -> only_allocation e -> E (State (T ++ K') n') e) ->
    wp m Q E (State (T ++ K) n).
Definition does_here (m : exec rv) (ans : bool) (wt : nat) (R : rv -> bool -> nat -> Prop) : Prop :=
  forall K n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
    Waiting ans wt K -> below n K -> a + count <= n ->
    (forall K' n' r ans' wt', kept K K' -> n <= n' -> below n' K' -> Waiting ans' wt' K' -> R r ans' wt' -> Q (State K' n') r) ->
    (forall K' n' e, kept K K' -> n <= n' -> only_allocation e -> E (State K' n') e) ->
    wp m Q E (State K n).
Lemma does_framed : forall m ans wt R, does_here m ans wt R -> does m ans wt R.
Proof.
  intros m ans wt R H T K n Q E Wt B A L HQ HE.
  apply H; [ | exact (below_above T n K A B) | exact L | | ].
  - apply (Waiting_same ans wt K); [intros b Lb; exact (lookup_above T n K b A Lb) | exact Wt].
  - intros K1 n' r ans' wt' G Ln Bn Wn Rn. destruct (kept_above T n K K1 A G) as (K' & -> & G').
    apply (HQ K' n' r ans' wt'); [exact G' | exact Ln | exact (below_under T n' K' Bn) | | exact Rn].
    apply (Waiting_same ans' wt' (T ++ K')); [intros b Lb; symmetry; exact (lookup_above T n K' b A Lb) | exact Wn].
  - intros K1 n' e G Ln Oe. destruct (kept_above T n K K1 A G) as (K' & -> & G'). apply HE; [exact G' | exact Ln | exact Oe].
Qed.

(* push_back of a pointer to a tree of the kind of the vector. *)
Lemma wp_push : forall refuse j x q r T K n ans wt (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  j < count -> item_kind x = j -> fetch M q = Some (item_object x) ->
  (forall n1 (Q' : state -> value -> Prop) E',
     Q' (State (T ++ K) n1) (VPtr (Some q)) -> wp (into refuse kernel_layout RPtr r) Q' E' (State (T ++ K) n1)) ->
  Waiting ans wt K -> below n K -> above T n ->
  (forall K' n', kept K K' -> n <= n' -> below n' K' -> Waiting (ans && item_walk x) (wt + item_size x) K' ->
     Q (State (T ++ K') n') (RVal VUnit)) ->
  (forall n' e, n <= n' -> only_allocation e -> E (State (T ++ K) n') e) ->
  wp (call_method refuse kernel_layout MPushBack (RLoc (at_cell (j + a))) [r]) Q E (State (T ++ K) n).
Proof.
  intros refuse j x q r T K n ans wt Q E L Kx Fq Row (W & I & <- & <-) B A HQ HE.
  pose proof I as (X & Qs & Z). destruct (Qs j L) as (g & ps & F & Sz & R).
  assert (F' : lookup (j + a) (T ++ K) = Some (Cell g (pointers ps))) by (rewrite (lookup_above T n K) by (assumption || lia); exact F).
  unfold call_method, located, append. apply wp_chain. eapply wp_load; [cbn [memory]; eapply fetch_cell; exact F' | reflexivity |].
  unfold pointers. cbv beta iota. apply wp_chain. apply wp_append_room; [intros G | intros e Oe; apply HE; [lia | exact Oe]].
  apply wp_chain. apply Row. apply wp_chain. eapply wp_store; [eapply assign_cell; [exact F' | reflexivity] |].
  apply wp_ret. rewrite (update_above T n K) by (assumption || lia).
  replace (map (fun p => VPtr (Some p)) ps ++ [VPtr (Some q)]) with (map (fun p => VPtr (Some p)) (ps ++ [q])) by (rewrite map_app; reflexivity).
  apply HQ.
  - apply (kept_put K K j); [apply kept_same | exact L].
  - lia.
  - apply below_update. eapply below_later; [exact B | lia].
  - exists (put j (W j ++ [x]) W). split; [|split].
    + apply (inside_put W K j g (pointers ps) (ps ++ [q]) (W j ++ [x]) (S g) I L F).
      * rewrite length_map in G. rewrite length_app. cbn [List.length]. unfold fits_size. rewrite Nat.add_1_r. exact G.
      * apply Forall2_app; [exact R | constructor; [split; assumption | constructor]].
    + apply (answer_more W _ j x); [lia | unfold put; rewrite Nat.eqb_refl; reflexivity | intros i N; unfold put; rewrite (proj2 (Nat.eqb_neq i j) N); reflexivity].
    + apply (weight_more W _ j x); [lia | unfold put; rewrite Nat.eqb_refl; reflexivity | intros i N; unfold put; rewrite (proj2 (Nat.eqb_neq i j) N); reflexivity].
Qed.

(* The functions of the guard, by what each is given: one object, the objects
   of a vector, a Box, the variant that a turn of the loop took, nothing. *)
Definition defers_one {A} (F : list rv -> exec rv) (object : A -> value) (walk : A -> bool) (size : A -> nat) : Prop :=
  forall X q ans wt, fetch M q = Some (object X) ->
    does (F [RLoc q]) ans wt (fun r ans' wt' => r = RVal (VBool true) /\ ans' = ans && walk X /\ wt' = wt + size X).
Definition defers_all {A} (F : list rv -> exec rv) (object : A -> value) (walk : A -> bool) (size : A -> nat) : Prop :=
  forall t Xs q ans wt, fetch M q = Some (VVec t (map object Xs)) ->
    does (F [RLoc q]) ans wt (fun r ans' wt' => r = RVal (VBool true) /\ ans' = ans && forallb walk Xs /\ wt' = wt + list_sum (map size Xs)).
Definition defers_box {A} (F : list rv -> exec rv) (object : A -> value) (walk : A -> bool) (size : A -> nat) : Prop :=
  forall o q ans wt, fetch M q = Some (match o with Some X => box (object X) | None => empty_box end) ->
    does (F [RLoc q]) ans wt (fun r ans' wt' =>
      match o with Some X => r = RVal (VBool true) /\ ans' = ans && walk X /\ wt' = wt + size X | None => r = RVal (VBool false) end).
Definition visits {A} (F : list rv -> exec rv) (object : A -> value) (walk : A -> bool) (size : A -> nat) : Prop :=
  forall X q ans wt, fetch M q = Some (object X) ->
    does (F [RLoc q]) ans wt (fun r ans' wt' =>
      (r = RVal (VBool true) /\ ans' = ans && walk X /\ S wt' = wt + size X) \/ (r = RVal (VBool false) /\ walk X = false)).
Definition visits_kind (j : nat) (F : list rv -> exec rv) : Prop :=
  forall x q ans wt, item_kind x = j -> fetch M q = Some (item_object x) ->
    does (F [RLoc q]) ans wt (fun r ans' wt' =>
      (r = RVal (VBool true) /\ ans' = ans && item_walk x /\ S wt' = wt + item_size x) \/ (r = RVal (VBool false) /\ item_walk x = false)).
Definition empties (F : list rv -> exec rv) : Prop :=
  forall ans wt, does (F []) ans wt (fun r ans' wt' => r = RVal (VBool ans) /\ (ans = true -> ans' = true /\ wt' = 0)).
Lemma visits_types : forall F, visits F enc_any_type walk_type variants_type -> visits_kind 0 F.
Proof. intros F H [T|t|k|P|e] q ans wt Kx Fq; try discriminate Kx. exact (H T q ans wt Fq). Qed.
Lemma visits_terms : forall F, visits F enc_any_term walk_term variants_term -> visits_kind 1 F.
Proof. intros F H [T|t|k|P|e] q ans wt Kx Fq; try discriminate Kx. exact (H t q ans wt Fq). Qed.
Lemma visits_certificates : forall F, visits F enc_any_certificate walk_certificate variants_certificate -> visits_kind 2 F.
Proof. intros F H [T|t|k|P|e] q ans wt Kx Fq; try discriminate Kx. exact (H k q ans wt Fq). Qed.
Lemma visits_props : forall F, visits F enc_any_prop walk_prop variants_prop -> visits_kind 3 F.
Proof. intros F H [T|t|k|P|e] q ans wt Kx Fq; try discriminate Kx. exact (H P q ans wt Fq). Qed.
Lemma visits_evids : forall F, visits F enc_any_evid walk_evid variants_evid -> visits_kind 4 F.
Proof. intros F H [T|t|k|P|e] q ans wt Kx Fq; try discriminate Kx. exact (H e q ans wt Fq). Qed.

Section Pushes.
Variables (refuse : platform) (q : place) (r : rv) (T K : heap) (n : nat) (ans : bool) (wt : nat) (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop).
Hypothesis Row : forall n1 (Q' : state -> value -> Prop) E',
  Q' (State (T ++ K) n1) (VPtr (Some q)) -> wp (into refuse kernel_layout RPtr r) Q' E' (State (T ++ K) n1).
Hypothesis Wt : Waiting ans wt K.
Hypothesis B : below n K.
Hypothesis A : above T n.
Hypothesis HE : forall n' e, n <= n' -> only_allocation e -> E (State (T ++ K) n') e.
Lemma wp_push_type : forall X, 0 < count -> fetch M q = Some (enc_any_type X) ->
  (forall K' n', kept K K' -> n <= n' -> below n' K' -> Waiting (ans && walk_type X) (wt + variants_type X) K' -> Q (State (T ++ K') n') (RVal VUnit)) ->
  wp (call_method refuse kernel_layout MPushBack (RLoc (at_cell a)) [r]) Q E (State (T ++ K) n).
Proof. intros X L F HQ. exact (wp_push refuse 0 (IType X) q r T K n ans wt Q E L eq_refl F Row Wt B A HQ HE). Qed.
Lemma wp_push_term : forall X, 1 < count -> fetch M q = Some (enc_any_term X) ->
  (forall K' n', kept K K' -> n <= n' -> below n' K' -> Waiting (ans && walk_term X) (wt + variants_term X) K' -> Q (State (T ++ K') n') (RVal VUnit)) ->
  wp (call_method refuse kernel_layout MPushBack (RLoc (at_cell (S a))) [r]) Q E (State (T ++ K) n).
Proof. intros X L F HQ. exact (wp_push refuse 1 (ITerm X) q r T K n ans wt Q E L eq_refl F Row Wt B A HQ HE). Qed.
Lemma wp_push_certificate : forall X, 2 < count -> fetch M q = Some (enc_any_certificate X) ->
  (forall K' n', kept K K' -> n <= n' -> below n' K' -> Waiting (ans && walk_certificate X) (wt + variants_certificate X) K' -> Q (State (T ++ K') n') (RVal VUnit)) ->
  wp (call_method refuse kernel_layout MPushBack (RLoc (at_cell (S (S a)))) [r]) Q E (State (T ++ K) n).
Proof. intros X L F HQ. exact (wp_push refuse 2 (ICertificate X) q r T K n ans wt Q E L eq_refl F Row Wt B A HQ HE). Qed.
Lemma wp_push_prop : forall X, 3 < count -> fetch M q = Some (enc_any_prop X) ->
  (forall K' n', kept K K' -> n <= n' -> below n' K' -> Waiting (ans && walk_prop X) (wt + variants_prop X) K' -> Q (State (T ++ K') n') (RVal VUnit)) ->
  wp (call_method refuse kernel_layout MPushBack (RLoc (at_cell (S (S (S a))))) [r]) Q E (State (T ++ K) n).
Proof. intros X L F HQ. exact (wp_push refuse 3 (IProp X) q r T K n ans wt Q E L eq_refl F Row Wt B A HQ HE). Qed.
Lemma wp_push_evid : forall X, 4 < count -> fetch M q = Some (enc_any_evid X) ->
  (forall K' n', kept K K' -> n <= n' -> below n' K' -> Waiting (ans && walk_evid X) (wt + variants_evid X) K' -> Q (State (T ++ K') n') (RVal VUnit)) ->
  wp (call_method refuse kernel_layout MPushBack (RLoc (at_cell (S (S (S (S a)))))) [r]) Q E (State (T ++ K) n).
Proof. intros X L F HQ. exact (wp_push refuse 4 (IEvid X) q r T K n ans wt Q E L eq_refl F Row Wt B A HQ HE). Qed.
End Pushes.
End Vectors.

(* A reference parameter that names an object of its type. *)
Lemma wp_refer : forall A refuse layout t p v (k : place -> exec A) (Q : state -> A -> Prop) E s,
  fetch (memory s) p = Some v -> has_type t v = true -> wp (k p) Q E s -> wp (bind_reference refuse layout t (RLoc p) k) Q E s.
Proof.
  intros A refuse layout t p v k Q E s F T H. unfold bind_reference. destruct t; try exact H; apply wp_chain; (eapply wp_peek; [exact F|]); rewrite T; exact H.
Qed.
Lemma firstn_next : forall A (xs : list A) i x, nth_error xs i = Some x -> firstn (S i) xs = firstn i xs ++ [x].
Proof.
  intros A xs. induction xs as [|y xs IH]; intros [|i] x H; try discriminate; cbn [nth_error firstn app] in *.
  - injection H as ->. reflexivity.
  - rewrite (IH i x H). reflexivity.
Qed.

(* The store as the cells of the running functions over the rest. *)
Ltac frame_of H := lazymatch H with ?c :: ?R => let T := frame_of R in constr:(c :: T) | _ => constr:(@nil (nat * cell)) end.
Ltac base_of H := lazymatch H with _ :: ?R => base_of R | _ => H end.
Ltac framed :=
  lazymatch goal with |- wp ?m ?Q ?E (State ?H ?n) => let T := frame_of H in let K := base_of H in change (wp m Q E (State (T ++ K) n)) end.
Ltac above_tac := repeat (constructor; [cbn [fst]; lia|]); constructor.
Ltac kept_tac :=
  lazymatch goal with
  | |- kept _ _ ?K ?K => apply kept_same
  | |- kept _ _ _ _ => first [eassumption | eapply kept_trans; [|eassumption]; kept_tac]
  end.
(* The result of a call, as facts about what waits now. *)
Ltac split_result R :=
  lazymatch type of R with
  | _ /\ _ => let R1 := fresh "R" in let R2 := fresh "R" in destruct R as [R1 R2]; split_result R1; split_result R2
  | _ \/ _ => destruct R as [R|R]; split_result R
  | match ?o with Some _ => _ | None => _ end => destruct o; cbv beta iota in R; split_result R
  | ?b = true -> _ =>
      first [ let H := fresh "H" in assert (H : b = true) by reflexivity; specialize (R H); clear H; split_result R | idtac ]
  | ?x = _ => first [subst x | idtac]
  | _ => idtac
  end.
(* What waits, where the walk of a tree in it is known to say yes or no. *)
Ltac known_walks W :=
  repeat match goal with
  | H : ?w = ?b |- _ =>
      lazymatch b with true => idtac | false => idtac end;
      lazymatch w with
      | walk_type _ => idtac | walk_term _ => idtac | walk_prop _ => idtac | walk_certificate _ => idtac | walk_evid _ => idtac
      | forallb _ _ => idtac
      end;
      match type of W with context [w] => rewrite H in W end
  end; cbn [andb] in W.
(* A failure to get storage leaves through the cells of the running functions. *)
Ltac raise_done :=
  cbn [app]; repeat lazymatch goal with |- popping _ _ _ _ => cbn [popping memory next]; split; [reflexivity|] end;
  lazymatch goal with HE : forall K' n' e, kept _ _ _ K' -> _ -> only_allocation e -> ?E _ e |- ?E _ _ => eapply HE; [kept_tac | lia | eassumption] end.
Ltac after_call :=
  let K' := fresh "K" in let n' := fresh "n" in let r := fresh "r" in let ans' := fresh "ans" in let wt' := fresh "wt" in
  let Kp := fresh "Kp" in let Ln := fresh "Ln" in let Bn := fresh "Bn" in let Wn := fresh "Wn" in let Rn := fresh "Rn" in
  intros K' n' r ans' wt' Kp Ln Bn Wn Rn; cbn [app]; cbv beta in Rn; split_result Rn; known_walks Wn;
  let Xn := fresh "Xn" in pose proof (Waiting_extends _ _ _ _ _ _ Wn) as Xn.
Ltac after_push :=
  let K' := fresh "K" in let n' := fresh "n" in let Kp := fresh "Kp" in let Ln := fresh "Ln" in let Bn := fresh "Bn" in let Wn := fresh "Wn" in
  intros K' n' Kp Ln Bn Wn; cbn [app]; known_walks Wn;
  let Xn := fresh "Xn" in pose proof (Waiting_extends _ _ _ _ _ _ Wn) as Xn.
Ltac guard_side :=
  lazymatch goal with
  | |- _ <= _ => first [assumption | lia]
  | |- _ < _ => lia
  | |- below _ _ => first [assumption | below_tac]
  | |- forall n1 Q' E', _ -> wp (into _ _ _ _) _ _ _ => let H := fresh "H" in intros ? ? ? H; cbn [app]; go; exact H
  | |- Waiting _ _ _ _ _ _ => eassumption
  | |- above _ _ _ _ => above_tac
  | |- fetch _ _ = Some _ => known_tac
  | |- forall n' e, _ -> only_allocation e -> _ => intros; raise_done
  | |- forall K' n' e, kept _ _ _ K' -> _ -> only_allocation e -> _ => intros; raise_done
  | |- forall K' n', kept _ _ _ K' -> _ => after_push
  | |- forall K' n' r ans' wt', kept _ _ _ K' -> _ => after_call
  end.
(* push_back on the vector of a kind, by its cell. *)
Ltac push_step :=
  lazymatch goal with |- wp (call_method ?refuse _ MPushBack (RLoc (Place ?b None [])) [?r]) _ _ _ =>
    framed;
    lazymatch goal with |- wp _ _ _ (State (_ ++ ?K) _) => lazymatch goal with W : Waiting ?count ?M ?a _ _ K |- _ =>
      let L := lazymatch b with
        | S (S (S (S _))) => constr:(wp_push_evid count M a)
        | S (S (S _)) => constr:(wp_push_prop count M a)
        | S (S _) => constr:(wp_push_certificate count M a)
        | S _ => constr:(wp_push_term count M a)
        | _ => constr:(wp_push_type count M a)
        end in
      (* The address of a member is given as it is written: the machine's
         conversion of a pointer would leave it taken apart. *)
      lazymatch r with
      | RVal (VPtr (Some ?q)) => eapply (L ltac:(first [assumption | lia]) ltac:(assumption) refuse q)
      | _ => eapply L
      end end end; guard_side end.
(* A call of a function of the guard of which the specification is known. *)
Ltac call_with H := framed; eapply H; guard_side.
Ltac call_step :=
  lazymatch goal with |- wp (?F _) _ _ _ =>
    is_var F;
    match goal with
    | H : defers_one _ _ _ F _ _ _ |- _ => call_with H
    | H : defers_all _ _ _ F _ _ _ |- _ => call_with H
    | H : defers_box _ _ _ F _ _ _ |- _ => call_with H
    | H : visits _ _ _ F _ _ _ |- _ => call_with H
    | H : empties _ _ _ F |- _ => call_with H
    end end.
(* `Box::get_if`, run where it is called. *)
Definition box_get_if : positive := ltac:(function_number "kernel/include/cppl/kernel/box.hpp" "Box::get_if" 0).
Ltac box_step :=
  let i := eval vm_compute in box_get_if in
  lazymatch goal with |- wp (kernel _ i _) _ _ _ => enter end.
Ltac guard_loop := repeat first [push_step | call_step | box_step | step | split_if].
(* The answer of a function of the guard, with what waits at its end. *)
Ltac bools :=
  cbn [walk_type walk_term walk_prop walk_certificate walk_evid forallb];
  rewrite ?andb_assoc, ?andb_true_r;
  first [reflexivity | repeat (progress (rewrite ?andb_false_r; cbn [andb])); reflexivity].
Ltac sizes := cbn [variants_type variants_term variants_prop variants_certificate variants_evid map list_sum fold_right]; lia.
Ltac result_done :=
  cbv beta iota;
  lazymatch goal with
  | |- _ \/ _ => first [left; result_done | right; result_done]
  | |- _ /\ _ => split; result_done
  | |- RVal _ = RVal _ => reflexivity
  | |- S _ = _ => sizes
  | |- _ = _ + _ => sizes
  | |- _ = _ => bools
  end.
Ltac answer_done :=
  lazymatch goal with HQ : forall K' n' r ans' wt', kept _ _ _ K' -> _ -> _ -> _ -> _ -> ?Q _ r |- ?Q (State ?K ?n) ?r =>
    lazymatch goal with W : Waiting _ _ _ ?ans ?wt K |- _ => apply (HQ K n r ans wt); [kept_tac | lia | below_tac | exact W | result_done] end end.

(* The members of a vector that the loop of the guard uses. *)
Lemma wp_vector_empty : forall refuse b g t vs e (Q : state -> rv -> Prop) E s,
  lookup b (memory s) = Some (Cell g (VVec t vs)) -> Nat.eqb (List.length vs) 0 = e -> Q s (RVal (VBool e)) ->
  wp (call_method refuse kernel_layout MEmpty (RLoc (at_cell b)) []) Q E s.
Proof.
  intros refuse b g t vs e Q E s F <- H. unfold call_method, read. apply wp_chain. eapply wp_load; [eapply fetch_cell; exact F | reflexivity |].
  cbv beta. unfold observe, size_of, of_option. go. exact H.
Qed.
Lemma wp_vector_size : forall refuse b g t vs (Q : state -> rv -> Prop) E s,
  lookup b (memory s) = Some (Cell g (VVec t vs)) -> Q s (RVal (VSize (List.length vs))) ->
  wp (call_method refuse kernel_layout MSize (RLoc (at_cell b)) []) Q E s.
Proof.
  intros refuse b g t vs Q E s F H. unfold call_method, read. apply wp_chain. eapply wp_load; [eapply fetch_cell; exact F | reflexivity |].
  cbv beta. unfold observe, size_of, of_option. go. exact H.
Qed.
Lemma wp_last_index : forall refuse m (Q : state -> value -> Prop) E s,
  fits_size (S m) -> Q s (VInt (KU 64) (Z.of_nat m)) -> wp (binary refuse BSub (VSize (S m)) (VInt (KI 32) 1)) Q E s.
Proof.
  intros refuse m Q E s Sz H. unfold fits_size in Sz. change (VSize (S m)) with (VInt (KU 64) (Z.of_nat (S m))).
  eapply wp_arith_ints; [arith_tac | exact I |]. replace (Z.of_nat (S m) - 1)%Z with (Z.of_nat m) by lia. exact H.
Qed.
Lemma wp_vector_at : forall refuse us b g t vs m (Q : state -> rv -> Prop) E s,
  lookup b (memory s) = Some (Cell g (VVec t vs)) -> m < List.length vs ->
  Q s (RLoc (Place b (Some g) [PIdx m])) ->
  wp (index_any kernel_layout refuse (kernel refuse) us (RLoc (at_cell b)) (RVal (VInt (KU 64) (Z.of_nat m)))) Q E s.
Proof.
  intros refuse us b g t vs m Q E s F L H. unfold index_any, read. apply wp_chain. eapply wp_load; [eapply fetch_cell; exact F | reflexivity |].
  cbv beta iota. apply wp_chain. apply wp_ret. unfold subscript, index_value.
  replace (Z.leb 0 (Z.of_nat m)) with true by (symmetry; apply Z.leb_le; lia). rewrite Nat2Z.id.
  apply wp_chain. apply wp_ret. apply wp_chain. eapply wp_load; [eapply fetch_cell; exact F | reflexivity |]. cbv beta iota.
  rewrite (proj2 (Nat.ltb_lt _ _) L). apply wp_chain. eapply wp_part_at; [exact F | reflexivity |]. apply wp_ret. exact H.
Qed.
Lemma wp_vector_pop : forall refuse b g t vs v (Q : state -> rv -> Prop) E H n,
  lookup b H = Some (Cell g (VVec t (vs ++ [v]))) ->
  Q (State (update b (Cell (S g) (VVec t vs)) H) n) (RVal VUnit) ->
  wp (call_method refuse kernel_layout MPopBack (RLoc (at_cell b)) []) Q E (State H n).
Proof.
  intros refuse b g t vs v Q E H n F HQ. unfold call_method, located. apply wp_chain.
  eapply wp_load; [cbn [memory]; eapply fetch_cell; exact F | reflexivity |].
  assert (Hl : exists x xs, vs ++ [v] = x :: xs) by (destruct vs; eexists; eexists; reflexivity). destruct Hl as (x & xs & Eq).
  rewrite Eq. cbv beta iota. apply wp_chain. rewrite Eq in F. eapply wp_store; [eapply assign_cell; [exact F | reflexivity] |].
  apply wp_ret. rewrite <- Eq, removelast_last. exact HQ.
Qed.
Lemma top_place : forall (K : heap) b g t vs v, lookup b K = Some (Cell g (VVec t (vs ++ [v]))) ->
  fetch K (Place b (Some g) [PIdx (List.length vs)]) = Some v.
Proof.
  intros K b g t vs v F. unfold fetch. cbn [root]. rewrite F. unfold current. cbn [version generation path contents]. rewrite Nat.eqb_refl.
  cbn [path_get step_get]. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

(* One turn of the loop for one vector and the statements after it: when the
   vector is not empty its last pointer is read and popped, the object it
   names is visited, and the turn ends the function with false when the visit
   answers false and continues the loop otherwise. *)
Definition turn (refuse : platform) (us1 us2 us3 : users) (b : place) (visit : list rv -> exec rv) (rest : exec control) : exec control :=
  then_
    (r <- (r <- (r <- ret (RLoc b); call_method refuse kernel_layout MEmpty r []);
           b0 <- truth (kernel refuse) us1 r; ret (RVal (VBool (if b0 then false else true))));
     x <- truth (kernel refuse) us1 r;
     (if x
      then
       then_
         (v <-
          (r0 <-
           (r0 <- ret (RLoc b);
            j <-
            (r1 <- (r1 <- ret (RLoc b); call_method refuse kernel_layout MSize r1 []);
             x0 <- read r1; r2 <- (v <- ret (VInt (KI 32) 1); ret (RVal v)); y <- read r2; v <- binary refuse BSub x0 y; ret (RVal v));
            index_any kernel_layout refuse (kernel refuse) us2 r0 j);
           into refuse kernel_layout RPtr r0);
          with_cell v
            (fun p : place =>
             (r0 <- ret (RLoc b); call_method refuse kernel_layout MPopBack r0 []);;
             then_
               (r0 <-
                (r0 <- (r0 <- (r0 <- ret (RLoc p); dereference (kernel refuse) us3 r0); visit [r0]);
                 b0 <- truth (kernel refuse) us1 r0; ret (RVal (VBool (if b0 then false else true))));
                x0 <- truth (kernel refuse) us1 r0;
                (if x0
                 then then_ (r1 <- ret (RVal (VBool false)); finish kernel_layout refuse (ByValue (RInt KBool)) r1) (ret CNext)
                 else ret CNext))
               (ret CContinue)))
         (ret CNext)
      else ret CNext))
    rest.

(* The same of a vector of pointers, by whether it holds any. *)
Lemma list_last_case : forall A (l : list A), l = [] \/ exists l' x, l = l' ++ [x].
Proof. intros A l. induction l as [|x l _] using rev_ind; [left; reflexivity | right; exists l, x; reflexivity]. Qed.
Lemma Forall2_last : forall A B (P : A -> B -> Prop) ps q ys,
  Forall2 P (ps ++ [q]) ys -> exists xs x, ys = xs ++ [x] /\ Forall2 P ps xs /\ P q x.
Proof.
  intros A B P ps q ys H. destruct (Forall2_app_inv_l _ _ H) as (xs & l2 & R1 & R2 & ->).
  inversion R2 as [|? x ? l' Px R3]; subst. inversion R3; subst. exists xs, x. split; [reflexivity | split; assumption].
Qed.
Lemma pointers_last : forall ps q, pointers (ps ++ [q]) = VVec RPtr (map (fun p => VPtr (Some p)) ps ++ [VPtr (Some q)]).
Proof. intros ps q. unfold pointers. rewrite map_app. reflexivity. Qed.
Lemma wp_pointers_none : forall refuse b g (Q : state -> rv -> Prop) E s,
  lookup b (memory s) = Some (Cell g (pointers [])) -> Q s (RVal (VBool true)) ->
  wp (call_method refuse kernel_layout MEmpty (RLoc (at_cell b)) []) Q E s.
Proof. intros refuse b g Q E s F H. eapply wp_vector_empty; [exact F | reflexivity | exact H]. Qed.
Lemma wp_pointers_some : forall refuse b g ps q (Q : state -> rv -> Prop) E s,
  lookup b (memory s) = Some (Cell g (pointers (ps ++ [q]))) -> Q s (RVal (VBool false)) ->
  wp (call_method refuse kernel_layout MEmpty (RLoc (at_cell b)) []) Q E s.
Proof.
  intros refuse b g ps q Q E s F H. rewrite pointers_last in F. eapply wp_vector_empty; [exact F | | exact H].
  rewrite length_app. cbn [List.length]. rewrite Nat.add_1_r. reflexivity.
Qed.
Lemma wp_pointers_size : forall refuse b g ps q (Q : state -> rv -> Prop) E s,
  lookup b (memory s) = Some (Cell g (pointers (ps ++ [q]))) -> Q s (RVal (VSize (S (List.length ps)))) ->
  wp (call_method refuse kernel_layout MSize (RLoc (at_cell b)) []) Q E s.
Proof.
  intros refuse b g ps q Q E s F H. rewrite pointers_last in F. eapply wp_vector_size; [exact F|].
  rewrite length_app, length_map. cbn [List.length]. rewrite Nat.add_1_r. exact H.
Qed.
Lemma wp_pointers_at : forall refuse us b g ps q (Q : state -> rv -> Prop) E s,
  lookup b (memory s) = Some (Cell g (pointers (ps ++ [q]))) ->
  Q s (RLoc (Place b (Some g) [PIdx (List.length ps)])) ->
  wp (index_any kernel_layout refuse (kernel refuse) us (RLoc (at_cell b)) (RVal (VInt (KU 64) (Z.of_nat (List.length ps))))) Q E s.
Proof.
  intros refuse us b g ps q Q E s F H. rewrite pointers_last in F. eapply wp_vector_at; [exact F | | exact H].
  rewrite length_app, length_map. cbn [List.length]. lia.
Qed.
Lemma wp_pointers_pop : forall refuse b g ps q (Q : state -> rv -> Prop) E H n,
  lookup b H = Some (Cell g (pointers (ps ++ [q]))) ->
  Q (State (update b (Cell (S g) (pointers ps)) H) n) (RVal VUnit) ->
  wp (call_method refuse kernel_layout MPopBack (RLoc (at_cell b)) []) Q E (State H n).
Proof. intros refuse b g ps q Q E H n F HQ. rewrite pointers_last in F. eapply wp_vector_pop; [exact F | exact HQ]. Qed.
Lemma top_pointer : forall (K : heap) b g ps q, lookup b K = Some (Cell g (pointers (ps ++ [q]))) ->
  fetch K (Place b (Some g) [PIdx (List.length ps)]) = Some (VPtr (Some q)).
Proof.
  intros K b g ps q F. rewrite pointers_last in F. pose proof (top_place K _ _ _ _ _ F) as H. rewrite length_map in H. exact H.
Qed.

Ltac vector_step :=
  lazymatch goal with
  | |- wp (call_method _ _ MEmpty (RLoc _) []) _ _ _ =>
      first [ eapply wp_pointers_none; [cbn [memory]; lookup_tac | ] | eapply wp_pointers_some; [cbn [memory]; lookup_tac | ] ]
  | |- wp (call_method _ _ MSize (RLoc _) []) _ _ _ => eapply wp_pointers_size; [cbn [memory]; lookup_tac | ]
  | |- wp (binary _ BSub (VSize (S _)) (VInt (KI 32) 1)) _ _ _ => eapply wp_last_index; [eassumption | ]
  | |- wp (index_any _ _ _ _ (RLoc _) (RVal (VInt (KU 64) (Z.of_nat _)))) _ _ _ => eapply wp_pointers_at; [cbn [memory]; lookup_tac | ]
  | |- wp (call_method _ _ MPopBack (RLoc _) []) _ _ _ => eapply wp_pointers_pop; [lookup_tac | rewrite ?update_cons by lia]
  end.

Section Turns.
Variables (count : nat) (M : heap) (a : nat).
Hypothesis Few : count <= 5.
Hypothesis Low : below a M.

Lemma wp_turn : forall refuse us1 us2 us3 j F rest W K n (Q : state -> control -> Prop) (E : state -> exception_kind -> Prop),
  j < count -> visits_kind count M a j F -> inside count M a W K -> below n K -> a + count <= n ->
  (W j = [] -> wp rest Q E (State K n)) ->
  (forall K' n' wt', kept count a K K' -> n <= n' -> below n' K' -> Waiting count M a (answer W) wt' K' -> S wt' = weight W -> Q (State K' n') CContinue) ->
  (forall K' n' ans' wt', kept count a K K' -> n <= n' -> below n' K' -> Waiting count M a ans' wt' K' -> answer W = false ->
     Q (State K' n') (CReturn (RVal (VBool false)))) ->
  (forall K' n' e, kept count a K K' -> n <= n' -> only_allocation e -> E (State K' n') e) ->
  wp (turn refuse us1 us2 us3 (at_cell (j + a)) F rest) Q E (State K n).
Proof.
  intros refuse us1 us2 us3 j F rest W K n Q E L HV I B La Hrest Hgo Hno HE.
  pose proof I as (X & Qs & Z). destruct (Qs j L) as (g & ps & Fc & Sz & R). unfold turn.
  destruct (list_last_case _ ps) as [->|(ps' & q & ->)].
  - assert (Ej : W j = []) by (revert R; destruct (W j); intros R; [reflexivity | inversion R]).
    repeat first [vector_step | step]. apply Hrest. exact Ej.
  - destruct (Forall2_last _ _ _ _ _ _ R) as (xs' & x & Ew & R1 & Fx & Kx).
    rewrite length_app in Sz. cbn [List.length] in Sz. rewrite Nat.add_1_r in Sz.
    pose proof (top_pointer K _ _ _ _ Fc) as Ftop.
    assert (I1 : inside count M a (put j xs' W) (update (j + a) (Cell (S g) (pointers ps')) K)).
    { apply (inside_put count M a Few Low W K j g _ ps' xs' (S g) I L Fc); [|exact R1]. unfold fits_size in *. lia. }
    assert (W1 : Waiting count M a (answer (put j xs' W)) (weight (put j xs' W)) (update (j + a) (Cell (S g) (pointers ps')) K))
      by (exists (put j xs' W); split; [exact I1 | split; reflexivity]).
    assert (Kpop : kept count a K (update (j + a) (Cell (S g) (pointers ps')) K)) by (apply kept_put; [apply kept_same | exact L]).
    assert (Ea : answer W = answer (put j xs' W) && item_walk x).
    { apply (answer_more (put j xs' W) W j x); [lia | unfold put; rewrite Nat.eqb_refl; exact Ew | intros i N; unfold put; rewrite (proj2 (Nat.eqb_neq i j) N); reflexivity]. }
    assert (Eg : weight W = weight (put j xs' W) + item_size x).
    { apply (weight_more (put j xs' W) W j x); [lia | unfold put; rewrite Nat.eqb_refl; exact Ew | intros i N; unfold put; rewrite (proj2 (Nat.eqb_neq i j) N); reflexivity]. }
    repeat first [vector_step | step].
    framed. eapply (HV x q _ _ Kx Fx); guard_side.
    + go. eapply Hgo; [kept_tac | lia | below_tac | rewrite Ea; eassumption | lia].
    + go. eapply Hno; [kept_tac | lia | below_tac | eassumption | ].
      rewrite Ea. match goal with H : item_walk x = false |- _ => rewrite H end. apply andb_false_r.
Qed.
End Turns.
