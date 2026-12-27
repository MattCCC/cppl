(* The relation `stands` of NativeUnrSpecialGoals as an inductive one, with the
   induction the proofs about it go by, and what follows from the values alone.

   `lies` has a rule for each way in which an object here can be a value of the
   abstract machine; `stands_lies` says that it is `stands`. An object with
   parts is related part by part, and each part owns cells of its own
   (`elements`, `members`, `entries_of`). `lies_nested` is the induction on it:
   its hypotheses hold of every part of an object, through every structure,
   vector, variant, table and Box around it.

   Two of the statements are here, for they need no run: `left_goal` (what a
   move leaves of an object stands for what the abstract machine leaves of the
   value) and `compared_goal`. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelOrderedTable
  NativeKernelOrderedTableHeights NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Induction on a value through the lists in it. *)
Definition children (v : value) : list value :=
  match v with
  | VObj _ fs => map snd fs
  | VVec _ xs | VInit xs => xs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v | VUniq (Some v) => [v]
  | VMap _ _ _ rs => flat_map (fun r => [fst r; snd r]) rs
  | _ => []
  end.
Theorem value_nested : forall P : value -> Prop, (forall v, Forall P (children v) -> P v) -> forall v, P v.
Proof.
  intros P Step. fix self 1. intros v. apply Step.
  destruct v as [k z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o k z rs|p|p|p i n|p i|c|xs| | |k]; cbn [children];
    try (constructor; fail); try (constructor; [apply self | constructor]).
  - induction fs as [|[f x] fs IH]; cbn [map snd]; constructor; [apply self | exact IH].
  - induction xs as [|x xs IH]; constructor; [apply self | exact IH].
  - induction rs as [|[a b] rs IH]; cbn [flat_map app fst snd]; [constructor|].
    constructor; [apply self|]. constructor; [apply self | exact IH].
  - induction xs as [|x xs IH]; constructor; [apply self | exact IH].
Qed.

(* ------------------------------------------------------------------------ *)
(* Lists of parts, each with the cells it owns. *)
Section Lists.
Variable R : value -> value -> list nat -> Prop.
Inductive elements : list value -> list value -> list nat -> Prop :=
| ENone : elements [] [] []
| EMore v w vs ws B C : R v w B -> elements vs ws C -> elements (v :: vs) (w :: ws) (B ++ C).
Inductive members : list (sym * value) -> list (sym * value) -> list nat -> Prop :=
| MNone : members [] [] []
| MMore f v w fs gs B C : R v w B -> members fs gs C -> members ((f, v) :: fs) ((f, w) :: gs) (B ++ C).
Inductive entries_of : list (value * value) -> list (value * value) -> list nat -> Prop :=
| RNone : entries_of [] [] []
| RMore a b x y rs xs B C D : R a x B -> R b y C -> entries_of rs xs D ->
    entries_of ((a, b) :: rs) ((x, y) :: xs) (B ++ C ++ D).
End Lists.
Lemma elements_mono : forall (R S : value -> value -> list nat -> Prop) vs ws A,
  (forall v w B, incl B A -> R v w B -> S v w B) -> elements R vs ws A -> elements S vs ws A.
Proof.
  intros R S vs ws A Imp H. induction H as [|v w vs ws B C Hv H IH]; [constructor|]. constructor.
  - apply Imp; [apply incl_appl, incl_refl | exact Hv].
  - apply IH. intros v' w' B' I0. apply Imp. apply incl_appr, I0.
Qed.
Lemma members_mono : forall (R S : value -> value -> list nat -> Prop) fs gs A,
  (forall v w B, incl B A -> R v w B -> S v w B) -> members R fs gs A -> members S fs gs A.
Proof.
  intros R S fs gs A Imp H. induction H as [|f v w fs gs B C Hv H IH]; [constructor|]. constructor.
  - apply Imp; [apply incl_appl, incl_refl | exact Hv].
  - apply IH. intros v' w' B' I0. apply Imp. apply incl_appr, I0.
Qed.
Lemma entries_mono : forall (R S : value -> value -> list nat -> Prop) rs xs A,
  (forall v w B, incl B A -> R v w B -> S v w B) -> entries_of R rs xs A -> entries_of S rs xs A.
Proof.
  intros R S rs xs A Imp H. induction H as [|a b x y rs xs B C D Ha Hb H IH]; [constructor|]. constructor.
  - apply Imp; [apply incl_appl, incl_refl | exact Ha].
  - apply Imp; [apply incl_appr, incl_appl, incl_refl | exact Hb].
  - apply IH. intros v' w' B' I0. apply Imp. apply incl_appr, incl_appr, I0.
Qed.
Lemma members_names : forall R fs gs A, members R fs gs A -> map fst fs = map fst gs.
Proof. intros R fs gs A H. induction H as [|f v w fs gs B C _ _ IH]; [reflexivity|]. cbn [map fst]. rewrite IH. reflexivity. Qed.
Lemma elements_length : forall R vs ws A, elements R vs ws A -> List.length vs = List.length ws.
Proof. intros R vs ws A H. induction H as [|v w vs ws B C _ _ IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma entries_length : forall R rs xs A, entries_of R rs xs A -> List.length rs = List.length xs.
Proof. intros R rs xs A H. induction H as [|a b x y rs xs B C D _ _ _ IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* The relation. *)

(* A value that is the same here and there and owns nothing. *)
Definition plainly (v : value) : Prop :=
  match v with
  | VInt _ _ | VEnum _ _ | VStr _ | VShared _ | VOrder _ | VUnit | VUninit _ | VPtr None => True
  | _ => False
  end.
(* A Box without an object, and one that owns the cell a. *)
Definition empty_box : value := VObj C_Box [(F_own, VUniq None)].
Definition box_at (a : nat) : value := VObj C_Box [(F_own, owner a)].

Section Relation.
Variable points : place -> place -> Prop.
Variable M : heap.
#[warnings="-register-all"]
Inductive lies : value -> value -> list nat -> Prop :=
| LMoved w : hollow w -> lies VMoved w []
| LPlain v : plainly v -> lies v v []
| LEmpty : lies empty_box empty_box []
| LBox x y a g B : is_object x -> lookup a M = Some (Cell g y) -> lies x y B -> lies (box x) (box_at a) (a :: B)
| LObject c fs gs A : c <> C_Box -> declared c gs -> members lies fs gs A -> lies (VObj c fs) (VObj c gs) A
| LVector t vs ws A : elements lies vs ws A -> lies (VVec t vs) (VVec t ws) A
| LNone t : lies (VOpt t None) (VOpt t None) []
| LSome t v w A : lies v w A -> lies (VOpt t (Some v)) (VOpt t (Some w)) A
| LExpected t e b v w A : lies v w A -> lies (VExp t e b v) (VExp t e b w) A
| LUnexpected v w A : lies v w A -> lies (VUnexpected v) (VUnexpected w) A
| LAlternative i v w A : lies v w A -> lies (VAlt i v) (VAlt i w) A
| LTable o k z rs t B : nodes_in M None t -> heights_ok t ->
    avl_balanced (NativeKernelOrderedTableHeights.shape t) -> (depth t < 2 ^ 31)%Z ->
    entries_of lies rs (rows t) B -> lies (VMap o k z rs) (planted o k z (owner_of t)) (preorder t ++ B)
| LPointer p q : points p q -> lies (VPtr (Some p)) (VPtr (Some q)) []
| LReference p q : points p q -> lies (VRef p) (VRef q) []
| LSpan p q i n : points p q -> lies (VSpan p i n) (VSpan q i n) []
| LIterator p q i : points p q -> lies (VIter p i) (VIter q i) [].

(* The induction: what holds of every part holds of the object. *)
Section Nested.
Variable P : value -> value -> list nat -> Prop.
Let Q v w A := lies v w A /\ P v w A.
Hypothesis on_moved : forall w, hollow w -> P VMoved w [].
Hypothesis on_plain : forall v, plainly v -> P v v [].
Hypothesis on_empty : P empty_box empty_box [].
Hypothesis on_box : forall x y a g B, is_object x -> lookup a M = Some (Cell g y) -> Q x y B -> P (box x) (box_at a) (a :: B).
Hypothesis on_object : forall c fs gs A, c <> C_Box -> declared c gs -> members Q fs gs A -> P (VObj c fs) (VObj c gs) A.
Hypothesis on_vector : forall t vs ws A, elements Q vs ws A -> P (VVec t vs) (VVec t ws) A.
Hypothesis on_none : forall t, P (VOpt t None) (VOpt t None) [].
Hypothesis on_some : forall t v w A, Q v w A -> P (VOpt t (Some v)) (VOpt t (Some w)) A.
Hypothesis on_expected : forall t e b v w A, Q v w A -> P (VExp t e b v) (VExp t e b w) A.
Hypothesis on_unexpected : forall v w A, Q v w A -> P (VUnexpected v) (VUnexpected w) A.
Hypothesis on_alternative : forall i v w A, Q v w A -> P (VAlt i v) (VAlt i w) A.
Hypothesis on_table : forall o k z rs t B, nodes_in M None t -> heights_ok t ->
  avl_balanced (NativeKernelOrderedTableHeights.shape t) -> (depth t < 2 ^ 31)%Z ->
  entries_of Q rs (rows t) B -> P (VMap o k z rs) (planted o k z (owner_of t)) (preorder t ++ B).
Hypothesis on_pointer : forall p q, points p q -> P (VPtr (Some p)) (VPtr (Some q)) [].
Hypothesis on_reference : forall p q, points p q -> P (VRef p) (VRef q) [].
Hypothesis on_span : forall p q i n, points p q -> P (VSpan p i n) (VSpan q i n) [].
Hypothesis on_iterator : forall p q i, points p q -> P (VIter p i) (VIter q i) [].
Theorem lies_nested : forall v w A, lies v w A -> P v w A.
Proof.
  fix self 4. intros v w A L. destruct L as [w H|v H| |x y a g B O Lk H|c fs gs A Ne D H|t vs ws A H|t|t v w A H
    |t e b v w A H|v w A H|i v w A H|o k z rs t B N Hk Av Dp H|p q H|p q H|p q i n H|p q i H].
  - exact (on_moved w H).
  - exact (on_plain v H).
  - exact on_empty.
  - exact (on_box x y a g B O Lk (conj H (self _ _ _ H))).
  - apply (on_object c fs gs A Ne D). clear Ne D.
    induction H as [|f v w fs gs B C Hv H IH]; constructor; [exact (conj Hv (self _ _ _ Hv)) | exact IH].
  - apply on_vector. induction H as [|v w vs ws B C Hv H IH]; constructor; [exact (conj Hv (self _ _ _ Hv)) | exact IH].
  - exact (on_none t).
  - exact (on_some t v w A (conj H (self _ _ _ H))).
  - exact (on_expected t e b v w A (conj H (self _ _ _ H))).
  - exact (on_unexpected v w A (conj H (self _ _ _ H))).
  - exact (on_alternative i v w A (conj H (self _ _ _ H))).
  - apply (on_table o k z rs t B N Hk Av Dp). clear N Hk Av Dp.
    induction H as [|a b x y rs xs B C D Ha Hb H IH]; constructor;
      [exact (conj Ha (self _ _ _ Ha)) | exact (conj Hb (self _ _ _ Hb)) | exact IH].
  - exact (on_pointer p q H).
  - exact (on_reference p q H).
  - exact (on_span p q i n H).
  - exact (on_iterator p q i H).
Qed.
End Nested.

(* ------------------------------------------------------------------------ *)
(* It is `stands`. *)
Local Abbreviation here := (stands points M).
Fixpoint stand_all (vs ws : list value) (A : list nat) : Prop := match vs, ws with
  | [], [] => A = []
  | v :: vs, w :: ws => exists B C, A = B ++ C /\ here v w B /\ stand_all vs ws C
  | _, _ => False end.
Fixpoint stand_members (fs gs : list (sym * value)) (A : list nat) : Prop := match fs, gs with
  | [], [] => A = []
  | (f, v) :: fs, (g, w) :: gs => f = g /\ exists B C, A = B ++ C /\ here v w B /\ stand_members fs gs C
  | _, _ => False end.
Fixpoint stand_entries (rs xs : list (value * value)) (A : list nat) : Prop := match rs, xs with
  | [], [] => A = []
  | (a, b) :: rs, (x, y) :: xs => exists B C D, A = B ++ C ++ D /\ here a x B /\ here b y C /\ stand_entries rs xs D
  | _, _ => False end.
Lemma stands_vector : forall t vs u ws A, here (VVec t vs) (VVec u ws) A = (t = u /\ stand_all vs ws A).
Proof. reflexivity. Qed.
Lemma stands_object : forall c fs d gs A, c <> C_Box ->
  here (VObj c fs) (VObj d gs) A = (c = d /\ declared c gs /\ stand_members fs gs A).
Proof.
  intros c fs d gs A Ne. transitivity (c = d /\ if Pos.eqb c C_Box then
      match fs with
      | [(f, VUniq None)] => f = F_own /\ gs = [(F_own, VUniq None)] /\ A = []
      | [(f, VUniq (Some x))] => f = F_own /\ is_object x /\ exists a g y B,
          gs = [(F_own, owner a)] /\ A = a :: B /\ lookup a M = Some (Cell g y) /\ here x y B
      | _ => False
      end else declared c gs /\ stand_members fs gs A); [reflexivity|].
  rewrite (proj2 (Pos.eqb_neq c C_Box) Ne). reflexivity.
Qed.
Lemma stands_table : forall o k z rs w A, here (VMap o k z rs) w A =
  exists t B, w = planted o k z (owner_of t) /\ nodes_in M None t /\ heights_ok t /\
    avl_balanced (NativeKernelOrderedTableHeights.shape t) /\ (depth t < 2 ^ 31)%Z /\ A = preorder t ++ B /\
    stand_entries rs (rows t) B.
Proof. reflexivity. Qed.

Local Ltac split_all := repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  | H : Some _ = Some _ |- _ => injection H as H
  end.
Theorem lies_stands : forall v w A, lies v w A -> here v w A.
Proof.
  apply lies_nested.
  - intros w H. destruct w; exact (conj H eq_refl).
  - intros v H. destruct v as [k z|e z|s|c fs|t xs|t o|t e g x|x|i x|o|o|o k z rs|[p|]|p|p i n|p i|c|xs| | |k]; try contradiction;
      split; reflexivity.
  - cbn. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - intros x y a g B O L [_ H]. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [exact O|].
    exists a, g, y, B. split; [reflexivity|]. split; [reflexivity|]. split; [exact L | exact H].
  - intros c fs gs A Ne D H. rewrite (stands_object _ _ _ _ _ Ne). split; [reflexivity|]. split; [exact D|]. clear D Ne.
    induction H as [|f v w fs gs B C [_ Hv] H IH]; [reflexivity|]. cbn [stand_members]. split; [reflexivity|].
    exists B, C. split; [reflexivity|]. split; [exact Hv | exact IH].
  - intros t vs ws A H. rewrite stands_vector. split; [reflexivity|].
    induction H as [|v w vs ws B C [_ Hv] H IH]; [reflexivity|]. cbn [stand_all].
    exists B, C. split; [reflexivity|]. split; [exact Hv | exact IH].
  - intros t. split; reflexivity.
  - intros t v w A [_ H]. split; [reflexivity | exact H].
  - intros t e b v w A [_ H]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity | exact H].
  - intros v w A [_ H]. exact H.
  - intros i v w A [_ H]. split; [reflexivity | exact H].
  - intros o k z rs t B N Hk Av Dp H. rewrite stands_table. exists t, B. split; [reflexivity|]. split; [exact N|].
    split; [exact Hk|]. split; [exact Av|]. split; [exact Dp|]. split; [reflexivity|]. clear N Hk Av Dp.
    induction H as [|a b x y rs xs B C D [_ Ha] [_ Hb] H IH]; [reflexivity|]. cbn [stand_entries].
    exists B, C, D. split; [reflexivity|]. split; [exact Ha|]. split; [exact Hb | exact IH].
  - intros p q H. exact (conj H eq_refl).
  - intros p q H. exact (conj H eq_refl).
  - intros p q i n H. split; [exact H|]. split; [reflexivity|]. split; reflexivity.
  - intros p q i H. split; [exact H|]. split; reflexivity.
Qed.
Theorem stands_lies : forall v w A, here v w A -> lies v w A.
Proof.
  intros v. enough (H : (forall w A, here v w A -> lies v w A) /\
      match v with VUniq (Some x) => forall w A, here x w A -> lies x w A | _ => True end) by exact (proj1 H).
  revert v. apply (value_nested (fun v => (forall w A, here v w A -> lies v w A) /\
      match v with VUniq (Some x) => forall w A, here x w A -> lies x w A | _ => True end)).
  intros v IH. split.
  2: { destruct v as [k z|e z|s|c fs|t xs|t o|t e g x|x|i x|[x|]|o|o k z rs|p|p|p i n|p i|c|xs| | |k]; try exact I.
       cbn [children] in IH. inversion IH as [|y ys H _]; subst. exact (proj1 H). }
  intros w A S.
  destruct v as [k z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o k z rs|[p|]|p|p i n|p i|c|xs| | |k].
  all: try (cbn in S; destruct S as [-> ->]; apply LPlain; exact I).
  - (* an object *)
    destruct (Pos.eq_dec c C_Box) as [->|Ne].
    + destruct w as [ | | |d gs| | | | | | | | | | | | | | | | | ]; try contradiction S.
      destruct S as [<- S]. cbn [Pos.eqb] in S. destruct fs as [|[f x] [|? ?]]; try contradiction S;
        [|destruct x as [ | | | | | | | | |[x|]| | | | | | | | | | | ]; contradiction S].
      destruct x as [ | | | | | | | | |[x|]| | | | | | | | | | | ]; try contradiction S.
      * destruct S as (-> & O & a & g & y & B & -> & -> & L & S). apply (LBox x y a g B O L).
        cbn [children map snd] in IH. inversion IH as [|u us H _]; subst. exact (proj2 H _ _ S).
      * destruct S as (-> & -> & ->). apply LEmpty.
    + destruct w as [ | | |d gs| | | | | | | | | | | | | | | | | ]; try contradiction S.
      rewrite (stands_object _ _ _ _ _ Ne) in S. destruct S as (<- & D & S). apply (LObject c fs gs A Ne D). clear D Ne.
      cbn [children] in IH. revert gs A S. induction fs as [|[f v] fs IHf]; intros [|[g w] gs] A S; cbn in S; try contradiction S.
      * subst A. constructor.
      * destruct S as (<- & B & C & -> & Hv & S). cbn [map snd] in IH. inversion IH as [|u us H Hs]; subst.
        constructor; [exact (proj1 H _ _ Hv) | exact (IHf Hs _ _ S)].
  - (* a vector *)
    destruct w as [ | | | |u ws| | | | | | | | | | | | | | | | ]; try contradiction S.
    rewrite stands_vector in S. destruct S as (<- & S). apply LVector.
    cbn [children] in IH. revert ws A S. induction xs as [|v vs IHv]; intros [|w ws] A S; cbn in S; try contradiction S.
    + subst A. constructor.
    + destruct S as (B & C & -> & Hv & S). inversion IH as [|u us H Hs]; subst.
      constructor; [exact (proj1 H _ _ Hv) | exact (IHv Hs _ _ S)].
  - destruct w as [ | | | | |u [w|]| | | | | | | | | | | | | | | ]; try contradiction S. destruct S as [<- S].
    cbn [children] in IH. inversion IH as [|u us H _]; subst. apply LSome. exact (proj1 H _ _ S).
  - destruct w as [ | | | | |u [w|]| | | | | | | | | | | | | | | ]; try contradiction S. destruct S as [<- ->]. apply LNone.
  - destruct w as [ | | | | | |u f c w| | | | | | | | | | | | | | ]; try contradiction S. destruct S as (<- & <- & -> & S).
    cbn [children] in IH. inversion IH as [|? us H _]; subst. apply LExpected. exact (proj1 H _ _ S).
  - destruct w as [ | | | | | | |w| | | | | | | | | | | | | ]; try contradiction S.
    cbn [children] in IH. inversion IH as [|? us H _]; subst. apply LUnexpected. exact (proj1 H _ _ S).
  - destruct w as [ | | | | | | | |j w| | | | | | | | | | | | ]; try contradiction S. destruct S as (<- & S).
    cbn [children] in IH. inversion IH as [|? us H _]; subst. apply LAlternative. exact (proj1 H _ _ S).
  - destruct w; contradiction S.
  - destruct w; contradiction S.
  - (* a table *)
    rewrite stands_table in S. destruct S as (t & B & -> & N & Hk & Av & Dp & -> & S).
    apply (LTable o k z rs t B N Hk Av Dp). clear N Hk Av Dp. cbn [children] in IH. revert B S. generalize (rows t).
    induction rs as [|[a b] rs IHr]; intros [|[x y] xs] B S; cbn in S; try contradiction S.
    + subst B. constructor.
    + destruct S as (B1 & C & D & -> & Ha & Hb & S). cbn [flat_map app fst snd] in IH.
      inversion IH as [|u us H Hs]; subst. inversion Hs as [|u us H' Hs']; subst.
      constructor; [exact (proj1 H _ _ Ha) | exact (proj1 H' _ _ Hb) | exact (IHr Hs' _ _ S)].
  - destruct w as [ | | | | | | | | | | | |[q|]| | | | | | | | ]; try contradiction S. destruct S as [H ->]. exact (LPointer p q H).
  - destruct w as [ | | | | | | | | | | | | |q| | | | | | | ]; try contradiction S. destruct S as [H ->]. exact (LReference p q H).
  - destruct w as [ | | | | | | | | | | | | | |q j m| | | | | | ]; try contradiction S. destruct S as (H & <- & <- & ->).
    exact (LSpan p q i n H).
  - destruct w as [ | | | | | | | | | | | | | | |q j| | | | | ]; try contradiction S. destruct S as (H & <- & ->).
    exact (LIterator p q i H).
  - destruct w; contradiction S.
  - assert (H : hollow w /\ A = []) by (destruct w; exact S). destruct H as [H ->]. exact (LMoved w H).
Qed.
End Relation.

(* ------------------------------------------------------------------------ *)
(* An object that owns nothing. *)
Lemma hollow_vector : forall t ws, hollow (VVec t ws) <-> Forall hollow ws.
Proof.
  intros t ws. induction ws as [|w ws IH]; split; intros H; [constructor | exact I | |].
  - destruct H as [Hw H]. constructor; [exact Hw | exact (proj1 IH H)].
  - inversion H as [|x xs Hw Hs]; subst. split; [exact Hw | exact (proj2 IH Hs)].
Qed.
Definition hollow_members := fix fields (gs : list (sym * value)) : Prop := match gs with
  | [] => True | (_, w) :: gs => hollow w /\ fields gs end.
Lemma hollow_members_all : forall gs, hollow_members gs <-> Forall (fun g => hollow (snd g)) gs.
Proof.
  induction gs as [|[g w] gs IH]; split; intros H; [constructor | exact I | |].
  - destruct H as [Hw H]. constructor; [exact Hw | exact (proj1 IH H)].
  - inversion H as [|x xs Hw Hs]; subst. split; [exact Hw | exact (proj2 IH Hs)].
Qed.
Lemma hollow_object : forall c gs, c <> C_Box ->
  hollow (VObj c gs) <-> declared c gs /\ Forall (fun g => hollow (snd g)) gs.
Proof.
  intros c gs Ne. transitivity (if Pos.eqb c C_Box then gs = [(F_own, VUniq None)] else declared c gs /\ hollow_members gs);
    [reflexivity|]. rewrite (proj2 (Pos.eqb_neq c C_Box) Ne), hollow_members_all. reflexivity.
Qed.
Lemma hollow_box : forall gs, hollow (VObj C_Box gs) <-> gs = [(F_own, VUniq None)].
Proof. intros gs. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* What a move leaves. *)
Definition moved_members := fix fields (fs : list (sym * value)) : list (sym * value) :=
  match fs with [] => [] | (f, x) :: fs => (f, moved_from x) :: fields fs end.
Lemma moved_object : forall c fs, moved_from (VObj c fs) = if Pos.eqb c s_pair then VObj c (moved_members fs) else VMoved.
Proof. reflexivity. Qed.
Lemma left_names : forall gs : list (sym * value), map fst (map (fun f => (fst f, left_by (snd f))) gs) = map fst gs.
Proof. intros gs. rewrite map_map. reflexivity. Qed.
Lemma left_acceptance : forall gs, left_by (VObj C_Acceptance gs) = emptied.
Proof. reflexivity. Qed.
Lemma left_context : forall gs, left_by (VObj C_Context gs) = enc_context [] None.
Proof. reflexivity. Qed.
Lemma left_object : forall c gs, c <> C_Acceptance -> c <> C_Context ->
  left_by (VObj c gs) = VObj c (map (fun f => (fst f, left_by (snd f))) gs).
Proof.
  intros c gs Na Nc. cbn [left_by]. rewrite (proj2 (Pos.eqb_neq _ _) Na), (proj2 (Pos.eqb_neq _ _) Nc). reflexivity.
Qed.
Lemma falsity_proposition : proposition (enc_of_prop Syntax.PFalse).
Proof.
  eexists _, _. split; [reflexivity|]. intros y H. change (enc_of_prop Syntax.PFalse) with
    (VObj C_Proposition [(F_node, VAlt 5 (VObj C_Falsity []))]) in H. injection H as <-. reflexivity.
Qed.
Lemma emptied_hollow : hollow emptied.
Proof.
  apply hollow_object; [discriminate|]. split.
  - split; [repeat constructor; cbn; intuition discriminate|]. split; [|discriminate]. intros _. eexists _, _, _.
    split; [reflexivity | exact falsity_proposition].
  - repeat constructor; solve [discriminate | intros []].
Qed.
Lemma empty_context_hollow : hollow (enc_context [] None).
Proof.
  apply hollow_object; [discriminate|]. split.
  - split; [repeat constructor; cbn; intuition discriminate|]. split; [discriminate|]. intros _. eexists _, _. reflexivity.
  - repeat constructor.
Qed.

Theorem left_goal_holds : left_goal.
Proof.
  intros points M v w A S Mv N. apply lies_stands. apply stands_lies in S.
  enough (H : movable v = true -> lies points N (moved_from v) (left_by w) [] /\ hollow (left_by w)) by exact (proj1 (H Mv)).
  clear Mv. revert v w A S. apply (lies_nested points M (fun v w _ => movable v = true ->
    lies points N (moved_from v) (left_by w) [] /\ hollow (left_by w))).
  - (* moved from *) intros w H _. enough (G : hollow (left_by w)) by exact (conj (LMoved points N _ G) G). revert H. clear.
    revert w. apply (value_nested (fun w => hollow w -> hollow (left_by w))). intros w IH H.
    destruct w as [k z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o k z rs|p|p|p i n|p i|c|xs| | |k]; cbn [children] in IH;
      try exact H; try exact I; try (inversion IH as [|y ys G _]; subst; exact (G H)).
    + destruct (Pos.eq_dec c C_Acceptance) as [->|Na]; [exact emptied_hollow|].
      destruct (Pos.eq_dec c C_Context) as [->|Nc]; [exact empty_context_hollow|].
      rewrite (left_object _ _ Na Nc). destruct (Pos.eq_dec c C_Box) as [->|Nb].
      * change (fs = [(F_own, VUniq None)]) in H. subst fs. reflexivity.
      * apply hollow_object in H; [|exact Nb]. apply hollow_object; [exact Nb|]. destruct H as ((D & _) & H). split.
        -- split; [rewrite left_names; exact D|]. split; intros ->; contradiction.
        -- apply Forall_map in IH. apply Forall_map. cbn [snd]. rewrite Forall_forall in *. intros f I0. exact (IH f I0 (H f I0)).
    + reflexivity.
  - intros v H Mv. destruct v as [k z|e z|s|c fs|t xs|t o|t e g x|x|i x|o|o|o k z rs|[p|]|p|p i n|p i|c|xs| | |k]; try contradiction;
      try discriminate Mv; split; try exact I; apply LPlain; exact I.
  - intros _. assert (H : hollow empty_box) by reflexivity. exact (conj (LMoved points N _ H) H).
  - intros x y a g B _ _ _ _. assert (H : hollow empty_box) by reflexivity. exact (conj (LMoved points N _ H) H).
  - intros c fs gs A Ne D H Mv. rewrite moved_object.
    destruct (Pos.eq_dec c C_Acceptance) as [->|Na]; [exact (conj (LMoved points N _ emptied_hollow) emptied_hollow)|].
    destruct (Pos.eq_dec c C_Context) as [->|Nc]; [exact (conj (LMoved points N _ empty_context_hollow) empty_context_hollow)|].
    rewrite (left_object _ _ Na Nc). cbn [movable] in Mv.
    assert (Dl : declared c (map (fun f => (fst f, left_by (snd f))) gs)).
    { destruct D as (D & _). split; [rewrite left_names; exact D|]. split; intros ->; contradiction. }
    assert (G : members (lies points N) (moved_members fs) (map (fun f => (fst f, left_by (snd f))) gs) [] /\
                Forall (fun g => hollow (snd g)) (map (fun f => (fst f, left_by (snd f))) gs)).
    { clear D Dl. induction H as [|f v w fs gs B C [_ Hv] H IH]; [split; constructor|]. cbn [forallb snd] in Mv.
      apply andb_prop in Mv as [M1 M2]. destruct (Hv M1) as [L1 H1]. destruct (IH M2) as [L2 H2].
      cbn [moved_members map fst snd]. split; [|constructor; assumption]. exact (MMore _ f _ _ _ _ [] [] L1 L2). }
    destruct G as [G1 G2]. assert (H0 : hollow (VObj c (map (fun f => (fst f, left_by (snd f))) gs)))
      by (apply hollow_object; [exact Ne | exact (conj Dl G2)]).
    split; [|exact H0]. destruct (Pos.eqb c s_pair); [exact (LObject points N c _ _ [] Ne Dl G1) | exact (LMoved points N _ H0)].
  - intros t vs ws A _ _. split; [apply LVector; constructor | exact I].
  - intros t _. split; [apply LNone | exact I].
  - intros t v w A [_ H] Mv. destruct (H Mv) as [L G]. split; [apply LSome; exact L | exact G].
  - intros t e b v w A [_ H] Mv. destruct (H Mv) as [L G]. split; [apply LExpected; exact L | exact G].
  - intros v w A [_ H] Mv. destruct (H Mv) as [L G]. split; [apply LUnexpected; exact L | exact G].
  - intros i v w A [_ H] Mv. destruct (H Mv) as [L G]. split; [apply LAlternative; exact L | exact G].
  - intros o k z rs t B _ _ _ _ _ _. split; [|reflexivity].
    refine (LTable points N o k z [] Leaf [] I I I _ (RNone _)). reflexivity.
  - intros p q H _. split; [exact (LPointer points N p q H) | exact I].
  - intros p q H _. split; [exact (LReference points N p q H) | exact I].
  - intros p q i n H _. split; [exact (LSpan points N p q i n H) | exact I].
  - intros p q i H _. split; [exact (LIterator points N p q i H) | exact I].
Qed.

(* ------------------------------------------------------------------------ *)
(* The comparison of two values, with the reason of a failure. *)
Theorem compared_goal_holds : compared_goal.
Proof.
  intros a. revert a. apply (value_nested (fun a => forall b,
    same_value a b = match compared a b with Some (Some r) => Some r | _ => None end)).
  intros a IH b.
  destruct a as [k z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o k z rs|p|p|p i n|p i|c|xs| | |k];
    destruct b as [k' z'|e' z'|s'|d gs|t' ys|t' [y|]|t' e' g' y|y|j y|[y|]|o'|o' k' z' rs'|q|q|q i' n'|q i'|c'|ys| | |k'];
    cbn [children] in IH;
    try reflexivity;
    try (inversion IH as [|? ? H _]; subst; exact (H _));
    try (cbn; match goal with |- ?s = match option_map _ ?s with _ => _ end => destruct s end; reflexivity).
  - (* objects *) cbn [same_value compared]. destruct (Pos.eqb c d); [|reflexivity]. revert gs.
    induction fs as [|[f x] fs IHf]; intros [|[g y] gs]; try reflexivity. cbn [map snd] in IH.
    inversion IH as [|? ? H Hs]; subst. destruct (Pos.eqb f g); [|reflexivity]. rewrite (H y).
    destruct (compared x y) as [[[|]|]|]; try reflexivity. exact (IHf Hs gs).
  - (* vectors *) cbn [same_value compared]. destruct (Nat.eqb (List.length xs) (List.length ys)); [|reflexivity]. revert ys.
    induction xs as [|x xs IHx]; intros [|y ys]; try reflexivity.
    inversion IH as [|? ? H Hs]; subst. rewrite (H y).
    destruct (compared x y) as [[[|]|]|]; try reflexivity. exact (IHx Hs ys).
  - cbn [same_value compared]. destruct (Nat.eqb i j); [|reflexivity]. inversion IH as [|? ? H _]; subst. exact (H y).
Qed.

(* ------------------------------------------------------------------------ *)
(* The relation in another storage, and what it says of the cells. *)
Section Frame.
Variable points : place -> place -> Prop.
Theorem lies_frame : forall M M' v w A, (forall a, In a A -> lookup a M' = lookup a M) ->
  lies points M v w A -> lies points M' v w A.
Proof.
  intros M M' v w A Same L. revert Same. revert v w A L.
  apply (lies_nested points M (fun v w A => (forall a, In a A -> lookup a M' = lookup a M) -> lies points M' v w A)).
  - intros w H _. exact (LMoved points M' w H).
  - intros v H _. exact (LPlain points M' v H).
  - intros _. apply LEmpty.
  - intros x y a g B O L [_ H] Same. apply (LBox points M' x y a g B O); [rewrite (Same a (or_introl eq_refl)); exact L|].
    apply H. intros b I0. apply Same. right. exact I0.
  - intros c fs gs A Ne D H Same. apply (LObject points M' c fs gs A Ne D). revert H. apply members_mono.
    intros v w B I0 [_ Hv]. apply Hv. intros a I1. apply Same, I0, I1.
  - intros t vs ws A H Same. apply LVector. revert H. apply elements_mono.
    intros v w B I0 [_ Hv]. apply Hv. intros a I1. apply Same, I0, I1.
  - intros t _. apply LNone.
  - intros t v w A [_ H] Same. apply LSome, H, Same.
  - intros t e b v w A [_ H] Same. apply LExpected, H, Same.
  - intros v w A [_ H] Same. apply LUnexpected, H, Same.
  - intros i v w A [_ H] Same. apply LAlternative, H, Same.
  - intros o k z rs t B N Hk Av Dp H Same. apply (LTable points M' o k z rs t B); [ | exact Hk | exact Av | exact Dp | ].
    + revert N. apply nodes_in_frame. intros c I0. apply Same, in_or_app. left.
      exact (Permutation_in _ (Permutation_sym (preorder_cells t)) I0).
    + revert H. apply entries_mono. intros v w C I0 [_ Hv]. apply Hv. intros a I1. apply Same, in_or_app. right. apply I0, I1.
  - intros p q H _. exact (LPointer points M' p q H).
  - intros p q H _. exact (LReference points M' p q H).
  - intros p q i n H _. exact (LSpan points M' p q i n H).
  - intros p q i H _. exact (LIterator points M' p q i H).
Qed.

Lemma elements_cells : forall (P : nat -> Prop) vs ws A,
  elements (fun v w A => forall a, In a A -> P a) vs ws A -> forall a, In a A -> P a.
Proof.
  intros P vs ws A H. induction H as [|v w vs ws B C Hv H IH]; intros a I0; [destruct I0|].
  apply in_app_or in I0. destruct I0 as [I0|I0]; [exact (Hv a I0) | exact (IH a I0)].
Qed.
Lemma members_cells : forall (P : nat -> Prop) fs gs A,
  members (fun v w A => forall a, In a A -> P a) fs gs A -> forall a, In a A -> P a.
Proof.
  intros P fs gs A H. induction H as [|f v w fs gs B C Hv H IH]; intros a I0; [destruct I0|].
  apply in_app_or in I0. destruct I0 as [I0|I0]; [exact (Hv a I0) | exact (IH a I0)].
Qed.
Lemma entries_cells : forall (P : nat -> Prop) rs xs A,
  entries_of (fun v w A => forall a, In a A -> P a) rs xs A -> forall a, In a A -> P a.
Proof.
  intros P rs xs A H. induction H as [|x y u v rs xs B C D Ha Hb H IH]; intros a I0; [destruct I0|].
  apply in_app_or in I0. destruct I0 as [I0|I0]; [exact (Ha a I0)|].
  apply in_app_or in I0. destruct I0 as [I0|I0]; [exact (Hb a I0) | exact (IH a I0)].
Qed.
Lemma nodes_cells : forall t M p a, nodes_in M p t -> In a (preorder t) -> exists c, lookup a M = Some c.
Proof.
  induction t as [|l IHl b k v h r IHr]; intros M p a N I0; [destruct I0|]. destruct N as ([g L] & Nl & Nr).
  cbn [preorder] in I0. destruct I0 as [<-|I0]; [eexists; exact L|]. apply in_app_or in I0.
  destruct I0 as [I0|I0]; [exact (IHl _ _ _ Nl I0) | exact (IHr _ _ _ Nr I0)].
Qed.
(* Every cell an object owns is in the storage. *)
Theorem lies_owned : forall M v w A, lies points M v w A -> forall a, In a A -> exists c, lookup a M = Some c.
Proof.
  intros M. apply (lies_nested points M (fun v w A => forall a, In a A -> exists c, lookup a M = Some c));
    try (intros; match goal with H : In _ [] |- _ => destruct H end; fail).
  - intros x y a g B _ L [_ H] b [<-|I0]; [eexists; exact L | exact (H b I0)].
  - intros c fs gs A _ _ H. apply (members_cells _ fs gs A). revert H. apply members_mono. intros v w B _ [_ H]. exact H.
  - intros t vs ws A H. apply (elements_cells _ vs ws A). revert H. apply elements_mono. intros v w B _ [_ H]. exact H.
  - intros t v w A [_ H]. exact H.
  - intros t e b v w A [_ H]. exact H.
  - intros v w A [_ H]. exact H.
  - intros i v w A [_ H]. exact H.
  - intros o k z rs t B N _ _ _ H a I0. apply in_app_or in I0. destruct I0 as [I0|I0]; [exact (nodes_cells _ _ _ _ N I0)|].
    revert a I0. apply (entries_cells _ rs (rows t) B). revert H. apply entries_mono. intros v w C _ [_ H]. exact H.
Qed.
(* The two sides of an object and of an alternative. *)
Lemma lies_of_object : forall M c fs w A, c <> C_Box -> lies points M (VObj c fs) w A ->
  exists gs, w = VObj c gs /\ declared c gs /\ members (lies points M) fs gs A.
Proof.
  intros M c fs w A Ne L. inversion L as [| v H| |x y a g B O L0 H|c0 fs0 gs A0 Ne0 D H| | | | | | | | | | |]; subst;
    try contradiction H; try (contradiction Ne; reflexivity). exists gs. auto.
Qed.
Lemma lies_to_object : forall M v c gs A, c <> C_Box -> copying v <> CopyMoved -> lies points M v (VObj c gs) A ->
  exists fs, v = VObj c fs /\ declared c gs /\ members (lies points M) fs gs A.
Proof.
  intros M v c gs A Ne C L. inversion L as [w H| v0 H| |x y a g B O L0 H|c0 fs gs0 A0 Ne0 D H| | | | | | | | | | |]; subst;
    try (contradiction C; reflexivity); try contradiction H; try (contradiction Ne; reflexivity). exists fs. auto.
Qed.
Lemma lies_of_alternative : forall M i u w A, lies points M (VAlt i u) w A -> exists x, w = VAlt i x /\ lies points M u x A.
Proof. intros M i u w A L. inversion L as [| v H| | | | | | | | |i0 v x A0 H| | | | |]; subst; [contradiction H | exists x; auto]. Qed.
Lemma lies_to_alternative : forall M v i x A, copying v <> CopyMoved -> lies points M v (VAlt i x) A ->
  exists u, v = VAlt i u /\ lies points M u x A.
Proof.
  intros M v i x A C L. inversion L as [w H| v0 H| | | | | | | | |i0 u x0 A0 H| | | | |]; subst;
    [contradiction C; reflexivity | contradiction H | exists u; auto].
Qed.
(* An object here is one there, of the same class. *)
Lemma lies_object : forall M v w A, is_object v -> lies points M v w A ->
  object_type w = object_type v /\ exists c gs, w = VObj c gs.
Proof.
  intros M v w A O L. destruct L; try contradiction O; try (split; [reflexivity | eexists _, _; reflexivity]).
  destruct v; try contradiction O. contradiction H.
Qed.
End Frame.
