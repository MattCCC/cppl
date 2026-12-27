(* A comparison can create temporary objects while its operands stay
   in their original cells. A missing Box fails at get(), before the
   comparison of the payloads. Normal and exceptional exits release
   both temporaries. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelOrderedTable
  NativeKernelOrderedTableHeights NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require NativeUnrBufferContracts NativeUnrTableGoals NativeUnrTableClone NativeUnrTableCode.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableSource NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialEnd NativeUnrSpecialCode NativeUnrSpecialCopy.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

Definition compared_result (r : option bool) : ending bool :=
  match r with Some b => Normal b | None => Thrown InvalidBoxFailure end.
Definition encoded_test (r : option bool) : ending hrv :=
  match r with Some b => Normal (HVal (VBool b)) | None => Thrown InvalidBoxFailure end.

Definition quiet_test E h {A} (p : tprog A) (r : ending A) :=
  twp E kernel_special p h (fun ns h' u => ns = [] /\ aged h h' /\ u = r).

Lemma pop_test : forall v h s, aged (pushed v h) s ->
  exists h', popped (next (autos h)) s = Some h' /\ aged h h'.
Proof.
  intros v [C [M n] B op q] s H. apply aged_later in H as [d ->].
  eexists. split; [eapply popped_over; reflexivity|].
  apply aged_store. cbn. lia.
Qed.

Definition test_pointer (p : option nat) :=
  option_map (fun a => VPtr (Some (at_cell a))) p.
Definition test_box p := box_of (test_pointer p).

Lemma test_held : forall p, held (test_pointer p).
Proof. intros [a|]; [right; exists (at_cell a)|left]; reflexivity. Qed.

Section Testing.
Variable E : platform.
Local Abbreviation runs := (reach E kernel_special).
Local Abbreviation test := (quiet_test E).

Lemma constant_test : forall h b, test h (done b) (Normal (b:bool)).
Proof. intros. apply twp_done. split; [reflexivity|]. split; [apply aged_refl|reflexivity]. Qed.

Lemma finish_boxes : forall p q h s (r : option bool) k K,
  let h1 := pushed (test_box p) h in
  let stack := TAutomatic (next (autos h1)) :: TAutomatic (next (autos h)) :: K in
  aged (pushed (test_box q) h1) s ->
  runs (lands (fun v => TLeave (TLeave (k v))) stack s (encoded_test r))
    (fun ns y => exists h' u, y = lands k K h' u /\ ns = [] /\ aged h h' /\ u = encoded_test r).
Proof.
  intros p q h s r k K h1 stack Age.
  destruct (pop_test _ _ _ Age) as (s' & PopQ & One).
  destruct (pop_test _ _ _ One) as (s'' & PopP & Done).
  destruct r as [b|].
  - eapply reach_leave_auto; [exact PopQ|]. eapply reach_leave_auto; [exact PopP|].
    apply reach_here. exists s'',(Normal (HVal (VBool b))). auto.
  - eapply reach_unwind_auto; [exact PopQ|]. eapply reach_unwind_auto; [exact PopP|].
    apply reach_here. exists s'',(Thrown InvalidBoxFailure). auto.
Qed.

Definition compared_slots h p q (r:option bool) :=
  match p, q with
  | Some a, Some b => exists x y g g',
      lookup a (memory (blocks h)) = Some (Cell g x) /\
      lookup b (memory (blocks h)) = Some (Cell g' y) /\ proper x = true /\ proper y = true /\
      test (pushed (test_box q) (pushed (test_box p) h)) (kcompare x y) (compared_result r)
  | _, _ => r = None
  end.

Lemma run_boxes : forall h p q r, compared_slots h p q r ->
  test h (special_body true of_any 19 [HVal (test_box p);HVal (test_box q)]) (encoded_test r).
Proof.
  intros h p q r Case. rewrite code_19_eq. intros k K. unfold code_19.
  apply reach_begin. apply reach_begin.
  pose (v := test_box p). pose (w := test_box q).
  pose (h1 := pushed v h). pose (h2 := pushed w h1).
  pose proof (settled_pushed w _ _ _ (settled_newest v h)) as First.
  pose proof (settled_newest w h1) as Second.
  eapply reach_look; [exact First|]. cbv beta iota delta [v test_box box_of same_class Pos.eqb].
  eapply special_called; [reflexivity | exact (get_does E true of_any h2 _ _ First (test_held p))|].
  intros ns t x (-> & -> & ->).
  destruct p as [a|].
  2: { cbn [compared_slots] in Case. subst r. exact (finish_boxes None q h h2 None k K (aged_refl _)). }
  eapply reach_look; [exact Second|]. cbv beta iota delta [w test_box box_of same_class Pos.eqb].
  eapply special_called; [reflexivity | exact (get_does E true of_any h2 _ _ Second (test_held q))|].
  intros ns t x (-> & -> & ->).
  destruct q as [b|].
  2: { cbn [compared_slots] in Case. subst r. exact (finish_boxes (Some a) None h h2 None k K (aged_refl _)). }
  destruct Case as (x & y & g & g' & L & R & X & Y & Run).
  eapply reach_have; [exact (settled_slot h2 a g x L)|exact X|].
  eapply reach_have; [exact (settled_slot h2 b g' y R)|exact Y|].
  eapply reach_twp; [exact Run|]. intros ns s u (-> & Age & ->).
  destruct r as [[|]|].
  - exact (finish_boxes (Some a) (Some b) h s (Some true) k K Age).
  - exact (finish_boxes (Some a) (Some b) h s (Some false) k K Age).
  - exact (finish_boxes (Some a) (Some b) h s None k K Age).
Qed.

Lemma compare_boxes : forall h p q r, compared_slots h p q r ->
  test h (kcompare (test_box p) (test_box q)) (compared_result r).
Proof.
  intros h p q r Case k K.
  change (kcompare (test_box p) (test_box q) k) with
    (TCall true of_any 19 [HVal (test_box p);HVal (test_box q)] (fun u => truth u k)).
  eapply special_called; [reflexivity|exact (run_boxes _ _ _ _ Case)|].
  intros ns t x (-> & Age & ->).
  destruct r as [[|]|]; apply reach_here;
    [exists t,(Normal true)|exists t,(Normal false)|exists t,(Thrown InvalidBoxFailure)]; auto.
Qed.

Lemma test_next : forall h (p q : tprog bool) u v r,
  (forall z, u = Some z -> test h p (compared_result z)) ->
  (forall s, aged h s -> v = Some r -> test s q (compared_result r)) ->
  (match u with Some (Some true) => v | x => x end) = Some r ->
  test h (b <- p ; if b then q else done false) (compared_result r).
Proof.
  intros * First Next Check. destruct u as [z|]; [|discriminate].
  eapply twp_sequel; [exact (First z eq_refl)|].
  intros ns s w (-> & Age & ->).
  destruct z as [[|]|].
  - eapply twp_mono; [exact (Next s Age Check)|].
    intros ns h' w (-> & More & ->). split; [reflexivity|].
    split; [exact (aged_trans _ _ _ Age More)|reflexivity].
  - injection Check as <-. apply twp_done. exact (conj eq_refl (conj Age eq_refl)).
  - injection Check as <-. exact (conj eq_refl (conj Age eq_refl)).
Qed.

Definition test_fields := fix fields (xs ys : list (sym * value)) : tprog bool :=
  match xs, ys with
  | [], [] => done true
  | (f, x) :: xs, (g, y) :: ys =>
      if Pos.eqb f g then b <- kcompare x y ; if b then fields xs ys else done false else fault Construct
  | _, _ => fault Construct end.

Lemma compare_object : forall c fs gs, c <> C_Box ->
  kcompare (VObj c fs) (VObj c gs) = test_fields fs gs.
Proof.
  intros c fs gs Ne. unfold kcompare. cbn [compare]. rewrite Pos.eqb_refl.
  destruct (Pos.eq_dec c 12) as [->|N1]; [rewrite kernel_written_acceptance; reflexivity|].
  destruct (Pos.eq_dec c 15) as [->|N2]; [rewrite kernel_written_context; reflexivity|].
  rewrite (kernel_written_other c Ne N1 N2). reflexivity.
Qed.

(* These are the list recursions local to compared and kcompare.
   Their occurrences below are checked by conversion. *)
Local Fixpoint answer_fields (fs gs : list (sym * value)) : option (option bool) :=
  match fs, gs with
  | [], [] => Some (Some true)
  | (f,v)::vs, (g,w)::ws =>
      if Pos.eqb f g then
        match compared v w with Some (Some true) => answer_fields vs ws | x => x end
      else None
  | _, _ => None end.
Local Fixpoint answer_elements (vs ws : list value) : option (option bool) :=
  match vs, ws with
  | [], [] => Some (Some true)
  | v::xs, w::ys => match compared v w with Some (Some true) => answer_elements xs ys | r => r end
  | _, _ => Some (Some false) end.
Local Fixpoint test_elements (xs ys : list value) : tprog bool :=
  match xs, ys with
  | [], [] => done true
  | x::xs, y::ys => b <- kcompare x y ; if b then test_elements xs ys else done false
  | _, _ => done false end.

Variable points : place -> place -> Prop.
Variable M : heap.
Local Abbreviation relates := (lies points M).
Definition faithful a x (_:list nat) := forall b y B r, relates b y B ->
  compared a b = Some r -> forall h, memory (blocks h) = M ->
  test h (kcompare x y) (compared_result r).
Local Abbreviation checked := (fun a x A => relates a x A /\ faithful a x A).

Lemma fields_in_order : forall fs gs A, members checked fs gs A ->
  forall us vs B r, members relates us vs B -> answer_fields fs us = Some r ->
  forall h, memory (blocks h) = M -> test h (test_fields gs vs) (compared_result r).
Proof.
  intros fs gs A P. induction P as [|f a x fs gs C D [_ First] Left IH];
    intros us vs B r Right Result h Mem;
    destruct Right as [|g b y us vs F G R Tail]; try discriminate Result.
  - injection Result as <-. apply constant_test.
  - cbn [answer_fields] in Result. unfold test_fields at 1.
    destruct (Pos.eqb f g); [|discriminate].
    eapply test_next with (u:=compared a b) (v:=answer_fields fs us);
      [| |destruct (compared a b) as [[[|]|]|]; exact Result].
    + intros w Value. exact (First _ _ _ _ R Value h Mem).
    + intros s [_ [Store _]] More. apply (IH _ _ _ _ Tail More). now rewrite Store.
Qed.

Lemma elements_in_order : forall xs ys A, elements checked xs ys A ->
  forall us vs B r, elements relates us vs B -> answer_elements xs us = Some r ->
  forall h, memory (blocks h) = M -> test h (test_elements ys vs) (compared_result r).
Proof.
  intros xs ys A P. induction P as [|a x xs ys C D [_ First] Left IH];
    intros us vs B r Right Result h Mem;
    destruct Right as [|b y us vs F G R Tail]; try (injection Result as <-; apply constant_test).
  cbn [answer_elements] in Result. cbn [test_elements].
  eapply test_next with (u:=compared a b) (v:=answer_elements xs us);
    [| |destruct (compared a b) as [[[|]|]|]; exact Result].
  - intros w Value. exact (First _ _ _ _ R Value h Mem).
  - intros s [_ [Store _]] More. apply (IH _ _ _ _ Tail More). now rewrite Store.
Qed.

Lemma boxes_related : forall fs y B,
  relates (VObj C_Box fs) y B ->
  (fs = [(F_own,VUniq None)] /\ y = test_box None) \/
  (exists b g u w, fs = [(F_own,VUniq (Some u))] /\ y = test_box (Some b) /\
   lookup b M = Some (Cell g w) /\ proper w = true /\ exists D, relates u w D).
Proof.
  intros * Rel.
  inversion Rel as [|v P| |x z a g D O L Child|c xs ys A Ne| | | | | | | | | | |]; subst.
  - contradiction P.
  - left. split; reflexivity.
  - right. exists a,g,x,z. split; [reflexivity|]. split; [reflexivity|].
    split; [exact L|]. split; [|now exists D].
    destruct (lies_object points M _ _ _ O Child) as [_ [d [gs ->]]]. reflexivity.
  - contradiction Ne. reflexivity.
Qed.

Lemma same_header : forall c fs b r,
  compared (VObj c fs) b = Some r -> exists gs, b = VObj c gs.
Proof.
  intros * Eq. destruct b as [ | | | d gs | | | | | | | | | | | | | | | | | ]; try discriminate Eq.
  cbn [compared] in Eq. destruct (Pos.eqb_spec c d) as [->|]; [now exists gs|discriminate].
Qed.

Lemma empty_faithful : faithful empty_box empty_box [].
Proof.
  intros b y B r R Eq h Mem. destruct (same_header _ _ _ _ Eq) as [fs ->].
  destruct (boxes_related _ _ _ R) as [[-> ->]|(a & g & u & w & -> & -> & _)].
  - injection Eq as <-. exact (compare_boxes h None None None eq_refl).
  - injection Eq as <-. exact (compare_boxes h None (Some a) None eq_refl).
Qed.

Lemma full_faithful : forall x y a g A, is_object x ->
  lookup a M = Some (Cell g y) -> checked x y A ->
  faithful (box x) (box_at a) (a :: A).
Proof.
  intros * Object Found [Held Child] b z B r R Eq h Mem.
  destruct (same_header _ _ _ _ Eq) as [fs ->].
  destruct (boxes_related _ _ _ R) as [[-> ->]|(d & e & u & w & -> & -> & At & Ok & D & L)].
  - injection Eq as <-. exact (compare_boxes h (Some a) None None eq_refl).
  - apply (compare_boxes h (Some a) (Some d) r). exists y,w,g,e.
    rewrite Mem. split; [exact Found|]. split; [exact At|]. split.
    + destruct (lies_object points M _ _ _ Object Held) as [_ [c [gs ->]]]. reflexivity.
    + split; [exact Ok|]. apply (Child u w D r L); [|exact Mem].
      change (match compared x u with Some (Some true) => Some (Some true) | v => v end = Some r) in Eq.
      destruct (compared x u) as [[[|]|]|]; exact Eq.
Qed.

Lemma object_faithful : forall c fs gs A, c <> C_Box ->
  members checked fs gs A -> faithful (VObj c fs) (VObj c gs) A.
Proof.
  intros * Plain Left b y B r Right Eq h Mem.
  destruct (same_header _ _ _ _ Eq) as [us ->].
  destruct (lies_of_object points M _ _ _ _ Plain Right) as (vs & -> & _ & Tail).
  rewrite (compare_object _ _ _ Plain). cbn [compared] in Eq. rewrite Pos.eqb_refl in Eq.
  exact (fields_in_order _ _ _ Left _ _ _ r Tail Eq h Mem).
Qed.

Lemma vector_faithful : forall t xs ys A, elements checked xs ys A ->
  faithful (VVec t xs) (VVec t ys) A.
Proof.
  intros * Left b y B r Right Eq h Mem.
  destruct b as [ | | | | u vs | | | | | | | | | | | | | | | | ]; try discriminate Eq.
  inversion Right as [|w P| | | |d ws zs D Tail| | | | | | | | | |]; subst; [contradiction P|].
  cbn [compared] in Eq. unfold kcompare. cbn [compare].
  rewrite <- (elements_length _ _ _ _ Left), <- (elements_length _ _ _ _ Tail).
  destruct (Nat.eqb _ _) in Eq |- *.
  - exact (elements_in_order _ _ _ Left _ _ _ r Tail Eq h Mem).
  - injection Eq as <-. apply constant_test.
Qed.

Lemma plain_faithful : forall v, plainly v -> faithful v v [].
Proof.
  intros v Plain b y B r Right Eq h Mem. apply lies_stands in Right.
  destruct v as [k z | e z | | | | | | | | | | | [p|] | | | | | | | | ]; try contradiction Plain;
    destruct b as [k' z' | e' z' | | | | | | | | | | | [q|] | | | | | | | | ]; try discriminate Eq;
    destruct Right as [-> _]; cbn [compared same_value] in Eq; unfold kcompare; cbn [compare].
  1: destruct (ikind_eqb k k'); [injection Eq as <-; apply constant_test|discriminate].
  1: destruct (Pos.eqb e e'); [injection Eq as <-; apply constant_test|discriminate].
  all: injection Eq as <-; apply constant_test.
Qed.

Lemma optional_faithful : forall t a x A, checked a x A ->
  faithful (VOpt t (Some a)) (VOpt t (Some x)) A.
Proof.
  intros * [_ Child] b y B r R Eq h Mem.
  destruct b as [ | | | | | u [v|] | | | | | | | | | | | | | | | ]; try discriminate Eq.
  - inversion R as [|w P| | | | | |d z q D Body| | | | | | | |]; subst; [contradiction P|].
    exact (Child _ _ _ _ Body Eq h Mem).
  - inversion R as [|w P| | | | | | | | | | | | | |]; subst; [contradiction P|].
    injection Eq as <-. apply constant_test.
Qed.

Lemma no_value_faithful : forall t, faithful (VOpt t None) (VOpt t None) [].
Proof.
  intros t b y B r R Eq h Mem.
  destruct b as [ | | | | | u [v|] | | | | | | | | | | | | | | | ]; try discriminate Eq;
    inversion R as [|w P| | | | | | | | | | | | | |]; subst; try contradiction P;
    injection Eq as <-; apply constant_test.
Qed.

Lemma variant_faithful : forall i a x A, checked a x A ->
  faithful (VAlt i a) (VAlt i x) A.
Proof.
  intros * [_ Child] b y B r R Eq h Mem.
  destruct b as [ | | | | | | | | j v | | | | | | | | | | | | ]; try discriminate Eq.
  destruct (lies_of_alternative _ _ _ _ _ _ R) as (w & -> & Part).
  cbn [compared] in Eq. unfold kcompare. cbn [compare].
  destruct (Nat.eqb i j) in Eq |- *.
  - exact (Child _ _ _ _ Part Eq h Mem).
  - injection Eq as <-. apply constant_test.
Qed.

Theorem compared_objects : forall a x A, relates a x A -> faithful a x A.
Proof.
  apply (lies_nested points M faithful).
  - intros w H b y B r R Eq. destruct b; discriminate.
  - exact plain_faithful.
  - exact empty_faithful.
  - exact full_faithful.
  - intros * Ne _ Left. now apply object_faithful.
  - exact vector_faithful.
  - exact no_value_faithful.
  - exact optional_faithful.
  - intros t e f v w A H b y B r R Eq. destruct b; discriminate.
  - intros v w A H b y B r R Eq. destruct b; discriminate.
  - exact variant_faithful.
  - intros o k z rs t B N Ok Bal Depth H b y A r R Eq. destruct b; discriminate.
  - intros p q H b y B r R Eq. destruct b as [ | | | | | | | | | | | | [u|] | | | | | | | | ]; discriminate.
  - intros p q H b y B r R Eq. destruct b; discriminate.
  - intros p q i n H b y B r R Eq. destruct b; discriminate.
  - intros p q i H b y B r R Eq. destruct b; discriminate.
Qed.
End Testing.

Theorem compare_goal_holds : compare_goal.
Proof.
  intros points E h a b x y A B Left Right Good.
  destruct (compared a b) as [r|] eqn:Result; [|contradiction].
  exact (compared_objects E points (memory (blocks h)) a x A (stands_lies _ _ _ _ _ Left)
    b y B r (stands_lies _ _ _ _ _ Right) Result h eq_refl).
Qed.
