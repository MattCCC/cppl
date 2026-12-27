(* The copy is completed before old storage is released. Neither a
   destination inside a live block nor its old cells can be fresh. *)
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
  NativeUnrSpecialStores NativeUnrSpecialEnd NativeUnrSpecialCode NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialGive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

Lemma settled_enlarged : forall n h h' l o, numbered h -> settled_at h l o ->
  enlarged n h h' -> rested h h' -> settled_at h' l o.
Proof.
  intros n h h' l o Nu (F & U & O & V) En (Cl & Au & Le).
  split; [|exact (conj U (conj (outer_le _ _ _ Le O) V))].
  rewrite fetch_is in F |- *. destruct (kind l); cbn [heap_of] in F |- *.
  - now rewrite Au.
  - destruct (fetch_inv _ _ _ F V) as (g & x & G & Path).
    rewrite (fetch_open _ _ _ _ (eq_trans (enlarged_keeps _ _ _ _ En (proj2 Nu _ _ G)) G) V).
    exact Path.
  - now rewrite Cl.
Qed.

Lemma lies_enlarged : forall points n h h' v w A, numbered h ->
  lies points (memory (blocks h)) v w A -> enlarged n h h' ->
  lies points (memory (blocks h')) v w A.
Proof.
  intros points n h h' v w A Nu L En. eapply lies_frame; [|exact L].
  intros a InA. exact (enlarged_keeps _ _ _ _ En (proj2 (there_here _ _ _ _ _ L Nu a InA))).
Qed.

Lemma assigned_after_copy : forall points h h1 h' l o wo B n v w,
  numbered h -> settled_at h l wo -> lies points (memory (blocks h)) o wo B ->
  enlarged n h h1 -> rested h h1 ->
  lies points (memory (blocks h1)) v w (seq (next (blocks h)) n) ->
  replaces l w B h1 h' ->
  assigned points h l B n v h' (Normal (HLoc l)) /\ next (client h') = next (client h1).
Proof.
  intros points h h1 h' l o wo B n v w Nu (F & U & O & V) Old En R New (j & k & h2 & P & ->).
  split; [|exact (proj1 (proj2 (proj2 (putting_clocks _ _ _ _ _ P))))].
  split; [reflexivity|]. exists w, h1, h2. split; [exact En|]. split; [exact R|].
  split; [apply (put_at_is _ _ _ _ V); exists j; exact P|].
  split; [split; [reflexivity|]; split; [reflexivity|]; cbn [later without autos next]; lia|].
  split; [reflexivity|]. apply lies_stands. eapply lies_frame; [|exact New].
  intros a Fresh. change (lookup a (cleared B (memory (blocks h2))) = lookup a (memory (blocks h1))).
  assert (Outside : ~ In a B).
  { intros I0. pose proof (proj2 (there_here _ _ _ _ _ Old Nu a I0)). apply in_seq in Fresh. lia. }
  rewrite (lookup_cleared _ _ _ Outside).
  refine (putting_cells _ _ _ _ _ _ _ P V _ Fresh).
  destruct l as [p|p|p|l]; try exact I; [|discriminate U].
  rewrite fetch_is in F. destruct (fetch_inv _ _ _ F V) as (g & x & G & _).
  cbn [spot_place] in G. pose proof (proj2 Nu _ _ G). cbn [aside]. intros InRoot. apply in_seq in InRoot. lia.
Qed.

Lemma box_destination : forall wo p, alike wo (box_of p) ->
  exists gs, wo = VObj C_Box gs.
Proof.
  intros wo p Ak. destruct wo as [ | | |c gs| |? [?|]| | | | | | | | | | | | | | | ]; try (destruct Ak as [Bad _]; discriminate Bad).
  destruct Ak as [-> _]. now exists gs.
Qed.

Lemma gives_case : forall E c v w z,
  match gives E c v w with
  | Normal r => r = w /\ gives E c v z = Normal z
  | Thrown e => gives E c v z = Thrown e
  end.
Proof.
  intros E c v w z. unfold gives, NativeUnrBufferContracts.copy_gives.
  destruct (NativeUnrBufferContracts.copy_asks v); [|split; reflexivity].
  destruct (serve E c 0 (copy_needs v)); [reflexivity|].
  destruct (copying v); try reflexivity; split; reflexivity.
Qed.

(* The call to get has returned an lvalue. Construction in fresh storage
   is a separately clocked copy, and a throw releases that storage. *)
Lemma housed_copy : forall points E h a g v w A, numbered h ->
  lookup a (memory (blocks h)) = Some (Cell g w) ->
  is_object v -> lies points (memory (blocks h)) v w A ->
  copying v <> CopyMoved -> plain_tables v ->
  twp E kernel_special
    (b <- house vacant ;
     y <- unwinding (unhouse b) (obtain kernel_written kernel_shape false (HLoc (Slot (at_cell a)))) ;
     store false (Slot (at_cell b)) y ;; done (owner b))
    h (fun ns h' x =>
      ns = spelled E (next (client h)) v /\ rested h h' /\
      next (client h') = NativeUnrBufferContracts.copy_clock (next (client h)) v /\
      match x with
      | Normal r => r = owner (next (blocks h)) /\ gives E (next (client h)) v v = Normal v /\
          enlarged (S (List.length A)) h h' /\
          lies points (memory (blocks h')) (box v) (box_at (next (blocks h)))
            (seq (next (blocks h)) (S (List.length A)))
      | Thrown e => gives E (next (client h)) v v = Thrown e /\ restored h h'
      end).
Proof.
  intros points E h a g v w A Nu L Obj Rep C Plain.
  assert (En : enlarged 1 h (placed vacant h)).
  { split; [cbn [blocks next placed]; lia|]. exists [(next (blocks h),Cell 0 vacant)]. split; reflexivity. }
  assert (L1 : lookup a (memory (blocks (placed vacant h))) = Some (Cell g w)).
  { rewrite (enlarged_keeps _ _ _ _ En (proj2 Nu _ _ L)). exact L. }
  eapply twp_housed.
  - cbn [obtain]. eapply twp_have; [exact (settled_slot _ _ _ _ L1)|exact (lies_proper _ _ _ _ _ Rep C)|].
    exact (copy_does points E _ v w A (lies_enlarged _ _ _ _ _ _ _ Nu Rep En) (numbered_placed _ _ Nu) C Plain).
  - intros ns h1 [y|e] (Ns & R & Cl & z & G & H).
    + pose proof (gives_case E (next (client h)) v z v) as Result.
      change (Normal y = gives E (next (client h)) v z) in G.
      rewrite <- G in Result. destruct Result as [-> Done]. destruct H as [More New].
      destruct (housed_full h h1 _ z More) as (h2 & Put & More2 & E1 & E2 & _ & _ & Head & Tail).
      exists h2. split; [exact Put|]. split; [exact Ns|].
      split; [unfold rested; rewrite E1, E2; exact R|]. split; [rewrite E1; exact Cl|].
      split; [reflexivity|]. split; [exact Done|]. split; [exact More2|].
      apply (LBox points _ v z _ 0 _ Obj Head). eapply lies_frame; [|exact New].
      intros b InB. apply Tail. apply in_seq in InB. cbn [placed blocks next] in InB. lia.
    + pose proof (gives_case E (next (client h)) v z v) as Result.
      change (Thrown e = gives E (next (client h)) v z) in G.
      rewrite <- G in Result.
      destruct (housed_empty h h1 H) as (h2 & Drop & Rest & E1 & E2 & _).
      exists h2. split; [exact Drop|]. split; [exact Ns|].
      split; [unfold rested; rewrite E1, E2; exact R|]. split; [rewrite E1; exact Cl|].
      exact (conj Result Rest).
Qed.

Theorem box_assign_goal_holds : box_assign_goal.
Proof.
  intros points E h l m o wo B v w A c Sl Sm Diff Aside Old Source Alike Nd Nu C Plain.
  apply stands_lies in Old, Source.
  unfold member_run. rewrite code_12_eq. intros k K. unfold code_12. rewrite Diff.
  eapply reach_look; [exact Sl|]. eapply reach_look; [exact Sm|]. cbv beta iota.
  eapply reach_look; [exact Sm|].
  inversion Source as [|u Bad| |x y a g D Obj L Rep|d fs gs A0 Ne Dec Fields| | | | | | | | | | |]; subst;
    try contradiction Bad; try (contradiction Ne; reflexivity).
  - cbv beta iota delta [empty_box same_class Pos.eqb].
    eapply special_called; [reflexivity|exact (get_does E false of_any h m None Sm (or_introl eq_refl))|].
    intros ns h0 r (-> & -> & ->). cbn [lands reference app]. apply reach_here.
    exists h, (Thrown InvalidBoxFailure). split; [reflexivity|].
    split; [split; [split; [reflexivity|lia]|apply rested_refl]|]. split; [reflexivity|]. split; reflexivity.
  - cbv beta iota delta [box_at same_class Pos.eqb].
    eapply special_called; [reflexivity|exact (get_does E false of_any h m (Some (VPtr (Some (at_cell a))))
      Sm (or_intror (ex_intro _ _ eq_refl)))|].
    intros ns h0 r (-> & -> & ->). cbn [lands reference app].
    destruct (lies_object _ _ _ _ _ Obj Rep) as [Ty (d & fs & Form)].
    assert (Good : proper y = true) by (rewrite Form; reflexivity).
    unfold make_unique. eapply reach_have; [exact (settled_slot _ _ _ _ L)|exact Good|]. rewrite Ty.
    apply reach_request.
    + intros e Refused. apply reach_here. exists (ticked h), (Thrown e). split; [reflexivity|].
      split; [split; [split; [reflexivity|exact (Nat.le_refl _)]|exact (rested_refl h)]|].
      change (serve E c 0 [Object (object_type x)] = Some e) in Refused. rewrite Refused.
      split; [reflexivity|]. split; reflexivity.
    + intro Granted. change (copying (box x) <> CopyMoved) in C. rewrite (box_copying x Obj) in C.
      assert (Pl : plain_tables x) by exact (proj1 Plain).
      pose proof (housed_copy points E (ticked h) a g x y D Nu L Obj Rep C Pl) as Copy.
      apply (reach_twp E kernel_special _ _ _ _ _ _ _ (numbered_twp _ _ _ _ _ _ Copy Nu)).
      intros ns h1 [u|e] ((-> & R & Cl & H) & Nu1); cbn [lands].
      2: { destruct H as [Done Rest]. apply reach_here. exists h1, (Thrown e). split; [reflexivity|].
           rewrite app_nil_r. split; [exact (conj Rest R)|].
           change (serve E c 0 [Object (object_type x)] = None) in Granted. rewrite Granted.
           split; [reflexivity|]. change (gives E (S c) x x = Thrown e) in Done.
           rewrite Done. exact (conj eq_refl Cl). }
      destruct H as (-> & Done & En & New).
      destruct (box_destination _ (Some (VPtr (Some (at_cell a)))) Alike) as [gs ->].
      change (enlarged (S (List.length D)) h h1) in En.
      pose proof (lies_enlarged _ _ _ _ _ _ _ Nu Old En) as Prev.
      destruct (here_box _ _ E kernel_special _ _ _ Prev) as (p & -> & End).
      pose proof (settled_enlarged _ _ _ _ _ Nu Sl En R) as Sl1.
      pose proof (pointer_assigned E h1 (member_spot l F_own) p
        (Some (VPtr (Some (at_cell (next (blocks h)))))) B
        (settled_own _ _ p Sl1) (aside_member _ _ _ Aside) End Nd Nu1) as Put.
      apply (reach_twp E kernel_special _ _ _ _ _ _ _ Put).
      intros ns1 h' r (-> & -> & Repl). cbn [lands app].
      pose proof (replaces_member h1 l C_Box [(F_own,VUniq p)] F_own (VUniq p)
        (owner (next (blocks h))) [(F_own, owner (next (blocks h)))] B h' Sl1 eq_refl eq_refl Repl) as Whole.
      destruct (assigned_after_copy _ _ _ _ _ _ _ _ _ _ _ Nu Sl Old En R New Whole) as [As Clock].
      apply reach_here. exists h', (Normal (HLoc l)). split; [reflexivity|]. rewrite app_nil_r.
      split; [exact As|].
      change (serve E c 0 [Object (object_type x)] = None) in Granted. rewrite Granted.
      split; [reflexivity|]. change (gives E (S c) x x = Normal x) in Done. rewrite Done.
      split; [eexists; reflexivity|]. exact (eq_trans Clock Cl).
Qed.
