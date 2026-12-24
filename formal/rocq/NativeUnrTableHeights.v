(* height, refresh and balance of ordered_table.hpp on the table machine.

   Purpose: the three contracts NativeUnrTableGoals states of the members
   that keep the recorded heights (code_108, code_109, code_110), proved by
   stepping the programs computed from the text; and, for these and the later
   members, the rules of the operations of the text on integers, on owners
   and pointers of nodes and on the arms of a conditional, with the tactic
   `walk` that applies them on stores whose storage is written with `put`.

   Premises: none beyond those of the goals. For height the owner is read
   where no record is kept and the recorded height is in the range of `int`;
   for refresh and balance the node lies in its cell, its two subtrees in
   storage and their heights are below 2^30. `refresh_wide` is `refresh_goal`
   for heights up to 2^31 - 2, which the rotations need: the node moved down
   has the height 1 + max of two heights below 2^30.

   Place under M7: row `library-primitives`, OrderedTable. These are
   called by rotate_left, rotate_right, rebalance and clone
   (NativeUnrTableRotate, NativeUnrTableRebalance, NativeUnrTableClone). *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals.
From CppL Require NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Integers of the type `int`. *)
Lemma arith_gt_i32 : forall x y, in_kind (KI 32) x = true -> in_kind (KI 32) y = true ->
  arith BGt (KI 32) x (KI 32) y = Some (KBool, Z.b2z (Z.ltb y x)).
Proof. intros x y Hx Hy. exact (arith_compares BGt (KI 32) x (KI 32) y (KI 32) (Z.ltb y x) eq_refl Hx Hy eq_refl). Qed.
Lemma arith_lt_i32 : forall x y, in_kind (KI 32) x = true -> in_kind (KI 32) y = true ->
  arith BLt (KI 32) x (KI 32) y = Some (KBool, Z.b2z (Z.ltb x y)).
Proof. intros x y Hx Hy. exact (arith_compares BLt (KI 32) x (KI 32) y (KI 32) (Z.ltb x y) eq_refl Hx Hy eq_refl). Qed.
Lemma arith_add_i32 : forall x y, in_kind (KI 32) x = true -> in_kind (KI 32) y = true ->
  in_kind (KI 32) (x + y) = true -> arith BAdd (KI 32) x (KI 32) y = Some (KI 32, (x + y)%Z).
Proof.
  intros x y Hx Hy Hz. apply (arith_exact BAdd (KI 32) x (KI 32) y (KI 32) (x + y)%Z eq_refl Hx Hy eq_refl Hz).
  intros D. discriminate D.
Qed.
Lemma arith_sub_i32 : forall x y, in_kind (KI 32) x = true -> in_kind (KI 32) y = true ->
  in_kind (KI 32) (x - y) = true -> arith BSub (KI 32) x (KI 32) y = Some (KI 32, (x - y)%Z).
Proof.
  intros x y Hx Hy Hz. apply (arith_exact BSub (KI 32) x (KI 32) y (KI 32) (x - y)%Z eq_refl Hx Hy eq_refl Hz).
  intros D. discriminate D.
Qed.

(* ------------------------------------------------------------------------ *)
(* Stores written out. *)
Lemma slot_assigns : forall C A B m op q p w B', assign false B p w = Some B' ->
  spot_assign false (HStore C A (State B m) op q) (Slot p) w = Some (HStore C A (State B' m) op q).
Proof. intros C A B m op q p w B' H. cbn [spot_assign blocks memory next client autos operation asked]. rewrite H. reflexivity. Qed.
Lemma auto_assigns : forall C A n B op q p w A', assign false A p w = Some A' ->
  spot_assign false (HStore C (State A n) B op q) (Auto p) w = Some (HStore C (State A' n) B op q).
Proof. intros C A n B op q p w A' H. cbn [spot_assign blocks memory next client autos operation asked]. rewrite H. reflexivity. Qed.
(* The store a member leaves that keeps everything but the storage. *)
Lemma kept_store : forall h h' B', kept h h' -> next (blocks h') = next (blocks h) -> memory (blocks h') = B' ->
  exists n', next (autos h) <= n' /\
    h' = HStore (client h) (State (memory (autos h)) n') (State B' (next (blocks h))) (operation h) (asked h).
Proof.
  intros h [C' [A' n'] [B1 m'] op' q'] B' (Hc & Ho & Hq & Hm & Hn) Hx Hb. cbn in *. subst.
  exists n'. split; [exact Hn | reflexivity].
Qed.

(* The same when the storage it leaves is known only by what holds of it. *)
Lemma kept_stores : forall h h', kept h h' -> next (blocks h') = next (blocks h) ->
  exists n' B', next (autos h) <= n' /\
    h' = HStore (client h) (State (memory (autos h)) n') (State B' (next (blocks h))) (operation h) (asked h).
Proof.
  intros h [C' [A' n'] [B1 m'] op' q'] (Hc & Ho & Hq & Hm & Hn) Hx. cbn in *. subst.
  exists n', B1. split; [exact Hn | reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* What the operations of the text are on integers, on owners and pointers
   of nodes and on the arms of a conditional. *)
Section Steps.
Variable E : platform.
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.
Variable F : shape.
Variable L : sym -> option (list (sym * rty * option value)).
Variable batch : bool.

(* The arm of a conditional that is taken as it is, and the glvalue arm of a
   prvalue conditional, which is copied. *)
Lemma reach_arm_plain : forall rule copy (m : tprog hrv) k K h (R : list note -> tconfig -> Prop),
  rule = ArmSame -> copy = CopyNone ->
  reach E enter (TRunning (m k) K h) R -> reach E enter (TRunning (take_arm F batch rule copy m k) K h) R.
Proof. intros rule copy m k K h R -> ->. exact (fun H => H). Qed.
Lemma reach_arm_copied : forall rule copy (m : tprog hrv) k K h (R : list note -> tconfig -> Prop),
  rule = ArmSame -> copy = CopyValue ->
  reach E enter (TRunning (m (fun r => obtain F batch r (fun v => k (HVal v)))) K h) R ->
  reach E enter (TRunning (take_arm F batch rule copy m k) K h) R.
Proof. intros rule copy m k K h R -> ->. exact (fun H => H). Qed.

(* An integer read from an object: its copy asks for nothing. *)
Lemma reach_obtain_int : forall l c z k K h (R : list note -> tconfig -> Prop), spot_fetch h l = Some (VInt c z) ->
  reach E enter (TRunning (k (VInt c z)) K h) (fun ns => R (looked l (VInt c z) ++ ns)) ->
  reach E enter (TRunning (obtain F batch (HLoc l) k) K h) R.
Proof.
  intros l c z k K h R Fe H. cbv beta iota delta [obtain sequel load].
  eapply reach_load; [exact Fe | reflexivity |]. unfold copy. destruct batch; exact H.
Qed.
(* An `int` from an integer that is a value of `int`. *)
Lemma reach_into_i32 : forall c z k K h (R : list note -> tconfig -> Prop), in_kind (KI 32) z = true ->
  reach E enter (TRunning (k (VInt (KI 32) z)) K h) R ->
  reach E enter (TRunning (into_own F L batch (RInt (KI 32)) (HVal (VInt c z)) k) K h) R.
Proof.
  intros c z k K h R In H. change (reach E enter (TRunning (k (VInt (KI 32) (convert (KI 32) z))) K h) R).
  rewrite (convert_in_kind _ _ In). exact H.
Qed.
(* A local object that is an integer. *)
Lemma reach_local_int : forall A c z (m : spot -> tprog A) (k : A -> tcommand) K h (R : list note -> tconfig -> Prop),
  reach E enter (TRunning (TBegin (VInt c z) (fun p => m (Auto p) (fun a => TLeave (k a)))) K h) R ->
  reach E enter (TRunning (local (VInt c z) m k) K h) R.
Proof. intros A c z m k K h R H. exact H. Qed.
(* Arithmetic and comparison of two integers. *)
Lemma reach_combine_ints : forall op c x d y e z k K h (R : list note -> tconfig -> Prop),
  match op with BEq | BNe | BSpaceship | BLogAnd | BLogOr => False | _ => True end ->
  arith op c x d y = Some (e, z) ->
  reach E enter (TRunning (k (VInt e z)) K h) R -> reach E enter (TRunning (combine op (VInt c x) (VInt d y) k) K h) R.
Proof.
  intros op c x d y e z k K h R Hop Ar H.
  destruct op; try contradiction; cbv beta iota delta [combine binary]; rewrite Ar; exact H.
Qed.
(* An `int` assigned to an `int`. *)
Lemma reach_assign_i32 : forall l z0 c z k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h l = Some (VInt (KI 32) z0) -> in_kind (KI 32) z = true ->
  spot_assign false h l (VInt (KI 32) z) = Some h' ->
  reach E enter (TRunning (k (HLoc l)) K h')
    (fun ns => R (peeked l (VInt (KI 32) z0) ++ peeked l (VInt (KI 32) z0) ++ wrote false l (VInt (KI 32) z) ++ ns)) ->
  reach E enter (TRunning (assign_to F L batch l (HVal (VInt c z)) k) K h) R.
Proof.
  intros l z0 c z k K h h' R Fe In As H.
  cbv beta iota delta [assign_to sequel obtain_own done peek].
  eapply reach_peek; [exact Fe|].
  cbv beta iota delta [store_converted sequel peek].
  eapply reach_peek; [exact Fe|].
  cbv beta iota delta [adapt given done store sequel is_scalar negb].
  rewrite (convert_in_kind _ _ In).
  eapply reach_write; [exact As|]. exact H.
Qed.

(* An owner moved out of an object into a new object of the function. *)
Lemma reach_into_owner_move : forall l o k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h l = Some (VUniq o) -> spot_assign false h l (VUniq None) = Some h' ->
  reach E enter (TRunning (k (VUniq o)) K h') (fun ns => R (looked l (VUniq o) ++ wrote false l (VUniq None) ++ ns)) ->
  reach E enter (TRunning (into_own F L batch RAny (HMove l) k) K h) R.
Proof.
  intros l o k K h h' R Fe As H. cbv beta iota delta [into_own sequel obtain_own load].
  eapply reach_load; [exact Fe | reflexivity |]. cbv beta iota delta [store sequel done].
  eapply reach_write; [exact As|]. exact H.
Qed.
(* An owner moved out of an object into an object of the function that is
   declared an owner of a node. *)
Lemma reach_into_unique_move : forall u l o k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h l = Some (VUniq o) -> spot_assign false h l (VUniq None) = Some h' ->
  reach E enter (TRunning (k (VUniq o)) K h') (fun ns => R (looked l (VUniq o) ++ wrote false l (VUniq None) ++ ns)) ->
  reach E enter (TRunning (into_own F L batch (RUniq u) (HMove l) k) K h) R.
Proof.
  intros u l o k K h h' R Fe As H. cbv beta iota delta [into_own sequel obtain_own load].
  eapply reach_load; [exact Fe | reflexivity |]. cbv beta iota delta [store sequel done].
  eapply reach_write; [exact As|]. exact H.
Qed.
(* An owner that is a value already. *)
Lemma reach_into_owner_value : forall o k K h (R : list note -> tconfig -> Prop),
  reach E enter (TRunning (k (VUniq o)) K h) R ->
  reach E enter (TRunning (into_own F L batch RAny (HVal (VUniq o)) k) K h) R.
Proof. intros o k K h R H. exact H. Qed.
(* A local object that owns a node: what it owns ends on both ways out of
   its scope. *)
Lemma reach_local_owner : forall A o (m : spot -> tprog A) (k : A -> tcommand) K h (R : list note -> tconfig -> Prop),
  reach E enter (TRunning (TBegin (VUniq o) (fun p =>
     TEnter (TCleanup (TPeek (Auto p) (fun w => TDelete w TResume)))
       (m (Auto p) (fun a => TLeave (TPeek (Auto p) (fun w => TDelete w (TLeave (k a)))))))) K h) R ->
  reach E enter (TRunning (local (VUniq o) m k) K h) R.
Proof. intros A o m k K h R H. exact H. Qed.
(* A pointer read from an object, for an object of the function. *)
Lemma reach_obtain_own_pointer : forall l p k K h (R : list note -> tconfig -> Prop), spot_fetch h l = Some (VPtr p) ->
  reach E enter (TRunning (k (VPtr p)) K h) (fun ns => R (looked l (VPtr p) ++ ns)) ->
  reach E enter (TRunning (obtain_own F batch (HLoc l) k) K h) R.
Proof.
  intros l p k K h R Fe H. cbv beta iota delta [obtain_own sequel load].
  eapply reach_load; [exact Fe | reflexivity |]. destruct batch; exact H.
Qed.
(* A pointer read from an object and assigned to a pointer. *)
Lemma reach_assign_pointer_loc : forall l l' p0 p k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h l' = Some (VPtr p) -> spot_fetch h l = Some (VPtr p0) -> spot_assign false h l (VPtr p) = Some h' ->
  reach E enter (TRunning (k (HLoc l)) K h')
    (fun ns => R (looked l' (VPtr p) ++ peeked l (VPtr p0) ++ peeked l (VPtr p0) ++ wrote false l (VPtr p) ++ ns)) ->
  reach E enter (TRunning (assign_to F L batch l (HLoc l') k) K h) R.
Proof.
  intros l l' p0 p k K h h' R Fe' Fe As H.
  unfold assign_to, sequel. eapply reach_obtain_own_pointer; [exact Fe'|].
  cbv beta iota delta [peek]. eapply reach_peek; [exact Fe|].
  cbv beta iota delta [store_converted sequel peek]. eapply reach_peek; [exact Fe|].
  cbv beta iota delta [adapt given done store sequel is_scalar negb].
  eapply reach_write; [exact As|]. exact H.
Qed.
(* -1, as the text writes it. *)
Lemma reach_minus_one : forall k K h (R : list note -> tconfig -> Prop),
  reach E enter (TRunning (k (VInt (KI 32) (-1))) K h) R ->
  reach E enter (TRunning (unary UNeg (VInt (KI 32) 1) k) K h) R.
Proof. intros k K h R H. exact H. Qed.
(* An owner moved out of an object into an owner that holds nothing. *)
Lemma reach_assign_owner_move : forall l l' o k K h h1 h2 (R : list note -> tconfig -> Prop),
  spot_fetch h l' = Some (VUniq o) -> spot_assign false h l' (VUniq None) = Some h1 ->
  spot_fetch h1 l = Some (VUniq None) -> spot_assign false h1 l (VUniq o) = Some h2 ->
  reach E enter (TRunning (k (HLoc l)) K h2)
    (fun ns => R (looked l' (VUniq o) ++ wrote false l' (VUniq None) ++ peeked l (VUniq None) ++
                  wrote false l (VUniq o) ++ ns)) ->
  reach E enter (TRunning (assign_to F L batch l (HMove l') k) K h) R.
Proof.
  intros l l' o k K h h1 h2 R Fe' As' Fe As H.
  cbv beta iota delta [assign_to sequel obtain_own load].
  eapply reach_load; [exact Fe' | reflexivity |]. cbv beta iota delta [store sequel done].
  eapply reach_write; [exact As'|]. cbv beta iota delta [peek].
  eapply reach_peek; [exact Fe|]. cbv beta iota delta [store delete sequel done].
  eapply reach_write; [exact As|]. apply reach_delete_null. exact H.
Qed.
(* The same for the owner of a tree that is not known to be empty or not. *)
Lemma reach_assign_tree_move : forall l l' t k K h h1 h2 (R : list note -> tconfig -> Prop),
  spot_fetch h l' = Some (owner_of t) -> spot_assign false h l' (VUniq None) = Some h1 ->
  spot_fetch h1 l = Some (VUniq None) -> spot_assign false h1 l (owner_of t) = Some h2 ->
  reach E enter (TRunning (k (HLoc l)) K h2)
    (fun ns => R (looked l' (owner_of t) ++ wrote false l' (VUniq None) ++ peeked l (VUniq None) ++
                  wrote false l (owner_of t) ++ ns)) ->
  reach E enter (TRunning (assign_to F L batch l (HMove l') k) K h) R.
Proof.
  intros l l' t k K h h1 h2 R. destruct t as [|tl a kk v hh tr].
  - exact (reach_assign_owner_move l l' None k K h h1 h2 R).
  - exact (reach_assign_owner_move l l' (Some (VPtr (Some (at_cell a)))) k K h h1 h2 R).
Qed.
(* An owner that is a value, assigned to an owner that holds nothing. *)
Lemma reach_assign_owner_value : forall l o k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h l = Some (VUniq None) -> spot_assign false h l (VUniq o) = Some h' ->
  reach E enter (TRunning (k (HLoc l)) K h') (fun ns => R (peeked l (VUniq None) ++ wrote false l (VUniq o) ++ ns)) ->
  reach E enter (TRunning (assign_to F L batch l (HVal (VUniq o)) k) K h) R.
Proof.
  intros l o k K h h' R Fe As H.
  cbv beta iota delta [assign_to sequel obtain_own done peek].
  eapply reach_peek; [exact Fe|]. cbv beta iota delta [store delete sequel done].
  eapply reach_write; [exact As|]. apply reach_delete_null. exact H.
Qed.
End Steps.

(* ------------------------------------------------------------------------ *)
(* Tactics. `walk` steps the machine as NativeUnrTableTree.go does, with the
   rules above, on stores whose storage is a memory written with `put`. *)
Ltac looks := first
  [ eassumption
  | apply lookup_cons_eq
  | (rewrite lookup_cons_ne by lia; looks)
  | (rewrite lookup_put_other by lia; looks)
  | (eapply lookup_put_same; looks) ].
Ltac fetch_path2 := first
  [ eassumption
  | apply NativeUnrBufferLogic.fetch_auto_top
  | (apply NativeUnrBufferLogic.fetch_auto_next; [lia | fetch_path2])
  | (eapply fetch_holder; [looks | assumption])
  | (eapply fetch_cell; looks)
  | (eapply fetch_member; [fetch_path2 | reflexivity]) ].
Ltac fetches2 := cbn [spot_fetch member_spot client autos blocks memory]; fetch_path2.
Ltac assign_path := first
  [ apply assign_cell_here
  | (apply assign_cons_other; [assign_path | cbn [root at_cell]; lia])
  | (eapply assign_holder; [looks | assumption])
  | (eapply assign_field_put; [looks | reflexivity])
  | (eapply assign_cell_put; looks) ].
Ltac assigns2 := cbn [member_spot]; first [apply slot_assigns | apply auto_assigns]; assign_path.
Ltac arm := first
  [ eapply reach_arm_plain; [lazy; reflexivity | lazy; reflexivity |]
  | eapply reach_arm_copied; [lazy; reflexivity | lazy; reflexivity |] ].
Ltac i32 := apply in_i32; cbn [depth] in *; unfold refreshed in *; lia.
(* A later module adds rules of its own here. *)
Ltac extra1 := fail.
Ltac base1 :=
  lazymatch goal with
  | |- reach _ _ (TRunning ?c ?K _) _ =>
      lazymatch c with
      | TLoad _ _ => eapply reach_load; [fetches2 | proper_value |]
      | TPeek _ _ => eapply reach_peek; [fetches2 |]
      | TWrite _ _ _ _ => eapply reach_write; [assigns2 |]
      | TDelete (VUniq None) _ => apply reach_delete_null
      | unary UNeg (VInt (KI 32) 1%Z) _ => apply reach_minus_one
      | take_arm _ _ _ _ _ _ => arm
      | obtain _ _ (HLoc _) _ => eapply reach_obtain_int; [fetches2 |]
      | into_own _ _ _ (RInt (KI 32)) (HVal (VInt _ _)) _ => apply reach_into_i32; [i32 |]
      | into_own _ _ _ RAny (HMove _) _ => eapply reach_into_owner_move; [fetches2 | assigns2 |]
      | into_own _ _ _ (RUniq _) (HMove _) _ => eapply reach_into_unique_move; [fetches2 | assigns2 |]
      | into_own _ _ _ RAny (HVal (VUniq _)) _ => apply reach_into_owner_value
      | into_own _ _ _ RPtr (HLoc _) _ => eapply reach_into_pointer_loc; [fetches2 |]
      | into_own _ _ _ RPtr (HMove _) _ => eapply reach_into_pointer_move; [fetches2 |]
      | local (VInt _ _) _ _ => apply reach_local_int
      | local (VUniq _) _ _ => apply reach_local_owner
      | combine BGt (VInt (KI 32) _) (VInt (KI 32) _) _ =>
          eapply reach_combine_ints; [exact I | apply arith_gt_i32; i32 |]
      | combine BLt (VInt (KI 32) _) (VInt (KI 32) _) _ =>
          eapply reach_combine_ints; [exact I | apply arith_lt_i32; i32 |]
      | combine BAdd (VInt (KI 32) _) (VInt (KI 32) _) _ =>
          eapply reach_combine_ints; [exact I | apply arith_add_i32; i32 |]
      | combine BSub (VInt (KI 32) _) (VInt (KI 32) _) _ =>
          eapply reach_combine_ints; [exact I | apply arith_sub_i32; i32 |]
      | assign_to _ _ _ _ (HVal (VInt _ _)) _ => eapply reach_assign_i32; [fetches2 | i32 | assigns2 |]
      | assign_to _ _ _ _ (HVal (VPtr _)) _ => eapply reach_assign_pointer; [fetches2 | assigns2 |]
      | assign_to _ _ _ _ (HLoc _) _ => eapply reach_assign_pointer_loc; [fetches2 | fetches2 | assigns2 |]
      | assign_to _ _ _ _ (HMove _) _ =>
          first [ eapply reach_assign_owner_move; [fetches2 | assigns2 | fetches2 | assigns2 |]
                | eapply reach_assign_tree_move; [fetches2 | assigns2 | fetches2 | assigns2 |] ]
      | assign_to _ _ _ _ (HVal (VUniq _)) _ => eapply reach_assign_owner_value; [fetches2 | assigns2 |]
      end
  end.
Ltac more1 := first [ extra1 | base1 ]; tidy.
Ltac walk := repeat first
  [ more1 | go1 | progress (cbv beta iota delta [owner]) | progress (cbn [owner_of]) | progress (cbn [Z.eqb negb Z.b2z]) ].
(* The program of a member, opened. *)
Ltac begin := open; cbn [member_spot].
(* The record of a read through a spot that is not marked. *)
Ltac unseen U := unfold looked; rewrite ?U; tidy.
(* After a call that keeps everything but the storage: the store written out. *)
Ltac settle Kept Nx Mem :=
  let n1 := fresh "n" in let Le := fresh "Le" in
  destruct (kept_store _ _ _ Kept Nx Mem) as (n1 & Le & ->); clear Kept Nx Mem;
  cbn [client autos memory next blocks operation asked] in *; tidy.
Ltac settles Kept Nx :=
  let n1 := fresh "n" in let M1 := fresh "M" in let Le := fresh "Le" in
  destruct (kept_stores _ _ Kept Nx) as (n1 & M1 & Le & ->); clear Kept Nx;
  cbn [client autos memory next blocks operation asked] in *; tidy.

(* ------------------------------------------------------------------------ *)
(* height(n). *)
Theorem height_goal_holds : height_goal.
Proof.
  intros E batch T [C [A n] [B m] op q] l t parent Fe Unseen N D k K.
  cbn [blocks memory] in N. unfold code_108. begin.
  destruct t as [|tl a kk v hh tr]; cbn [owner_of depth nodes_in] in *.
  - walk. unseen Unseen. returns. auto.
  - destruct N as [[g La] [Nl Nr]]. walk. unseen Unseen. returns. auto.
Qed.

(* refresh(n), for heights that leave room for one more. *)
Lemma refresh_wide : forall (E : platform) batch T h a g k v l r p hh,
  let M := memory (blocks h) in
  lookup a M = Some (Cell g (node k v l r p hh)) -> nodes_in M (Some a) l -> nodes_in M (Some a) r ->
  (0 <= depth l < 2 ^ 31 - 1)%Z -> (0 <= depth r < 2 ^ 31 - 1)%Z ->
  twp E kernel_table (code_109 batch T (kernel_ops batch T) (Slot (at_cell a))) h
    (fun ns h' x => ns = [] /\ x = Normal (HVal VUnit) /\ kept h h' /\ next (blocks h') = next (blocks h) /\
       memory (blocks h') = put a (node k v l r p (refreshed l r)) M).
Proof.
  intros E batch T [C [A n] [B m] op q] a g kk v tl tr p hh M La Nl Nr Dl Dr k K.
  subst M. cbn [blocks memory] in *. unfold code_109. begin. walk.
  eapply reach_called; [apply enters_108
    | apply (height_goal_holds E batch T _ _ tl (Some a)); [fetches2 | reflexivity | exact Nl | lia]
    | intros ns h' x (-> & -> & ->)].
  tidy. walk.
  eapply reach_called; [apply enters_108
    | apply (height_goal_holds E batch T _ _ tr (Some a)); [fetches2 | reflexivity | exact Nr | lia]
    | intros ns h' x (-> & -> & ->)].
  tidy. walk.
  destruct (Z.ltb_spec (depth tr) (depth tl)) as [Gt|Le]; walk.
  all: returns; split; [reflexivity|]; split; [reflexivity|].
  all: split; [repeat split; cbn [autos next]; lia|]; split; [reflexivity|].
  all: cbn [blocks memory]; unfold node, refreshed; repeat f_equal; lia.
Qed.
Theorem refresh_goal_holds : refresh_goal.
Proof.
  intros E batch T h a g k v l r p hh M La Nl Nr Dl Dr.
  apply (refresh_wide E batch T h a g k v l r p hh La Nl Nr); lia.
Qed.

(* balance(n). *)
Theorem balance_goal_holds : balance_goal.
Proof.
  intros E batch T [C [A n] [B m] op q] a g kk v tl tr p hh M La Nl Nr Dl Dr k K.
  subst M. cbn [blocks memory] in *. unfold code_110. begin. walk.
  eapply reach_called; [apply enters_108
    | apply (height_goal_holds E batch T _ _ tl (Some a)); [fetches2 | reflexivity | exact Nl | lia]
    | intros ns h' x (-> & -> & ->)].
  tidy. walk.
  eapply reach_called; [apply enters_108
    | apply (height_goal_holds E batch T _ _ tr (Some a)); [fetches2 | reflexivity | exact Nr | lia]
    | intros ns h' x (-> & -> & ->)].
  tidy. walk.
  returns. split; [reflexivity|]. split; [apply aged_refl | reflexivity].
Qed.
