From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableProjection NativeUnrTableTree NativeUnrTableStored NativeUnrTableSites.
From CppL Require NativeCxxHeapLogic NativeCxxFrames NativeUnrTableSubtractRelease NativeUnrTableBuildOwner NativeUnrTableBuilder.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* One heap for all receivers, including the expressions in cache
   nodes. A returned expression carries its root until the receiving
   declaration installs it. No client rows are used to build a tree. *)
Record heap := Heap {
  headers : list (place * nat);
  space : state;
  calls : nat;
  claims : nat;
  outgoing : option tree
}.
Definition empty := Heap [] (State [] 0) 0 0 None.
Definition addresses (r : heap) p :=
  option_map snd (find (fun entry => same_place (fst entry) p) (headers r)).
Definition save (r : heap) (s : site) :=
  Heap (headers r) (node_store s) (call_number s) (claim_number s) (outgoing r).
Definition place_tree (r : heap) l t :=
  let n := next (space r) in
  let h := HStore (State [] 0) (State [] 0) (space r) (calls r) (claims r) in
  Heap ((l,n) :: headers r) (blocks (placed (table_object t) h))
    (calls r) (claims r) (outgoing r).
Definition install (r : heap) l := place_tree r l Leaf.
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Definition builder (r : heap) a :=
  let q := next (space r) in
  let h := HStore (State [] 0) (State [] 0) (space r) (calls r) (claims r) in
  (* Slot numbers agree with builder_tables_created. List order follows
     destruction of the members, last declaration first. *)
  Heap ((field a F_ranges_,S (S (S q))) :: (field a F_divisions_,q) ::
        (field a F_values_,S (S q)) :: (field a F_variables_,S q) :: headers r)
    (blocks (Nat.iter 4 (placed (table_object Leaf)) h)) (calls r) (claims r) (outgoing r).

Fixpoint expression (p : place) v : option (place * bool) :=
  match v with
  | VExp _ _ true w | VOpt _ (Some w) => expression (extend 0 p PSome) w
  | VObj c ((f,VMap _ _ _ rows) :: _) =>
    if Pos.eqb c C_Expression && Pos.eqb f F_terms
    then Some (NativeCxxValue.member p f,match rows with [] => true | _ => false end)
    else None
  | _ => None end.

Definition vacate (r : heap) l :=
  match addresses r l with
  | Some q =>
    let B := space r in
    match read_table (memory B) q with
    | Some t =>
      Heap (filter (fun entry => negb (same_place (fst entry) l)) (headers r))
        (State (NativeCxxHeapLogic.drop q (memory B)) (next B)) (calls r) (claims r) (Some t)
    | None => r end
  | None => r end.
(* moved_from marks class objects VMoved. Inspect the old header at
   the path being written, including enclosing optional/expected values. *)
Fixpoint moved (r : heap) p v :=
  match v with
  | VExp _ _ true w | VOpt _ (Some w) => moved r (extend 0 p PSome) w
  | VMoved => vacate r (NativeCxxValue.member p F_terms)
  | _ => r end.

Definition take_tree (r : heap) l clear :=
  match outgoing r with
  | Some t => place_tree (Heap (headers r) (space r) (calls r) (claims r) None) l t
  | None => if clear : bool then install r l else r end.
Definition begin_cell (r : heap) a v :=
  match expression (at_cell a) v with
  | Some (p,clear) => take_tree r p clear
  | None =>
    match v with
    | VObj c _ => if Pos.eqb c C_Builder then builder r a else r
    | VMap _ _ _ [] => install r (at_cell a)
    | _ => r end end.

(* Values own an additional table in the mapped object. Destruction
   visits the right and left subtrees before the row and its owner. *)
Fixpoint clear_values (t : tree) M :=
  match t with
  | Leaf => M
  | Branch l a _ v _ r =>
    let N := clear_values l (clear_values r M) in
    let B := match v with
      | VObj _ ((_,VMap _ _ _ [(owner,VUnit)]) :: _) =>
        match read_nodes N (List.length N) None owner with
        | Some terms => NativeKernelOrderedTable.dropped terms N
        | None => N end
      | _ => N end in
    NativeCxxHeapLogic.drop a B end.
Definition reclaim a (M : list (nat * cell)) (entry : place * nat) :=
  let '(p,q) := entry in
  if Nat.eqb (root p) a then
    match read_table M q with
    | Some t =>
      let N := if same_place p (field a F_values_) then clear_values t M
               else NativeKernelOrderedTable.dropped t M in
      NativeCxxHeapLogic.drop q N
    | None => M end
  else M.
Definition end_cell (r : heap) a :=
  let B := space r in
  Heap (filter (fun entry => negb (Nat.eqb (root (fst entry)) a)) (headers r))
    (State (fold_left (reclaim a) (headers r) (memory B)) (next B)) (calls r) (claims r) (outgoing r).

Lemma placed_at : forall r l t,
  addresses (place_tree r l t) l = Some (next (space r)).
Proof.
  intros. unfold addresses. cbn [place_tree headers find fst].
  now rewrite (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl).
Qed.

Lemma ends_at : forall r a p, root p = a -> addresses (end_cell r a) p = None.
Proof.
  intros r a p Root. unfold addresses. cbn [end_cell headers].
  destruct (find _ _) as [[l q]|] eqn:Found;[|reflexivity].
  apply find_some in Found as [In Eq]. apply filter_In in In as [_ Keep].
  cbn [fst] in Keep,Eq. unfold same_place in Eq.
  apply andb_true_iff in Eq as [Equal _]. rewrite <- Root,Equal in Keep. discriminate.
Qed.

Lemma builder_addresses : forall a pc pl q first count,
  let v := NativeUnrTableBuilder.empty_builder pc pl q first count in
  let r := begin_cell empty a v in
  addresses r (field a F_divisions_) = Some 0 /\ addresses r (field a F_variables_) = Some 1 /\
  addresses r (field a F_values_) = Some 2 /\ addresses r (field a F_ranges_) = Some 3 /\
  space r = blocks (Nat.iter 4 (placed (table_object Leaf)) (NativeUnrTableBuilder.header_storage (S a))).
Proof.
  intros. unfold r. change (begin_cell empty a v) with (builder empty a).
  unfold addresses. cbn [builder headers find fst NativeCxxValue.member at_cell same_place root].
  unfold same_place. cbn [root NativeCxxValue.member at_cell]. rewrite Nat.eqb_refl. repeat split.
Qed.

Lemma spares_others : forall entries a, Forall (fun entry : place * nat => root (fst entry) <> a) entries ->
  filter (fun entry => negb (Nat.eqb (root (fst entry)) a)) entries = entries /\
  (forall M, fold_left (reclaim a) entries M = M) /\
  forall l, root l = a -> filter (fun e => negb (same_place (fst e) l)) entries = entries.
Proof.
  intros * Others. induction Others as [|[p q] rest Other Rem (Keep & Skip & Away)].
  - repeat split;reflexivity.
  - change (root p <> a) in Other. apply Nat.eqb_neq in Other.
    split;[cbn [filter fst];now rewrite Other,Keep|]. split.
    + intro M. cbn [fold_left reclaim]. rewrite Other. apply Skip.
    + intros l Root. assert (Diff : same_place p l = false).
      { unfold same_place. now rewrite Root,Other. }
      cbn [filter fst]. now rewrite Diff,(Away l Root).
Qed.

(* Move the very header returned from subtraction into the caller's
   expected<Expression,...>. The transfer and installation are steps
   of the existing special-member machine, even across a scope exit. *)
Theorem difference_received : forall E h q t keys rs z a b rest,
  let l := field a F_terms in let dest := NativeCxxValue.member (extend 0 (at_cell b) PSome) F_terms in
  let before := Heap ((l,q) :: rest) (blocks h) (operation h) (asked h) None in
  let ex := enc_expression rs z in
  let after := begin_cell (end_cell (moved before (at_cell a) (moved_from ex)) a) b
    (VExp (RClass C_Expression) (RClass C_CoreError) true ex) in
  Forall (fun entry => root (fst entry) <> a) rest ->
  natural_table T_terms h q 0 t keys -> NativeUnrTableSubtractRelease.transferred E h q t rs z ->
  NativeUnrTableBuildOwner.difference_installed E h q t z /\
  addresses after dest = Some (next (blocks h)) /\
  space after = blocks (NativeUnrTableBuildOwner.difference_store h q t) /\
  outgoing after = None.
Proof.
  intros * Others Table Moved.
  destruct (NativeUnrTableBuildOwner.install_difference _ _ _ _ _ _ _ Table Moved) as (Installed & Held & Low).
  split;[exact Installed|].
  destruct (spares_others _ _ Others) as (Keep & Skip & Away).
  assert (Addr : addresses before l = Some q).
  { unfold addresses. cbn [before headers find fst].
    now rewrite (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl). }
  pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))) as Root.
  change (moved before (at_cell a) (moved_from ex)) with (vacate before l) in after.
  unfold after,vacate. rewrite Addr. cbn [before space]. rewrite Root.
  cbn [before headers filter fst]. rewrite (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl),(Away l eq_refl).
  unfold end_cell. cbn [negb headers space]. rewrite Keep,Skip.
  split;[|split;reflexivity].
  change (addresses (place_tree (Heap rest (blocks (NativeUnrTableSubtractRelease.shed_header q h))
    (operation h) (asked h) None) dest t) dest = Some (next (blocks h))).
  rewrite placed_at. repeat split.
Qed.

Theorem terms_released : forall E h q t keys rs result a p rest transfer,
  let r := Heap ((p,q) :: rest) (blocks h) (operation h) (asked h) transfer in
  let cleared := NativeCxxHeapLogic.drop q (NativeKernelOrderedTable.dropped t (memory (blocks h))) in
  root p = a -> same_place p (field a F_values_) = false ->
  Forall (fun entry => root (fst entry) <> a) rest ->
  natural_table T_terms h q 0 t keys -> holds_terms (memory (blocks h)) t rs ->
  NativeUnrTableSubtractRelease.released E h q t result /\
  end_cell r a = Heap rest (State cleared (next (blocks h))) (operation h) (asked h) transfer.
Proof.
  intros * Root Terms Others Table Held.
  split;[exact (NativeUnrTableSubtractRelease.release_result _ _ _ _ _ _ _ Table Held)|].
  destruct (spares_others _ _ Others) as (Keep & Skip & _).
  assert (At : Nat.eqb (root p) a = true) by now apply Nat.eqb_eq.
  unfold end_cell. cbn [r headers space filter fst fold_left reclaim].
  rewrite At,Keep,Skip,(read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))),Terms. reflexivity.
Qed.
