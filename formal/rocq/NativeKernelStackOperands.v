(* Validate a pair of whole borrowed expressions without extracting
   them from the caller image or arranging them in argument order. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelLinearState NativeKernelCallerLifetime
  NativeKernelExpressionRead NativeKernelExpressionScan NativeKernelExpressionImage
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelStackOwners.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition borrowed_row V p :=
  match path p, fetch V p with
  | [],Some v => ordered_expression v
  | _,_ => None
  end.

Definition borrowed_at V p R x :=
  path p = [] /\ increasing R /\
  exists c, lookup (root p) V = Some c /\ current p c = true /\ contents c = enc_expression R x.

Lemma borrowed_row_exact : forall V p R x,
  borrowed_row V p = Some (R,x) <-> borrowed_at V p R x.
Proof.
  intros V p R x. unfold borrowed_at, borrowed_row, fetch. split.
  - destruct (path p) as [|s tail] eqn:Path; [|discriminate].
    destruct (lookup _ _) as [c|] eqn:Lookup; [|discriminate].
    destruct (current p c) eqn:Valid; [|discriminate].
    cbn [path_get]. intros Read. apply ordered_expression_exact in Read as [Value Inc].
    split; [reflexivity|]. split; [exact Inc|]. now exists c.
  - intros [-> [Inc [c [-> [-> Value]]]]]. apply ordered_expression_exact. auto.
Qed.

Lemma borrowed_cell : forall V p R x, borrowed_at V p R x ->
  inspect_expression V (RLoc p) = Some (R,x) /\
  In (enc_expression R x) (cell_values V) /\
  cell_values V = before_cell (root p) V ++ enc_expression R x :: after_cell (root p) V.
Proof.
  intros V p R x [Path [_ [c [L [Live Value]]]]]. split.
  - cbn [inspect_expression]. unfold fetch. rewrite L, Live, Path.
    cbn [path_get]. now rewrite Value, read_expression_complete.
  - rewrite <- Value. exact (conj (present_owner _ _ _ L) (split_cells _ _ _ L)).
Qed.

Definition scan_stack E low under im V p q :=
  if read_image E low under (cell_values V) im then
    match borrowed_row V p, borrowed_row V q with
    | Some l,Some r => Some (l,r)
    | _,_ => None
    end
  else None.

Theorem scan_stack_exact : forall E low under im V p q R x D y,
  scan_stack E low under im V p q = Some ((R,x),(D,y)) <->
  read_image E low under (cell_values V) im = true /\
  borrowed_at V p R x /\ borrowed_at V q D y.
Proof.
  intros E low under im V p q R x D y. unfold scan_stack.
  rewrite <- !borrowed_row_exact. split.
  - destruct (read_image _ _ _ _ _); [|discriminate].
    destruct (borrowed_row V p), (borrowed_row V q); try discriminate.
    intros Eq. injection Eq as -> ->. auto.
  - intros [-> [-> ->]]. reflexivity.
Qed.

Lemma read_borrow : forall E low under im V p R x,
  read_image E low under (cell_values V) im = true -> borrowed_at V p R x ->
  readable_operand V (RLoc p) R x.
Proof.
  intros E low under im V p R x Read Borrow.
  destruct (borrowed_cell _ _ _ _ Borrow) as [L [Member _]].
  destruct (image_storage _ _ _ _ _ Read) as [Bytes _].
  rewrite Forall_forall in Bytes.
  destruct (expression_written _ _ _ _ (Bytes _ Member)) as [Fit Wide].
  exact (conj L (conj Fit (conj (proj1 (proj2 Borrow)) Wide))).
Qed.

Theorem stack_operands : forall E low under im V p q R x D y,
  scan_stack E low under im V p q = Some ((R,x),(D,y)) ->
  let owners := before_cell (root q) V ++ enc_expression D y :: after_cell (root q) V in
  read_image E low under owners im = true /\ In (enc_expression R x) owners /\
  readable_operand V (RLoc p) R x /\ readable_operand V (RLoc q) D y.
Proof.
  intros E low under im V p q R x D y Scan owners.
  apply scan_stack_exact in Scan as [Read [L H]].
  unfold owners. rewrite <- (proj2 (proj2 (borrowed_cell _ _ _ _ H))).
  split; [exact Read|]. split; [exact (proj1 (proj2 (borrowed_cell _ _ _ _ L)))|].
  exact (conj (read_borrow _ _ _ _ _ _ _ _ Read L) (read_borrow _ _ _ _ _ _ _ _ Read H)).
Qed.

Theorem stack_frame : forall E low under im V p q R x D y,
  scan_stack E low under im V p q = Some ((R,x),(D,y)) ->
  let reserve := enclosing (before_cell (root q) V) im D in
  Forall2 (houses E) (flat_map stored (outside (root q) V)) reserve /\
  forall b d, lookup b V = Some d -> b <> root q ->
    exists xs ys zs, reserve = xs ++ ys ++ zs /\
      Forall2 (houses E) (stored (contents d)) ys /\ disjoint ys.
Proof.
  intros E low under im V p q R x D y Scan reserve.
  apply scan_stack_exact in Scan as [Read [_ [_ [_ [c [L [_ Value]]]]]]].
  split.
  - exact (proj1 (proj2 (proj2 (stack_reservations _ _ _ _ _ _ _ _ _ Read L Value)))).
  - exact (outside_storage _ _ _ _ _ _ _ _ _ Read L Value).
Qed.

Lemma expired_stack : forall E low under im V m p q,
  expired (State V m) q -> scan_stack E low under im V p q = None.
Proof.
  intros E low under im V m p q Old. unfold scan_stack, borrowed_row.
  destruct (read_image _ _ _ _ _); [|reflexivity].
  pose proof (proj1 (expired_unreadable _ _ Old)) as Gone. cbn [memory] in Gone.
  rewrite Gone. destruct (path q), (path p), (fetch V p); try reflexivity.
  all: destruct (ordered_expression _); reflexivity.
Qed.
