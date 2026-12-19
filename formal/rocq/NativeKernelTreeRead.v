(* Follow the owning pointers in an observed heap. The depth limit
   and node budget are distinct. The right branch receives only the
   budget left by the left branch, even on a malformed graph. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxHeap
  NativeKernelOrderedTable NativeKernelNodeFields.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint follow_tree fuel M p o budget : option (tree * nat) :=
  match fuel with
  | 0 => None
  | S f =>
    match owner_link o with
    | None => None
    | Some None => Some (Leaf,budget)
    | Some (Some a) =>
      match budget, lookup a M with
      | S available, Some c =>
        match node_fields p (contents c) with
        | Some (k,v,x,y,h) =>
          match follow_tree f M (Some a) x available with
          | Some (l,remaining) =>
            option_map (fun rr => (Branch l a k v h (fst rr), snd rr))
              (follow_tree f M (Some a) y remaining)
          | None => None
          end
        | None => None
        end
      | _,_ => None
      end
    end
  end.

Theorem follow_sound : forall fuel M p o budget t rest,
  follow_tree fuel M p o budget = Some (t,rest) ->
  o = owner_of t /\ nodes_in M p t /\ length (cells t) + rest = budget /\ levels t < fuel.
Proof.
  induction fuel as [|f IH]; intros M p o budget t rest H; [discriminate|].
  cbn [follow_tree] in H.
  destruct (owner_link o) as [[a|]|] eqn:Link; [| |discriminate].
  - destruct budget as [|n]; [discriminate|].
    destruct (lookup a M) as [[g z]|] eqn:Read; [|discriminate].
    destruct (node_fields p _) as [[[[[k v] x] y] h]|] eqn:Node; [|discriminate].
    destruct (follow_tree f M (Some a) x n) as [[l m]|] eqn:Left; [|discriminate].
    destruct (follow_tree f M (Some a) y m) as [[r q]|] eqn:Right; [|discriminate].
    injection H as <- <-. cbn [fst snd].
    destruct (IH _ _ _ _ _ _ Left) as [-> [L [LeftSize LeftDepth]]].
    destruct (IH _ _ _ _ _ _ Right) as [-> [R [RightSize RightDepth]]].
    split; [now apply owner_link_exact in Link|]. split.
    + apply node_fields_exact in Node. cbn [contents] in Node. subst z.
      split; [now exists g|auto].
    + cbn [cells levels]. rewrite length_app. cbn [length]. lia.
  - injection H as <- <-. split; [now apply owner_link_exact in Link|].
    cbn [nodes_in cells levels length]. split; [exact I|lia].
Qed.

Theorem follow_complete : forall t M p fuel rest,
  nodes_in M p t -> levels t < fuel ->
  follow_tree fuel M p (owner_of t) (length (cells t) + rest) = Some (t,rest).
Proof.
  induction t as [|l Left a k v h r Right]; intros M p [|f] rest Nodes Depth; try lia.
  - reflexivity.
  - destruct Nodes as [[g Read] [L R]]. cbn [levels] in Depth.
    change (lookup a M = Some (Cell g (node k v l r p h))) in Read.
    cbn [cells]. rewrite length_app. cbn [length].
    replace (length (cells l) + S (length (cells r)) + rest)
      with (S (length (cells l) + (length (cells r) + rest))) by lia.
    cbn [follow_tree owner_of owner_link owner at_cell].
    rewrite Read. cbn [contents]. rewrite read_node.
    rewrite (Left M (Some a) f _ L ltac:(lia)), (Right M (Some a) f _ R ltac:(lia)).
    reflexivity.
Qed.

Lemma depth_within_size : forall t, levels t <= length (cells t).
Proof.
  induction t; cbn [cells levels]; [reflexivity|]. rewrite length_app. cbn [length]. lia.
Qed.

Definition read_tree M a count :=
  match lookup a M with
  | Some c =>
    match root_field (contents c) with
    | Some o =>
      match follow_tree (S count) M None o count with
      | Some (t,0) => Some t
      | _ => None
      end
    | None => None
    end
  | None => None
  end.

Theorem read_tree_exact : forall M a count t,
  read_tree M a count = Some t <->
  (exists g, lookup a M = Some (Cell g (VObj s_table [(s_root,owner_of t)]))) /\
  nodes_in M None t /\ length (cells t) = count.
Proof.
  intros M a count t. unfold read_tree. split.
  - destruct (lookup a M) as [[g z]|] eqn:Table; [|discriminate].
    destruct (root_field _) as [o|] eqn:Root; [|discriminate].
    destruct (follow_tree _ _ _ _ _) as [[u [|rest]]|] eqn:Read; try discriminate.
    intros Eq. injection Eq as ->.
    destruct (follow_sound _ _ _ _ _ _ _ Read) as [-> [Nodes [Size _]]].
    apply root_field_exact in Root. cbn [contents] in Root. subst z.
    split; [now exists g|]. split; [exact Nodes|lia].
  - intros [[g ->] [Nodes <-]]. cbn [contents].
    rewrite (proj2 (root_field_exact _ _) eq_refl).
    pose proof (follow_complete t M None (S (length (cells t))) 0 Nodes
      ltac:(pose proof (depth_within_size t); lia)) as Done.
    now rewrite Nat.add_0_r in Done; rewrite Done.
Qed.

Theorem tree_unique : forall M a n m t u,
  read_tree M a n = Some t -> read_tree M a m = Some u -> t = u /\ n = m.
Proof.
  intros M a n m t u T U.
  apply read_tree_exact in T as [[g Table] [Left <-]].
  apply read_tree_exact in U as [[h Other] [Right <-]].
  rewrite Table in Other. injection Other as _ Link.
  set (d := S (Nat.max (levels t) (levels u))).
  pose proof (follow_complete t M None d (length (cells u)) Left ltac:(unfold d; lia)) as A.
  pose proof (follow_complete u M None d (length (cells t)) Right ltac:(unfold d; lia)) as B.
  rewrite Link, Nat.add_comm, B in A. injection A as -> _. auto.
Qed.

Lemma wrong_count : forall M a t count, nodes_in M None t ->
  (exists g, lookup a M = Some (Cell g (VObj s_table [(s_root,owner_of t)]))) ->
  length (cells t) <> count -> read_tree M a count = None.
Proof.
  intros M a t count Nodes Obj Bad. destruct (read_tree M a count) as [u|] eqn:Read; [|reflexivity].
  assert (T : read_tree M a (length (cells t)) = Some t) by (apply read_tree_exact; auto).
  exact (False_rect _ (Bad (proj2 (tree_unique _ _ _ _ _ _ T Read)))).
Qed.
