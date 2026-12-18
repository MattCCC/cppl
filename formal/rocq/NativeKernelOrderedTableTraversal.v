(* Follow find on the captured nodes. Each comparison owns its own
   interval on the counter. Either direction can throw, in which case
   unwinding must remove the local cursor before returning to the caller. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableEmplace NativeKernelOrderedTableEnd.
Import ListNotations.
Local Open Scope exec_scope.

#[local] Arguments wp : simpl never.
#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments raise : simpl never.
#[local] Arguments undefined : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments peek : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments quiet : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments catching : simpl never.
#[local] Arguments with_cell : simpl never.
#[local] Arguments NativeCxxMachine.repeat : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments new_cell : simpl never.
#[local] Arguments free_cell : simpl never.
#[local] Arguments heap_run : simpl never.
#[local] Arguments binary : simpl never.
#[local] Arguments copy : simpl never.
#[local] Arguments into : simpl never.
#[local] Arguments truthy : simpl never.
#[local] Arguments local : simpl never.
#[local] Arguments htruth : simpl never.
#[local] Arguments hinto : simpl never.
#[local] Arguments put : simpl never.
#[local] Arguments drop : simpl never.
#[local] Arguments pointed : simpl never.
#[local] Arguments call_member : simpl never.
#[local] Arguments hmethod : simpl never.

Definition compares_in (dom : value -> Prop) (less : precedes) (ltb : value -> value -> bool) errors :=
  forall x y M n, dom x -> dom y -> below n M ->
    pure (less x y) M n (fun b => b = ltb x y) errors.

Theorem traverse : forall refuse tk tv less, steady less -> forall M n a t (dom : value -> Prop) ltb q x errors,
  (forall z, dom z -> proper z = true) -> compares_in dom less ltb errors ->
  table_holds dom ltb M a t -> fetch M q = Some x -> dom x -> below n M ->
  wp (table_run refuse tk tv less tb_find [RLoc (at_cell a); RLoc q])
     (fun s r => memory s = M /\ n < next s /\ r = RVal (iterator_at (search ltb x t)))
     (fun s e => memory s = M /\ n < next s /\ errors e) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb q x errors Good Compare H F Dx B. pose proof (fetch_below _ _ _ _ B F) as Bq.

  destruct (table_object _ _ _ _ _ H) as [g L].
  table_enter tb_find. cbn. tgo.
  eapply wp_get; [rewrite (fetch_field _ _ _ _ _ _ L); reflexivity |]. cbn. tgo.
  apply wp_repeat with (k := levels t) (I := fun k s => exists u par p, k = levels u /\ n < p /\
     s = State ((n, Cell 0 (VPtr (option_map at_cell (top u)))) :: M) p /\
     nodes_in M par u /\ Forall (fun row => dom (fst row)) (rows u) /\ search ltb x u = search ltb x t).
  - exists t, None, (S n). split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [exact (table_nodes _ _ _ _ _ H)|].
    split; [exact (table_keys _ _ _ _ _ H) | reflexivity].
  - intros k s [u [par [p [-> [P [-> [Nu [Ku Su]]]]]]]]. tgo. destruct u as [|l c k v h r]; cbn; tgo.
    + cbn in Su. assert (An : a < n) by exact (lookup_below _ _ _ _ B L).
      eapply wp_member; [fetch_tac |]. cbn.
      eapply wp_mono; [exact (end_clock refuse tk tv less St _ p a) | | intros ? ? []].
      intros [M1 n1] r [E [Later ->]]. cbn in E, Later. subst M1. tgo. apply wp_hinto_value. cbn. tgo.
      split; [reflexivity|]. tgo. cbn. split; [reflexivity|]. split; [cbn; lia|]. rewrite <- Su. reflexivity.
    + assert (Dk : dom k) by (rewrite Forall_forall in Ku; apply (Ku (k, v)); cbn; apply in_or_app; right; left; reflexivity).
      cbn in Ku. apply Forall_app in Ku. destruct Ku as [Kl Kr]. inversion Kr as [|? ? _ Kr']. subst.
      destruct Nu as [[gc Lc] [Nl Nr]]. assert (Cn : c < n) by exact (lookup_below _ _ _ _ B Lc).
      cbn in Su.
      eapply wp_load; [cbn [memory]; rewrite fetch_cons_other by lia; exact F | exact (Good x Dx) |]. cbn. tgo.
      eapply wp_load; [fetch_tac | exact (Good k Dk) |]. cbn. tgo.
      assert (Live : below p ((n, Cell 0 (VPtr (Some (at_cell c)))) :: M))
        by (apply below_cons; [eapply below_later; [exact B|lia]|lia]).
      eapply wp_pure; [exact (Compare _ _ _ _ Dx Dk Live)| |].
      2: { intros p' e Time Err. cbn. tgo. repeat split; auto; lia. }
      intros p' b Time ->. cbn. tgo.
      destruct (ltb x k) eqn:E1; cbn; tgo.
      * eapply (wp_get _ _ l); [fetch_tac |]. cbn. tgo.
        eapply wp_hassign_pointer_value; [fetch_tac | apply assign_cell_here |]. cbn. tgo.
        exists (levels l). split; [lia|].
        exists l, (Some c), p'. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [exact Nl|].
        split; [exact Kl|]. rewrite <- Su; cbn; rewrite ?E1; reflexivity.
      * eapply wp_load; [fetch_tac | exact (Good k Dk) |]. cbn. tgo.
        eapply wp_load; [cbn [memory]; rewrite fetch_cons_other by lia; exact F | exact (Good x Dx) |]. cbn. tgo.
        eapply wp_pure; [exact (Compare _ _ _ _ Dk Dx (below_later _ _ _ Live Time))| |].
        2: { intros p'' e Clock Err. cbn. tgo. repeat split; auto; lia. }
        intros p'' b Clock ->. cbn. tgo.
        destruct (ltb k x) eqn:E2; cbn; tgo.
        -- eapply (wp_get _ _ r); [fetch_tac |]. cbn. tgo.
           eapply wp_hassign_pointer_value; [fetch_tac | apply assign_cell_here |]. cbn. tgo.
           exists (levels r). split; [lia|].
           exists r, (Some c), p''. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [exact Nr|].
           split; [exact Kr'|]. rewrite <- Su; cbn; rewrite ?E1, ?E2; reflexivity.
        -- assert (Fn : fetch ((n, Cell 0 (VPtr (Some (at_cell c)))) :: M) (at_cell n) = Some (VPtr (Some (at_cell c))))
             by fetch_tac.
           assert (Bn : below p'' ((n, Cell 0 (VPtr (Some (at_cell c)))) :: M))
             by (apply below_cons; [eapply below_later; [exact B | lia] | lia]).
           eapply wp_mono; [exact (iterator_at_spec refuse tk tv less St _ p'' _ _ Fn Bn) | | intros ? ? []].
           intros [M1 n1] r0 [E [Later ->]]. cbn in E, Later. subst M1. tgo. apply wp_hinto_value. cbn. tgo.
           split; [reflexivity|]. tgo. split; [reflexivity|]. split; [cbn; lia|]. rewrite <- Su; cbn; rewrite ?E1, ?E2; reflexivity.
Qed.
