(* The calls the kernel makes of its tables under std::less (terms,
   coefficients, ranges_), each run from the text of ordered_table.hpp to its
   end with nothing left for a caller to say of the row.

   NativeUnrTableMembers hands the run over where the row is made (`puts`),
   because under an order of the program client code has run by then. Under
   std::less nothing of client code runs inside a member, so the row is made
   here, by what the arguments of the call are, and the member is said as one
   contract: `put_natural` for
   emplace, try_emplace and [], `find_natural`, `erase_natural`. The rank it
   names is the one of the key among the keys in their order (`stands`), the
   one request is that of the row at the client's clock, and the table left
   behind is again one of the kernel's (`natural_table`): its keys rise and
   are of 32 bits, so its depth needs no premise. The five forms the kernel
   passes a mapped value in are `mapped_blank`, `mapped_value`,
   `mapped_object`, `mapped_moved` and `mapped_pair`. An argument of emplace
   that is a prvalue is a temporary of the call, begun first and ended last
   (`twp_temporary`).

   The tables under TypedTermOrder (variables_, values_, divisions_) are in
   NativeUnrTableParked: their members stop at a question of client code
   whenever two keys are compared.

   Place under the M7 theorem: with NativeUnrTableAgreement these are what a
   host needs of the table at each call of kernel/src. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation Sorted.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableRead NativeUnrTableInsert NativeUnrTableRank NativeUnrTableBound NativeUnrTableMembers
  NativeUnrTableNames NativeUnrTableClone NativeUnrTableValues NativeUnrTableStored.
From CppL Require NativeKernelLinear NativeUnrBufferLogic NativeUnrTableRemove.
Import ListNotations.
Local Open Scope list_scope.

Local Abbreviation tshape := NativeKernelOrderedTableHeights.shape.
Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).

(* ------------------------------------------------------------------------ *)
(* Tables in the storage. *)

(* The object of a table in the cell cq, its tree and what every member keeps of it. *)
Definition table_in (M : list (nat * cell)) (cq gq : nat) (t : tree) : Prop :=
  lookup cq M = Some (Cell gq (table_object t)) /\ nodes_in M None t /\ NoDup (cq :: cells t) /\
  heights_ok t /\ avl_balanced (tshape t).

(* The keys of a table under std::less in the kernel: variables, in their order, each once. *)
Definition keyed_by (t : tree) (ns : list nat) : Prop := indexed t ns /\ StronglySorted lt ns /\ Forall fits_index ns.
Definition natural_table (T : instance) (h : hstore) (cq gq : nat) (t : tree) (ns : list nat) : Prop :=
  i_order T = None /\ i_key T = RInt (KU 32) /\ table_in (memory (blocks h)) cq gq t /\ keyed_by t ns /\
  below (next (blocks h)) (memory (blocks h)).
(* The key of such a call: a variable in an object of the caller, read without a note. *)
Definition index_at (h : hstore) (ks : spot) (v : nat) : Prop :=
  outer (next (autos h)) ks /\ is_seen ks = false /\ fits_index v /\ spot_fetch h ks = Some (V_index v).

(* Where v stands among the keys: at rank i, or before the key of rank i. *)
Definition stands (ns : list nat) (v i : nat) (there : bool) : Prop :=
  i <= List.length ns /\ Forall (fun a => a < v) (firstn i ns) /\
  if there then nth_error ns i = Some v else Forall (fun a => v < a) (skipn i ns).

Lemma indexed_length : forall t ns, indexed t ns -> List.length ns = List.length (cells t).
Proof.
  intros t ns H. rewrite <- rows_cells, <- (length_map fst (rows t)). unfold indexed in H. rewrite H, length_map. reflexivity.
Qed.
Lemma sorted_between : forall l1 l2 v, StronglySorted lt (l1 ++ l2) -> Forall (fun a => a < v) l1 -> Forall (fun a => v < a) l2 ->
  StronglySorted lt (l1 ++ v :: l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 v S F1 F2; cbn [app] in *; [constructor; assumption|].
  inversion S as [|x xs Sl Fa]; subst. inversion F1 as [|x xs La F1']; subst. constructor; [exact (IH l2 v Sl F1' F2)|].
  apply Forall_app in Fa as [Fa1 Fa2]. apply Forall_app. split; [exact Fa1|]. constructor; [exact La | exact Fa2].
Qed.
Lemma sorted_without : forall l1 (a : nat) l2, StronglySorted lt (l1 ++ a :: l2) -> StronglySorted lt (l1 ++ l2).
Proof.
  induction l1 as [|b l1 IH]; intros a l2 S; cbn [app] in *; inversion S as [|x xs Sl Fb]; subst; [exact Sl|].
  constructor; [exact (IH a l2 Sl)|]. apply Forall_app in Fb as [F1 F2]. apply Forall_app. split; [exact F1|]. exact (Forall_inv_tail F2).
Qed.
Lemma keyed_insert : forall t t' ns v x i, keyed_by t ns -> fits_index v -> stands ns v i false ->
  rows t' = insert_at i (V_index v, x) (rows t) -> keyed_by t' (insert_at i v ns).
Proof.
  intros t t' ns v x i (Ix & St & Fit) Fv (Le & Bef & Aft) Rw. unfold insert_at in *. split.
  - unfold indexed in *. rewrite Rw, map_app. cbn [map fst]. rewrite <- firstn_map, <- skipn_map, Ix, map_app. cbn [map].
    rewrite <- firstn_map, <- skipn_map. reflexivity.
  - split; [apply sorted_between; [rewrite firstn_skipn; exact St | exact Bef | exact Aft]|].
    rewrite <- (firstn_skipn i ns) in Fit. apply Forall_app in Fit as [F1 F2]. apply Forall_app. split; [exact F1|]. constructor; assumption.
Qed.
Lemma keyed_remove : forall t t' ns i v, keyed_by t ns -> nth_error ns i = Some v ->
  rows t' = remove_at i (rows t) -> keyed_by t' (remove_at i ns).
Proof.
  intros t t' ns i v (Ix & St & Fit) At Rw. unfold remove_at in *.
  destruct (nth_error_split ns i At) as (l1 & l2 & -> & <-).
  assert (F : firstn (List.length l1) (l1 ++ v :: l2) = l1).
  { rewrite <- (Nat.add_0_r (List.length l1)), firstn_app_2. cbn [firstn]. apply app_nil_r. }
  assert (K : skipn (S (List.length l1)) (l1 ++ v :: l2) = l2).
  { rewrite skipn_app, skipn_all2 by lia. replace (S (List.length l1) - List.length l1) with 1 by lia. reflexivity. }
  rewrite F, K. split.
  - unfold indexed in *. rewrite Rw, map_app, <- firstn_map, <- skipn_map, Ix, firstn_map, skipn_map, F, K. symmetry. apply map_app.
  - split; [exact (sorted_without _ _ _ St)|]. apply Forall_app in Fit as [F1 F2]. apply Forall_app. split; [exact F1 | exact (Forall_inv_tail F2)].
Qed.

(* The search of a tree ends where the key stands. *)
Lemma descent_records_nothing : forall ks X t ms i f, descent ks X t ms i f -> notes_of ms = [].
Proof. intros ks X t ms i f D. induction D; cbn; auto. Qed.
Lemma descent_stands : forall ks t ns v ms i f, keyed_by t ns ->
  descent ks (fun o => o = Some (V_index v)) t ms i f -> natural ms ->
  stands ns v i (match f with Some _ => true | None => false end) /\ (forall a, f = Some a -> nth_error (cells t) i = Some a).
Proof.
  intros ks t ns v ms i f (Ix & St & Fit) D Na.
  destruct (descent_natural ks (KU 32) (Z.of_nat v) t ms i f D Na (indexed_kinded t ns Ix) (indexed_rise t ns Ix St)) as [Bef At].
  pose proof (descent_within _ _ _ _ _ _ D) as Le. rewrite <- (indexed_length t ns Ix) in Le. unfold indexed in Ix.
  assert (Kf : forall (P : Z -> Prop) l l', map fst l = map (fun n => V_index n) l' ->
            Forall (fun row => P (key_of row)) l -> Forall (fun a => P (Z.of_nat a)) l').
  { intros P l l' El Fl. assert (G : Forall (fun u => P match u with VInt _ z => z | _ => 0%Z end) (map fst l)) by (apply Forall_map; exact Fl).
    rewrite El in G. rewrite Forall_map in G. exact G. }
  split; [split; [exact Le|]; split|].
  - eapply Forall_impl; [|apply (Kf (fun z => (z < Z.of_nat v)%Z) (firstn i (rows t)) (firstn i ns)); [|exact Bef]]; [intros a Ha; cbv beta in Ha; lia|].
    rewrite <- !firstn_map, Ix. reflexivity.
  - destruct f as [a|].
    + destruct At as [_ (u & Nr)]. assert (G : nth_error (map fst (rows t)) i = Some (V_index v)) by (rewrite nth_error_map, Nr; reflexivity).
      rewrite Ix, nth_error_map in G. destruct (nth_error ns i) as [w|]; [|discriminate G]. injection G as G. f_equal. lia.
    + eapply Forall_impl; [|apply (Kf (fun z => (Z.of_nat v < z)%Z) (skipn i (rows t)) (skipn i ns)); [|exact At]]; [intros a Ha; cbv beta in Ha; lia|].
      rewrite <- !skipn_map, Ix. reflexivity.
  - intros a ->. exact (proj1 At).
Qed.

(* ------------------------------------------------------------------------ *)
(* Values that a copy and a move leave as they are, and that ask for nothing. *)
Definition simple (t : rty) (v : value) : Prop :=
  typed t v /\ whole v = true /\ owns_storage v = false /\ moved_from v = v.
Lemma simple_wide : forall z, fits_wide z -> simple (RInt (KI 128)) (V_wide z).
Proof.
  intros z Fz. split; [apply typed_int; exact (proj2 (NativeKernelLinear.wide_in_kind z) Fz)|]. repeat split.
Qed.
Lemma simple_index : forall v, fits_index v -> simple (RInt (KU 32)) (V_index v).
Proof. intros v Fv. split; [apply typed_int; exact (index_kind v Fv)|]. repeat split. Qed.
Lemma simple_range : forall a b, simple (RPair (RInt (KI 128)) (RInt (KI 128))) (VPair (V_wide a) (V_wide b)).
Proof. intros a b. split; [apply typed_range|]. repeat split. Qed.

Lemma update_same : forall a c (M : list (nat * cell)), lookup a M = Some c -> update a c M = M.
Proof.
  intros a c M. induction M as [|[b d] M IH]; intros H; [reflexivity|]. cbn [lookup update] in *.
  destruct (Nat.eqb_spec a b) as [->|N]; [injection H as ->; reflexivity | rewrite (IH H); reflexivity].
Qed.
Lemma assign_same : forall a g v (M : list (nat * cell)), lookup a M = Some (Cell g v) -> assign false M (at_cell a) v = Some M.
Proof. intros a g v M H. unfold assign. cbn. rewrite H. cbn. rewrite (update_same _ _ _ H). reflexivity. Qed.

Section Sites.
Variable E : platform.
Local Abbreviation does := (twp E kernel_table).

(* ------------------------------------------------------------------------ *)
(* A temporary of the call: it begins first and ends last. *)
Lemma twp_temporary : forall R v (m : spot -> tprog R) C A n B op q (Q : list note -> hstore -> ending R -> Prop),
  does (m (Auto (at_cell n))) (HStore C (State ((n, Cell 0 v) :: A) (S n)) B op q)
    (fun ns h' r => exists w A', memory (autos h') = (n, w) :: A' /\
       Q ns (HStore (client h') (State A' (next (autos h'))) (blocks h') (operation h') (asked h')) r) ->
  does (with_auto v m) (HStore C (State A n) B op q) Q.
Proof.
  intros R v m C A n B op q Q W k K. unfold with_auto. apply reach_begin.
  apply (reach_twp E kernel_table _ _ _ _ _ _ _ W). intros ns [C' [A1 n1] B' op' q'] r (w & A' & Ea & HQ).
  cbn [autos memory client next blocks operation asked] in Ea, HQ. subst A1. cbn [next autos] in *.
  destruct r as [a|e]; cbn [lands].
  - eapply reach_leave_auto; [apply NativeUnrBufferLogic.popped_top|]. apply reach_here. eexists _, (Normal a).
    split; [reflexivity|]. rewrite app_nil_r. exact HQ.
  - eapply reach_unwind_auto; [apply NativeUnrBufferLogic.popped_top|]. apply reach_here. eexists _, (Thrown e).
    split; [reflexivity|]. rewrite app_nil_r. exact HQ.
Qed.

(* ------------------------------------------------------------------------ *)
(* The mapped value, in the forms the kernel passes it. *)
Definition plainly (v : value) (h : hstore) (ns : list note) (h' : hstore) (r : ending value) : Prop :=
  ns = [] /\ h' = h /\ r = Normal v.
Lemma mapped_blank : forall T v h, blank kernel_layout 8 (i_value T) = Some v -> does (mapped false T []) h (plainly v h).
Proof. intros T v h B. unfold mapped. rewrite B. apply twp_done. repeat split. Qed.
Lemma mapped_value : forall T v h, typed (i_value T) v -> does (mapped false T [HVal v]) h (plainly v h).
Proof. intros T v h Ty. exact (into_value E (i_value T) v h Ty). Qed.
Lemma mapped_object : forall T v l h, simple (i_value T) v -> is_seen l = false -> spot_fetch h l = Some v ->
  does (mapped false T [HLoc l]) h (plainly v h).
Proof.
  intros T v l h (Ty & W & Ow & _) Un Fe. eapply twp_mono; [exact (into_object E (i_value T) v l h Ty W Fe)|].
  intros ns h' r (ns' & -> & C). unfold copied in C. rewrite Ow in C. destruct C as (-> & -> & ->).
  unfold looked. rewrite Un. repeat split.
Qed.
Lemma mapped_moved : forall T v a g C A n B op q, simple (i_value T) v -> lookup a A = Some (Cell g v) ->
  let h := HStore C (State A n) B op q in does (mapped false T [HMove (Auto (at_cell a))]) h (plainly v h).
Proof.
  intros T v a g C A n B op q (Ty & W & Ow & Mv) La h.
  assert (Fe : spot_fetch h (Auto (at_cell a)) = Some v) by exact (fetch_cell A a g v La).
  assert (As : spot_assign false h (Auto (at_cell a)) (moved_from v) = Some h).
  { rewrite Mv. cbn [h spot_assign autos memory next client blocks operation asked]. rewrite (assign_same a g v A La). reflexivity. }
  eapply twp_mono; [exact (into_moved E (i_value T) v (Auto (at_cell a)) h Ty W Fe (fun _ => ex_intro _ h As))|].
  intros ns h' r (-> & Hm). destruct (is_scalar v).
  - destruct Hm as (-> & ->). repeat split.
  - destruct Hm as (-> & Eh). rewrite As in Eh. injection Eh as <-. repeat split.
Qed.
Lemma mapped_pair : forall T s u x y h, i_value T = RPair s u -> typed s x -> typed u y -> inert E x ->
  does (mapped false T [HVal x; HVal y]) h (plainly (VPair x y) h).
Proof.
  intros T s u x y h Ev Tx Ty In. unfold mapped. rewrite Ev. apply (twp_sequel E _ _ _ _ _ _ _ (into_value E s x h Tx)).
  - intros ns h1 a (-> & -> & Ea). injection Ea as ->. intros k K. unfold sequel, unwinding, delete. apply reach_enter.
    apply (reach_twp E kernel_table _ _ h _ _ _ _ (into_value E u y h Ty)). intros ns2 h2 r (-> & -> & ->). cbn [lands].
    apply reach_leave_cleanup. apply reach_here. exists h, (Normal (VPair x y)). repeat split.
  - intros ns h1 e (_ & _ & Er). discriminate Er.
Qed.
(* The row of a call with an integer for its key. *)
Lemma natural_row : forall T ks v rest x h, i_key T = RInt (KU 32) -> fits_index v -> is_seen ks = false ->
  spot_fetch h ks = Some (V_index v) -> does (mapped false T rest) h (plainly x h) ->
  does (row_of false T (HLoc ks) rest) h (plainly (VPair (V_index v) x) h).
Proof.
  intros T ks v rest x h Ek Fv Un Fe W. destruct (simple_index v Fv) as (Ty & Wh & Ow & _).
  apply (row_made E T (HLoc ks) rest h (plainly (V_index v) h)).
  - rewrite Ek. eapply twp_mono; [exact (into_object E _ _ ks h Ty Wh Fe)|]. intros ns h' r (ns' & -> & C).
    unfold copied in C. rewrite Ow in C. destruct C as (-> & -> & ->). unfold looked. rewrite Un. repeat split.
  - intros ns h1 u (-> & -> & Eu). injection Eu as ->. split; [apply inert_int|].
    eapply twp_mono; [exact W|]. intros ns2 h2 r (-> & -> & ->). repeat split.
  - intros ns h1 e (_ & _ & Er). discriminate Er.
Qed.

(* ------------------------------------------------------------------------ *)
(* Tables under std::less. *)

(* A member under std::less makes one run to its end, whatever client code is. *)
Lemma natural_twp : forall T R (m : tprog R) h (Q : list mark -> hstore -> ending R -> Prop), i_order T = None ->
  otwp E kernel_table T m h Q -> does m h (fun ns h' r => exists ms, Q ms h' r /\ notes_of ms = ns /\ natural ms).
Proof.
  intros T R m h Q Nat W k K. apply (reach_mono _ _ _ _ _ (opens_natural E kernel_table T Nat _ _ (W k K))).
  intros ns y (ms & (h' & r & -> & HQ) & En & Na). exists h', r. split; [reflexivity|]. exists ms. auto.
Qed.

(* What a member that puts a row leaves. *)
Definition put_natural (T : instance) (v : nat) (x : value) (found made : nat -> hrv) (h : hstore) (cq gq : nat) (t : tree)
    (keys : list nat) (ns : list note) (h' : hstore) (r : ending hrv) : Prop :=
  memory (autos h') = memory (autos h) /\ next (autos h) <= next (autos h') /\ operation h' = operation h /\
  asked h' = asked h /\ exists i,
  (exists a, stands keys v i true /\ nth_error (cells t) i = Some a /\ ns = [] /\ client h' = client h /\
     blocks h' = blocks h /\ r = Normal (found a)) \/
  (stands keys v i false /\
   ns = [Acquired (next (client h)) (row_need T) (serve E (next (client h)) 0 (row_need T))] /\
   client h' = State (memory (client h)) (S (next (client h))) /\
   match serve E (next (client h)) 0 (row_need T) with
   | Some e => r = Thrown e /\ blocks h' = blocks h
   | None =>
       let m := next (blocks h) in
       r = Normal (made m) /\ next (blocks h') = S m /\
       map fst (memory (blocks h')) = m :: map fst (memory (blocks h)) /\
       touches (m :: cq :: cells t) (memory (blocks h)) (memory (blocks h')) /\
       exists t', natural_table T h' cq gq t' (insert_at i v keys) /\
         rows t' = insert_at i (V_index v, x) (rows t) /\ cells t' = insert_at i m (cells t)
   end).
Lemma table_grown : forall B M cq gq t t' m i, table_in B cq gq t -> below m B ->
  lookup cq M = Some (Cell gq (table_object t')) -> nodes_in M None t' -> heights_ok t' -> avl_balanced (tshape t') ->
  cells t' = insert_at i m (cells t) -> table_in M cq gq t'.
Proof.
  intros B M cq gq t t' m i (Lq & Nt & ND & _ & _) Bl Lq' Nt' Hh Av Cl. split; [exact Lq'|]. split; [exact Nt'|].
  split; [|split; assumption]. apply (nodup_grown cq m (cells t) (cells t') ND).
  - exact (fresh_cell B B m cq _ None t Bl (fun _ _ => eq_refl) Lq Nt).
  - rewrite Cl. apply insert_at_perm.
Qed.
Theorem put_holds : forall T h cq gq t keys ks v x found made row prog,
  natural_table T h cq gq t keys -> index_at h ks v ->
  puts E T (client h) (memory (autos h)) (next (autos h)) (memory (blocks h)) (next (blocks h)) (operation h) (asked h) ks
    (fun o => o = Some (V_index v)) cq gq s_table [] [] s_root None t found made row prog ->
  (forall J n2, Forall (fun a : nat * cell => next (autos h) <= fst a) J -> next (autos h) <= n2 ->
     let h1 := HStore (State (memory (client h)) (S (next (client h)))) (State (J ++ memory (autos h)) n2) (blocks h)
                 (operation h) (asked h) in
     does row h1 (plainly (VPair (V_index v) x) h1)) ->
  does prog h (put_natural T v x found made h cq gq t keys).
Proof.
  intros T [C [A n] [B m] op q] cq gq t keys ks v x found made row prog (Nat & Ek & Tb & Kb & Bl) (Out & Un & Fv & Fe) P W.
  cbn [client autos blocks memory next operation asked] in *.
  assert (O : otwp E kernel_table T prog (HStore C (State A n) (State B m) op q) (fun ms h' r =>
    memory (autos h') = A /\ n <= next (autos h') /\ operation h' = op /\ asked h' = q /\
    exists ms0 i f, descent ks (fun o => o = Some (V_index v)) t ms0 i f /\
    match f with
    | Some a => ms = ms0 /\ client h' = C /\ blocks h' = State B m /\ r = Normal (found a)
    | None => ms = ms0 ++ [Note (Acquired (next C) (row_need T) (serve E (next C) 0 (row_need T)))] /\
        client h' = State (memory C) (S (next C)) /\
        match serve E (next C) 0 (row_need T) with
        | Some e => r = Thrown e /\ blocks h' = State B m
        | None => r = Normal (made m) /\ next (blocks h') = S m /\ map fst (memory (blocks h')) = m :: map fst B /\
            touches (m :: cq :: cells t) B (memory (blocks h')) /\
            exists t', lookup cq (memory (blocks h')) = Some (Cell gq (table_object t')) /\
              nodes_in (memory (blocks h')) None t' /\ rows t' = insert_at i (V_index v, x) (rows t) /\
              cells t' = insert_at i m (cells t) /\ heights_ok t' /\ avl_balanced (tshape t')
        end
    end)).
  { intros k K.
    lazymatch goal with |- opens _ _ _ _ ?Rfin =>
      apply (opens_then E kernel_table T _ (fun ms y => opens E kernel_table T y (fun ms' => Rfin (ms ++ ms'))));
        [|intros ms y H; exact H] end.
    apply (P C [] n k K _ (fun _ => eq_refl) (Forall_nil _) (le_n n)).
    - intros ms i a C2 n2 D HC2 Le. pose proof (HC2 Nat) as EC. subst C2.
      apply OHere. cbv beta. apply OHere. cbv beta. rewrite !app_nil_r. cbn [app].
      eexists _, (Normal _). split; [reflexivity|]. cbn [operation asked autos memory next client blocks].
      split; [reflexivity|]. split; [exact Le|]. split; [reflexivity|]. split; [reflexivity|].
      exists ms, i, (Some a). split; [exact D|]. repeat split.
    - intros ms e C2 n2 Rf Hn0 Le. exfalso. exact (Hn0 Nat).
    - intros ms i C2 n2 e D HC2 Le Sv. pose proof (HC2 Nat) as EC. subst C2.
      apply OHere. cbv beta. apply OHere. cbv beta. rewrite !app_nil_r. cbn [app].
      eexists _, (Thrown e). split; [reflexivity|]. cbn [operation asked autos memory next client blocks].
      split; [reflexivity|]. split; [exact Le|]. split; [reflexivity|]. split; [reflexivity|].
      exists ms, i, None. split; [exact D|]. rewrite Sv. repeat split.
    - intros ms i C2 J1 n2 k1 K1 D HC2 Sv HJ1 Hn2 G. pose proof (HC2 Nat) as EC. subst C2. cbv beta.
      eapply ascends_row; [exact G | apply twp_otwp; exact (W J1 n2 HJ1 Hn2) |].
      intros ms' h2 r (ns & -> & -> & -> & ->). exists A, (Normal (V_index v, x)).
      split; [reflexivity|]. split; [reflexivity|]. split; [apply le_n|]. split; [intros; reflexivity|].
      split; [exact Bl|]. intros h' r' Gr. unfold grown in Gr.
      cbn [client operation asked autos memory next blocks app] in Gr.
      destruct Gr as (Ec & Eo & Eq & Em & Le & -> & Nx & Sp & To & t' & Lq' & Nt' & Rw & Cl & Hh' & Av' & Gp).
      apply OHere. cbv beta. cbn [noting]. rewrite !app_nil_r.
      exists h', (Normal (made m)). split; [reflexivity|]. cbn [app] in Em.
      split; [exact Em|]. split; [exact Le|]. split; [exact Eo|]. split; [exact Eq|].
      exists ms, i, None. split; [exact D|]. rewrite Sv. split; [reflexivity|]. split; [exact Ec|].
      split; [reflexivity|]. split; [exact Nx|]. split; [exact Sp|]. split; [exact To|].
      exists t'. repeat (split; [assumption|]). assumption. }
  eapply twp_mono; [exact (natural_twp T _ _ _ _ Nat O)|].
  intros ns h' r (ms & (Em & Le & Eo & Eq & ms0 & i & f & D & Hf) & <- & Na). unfold put_natural.
  cbn [client autos blocks memory next operation asked].
  split; [exact Em|]. split; [exact Le|]. split; [exact Eo|]. split; [exact Eq|]. exists i.
  pose proof (descent_records_nothing _ _ _ _ _ _ D) as Nn. destruct f as [a|].
  - left. exists a. destruct Hf as (-> & Ec & Eb & ->). destruct (descent_stands ks t keys v ms0 i _ Kb D Na) as [St At].
    split; [exact St|]. split; [exact (At a eq_refl)|]. split; [exact Nn|]. split; [exact Ec|]. split; [exact Eb | reflexivity].
  - right. destruct Hf as (-> & Ec & Hf). unfold natural in Na. apply Forall_app in Na as [Na _].
    destruct (descent_stands ks t keys v ms0 i _ Kb D Na) as [St _].
    split; [exact St|]. split; [rewrite notes_of_app, Nn; reflexivity|]. split; [exact Ec|].
    destruct (serve E (next C) 0 (row_need T)) as [e|]; [exact Hf|].
    destruct Hf as (-> & Nx & Sp & To & t' & Lq' & Nt' & Rw & Cl & Hh' & Av').
    split; [reflexivity|]. split; [exact Nx|]. split; [exact Sp|]. split; [exact To|]. exists t'.
    split; [|split; assumption]. split; [exact Nat|]. split; [exact Ek|].
    split; [exact (table_grown B _ cq gq t t' m i Tb Bl Lq' Nt' Hh' Av' Cl)|].
    split; [exact (keyed_insert t t' keys v x i Kb Fv St Rw)|].
    intros a cl La. rewrite Nx. destruct (Nat.eq_dec a m) as [->|Ne]; [lia|].
    destruct (in_dec Nat.eq_dec a (m :: cq :: cells t)) as [I0|O0].
    + destruct Tb as (Lq & Nt & _). destruct I0 as [E0|[E0|I0]]; [congruence | |].
      * subst a. pose proof (Bl _ _ Lq). lia.
      * destruct (nodes_in_cells _ _ _ _ Nt I0) as [y Ly]. pose proof (Bl _ _ Ly). lia.
    + rewrite (To a O0) in La. pose proof (Bl _ _ La). lia.
Qed.

(* What the members ask of the key's place and of the depth. *)
Lemma natural_premises : forall T h cq gq t keys ks v, natural_table T h cq gq t keys -> index_at h ks v ->
  (forall C', (i_order T = None -> C' = client h) ->
     spot_fetch (HStore C' (autos h) (blocks h) (operation h) (asked h)) ks = Some (V_index v)) /\
  (i_order T = None -> spot_fetch h ks = Some (V_index v) /\ is_seen ks = false) /\
  (i_order T = None -> kinded (KU 32) t) /\ (depth t < 2 ^ 28)%Z.
Proof.
  intros T [C A B op q] cq gq t keys ks v (Nat & Ek & Tb & (Ix & St & Fit) & Bl) (Out & Un & Fv & Fe).
  split; [intros C' HC; rewrite (HC Nat); exact Fe|]. split; [intros _; split; assumption|].
  split; [intros _; exact (indexed_kinded t keys Ix)|]. destruct Tb as (_ & _ & _ & Hh & Av). exact (indexed_depth t keys Hh Av Ix St Fit).
Qed.

(* emplace(key, value) with a prvalue for the mapped value: linear.cpp for
   the coefficients 1, -modulus(type) and the like, and for the range. *)
Theorem emplace_value : forall T h cq gq t keys ks v x, natural_table T h cq gq t keys -> index_at h ks v ->
  simple (i_value T) x ->
  does (code_137 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) (HVal x)) h
    (put_natural T v x (fun a => HVal (emplaced (Some (at_cell a)) 0)) (fun b => HVal (emplaced (Some (at_cell b)) 1)) h cq gq t keys).
Proof.
  intros T [C [A n] [B m] op q] cq gq t keys ks v x Nt Ks Sx.
  apply (twp_temporary _ x (fun l => code_137 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) (HMove l))).
  set (h1 := HStore C (State ((n, Cell 0 x) :: A) (S n)) (State B m) op q).
  assert (Nt1 : natural_table T h1 cq gq t keys) by exact Nt.
  assert (Ks1 : index_at h1 ks v).
  { destruct Ks as (Out & Un & Fv & Fe). split; [exact (outer_later n (S n) ks Out (Nat.le_succ_diag_r n))|].
    split; [exact Un|]. split; [exact Fv|]. rewrite <- Fe. exact (fetch_outer_pushed C A (State B m) op q n (S n) n _ ks Out (le_n n)). }
  destruct (natural_premises T h1 cq gq t keys ks v Nt1 Ks1) as (HX & NatK & Ku & Dp).
  destruct Nt1 as (Nat & Ek & (Lq & Nd & ND & Hh & Av) & Kb & Bl). pose proof Ks1 as (Out & Un & Fv & Fe).
  eapply twp_mono; [apply (put_holds T h1 cq gq t keys ks v x _ _ _ _ (conj Nat (conj Ek (conj (conj Lq (conj Nd (conj ND (conj Hh Av)))) (conj Kb Bl)))) Ks1
      (emplace_puts E T C ((n, Cell 0 x) :: A) (S n) B m op q ks (HLoc ks) (Auto (at_cell n)) (HMove (Auto (at_cell n)))
         (fun o => o = Some (V_index v)) (KU 32) (Z.of_nat v) (or_introl eq_refl) (or_intror eq_refl) Out HX NatK t cq gq Lq Nd ND Hh Av Dp Ku))|].
  - intros J n2 HJ Hn. cbn [h1 client autos blocks memory next operation asked] in HJ, Hn |- *.
    apply natural_row; [exact Ek | exact Fv | exact Un | |].
    + rewrite <- Fe. exact (eq_trans (fetch_outer_over _ ((n, Cell 0 x) :: A) (State B m) op q (S n) J n2 ks Out HJ) (fetch_clock C _ _ _ op q ks)).
    + apply (mapped_moved T x n 0 _ _ _ _ _ _ Sx). clear - HJ.
      induction HJ as [|[j c] J Hj HJ IH]; [apply lookup_cons_eq|]. cbn [app fst] in *. rewrite lookup_cons_ne by lia. exact IH.
  - intros ns h' r H. exists (Cell 0 x), A. destruct H as (Em & Le & Rest). split; [exact Em|].
    split; [reflexivity|]. split; [cbn [autos next] in Le |- *; cbn in Le; lia | exact Rest].
Qed.
(* emplace(key, value) with an lvalue for the mapped value. *)
Theorem emplace_object : forall T h cq gq t keys ks v vs x, natural_table T h cq gq t keys -> index_at h ks v ->
  simple (i_value T) x -> outer (next (autos h)) vs -> is_seen vs = false -> spot_fetch h vs = Some x ->
  does (code_137 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) (HLoc vs)) h
    (put_natural T v x (fun a => HVal (emplaced (Some (at_cell a)) 0)) (fun b => HVal (emplaced (Some (at_cell b)) 1)) h cq gq t keys).
Proof.
  intros T [C [A n] [B m] op q] cq gq t keys ks v vs x Nt Ks Sx Ov Uv Fx.
  destruct (natural_premises T _ cq gq t keys ks v Nt Ks) as (HX & NatK & Ku & Dp).
  pose proof Nt as (Nat & Ek & (Lq & Nd & ND & Hh & Av) & Kb & Bl). pose proof Ks as (Out & Un & Fv & Fe).
  apply (put_holds T _ cq gq t keys ks v x _ _ _ _ Nt Ks
      (emplace_puts E T C A n B m op q ks (HLoc ks) vs (HLoc vs) (fun o => o = Some (V_index v)) (KU 32) (Z.of_nat v)
         (or_introl eq_refl) (or_introl eq_refl) Out HX NatK t cq gq Lq Nd ND Hh Av Dp Ku)).
  intros J n2 HJ Hn. cbn [client autos blocks memory next operation asked] in HJ, Hn, Ov |- *.
  apply natural_row; [exact Ek | exact Fv | exact Un | |].
  - rewrite <- Fe. exact (eq_trans (fetch_outer_over _ A (State B m) op q n J n2 ks Out HJ) (fetch_clock C _ _ _ op q ks)).
  - apply (mapped_object T x vs _ Sx Uv). rewrite <- Fx.
    exact (eq_trans (fetch_outer_over _ A (State B m) op q n J n2 vs Ov HJ) (fetch_clock C _ _ _ op q vs)).
Qed.
(* try_emplace(key, args...) with prvalues, and table[key]. *)
Lemma try_emplace_form : forall T h cq gq t keys ks v x rest, natural_table T h cq gq t keys -> index_at h ks v ->
  (forall h1, does (mapped false T rest) h1 (plainly x h1)) ->
  does (code_136 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) rest) h
    (put_natural T v x (fun a => HVal (emplaced (Some (at_cell a)) 0)) (fun b => HVal (emplaced (Some (at_cell b)) 1)) h cq gq t keys).
Proof.
  intros T [C [A n] [B m] op q] cq gq t keys ks v x rest Nt Ks W.
  destruct (natural_premises T _ cq gq t keys ks v Nt Ks) as (HX & NatK & Ku & Dp).
  pose proof Nt as (Nat & Ek & (Lq & Nd & ND & Hh & Av) & Kb & Bl). pose proof Ks as (Out & Un & Fv & Fe).
  apply (put_holds T _ cq gq t keys ks v x _ _ _ _ Nt Ks
      (try_emplace_puts E T C A n B m op q ks (HLoc ks) rest (fun o => o = Some (V_index v)) (KU 32) (Z.of_nat v)
         (or_introl eq_refl) Out HX NatK t cq gq Lq Nd ND Hh Av Dp Ku)).
  intros J n2 HJ Hn. cbn [client autos blocks memory next operation asked] in HJ, Hn |- *.
  apply natural_row; [exact Ek | exact Fv | exact Un | | apply W].
  rewrite <- Fe. exact (eq_trans (fetch_outer_over _ A (State B m) op q n J n2 ks Out HJ) (fetch_clock C _ _ _ op q ks)).
Qed.
Theorem try_emplace_value : forall T h cq gq t keys ks v x, natural_table T h cq gq t keys -> index_at h ks v ->
  typed (i_value T) x ->
  does (code_136 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) [HVal x]) h
    (put_natural T v x (fun a => HVal (emplaced (Some (at_cell a)) 0)) (fun b => HVal (emplaced (Some (at_cell b)) 1)) h cq gq t keys).
Proof. intros T h cq gq t keys ks v x Nt Ks Tx. apply (try_emplace_form T h cq gq t keys ks v x _ Nt Ks). intros h1. exact (mapped_value T x h1 Tx). Qed.
Theorem try_emplace_pair : forall T h cq gq t keys ks v s u x y, natural_table T h cq gq t keys -> index_at h ks v ->
  i_value T = RPair s u -> typed s x -> typed u y -> whole x = true ->
  does (code_136 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) [HVal x; HVal y]) h
    (put_natural T v (VPair x y) (fun a => HVal (emplaced (Some (at_cell a)) 0)) (fun b => HVal (emplaced (Some (at_cell b)) 1)) h cq gq t keys).
Proof.
  intros T h cq gq t keys ks v s u x y Nt Ks Ev Tx Ty Wx. apply (try_emplace_form T h cq gq t keys ks v (VPair x y) _ Nt Ks).
  intros h1. exact (mapped_pair T s u x y h1 Ev Tx Ty (whole_inert E x Wx)).
Qed.
Theorem subscript_blank : forall T h cq gq t keys ks v x, natural_table T h cq gq t keys -> index_at h ks v ->
  blank kernel_layout 8 (i_value T) = Some x ->
  does (code_138 false T (kernel_ops false T) (Slot (at_cell cq)) ks) h
    (put_natural T v x (fun a => HLoc (mapped_spot a)) (fun b => HLoc (mapped_spot b)) h cq gq t keys).
Proof.
  intros T [C [A n] [B m] op q] cq gq t keys ks v x Nt Ks Bk.
  destruct (natural_premises T _ cq gq t keys ks v Nt Ks) as (HX & NatK & Ku & Dp).
  pose proof Nt as (Nat & Ek & (Lq & Nd & ND & Hh & Av) & Kb & Bl). pose proof Ks as (Out & Un & Fv & Fe).
  apply (put_holds T _ cq gq t keys ks v x _ _ _ _ Nt Ks
      (subscript_puts E T C A n B m op q ks (fun o => o = Some (V_index v)) (KU 32) (Z.of_nat v)
         Out HX NatK t cq gq Lq Nd ND Hh Av Dp Ku)).
  intros J n2 HJ Hn. cbn [client autos blocks memory next operation asked] in HJ, Hn |- *.
  apply natural_row; [exact Ek | exact Fv | exact Un | | exact (mapped_blank T x _ Bk)].
  rewrite <- Fe. exact (eq_trans (fetch_outer_over _ A (State B m) op q n J n2 ks Out HJ) (fetch_clock C _ _ _ op q ks)).
Qed.

(* find(key). *)
Theorem find_natural : forall T h cq gq t keys ks v, natural_table T h cq gq t keys -> index_at h ks v ->
  does (code_135 false T (kernel_ops false T) (Slot (at_cell cq)) ks) h (fun ns h' r =>
    ns = [] /\ aged h h' /\ exists i f, stands keys v i (match f with Some _ => true | None => false end) /\
      (forall a, f = Some a -> nth_error (cells t) i = Some a) /\ r = Normal (HVal (iterator f))).
Proof.
  intros T [C [A n] [B m] op q] cq gq t keys ks v Nt Ks.
  destruct (natural_premises T _ cq gq t keys ks v Nt Ks) as (HX & NatK & Ku & Dp).
  pose proof Nt as (Nat & Ek & (Lq & Nd & ND & Hh & Av) & Kb & Bl). pose proof Ks as (Out & Un & Fv & Fe).
  pose proof (find_does E false T C A n B m op q cq gq t None ks (fun o => o = Some (V_index v)) Lq Nd Out HX
    (fun Hn => ex_intro _ (KU 32) (ex_intro _ (Z.of_nat v) (conj (proj1 (NatK Hn)) (conj Un (Ku Hn)))))) as W.
  eapply twp_mono; [exact (natural_twp T _ _ _ _ Nat W)|].
  intros ns h' r (ms & (Eb & Em & Le & Eo & Eq & Ec & Hr) & <- & Na).
  destruct r as [r|e].
  - destruct Hr as (i & f & D & ->). split; [exact (descent_records_nothing _ _ _ _ _ _ D)|].
    split; [split; [exact (Ec Nat)|]; repeat (split; [assumption|]); assumption|].
    exists i, f. destruct (descent_stands ks t keys v ms i f Kb D Na) as [St At]. repeat (split; [assumption|]). reflexivity.
  - exfalso. unfold natural in Na. clear - Hr Na.
    induction Hr as [l a k v0 h r e|l a k v0 h r x e Hx|l a k v0 h r x ms e Hx R IH|l a k v0 h r x x' ms e Hx Hx' R IH].
    + exact (Forall_inv Na).
    + exact (Forall_inv (Forall_inv_tail Na)).
    + exact (IH (Forall_inv_tail Na)).
    + exact (IH (Forall_inv_tail (Forall_inv_tail Na))).
Qed.

(* erase(key): of a table whose rows free nothing at their end. *)
Theorem erase_natural : forall T h cq gq t keys ks v, natural_table T h cq gq t keys -> index_at h ks v -> rows_inert E t ->
  does (code_139 false T (kernel_ops false T) (Slot (at_cell cq)) ks) h (fun ns h' r =>
    ns = [] /\ client h' = client h /\ memory (autos h') = memory (autos h) /\ next (autos h) <= next (autos h') /\
    operation h' = operation h /\ asked h' = asked h /\ next (blocks h') = next (blocks h) /\ exists i,
    (stands keys v i false /\ r = Normal (HVal (VBool false)) /\ memory (blocks h') = memory (blocks h)) \/
    (exists a t', stands keys v i true /\ nth_error (cells t) i = Some a /\ r = Normal (HVal (VBool true)) /\
       natural_table T h' cq gq t' (remove_at i keys) /\ rows t' = remove_at i (rows t) /\
       Permutation (a :: cells t') (cells t) /\ map fst (memory (blocks h')) = map fst (drop a (memory (blocks h))) /\
       touches (cq :: cells t) (memory (blocks h)) (memory (blocks h')))).
Proof.
  intros T [C [A n] [B m] op q] cq gq t keys ks v Nt Ks Fre.
  destruct (natural_premises T _ cq gq t keys ks v Nt Ks) as (HX & NatK & Ku & Dp).
  pose proof Nt as (Nat & Ek & (Lq & Nd & ND & Hh & Av) & Kb & Bl). pose proof Ks as (Out & Un & Fv & Fe).
  pose proof (erase_does E T false C A n B m op q cq gq t ks (fun o => o = Some (V_index v)) Lq Nd ND Hh Av Dp HX
    (fun Hn => ex_intro _ (KU 32) (ex_intro _ (Z.of_nat v) (conj (proj1 (NatK Hn)) (conj Un (Ku Hn))))) Fre) as W.
  eapply twp_mono; [exact (natural_twp T _ _ _ _ Nat W)|].
  intros ns h' r (ms & (Em & Le & Eo & Eq & Ec & Nx & Hr) & <- & Na). cbn [client autos blocks memory next operation asked].
  destruct r as [r|e].
  - destruct Hr as (i & f & D & Hf). split; [exact (descent_records_nothing _ _ _ _ _ _ D)|]. split; [exact (Ec Nat)|].
    repeat (split; [assumption|]). exists i. destruct (descent_stands ks t keys v ms i f Kb D Na) as [St At].
    destruct f as [a|]; [right | left].
    + destruct Hf as (-> & t' & Lq' & Nt' & Rw & Pm & Nm & To & Hh' & Av' & Dp'). exists a, t'.
      split; [exact St|]. split; [exact (At a eq_refl)|]. split; [reflexivity|].
      assert (ND' : NoDup (cq :: cells t')).
      { apply NoDup_cons_iff in ND as [Nq Nc]. pose proof (Permutation_NoDup (Permutation_sym Pm) Nc) as Na'.
        apply NoDup_cons_iff in Na' as [_ Nc']. constructor; [|exact Nc']. intros I0. apply Nq.
        apply (Permutation_in _ Pm). right. exact I0. }
      split; [|repeat (split; [assumption|]); assumption]. split; [exact Nat|]. split; [exact Ek|].
      split; [repeat (split; [assumption|]); assumption|].
      split; [destruct St as (_ & _ & Ni); exact (keyed_remove t t' keys i v Kb Ni Rw)|].
      intros b cl Lb. rewrite Nx. assert (Ib : In b (map fst (memory (blocks h')))).
      { clear - Lb. induction (memory (blocks h')) as [|[d c] M IH]; [discriminate Lb|]. cbn [lookup] in Lb. cbn [map fst].
        destruct (Nat.eqb_spec b d) as [->|Nb]; [left; reflexivity | right; exact (IH Lb)]. }
      rewrite Nm in Ib. apply names_dropped in Ib. destruct (named_in b B Ib) as [c Lc]. exact (Bl b c Lc).
    + destruct Hf as (-> & Eb). repeat split; try assumption; destruct St as (S1 & S2 & S3); assumption.
  - exfalso. destruct Hr as [Hr _]. unfold natural in Na. clear - Hr Na.
    induction Hr as [l a k v0 h r e|l a k v0 h r x e Hx|l a k v0 h r x ms e Hx R IH|l a k v0 h r x x' ms e Hx Hx' R IH].
    + exact (Forall_inv Na).
    + exact (Forall_inv (Forall_inv_tail Na)).
    + exact (IH (Forall_inv_tail Na)).
    + exact (IH (Forall_inv_tail (Forall_inv_tail Na))).
Qed.
End Sites.
