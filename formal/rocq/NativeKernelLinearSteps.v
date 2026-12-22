(* Stepping through the bodies of value(), variable() and the definitions, and
   the numbers and rows they make. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers
  NativeKernelLinearStatic NativeKernelLinearWrap.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Lemma builder_limits : forall ds L G N c0 r St g pc pl lv r2 vars St2 vt xt dt rt, builder_at N c0 ds L G r St ->
  lookup c0 N = Some (Cell g (enc_builder pc pl lv r2 vars St2 vt xt dt rt)) ->
  limits_fit L /\ root pl <> c0 /\ fetch N pl = Some (enc_limits L).
Proof.
  intros ds L G N c0 r St g pc pl lv r2 vars St2 vt xt dt rt (g' & b & pc' & pl' & lv' & rv & q & first & t & before & after & Lk & Bo & _ & _ & _ & Rl & Fl & Lf & _) Lk'.
  destruct Bo as (hints & vt' & xt' & dt' & rt' & _ & -> & _). rewrite Lk in Lk'. injection Lk'. intros. subst.
  split; [exact Lf | split; [lia | exact Fl]].
Qed.

Lemma residue_wide : forall w s z, int_ty_ok w s = true -> residue w z -> fits_wide z.
Proof.
  intros [|w] s z Ok R; [exact R|]. cbn [residue] in R. destruct (admitted_cases _ _ Ok) as [[E _]|W]; [discriminate E|].
  pose proof (machine_powers _ W) as (P1 & P2). unfold fits_wide. lia.
Qed.
Lemma twrap_wide : forall w s z, int_ty_ok w s = true -> fits_wide z -> fits_wide (twrap w s z).
Proof.
  intros w s z Ok F. destruct (admitted_cases _ _ Ok) as [[-> _]|W]; [exact F|].
  pose proof (machine_value_bounds w s W) as (B1 & B2). pose proof (twrap_in_range w s z) as T.
  destruct w as [|w]; [destruct W; lia|]. cbn [tin_range] in T. unfold Semantics.in_range in T. unfold fits_wide. lia.
Qed.
Ltac element_step := lazymatch goal with
  | |- wp (part (member (extend _ _ _) _) _) _ _ _ => eapply wp_part_at;
      [unfold extend, at_cell; cbn [root memory is_dynamic member path version]; lookup_tac | reflexivity
      | unfold extend, at_cell; cbn [extend is_dynamic root version path member generation List.app]; cbv beta iota] end.
(* A conjunction of tests, taken as one. *)
Ltac at_test := lazymatch goal with |- wp (chain _ (fun r => chain (truth _ _ r) (fun x => if x then _ else ret (RVal (VBool false))))) _ _ _ => idtac end.
Lemma wp_tested : forall (m : exec rv) b (Q : state -> rv -> Prop) E s,
  wp m (fun t a => t = s /\ a = RVal (VBool b)) E s -> Q s (RVal (VBool b)) -> wp m Q E s.
Proof. intros m b Q E s H HQ. eapply wp_mono; [exact H | | auto]. intros t a [-> ->]. exact HQ. Qed.
Lemma wp_tested_at : forall (m : exec rv) b (Q : state -> rv -> Prop) E s s',
  wp m (fun t a => t = s' /\ a = RVal (VBool b)) E s -> Q s' (RVal (VBool b)) -> wp m Q E s.
Proof. intros m b Q E s s' H HQ. eapply wp_mono; [exact H | | auto]. intros t a [-> ->]. exact HQ. Qed.
(* A test whose outcome computes, and the ones only facts decide. *)
Ltac decide_test := lazymatch goal with |- wp (if ?b then _ else _) _ _ _ =>
  let v := eval cbv [List.length map Z.of_nat Z.to_nat Pos.of_succ_nat Pos.succ Pos.to_nat Pos.iter_op Nat.add Z.eqb Pos.eqb Nat.eqb Nat.ltb Nat.leb snd enc_monomial] in b in
  lazymatch v with true => change b with true | false => change b with false end; cbv iota end.
Ltac length_side := lazymatch goal with
  | |- (_ <= Z.of_nat (List.length _) <= _)%Z => cbn [List.length]; numerals; lia
  | |- (_ <= snd _ <= _)%Z => cbn [snd]; numerals; lia end.
Ltac until_test := repeat (tryif at_test then fail else first [length_side | element_step | builder_step]).
Ltac impossible := exfalso; lazymatch goal with D : _ |- _ => clear - D; congruence end.
Ltac value_run := repeat (first [length_side | element_step | builder_step | decide_test | split_if; try impossible]).
(* An element of the polynomial, in any store that still has the polynomial's cell. *)
Ltac element_fetch := cbn [memory]; unfold member, extend, at_cell; cbn [root version path app is_dynamic];
  first [match goal with Fq : forall M', lookup _ M' = Some _ -> fetch M' ?q = Some _ |- fetch _ ?q = Some _ => apply Fq; lookup_tac end
       | match goal with Fq : forall M', lookup _ M' = Some _ -> fetch M' ?q = Some _ |- fetch _ (Place (root ?q) (version ?q) (path ?q ++ [PField ?f])) = Some _ =>
           change (Place (root q) (version q) (path q ++ [PField f])) with (member q f); eapply fetch_member; [apply Fq; lookup_tac | reflexivity] end].
Ltac row_step := lazymatch goal with
  | |- wp (load _) _ _ _ => eapply wp_load; [element_fetch | reflexivity | cbv beta iota]
  | |- wp (peek _) _ _ _ => eapply wp_peek; [element_fetch | cbv beta iota]
  | Ir : increasing ?rows |- wp (?f _ _ (enc_terms ?rows) _) _ _ _ =>
      eapply wp_position_increasing; [exact Ir | cbn [Nat.add]; cbv beta iota]
  | Rt : range_table ?rt _ |- wp (?f _ _ (map range_row ?rt) _) _ _ _ =>
      eapply (wp_position_index _ rt); [apply range_rows_index | exact (proj1 Rt) | cbn [Nat.add]; cbv beta iota];
      let Kr := fresh "Kr" in lazymatch goal with |- context [index_in ?i rt] => destruct (index_in i rt) eqn:Kr end; cbn [fst snd]; cbv iota end.
Ltac loop_run := repeat (first [row_step | element_step | builder_step]).
(* The cell after an entry was made is the Builder of the state S2. *)
Ltac recorded_as S2 hints vt xt dt rt P := lazymatch goal with Kb : forall _ _ _ _ _ _ _ _, _ -> builder_at _ ?c0 ?ds ?L ?G _ _ |- context [update ?c0 (Cell ?g1 ?cont) ?M] =>
  let CONT := fresh "CONT" in set (CONT := cont);
  let Kn := fresh "Kn" in assert (Kn : builder_at (update c0 (Cell g1 CONT) M) c0 ds L G _ S2) by
    (pose proof (Kb g1 _ _ _ _ _ _ _ P) as P3; unfold CONT; unfold enc_builder, enc_system in P3; rewrite ?map_insert_at in P3; subst; exact P3) end.

(* The cell where the value was recorded before: it is the Builder of the state with the entry too. *)
Lemma kept_builder : forall c0 N g1 b ds L G r S2, lookup c0 N = Some (Cell g1 b) ->
  builder_at (update c0 (Cell g1 b) N) c0 ds L G r S2 -> builder_at N c0 ds L G r S2.
Proof. intros c0 N g1 b ds L G r S2 Lk H. rewrite update_self in H by exact Lk. exact H. Qed.
Lemma index_mod : forall i, fits_index i -> (Z.of_nat i mod 4294967296 = Z.of_nat i)%Z.
Proof. intros i H. unfold fits_index in H. apply Z.mod_small. numerals. lia. Qed.

Lemma centered_wide : forall w s c, int_ty_ok w s = true -> fits_wide c -> fits_wide (Linear.centered w c).
Proof.
  intros w s c Ok F. destruct (admitted_cases _ _ Ok) as [[-> _]|W]; [exact F|]. rewrite (centered_machine w c W).
  pose proof (machine_powers w W) as (P1 & P2). pose proof (Z.mod_pos_bound c (2 ^ Z.of_nat w) ltac:(lia)) as B.
  destruct (2 ^ (Z.of_nat w - 1) <? c mod 2 ^ Z.of_nat w)%Z; unfold fits_wide; lia.
Qed.
Lemma variable_fits : forall sig bodies G nf S1 w s fs S2 j, consistent S1 -> state_fits S2 ->
  eventually (fun l => Linear.variable sig bodies G nf l S1 w s fs) (S2, j) -> fits_index j.
Proof.
  intros sig bodies G nf S1 w s fs S2 j C F (l & V).
  destruct (proj1 (proj2 (translation_keeps sig bodies G nf l)) _ _ _ _ _ _ (V l (le_n l)) C) as (C2 & _ & Fv).
  apply (state_index_fits S2); [exact F | eapply variable_bound; eassumption].
Qed.
Lemma unbounded_width : forall w s, int_ty_ok w s = true -> unbounded w (sign_number s) = true -> w = 0.
Proof. intros w s Ok U. destruct (admitted_cases _ _ Ok) as [[E _]|W]; [exact E|]. unfold unbounded in U. destruct W. destruct w; [lia | discriminate U]. Qed.
Lemma machine_not_zero : forall w s, unbounded w (sign_number s) = false -> int_ty_ok w s = true -> w <> 0.
Proof. intros w s U Ok E. subst w. destruct s; [discriminate U | discriminate Ok]. Qed.
Lemma convert_wide : forall c, fits_wide c -> convert (KI 128) c = c.
Proof. intros c F. apply convert_in_kind, in_range. unfold fits_wide in F. cbn [lowest highest]. numerals. lia. Qed.
Lemma insert_last : forall A (x : A) l, insert_at (List.length l) x l = (l ++ [x])%list.
Proof. intros A x l. unfold insert_at. rewrite firstn_all, skipn_all. reflexivity. Qed.
(* One cell of a store, as a store of its own. *)
Lemma extends_cell : forall a c M, lookup a M = Some c -> extends [(a, c)] M.
Proof. intros a c M H b d K. cbn [lookup] in K. destruct (Nat.eqb_spec b a) as [->|]; [injection K as <-; exact H | discriminate K]. Qed.

(* ------------------------------------------------------------------------ *)
(* A variable after all the others, as a wrap is.                           *)
Lemma rows_beyond : forall rows k c, increasing rows -> every (fun x => fst x < k) rows ->
  below_count k rows = List.length rows /\ has_key k rows = false /\ increasing (rows ++ [(k, c)])%list.
Proof.
  intros rows k c I Bd. apply every_forall in Bd. induction rows as [|r rows IH]; [split; [reflexivity | split; [reflexivity | repeat constructor]]|].
  apply StronglySorted_inv in I as [I F]. apply Forall_cons_iff in Bd as [B1 Bd]. destruct (IH I Bd) as (H1 & H2 & H3).
  unfold below_count, has_key in *. cbn [filter existsb List.length app]. destruct (Nat.ltb_spec (fst r) k); [|lia].
  destruct (Nat.eqb_spec (fst r) k); [lia|]. cbn [List.length orb]. split; [rewrite H1; reflexivity | split; [exact H2|]].
  constructor; [exact H3|]. apply Forall_app. split; [exact F | repeat constructor; cbn [fst]; lia].
Qed.
Lemma same_bounded : forall rows k e n, expr_same rows k e -> Linear.bounded n e -> every (fun x => fst x < n) rows.
Proof.
  intros rows k e n (_ & P & _) B. apply every_forall. unfold Linear.bounded in B. rewrite Forall_forall in *. intros x Hx. apply B.
  eapply Permutation_in; eassumption.
Qed.
Lemma same_plus : forall rows k e j c, expr_same rows k e -> every (fun x => fst x < j) rows -> expr_same (rows ++ [(j, c)])%list k (eplus e j c).
Proof.
  intros rows k e j c (I & P & E) B. split; [apply (rows_beyond rows j c I B) | split; [apply Permutation_app_tail; exact P | exact E]].
Qed.
(* An admitted type is the mathematical integers or a machine's, and the kernel's tests say which. *)
Lemma type_kind : forall w s, int_ty_ok w s = true ->
  (w = 0 /\ s = true /\ unbounded w (sign_number s) = true /\ machine w (sign_number s) = false) \/
  (machine_width w /\ w <> 0 /\ unbounded w (sign_number s) = false /\ machine w (sign_number s) = true).
Proof.
  intros w s Ok. destruct (admitted_cases _ _ Ok) as [[-> ->]|W]; [left; repeat split | right]. split; [exact W|]. destruct W as [W1 W2].
  split; [lia|]. unfold unbounded, machine, int_ok. replace (Nat.eqb w 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (Nat.leb 1 w) with true by (symmetry; apply Nat.leb_le; lia). replace (Nat.leb w 64) with true by (symmetry; apply Nat.leb_le; lia).
  destruct s; split; reflexivity.
Qed.
(* The same, deciding the kernel's tests of a type by the facts about it. *)
Ltac kind_test := match goal with
  | U : ?b = true |- wp (if ?b then _ else _) _ _ _ => rewrite U; cbv iota
  | U : ?b = false |- wp (if ?b then _ else _) _ _ _ => rewrite U; cbv iota end.
Ltac define_run := repeat (first [kind_test | row_step | element_step | builder_step | decide_test | split_if; try (exfalso; congruence)]).
(* A number as a 128-bit operation leaves it. *)
Lemma wrapped_wide : forall x, fits_wide ((x + 170141183460469231731687303715884105728) mod 340282366920938463463374607431768211456 - 170141183460469231731687303715884105728).
Proof. intros x. pose proof (Z.mod_pos_bound (x + 170141183460469231731687303715884105728) 340282366920938463463374607431768211456 ltac:(lia)). unfold fits_wide. numerals. lia. Qed.
Ltac hint_fit := split; cbn [fst snd]; first [apply wrapped_wide | unfold fits_wide; numerals; lia | vm_compute; split; discriminate].
(* Rows that a copy has written out. *)
Ltac fold_rows := repeat match goal with |- context [map ?f ?rows] =>
  lazymatch type of rows with list (nat * Z) => change (map f rows) with (enc_terms rows) end end.
