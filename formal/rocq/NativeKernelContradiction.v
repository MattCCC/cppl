(* Checker::contradiction of kernel/src/certificate.cpp, run from its source:
   the multiples it accepts sum to no variable and a positive constant, which
   is what native_farkas asks of them. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Sorted.
From CppL Require Import Certificate NativeArithmeticCertificate.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelCertificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Abbreviation here name nth := ltac:(function_number "kernel/src/certificate.cpp" name nth) (only parsing).
Abbreviation linear name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).
Abbreviation C_Checker := ltac:(kernel_symbol "Checker") (only parsing).
Abbreviation F_system_ := ltac:(kernel_symbol "system_") (only parsing).
Abbreviation F_limits_ := ltac:(kernel_symbol "limits_") (only parsing).
Abbreviation F_active_ := ltac:(kernel_symbol "active_") (only parsing).
Abbreviation F_nodes_ := ltac:(kernel_symbol "nodes_") (only parsing).
Lemma inlined_add : inlined (linear "detail::add" 0). Proof. constructor. Qed.
Lemma inlined_multiply : inlined (linear "detail::multiply" 0). Proof. constructor. Qed.
#[export] Hint Resolve inlined_add inlined_multiply : inlined_functions.
Definition checker_object (ps pl : place) (act : list constraint) (k : nat) : value :=
  VObj C_Checker [(F_system_, VRef ps); (F_limits_, VRef pl);
    (F_active_, VVec (RClass C_LinearConstraint) (map enc_constraint act)); (F_nodes_, VInt (KU 64) (Z.of_nat k))].
Lemma index_value_unsigned : forall b z, (0 <= z)%Z -> index_value (VInt (KU b) z) = Some (Z.to_nat z).
Proof. intros b z H. unfold index_value. rewrite (proj2 (Z.leb_le 0 z) H). reflexivity. Qed.
Ltac element_tac :=
  cbn [step_get]; rewrite ?nth_error_map;
  match goal with E : nth_error ?l ?i = Some _ |- context [nth_error ?l ?i] => rewrite E end; cbn [option_map enc_row fst snd]; reflexivity.
Ltac row_tac := first [ apply row_set_at; match goal with H : tabulates _ _ |- _ => exact (proj1 H) end
                      | eapply row_at_before; [match goal with H : tabulates _ _ |- _ => exact (proj1 H) end | eassumption] ].
Ltac cstep :=
  match goal with
  | |- wp ?m _ _ _ => lazymatch m with context [convert (KU 32) (Z.of_nat ?v)] => rewrite (convert_in_kind (KU 32) (Z.of_nat v)) by range end
  | |- wp ?m _ _ _ => lazymatch m with context [extend ?g (at_cell ?a) (PRow ?k)] => change (extend g (at_cell a) (PRow k)) with (Place a (Some g) [PRow k]) end
  | |- wp (part (at_cell ?a) ?st) _ _ _ =>
      eapply wp_part_at; [cbn [root at_cell memory]; lookup_tac | reflexivity
                         | cbv beta iota; cbn [extend is_dynamic root version path at_cell generation List.app]]
  | |- wp (if row_found ?v ?rs then _ else _) _ _ _ => match goal with H : row_found v rs = _ |- _ => rewrite H; cbv iota end
  | |- wp ?m _ _ _ => lazymatch m with context [insert_at (rows_before ?v ?rs) (V_index ?v, V_wide 0) (coefficient_rows ?rs)] =>
      rewrite (insert_rows v rs) by first [assumption | match goal with H : tabulates rs _ |- _ => exact (proj1 H) end] end
  | |- wp (?f ?less ?key (coefficient_rows ?rs) 0) _ _ _ =>
      eapply wp_position_first; [match goal with H : tabulates rs _ |- _ => exact (proj1 H) end | cbv beta iota]
  | |- wp (overflowing _ (VInt _ _) (VInt _ _) (VPtr (Some ?p))) _ _ _ =>
      eapply wp_overflowing; [first [fetch_tac | eassumption | eapply table_fetch; [lookup_tac | row_tac]]
        | first [assign_tac | eapply table_assign; [lookup_tac | row_tac]] | cbv beta iota; settle; rewrite ?update_head]
  | |- wp (if ?b then _ else _) _ _ _ => lazymatch b with context [in_kind ?k ?z] => let D := fresh "D" in destruct (in_kind k z) eqn:D; cbn [negb] end
  | |- wp (peek (member (Place ?a (Some ?g) [PRow ?k]) s_second)) _ _ _ =>
      eapply wp_peek; [eapply table_fetch; [cbn [memory]; lookup_tac | row_tac] | cbv beta iota]
  | |- wp (load (member (Place ?a (Some ?g) [PRow ?k]) s_second)) _ _ _ =>
      eapply wp_load; [eapply table_fetch; [cbn [memory]; lookup_tac | row_tac] | reflexivity | cbv beta iota]
  | |- wp (load ?p) _ _ _ => match goal with H : fetch ?M p = Some _ |- _ =>
      eapply wp_load; [refine (fetch_extends M _ p _ H _); cbn [memory]; extends_tac | reflexivity | cbv beta iota] end
  | |- wp (peek ?p) _ _ _ => match goal with H : fetch ?M p = Some _ |- _ =>
      eapply wp_peek; [refine (fetch_extends M _ p _ H _); cbn [memory]; extends_tac | cbv beta iota] end
  | |- wp ?m _ _ _ => lazymatch m with context [fst (_, _)] => progress cbn [fst snd] | context [snd (_, _)] => progress cbn [fst snd] end
  | |- wp (match map ?f [] with _ => _ end) _ _ _ => change (map f []) with (@nil place); cbv beta iota; cbn [fst snd]
  | |- wp (part ?p (PIdx ?i)) _ _ _ =>
      let b := base_place p in
      match goal with H : fetch ?M b = Some _ |- _ =>
        eapply (wp_part M); [fetch_tac | cbn [memory]; extends_tac | element_tac
                            | let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in intros q F R; cbv beta iota] end
  | |- wp (match index_value (VInt (KU ?b) ?z) with _ => _ end) _ _ _ => rewrite (index_value_unsigned b z) by lia; cbv beta iota
  | |- wp (if Nat.ltb ?x ?y then _ else _) _ _ _ => rewrite (proj2 (Nat.ltb_lt x y)) by (rewrite ?length_map; cbn [Datatypes.length] in *; lia); cbv iota
  | |- wp ?m _ _ _ => lazymatch m with context [Z.to_nat (Z.of_nat ?x)] => rewrite Nat2Z.id end
  end.
Ltac cgo := repeat first [cstep | step].
Ltac crun := repeat (cgo; try (split_if; try (exfalso; congruence))).
(* The constant of the sum fits in 128 bits. *)
Lemma checked_combination_constant : forall act ms acc c out k,
  checked_combination act ms acc c = Some (out, k) ->
  (- 170141183460469231731687303715884105728 <= c <= 170141183460469231731687303715884105727)%Z ->
  (- 170141183460469231731687303715884105728 <= k <= 170141183460469231731687303715884105727)%Z.
Proof.
  intros act ms. induction ms as [|[p m] ms IH]; intros acc c out k E W; cbn [checked_combination] in E.
  - injection E as <- <-. exact W.
  - destruct (0 <? m)%Z; [|discriminate]. destruct (nth_error act p) as [row|]; [|discriminate].
    destruct (checked_terms m (terms row) acc) as [acc'|]; [|discriminate].
    destruct (checked_madd c (constant row) m) as [c'|] eqn:M; [|discriminate]. apply (IH _ _ _ _ E).
    unfold checked_madd in M. destruct (checked_wide (constant row * m)); [|discriminate].
    apply checked_wide_exact in M as [_ M]. unfold wide_limit in M. numerals. lia.
Qed.
Lemma contradiction_spec : forall refuse pc q ps pl act nodes ms N n,
  below n N -> fetch N pc = Some (checker_object ps pl act nodes) ->
  fetch N q = Some (VObj C_FarkasSum [(F_multipliers, VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) ms))]) ->
  every constraint_fits act -> fits_size (List.length act) ->
  fits_size (List.length ms) -> every (fun m => fits_index (fst m) /\ fits_wide (snd m)) ms ->
  pure (kernel refuse (here "Checker::contradiction" 0) [RLoc pc; RLoc q]) N n
    (fun r => (exists w, r = RVal (VExp RUnit RStr true w) /\ native_farkas act ms = true) \/
              (exists text, r = RVal (VExp RUnit RStr false (VStr text)))) only_allocation.
Proof.
  intros refuse pc q ps pl act nodes ms N n B Pc Q Fa La Lm Fm. unfold checker_object in Pc. known_bounds.
  enter. go. destruct ms as [|m0 ms0]; cbn [map Datatypes.length Nat.eqb].
  { go. leave. right. eexists. reflexivity. }
  go.
  eapply (wp_repeat (fun turns s => exists i rs acc c g m, turns = S (List.length ms0) - i /\
    s = State ((S (S n), Cell 0 (VInt (KU 64) (Z.of_nat i))) :: (S n, Cell 0 (V_wide c)) :: (n, Cell g (coefficient_table rs)) :: N) m /\
    S (S (S n)) <= m /\ i <= S (List.length ms0) /\
    checked_combination act (firstn i (m0 :: ms0)) [] 0 = Some (acc, c) /\ tabulates rs acc /\
    increasing (map fst (firstn i (m0 :: ms0))) = true) _ _ _ _ _ (S (List.length ms0))).
  { exists 0, [], [], 0%Z, 0, (S (S (S n))). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    split; [reflexivity|]. split; [exact tabulates_nil | reflexivity]. }
  intros turns s (i & rs & acc & c & g & m & -> & -> & Hm & Hi & Hc & Ht & Hinc).
  assert (Z.of_nat i < 9223372036854775808)%Z by (cbn [Datatypes.length] in *; lia).
  go. split_if.
  2: { assert (i = S (List.length ms0)) as -> by (cbn [Datatypes.length] in *; lia).
       rewrite firstn_all2 in Hc, Hinc by (cbn [Datatypes.length]; lia).
       cgo.
       match goal with |- wp _ _ _ ?s =>
         eapply (wp_each_row (fun k t => t = s /\ forall k' r, k' < k -> nth_error rs k' = Some r -> snd r = 0%Z) (memory s)) end;
         [cbn [memory]; fetch_tac | apply extends_refl | split; [reflexivity | intros; lia] | | ].
       - intros k r q3 t Hr Fq Rq [-> Hz]. unfold coefficient_rows in Hr. rewrite nth_error_map in Hr.
         destruct (nth_error rs k) as [[u z]|] eqn:Ek; [|discriminate]. injection Hr as <-. cbn [fst snd] in Fq.
         assert (Fq1 : fetch (memory {| memory := (S n, Cell 0 (V_wide c)) :: (n, Cell g (coefficient_table rs)) :: N; next := m |})
           (member q3 s_first) = Some (V_index u)) by (eapply fetch_member; [exact Fq | reflexivity]).
         assert (Fq2 : fetch (memory {| memory := (S n, Cell 0 (V_wide c)) :: (n, Cell g (coefficient_table rs)) :: N; next := m |})
           (member q3 s_second) = Some (V_wide z)) by (eapply fetch_member; [exact Fq | reflexivity]).
         cbn [memory] in Fq1, Fq2.
         repeat (first [cstep | step]); try (split_if; repeat (first [cstep | step])).
         all: try (leave; right; eexists; reflexivity).
         all: try (eapply tabulated_wide; [exact Ht | eapply checked_combination_wide; [exact Hc | intros ? []] | eapply nth_error_In; exact Ek]).
         all: try (intros k' r0 L0 N0; destruct (Nat.eq_dec k' k) as [->|]; [rewrite Ek in N0; injection N0 as <-; cbn [snd]; assumption | apply (Hz k' r0); [lia | exact N0]]).
         all: report.
       - intros t [-> Hz]. assert (Zero : all_zero acc = true).
         { eapply tabulates_zero; [exact Ht|]. intros r I. apply In_nth_error in I as [k Ek]. apply (Hz k r); [|exact Ek].
           unfold coefficient_rows. rewrite length_map. apply nth_error_Some. congruence. }
         repeat (first [cstep | step]); try (split_if; repeat (first [cstep | step])).
         all: try (leave; right; eexists; reflexivity).
         all: try (leave; left; eexists; split; [reflexivity|]; unfold native_farkas; rewrite Hinc, Hc, Zero; cbn [andb]; apply Z.ltb_lt; lia).
         all: try (eapply checked_combination_constant; [exact Hc | lia]).
         all: report. }

  destruct (nth_error (m0 :: ms0) i) as [[p mu]|] eqn:Ei; [|apply nth_error_None in Ei; lia].
  pose proof (every_nth _ _ _ _ _ Fm Ei) as [Fp Fmu]; cbn [fst snd] in Fp, Fmu. numerals.
  crun.
  all: try (leave; right; eexists; reflexivity).
  all: try (replace (Z.to_nat (Z.of_nat i - 1)) with (i - 1) by lia;
    destruct (nth_error (m0 :: ms0) (i - 1)) as [[p1 mu1]|] eqn:Ej; [|apply nth_error_None in Ej; cbn [Datatypes.length] in *; lia];
    pose proof (every_nth _ _ _ _ _ Fm Ej) as [Fp1 Fmu1]; cbn [fst snd] in Fp1, Fmu1; crun).
  all: try (leave; right; eexists; reflexivity).
  all: destruct (nth_error act p) as [row|] eqn:Er; [|apply nth_error_None in Er; lia].
  all: crun.
  all: pose proof (every_nth _ _ _ _ _ Fa Er) as (Fr1 & Fr2 & Fr3).
  all: eapply (wp_each_element (fun j s => exists rs' acc' g' m',
    s = State ((S (S n), Cell 0 (VInt (KU 64) (Z.of_nat i))) :: (S n, Cell 0 (V_wide c)) :: (n, Cell g' (coefficient_table rs')) :: N) m' /\
    m <= m' /\ checked_terms mu (firstn j (terms row)) acc = Some acc' /\ tabulates rs' acc') N);
    [eapply fetch_member; [eassumption | unfold enc_constraint; reflexivity] | cbn [memory]; extends_tac
    | eexists rs, acc, g, _; split; [reflexivity | split; [lia | split; [reflexivity | exact Ht]]]
    | intros j v0 q3 s3 Hv Fq Rq (rs' & acc' & g' & m' & -> & Hm' & Hct & Ht');
      rewrite nth_error_map in Hv; destruct (nth_error (terms row) j) as [[v a]|] eqn:Et; [|discriminate]; injection Hv as <-;
      pose proof (every_nth _ _ _ _ _ Fr2 Et) as [Fv Fav]; cbn [fst snd] in Fv, Fav; unfold enc_row in Fq; cbn [fst snd] in Fq;
      numerals;
      assert (Fq1 : fetch N (member q3 s_first) = Some (V_index v)) by (eapply fetch_member; [exact Fq | reflexivity]);
      assert (Fq2 : fetch N (member q3 s_second) = Some (V_wide a)) by (eapply fetch_member; [exact Fq | reflexivity]);
      destruct (tabulates_found rs' acc' v Ht') as (z & [[Fd Iz]|[Fd ->]] & Cz);
      repeat (first [cstep | step]); try (leave; right; eexists; reflexivity);
      try (match goal with |- exists _ _ _ _, _ => idtac end; wides;
        eexists _, _, _, _; split; [reflexivity|]; split; [lia|]; split;
        [ rewrite (firstn_snoc _ _ _ _ Et); eapply checked_terms_snoc; [exact Hct|]; rewrite Cz; apply checked_madd_kinds; eassumption
        | first [match goal with Iz : In (v, ?z) rs' |- _ => rewrite (set_found v z _ rs' (proj1 Ht') Iz) end
                | rewrite (set_row_set v 0 _ rs' (proj1 Ht'))];
          match goal with |- context [(?x + ?y * ?w)%Z] => replace (x + y * w)%Z with (coeff_at v acc' + mu * a)%Z by (rewrite Cz; ring) end;
          apply tabulates_add, Ht' ])


    | intros s3 (rs' & acc' & g' & m' & -> & Hm' & Hct & Ht'); repeat (first [cstep | step]) ].
  all: try (leave; right; eexists; reflexivity).
  all: wides.
  all: replace (Z.of_nat i + 1)%Z with (Z.of_nat (S i)) by lia.
  all: try (exists (S (List.length ms0) - S i); split; [cbn [Datatypes.length] in *; lia|];
  eexists (S i), rs', acc', _, g', _; split; [reflexivity|]; split; [reflexivity|];
  split; [lia|]; split; [cbn [Datatypes.length] in *; lia|];
  split; [eapply combination_step; [exact Ei | exact Hc | exact D0 | exact Er
    | rewrite length_map, firstn_all in Hct; exact Hct | apply checked_madd_kinds; eassumption] |];
  split; [exact Ht' | eapply increasing_firstn; [exact Ei | exact Hinc | ]];
  first [left; lia | right; eexists _, _; split; [eassumption | lia]]).
Qed.
#[export] Hint Resolve contradiction_spec : kernel_specs.
