(* The polynomial of a Work, its negation and the term it renders, in
   kernel/src/arithmetic.cpp, run from its source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelReader.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).

#[local] Hint Resolve inlined_term_primitive inlined_term_literal inlined_is_arithmetic inlined_arity inlined_fail inlined_overflow : inlined_functions.
#[local] Hint Resolve half_spec residue_spec mask_spec render_factors_spec : kernel_specs.

Lemma machine_width : forall w s, int_ty_ok w s = true -> unbounded w (sign_number s) = false -> (1 <= w <= 64)%nat.
Proof.
  intros w s Ok U. rewrite unbounded_sign in U. destruct (supported_cases w s Ok) as [[-> ->] | H]; [discriminate | exact H].
Qed.
Ltac machine_width :=
  match goal with D : unbounded ?w (sign_number ?s) = false, Ok : int_ty_ok ?w ?s = true |- _ =>
    lazymatch goal with _ : (1 <= w <= 64)%nat |- _ => fail | _ => pose proof (machine_width w s Ok D) end end.

Lemma negc_decided : forall w s c, int_ty_ok w s = true -> coefficient_range w c ->
  negc w c = if unbounded w (sign_number s) then (c <? 0)%Z else (2 ^ (Z.of_nat w - 1) <? c mod 18446744073709551616)%Z.
Proof.
  intros w s c Ok R. rewrite unbounded_sign. destruct (supported_cases w s Ok) as [[-> ->] | H]; [reflexivity|].
  destruct w as [|w']; [lia|]. cbn [Nat.eqb andb negc]. cbn [coefficient_range] in R.
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w')) 64 ltac:(lia) ltac:(lia)). rewrite (Z.mod_small c) by lia. reflexivity.
Qed.
Lemma addpos_next : forall w s l i km, nth_error l i = Some km ->
  fold_left (addpos w s) (firstn (S i) l) None = addpos w s (fold_left (addpos w s) (firstn i l) None) km.
Proof. intros w s l i km E. rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ E), fold_left_app. reflexivity. Qed.
Lemma subneg_next : forall w s l i km a0, nth_error l i = Some km ->
  fold_left (subneg w s) (firstn (S i) l) a0 = subneg w s (fold_left (subneg w s) (firstn i l) a0) km.
Proof. intros w s l i km a0 E. rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ E), fold_left_app. reflexivity. Qed.
Ltac decide_ltb := first [rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia].
Ltac decide_eqb := first [rewrite (proj2 (Z.eqb_eq _ _)) by lia | rewrite (proj2 (Z.eqb_neq _ _)) by lia].

Lemma finish_spec : forall refuse pa w s p M n,
  below n M -> fetch M pa = Some (enc_work w s p) -> poly_fits w p -> int_ty_ok w s = true ->
  wp (kernel refuse (here "finish" 0) [RLoc pa])
    (fun u r => memory u = M /\ n <= next u /\ r = RVal (enc_polynomial w s p)) (fun u e => memory u = M /\ only_allocation e) (State M n).
Proof.
  intros refuse pa w s p M n B A P Ok. assert (Ra : root pa < n) by (exact (fetch_root _ _ _ _ A B)). pose proof P as (Op & Ep & Lp & Cp).
  assert (Wc : fits_wide (snd p)) by (apply (coefficient_range_wide w); [destruct (supported_cases w s Ok) as [[-> _] | ?]; lia | exact Cp]).
  assert (Wc' : (-170141183460469231731687303715884105728 <= snd p < 170141183460469231731687303715884105728)%Z) by exact Wc.
  numerals. enter. unfold enc_work, enc_terms in *. reader_run.
  all: try (rewrite centered_small by exact Wc').
  all: try (split; [reflexivity|]); try reflexivity.
  all: lazymatch goal with |- wp _ _ _ {| memory := (?c, Cell _ (VObj ?C [(?f1, ?ty); (?f2, VVec ?t []); (?f3, V_wide ?k)])) :: ?R; next := ?nx |} =>
    eapply (wp_each_row (fun i st => exists g' n', nx <= n' /\
      st = State ((c, Cell g' (VObj C [(f1, ty); (f2, VVec t (map enc_monomial (firstn i (fst p)))); (f3, V_wide k)])) :: R) n') M (member pa 131%positive));
    [ eapply fetch_member; [exact A | reflexivity]
    | cbn [memory]; intros ? ? Hx; cbn [lookup]; rewrite (proj2 (Nat.eqb_neq _ c)) by (pose proof (B _ _ Hx); lia); exact Hx
    | exists 1, nx; split; [lia | reflexivity]
    | let i := fresh "i" in let v := fresh "v" in let q0 := fresh "q" in let st := fresh "st" in
      let Hi := fresh "Hi" in let Fq := fresh "Fq" in let Rq := fresh "Rq" in
      intros i v q0 st Hi Fq Rq (g' & n' & Ln & ->);
      rewrite nth_error_map in Hi; let km := fresh "km" in let Ei := fresh "Ei" in
      destruct (nth_error (fst p) i) as [km|] eqn:Ei; [|discriminate]; injection Hi as <-; unfold factor_row in Fq; cbn [fst snd] in Fq;
      let Nk := fresh "Nk" in let Lk := fresh "Lk" in let Tk := fresh "Tk" in let Nc := fresh "Nc" in let Rc := fresh "Rc" in
      pose proof Ep as Ep'; apply every_forall in Ep'; rewrite Forall_forall in Ep';
      destruct (Ep' _ (nth_error_In _ _ Ei)) as (Nk & Lk & Tk & Nc & Rc); clear Ep';
      unfold enc_factors in *; reader_run;
      try (exists (Datatypes.S g'); eexists; split; cycle 1;
        assert (Wk : (-170141183460469231731687303715884105728 <= snd km < 170141183460469231731687303715884105728)%Z)
          by (exact (coefficient_range_wide w _ ltac:(destruct (supported_cases w s Ok) as [[-> _] | ?]; lia) Rc));
        [rewrite centered_small by exact Wk; rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ Ei), map_app; reflexivity | lia]);
      try reflexivity
    | let st := fresh "st" in intros st (g' & n' & Ln & ->); rewrite length_map, firstn_all ]
  end.
  all: repeat (first [match goal with HK : forall (t : state) c, _ -> ?K t c |- ?K _ _ => apply HK; cbv beta iota end | progress reader_run]).
  all: split; [reflexivity|]; split; [cbn [next]; lia | reflexivity].
Qed.

Definition negm (w : nat) (m : mono) : mono := (fst m, ((- snd m) mod tmod w)%Z).
Lemma pneg_negm : forall w p, pneg (tmod w) p = (map (negm w) (fst p), ((- snd p) mod tmod w)%Z).
Proof. reflexivity. Qed.

Lemma list_set_middle : forall A (a x : A) l r, list_set (List.length l) a (l ++ x :: r)%list = Some (l ++ a :: r)%list.
Proof. intros A a x l r. induction l as [|y l IH]; [reflexivity|]. cbn [List.length List.app list_set]. rewrite IH. reflexivity. Qed.
Lemma set_coefficient : forall C ty t k A km B y i, List.length A = i ->
  path_set [PField 101%positive; PIdx i; PField 99%positive] (V_wide y)
    (VObj C [(100%positive, ty); (101%positive, VVec t (map enc_monomial (A ++ km :: B))); (102%positive, k)])
  = Some (VObj C [(100%positive, ty); (101%positive, VVec t (map enc_monomial (A ++ (fst km, y) :: B))); (102%positive, k)]).
Proof.
  intros C ty t k A km B y i <-. rewrite !map_app. cbn [map].
  cbn [path_set step_get field_get Pos.eqb]. rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Nat.sub_diag.
  cbn [nth_error enc_monomial step_get field_get Pos.eqb path_set step_set field_set option_map].
  rewrite <- (length_map enc_monomial A), list_set_middle. reflexivity.
Qed.

Lemma negate_range : forall w c, w <= 64 -> coefficient_range w c -> coefficient_range w ((- c) mod tmod w)%Z.
Proof.
  intros [|w] c Wd R.
  - rewrite coefficient_range_unbounded. cbn [coefficient_range] in *. lia.
  - rewrite tmod_machine by lia. apply coefficient_range_mod. lia.
Qed.
Lemma negm_step : forall w l i km, nth_error l i = Some km ->
  (map (negm w) (firstn (S i) l) ++ skipn (S i) l)%list = (map (negm w) (firstn i l) ++ (fst km, ((- snd km) mod tmod w)%Z) :: skipn (S i) l)%list.
Proof. intros w l i km E. rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ E), map_app, <- app_assoc. reflexivity. Qed.

Lemma monomial_copies : forall w m, mono_fits w m -> copying (enc_monomial m) = CopyOk.
Proof.
  intros w m (_ & _ & T & _). apply copies_object, copies_field; [apply trees_copy, T|].
  apply copies_field; [reflexivity | reflexivity].
Qed.
Lemma polynomial_copies : forall w s p, every (mono_fits w) (fst p) -> copying (enc_polynomial w s p) = CopyOk.
Proof.
  intros w s p H. apply copies_object, copies_field; [apply int_copies|].
  apply copies_field; [eapply copies_vector_all; [intros m Hm; exact (monomial_copies w m Hm) | exact H] | apply copies_field; reflexivity].
Qed.
#[export] Hint Resolve monomial_copies polynomial_copies : copies.

Lemma negated_spec : forall refuse pp w s p M n,
  below n M -> fetch M pp = Some (enc_polynomial w s p) -> poly_fits w p -> int_ty_ok w s = true ->
  wp (kernel refuse (here "negated" 0) [RLoc pp])
    (fun u r => memory u = M /\ n <= next u /\ r = RVal (enc_polynomial w s (pneg (tmod w) p))) (fun u e => memory u = M /\ only_allocation e) (State M n).
Proof.
  intros refuse pp w s p M n B A P Ok. assert (Ra : root pp < n) by (exact (fetch_root _ _ _ _ A B)). pose proof P as (Op & Ep & Lp & Cp).
  assert (Wd : w <= 64) by (destruct (supported_cases w s Ok) as [[-> _] | ?]; lia).
  numerals. enter. reader_run.
  all: try (split; [reflexivity|]); try reflexivity.
  all: lazymatch goal with |- wp _ _ _ {| memory := (?c, Cell ?g (VObj ?C [(?f1, ?ty); (?f2, VVec ?t ?xs); (?f3, ?k)])) :: ?R; next := ?nx |} =>
    eapply (wp_each_place (fun i st => exists n', nx <= n' /\
      st = State ((c, Cell g (VObj C [(f1, ty); (f2, VVec t (map enc_monomial (map (negm w) (firstn i (fst p)) ++ skipn i (fst p)))); (f3, k)])) :: R) n')
      ((c, Cell g (VObj C [(f1, ty); (f2, VVec t xs); (f3, k)])) :: R) (member (at_cell c) f2) (Cell g (VObj C [(f1, ty); (f2, VVec t xs); (f3, k)])));
    [ cbn [root member at_cell lookup]; rewrite Nat.eqb_refl; reflexivity
    | own_fetch
    | cbn [memory]; intros ? ? Hx; exact Hx
    | exists nx; split; [lia | reflexivity]
    | let i := fresh "i" in let st := fresh "st" in let Hi := fresh "Hi" in
      intros i st Hi (n' & Ln & ->); rewrite length_map in Hi; change (i < List.length (fst p)) in Hi;
      let km := fresh "km" in let Ei := fresh "Ei" in
      destruct (nth_error (fst p) i) as [km|] eqn:Ei; [|apply nth_error_None in Ei; lia];
      rewrite (skipn_nth _ _ _ _ Ei); unfold element_at; cbn [root member at_cell version path generation List.app];
      let Fe := fresh "Fe" in
      assert (Fe : fetch ((c, Cell g (VObj C [(f1, ty); (f2, VVec t (map enc_monomial (map (negm w) (firstn i (fst p)) ++ km :: skipn (S i) (fst p)))); (f3, k)])) :: R)
                     (Place c (Some g) [PField f2; PIdx i]) = Some (enc_monomial km))
        by (rewrite fetch_here_at; cbn [path_get step_get field_get Pos.eqb]; rewrite map_app, nth_error_app2 by (rewrite !length_map, length_firstn; lia);
            rewrite !length_map, length_firstn, Nat.min_l, Nat.sub_diag by lia; reflexivity);
      apply wp_chain; eapply wp_peek; [exact Fe|]; cbv beta iota; reader_run;
      let Rk := fresh "Rk" in
      assert (Rk : coefficient_range w (snd km))
        by (pose proof Ep as Ep'; apply every_forall in Ep'; rewrite Forall_forall in Ep'; exact (proj2 (proj2 (proj2 (proj2 (Ep' _ (nth_error_In _ _ Ei)))))));
      eapply wp_pure;
        [eapply ring_negate_spec; [below_tac | cbn [gives memory]; own_fetch | cbn [gives memory]; eapply fetch_member; [exact Fe | reflexivity] | exact Ok | unfold fits_width; lia | exact Rk]
        | let n2 := fresh "n" in let r2 := fresh "r" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 r2 L2 Y; cbv beta iota; unfold yields in Y; subst r2
        | let n2 := fresh "n" in let e2 := fresh "e" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 e2 L2 Y];
      reader_run;
      try (eapply wp_store_int; [cbn [memory]; eapply fetch_member; [exact Fe | reflexivity] | right; eexists; reflexivity | convert_tac |];
        eapply wp_store; [apply assign_here_at; apply set_coefficient; rewrite length_map, length_firstn; lia|]);
      reader_run;
      try (let Wn := fresh "Wn" in
        assert (Wn : (-170141183460469231731687303715884105728 <= (- snd km) mod tmod w < 170141183460469231731687303715884105728)%Z)
          by (exact (coefficient_range_wide w _ Wd (negate_range w _ Wd Rk)));
        eexists; split; [|cbn [root]; rewrite centered_small by exact Wn; rewrite (negm_step w _ _ _ Ei); reflexivity]; lia)
    | let st := fresh "st" in intros st (n' & Ln & ->); rewrite length_map, firstn_all, skipn_all, app_nil_r ]
  end.
  all: try assumption.
  all: repeat (first [match goal with HK : forall (t : state) c, _ -> ?K t c |- ?K _ _ => apply HK; cbv beta iota end | progress reader_run]).
  all: try assumption.
  all: assert (Wn : (-170141183460469231731687303715884105728 <= (- snd p) mod tmod w < 170141183460469231731687303715884105728)%Z)
         by (exact (coefficient_range_wide w _ Wd (negate_range w _ Wd Cp))).
  all: split; [reflexivity|]; split; [cbn [next]; lia|]. all: rewrite centered_small by exact Wn; reflexivity.
Qed.

Lemma render_spec : forall refuse pp w s p M n,
  below n M -> fetch M pp = Some (enc_polynomial w s p) -> poly_fits w p -> int_ty_ok w s = true ->
  wp (kernel refuse (here "render" 0) [RLoc pp])
    (fun u r => memory u = M /\ n <= next u /\ r = RVal (enc_of_term (render w s p))) (fun u e => memory u = M /\ only_allocation e) (State M n).
Proof.
  intros refuse pp w s p M n B A P Ok. assert (Ra : root pp < n) by (exact (fetch_root _ _ _ _ A B)). pose proof P as (Op & Ep & Lp & Cp).
  assert (Wd : w <= 64) by (destruct (supported_cases w s Ok) as [[-> _] | ?]; lia).
  assert (Fw : fits_width w) by (unfold fits_width; lia).
  numerals. enter. reader_run.
  all: try (split; [reflexivity|]); try reflexivity.
  all: lazymatch goal with |- wp _ _ _ {| memory := (?c, Cell ?g0 (VOpt ?t None)) :: ?R; next := ?nx |} =>
    eapply (wp_each_element (fun i st => exists g' n', nx <= n' /\
      st = State ((c, Cell g' (VOpt t (option_map enc_of_term (fold_left (addpos w s) (firstn i (fst p)) None)))) :: R) n')
      M (member pp 101%positive));
    [ eapply fetch_member; [exact A | reflexivity]
    | cbn [memory]; intros ? ? Hx; cbn [lookup]; rewrite (proj2 (Nat.eqb_neq _ c)) by (pose proof (B _ _ Hx); lia); exact Hx
    | exists g0, nx; split; [lia | reflexivity]
    | let i := fresh "i" in let v := fresh "v" in let q0 := fresh "q" in let st := fresh "st" in
      let Hi := fresh "Hi" in let Fq := fresh "Fq" in let Rq := fresh "Rq" in
      intros i v q0 st Hi Fq Rq (g' & n' & Ln & ->);
      rewrite nth_error_map in Hi; let km := fresh "km" in let Ei := fresh "Ei" in
      destruct (nth_error (fst p) i) as [km|] eqn:Ei; [|discriminate]; injection Hi as <-;
      let Nk := fresh "Nk" in let Lk := fresh "Lk" in let Tk := fresh "Tk" in let Nc := fresh "Nc" in let Rc := fresh "Rc" in
      pose proof Ep as Ep'; apply every_forall in Ep'; rewrite Forall_forall in Ep';
      destruct (Ep' _ (nth_error_In _ _ Ei)) as (Nk & Lk & Tk & Nc & Rc); clear Ep';
      apply wp_chain; eapply wp_peek; [cbn [memory]; rewrite fetch_there by (rewrite Rq; cbn [root member]; lia); exact Fq|]; cbv beta iota;
      let Wk := fresh "Wk" in let Wk' := fresh "Wk" in let Ea := fresh "Ea" in let a := fresh "a" in
      assert (Wk : fits_wide (snd km)) by (exact (coefficient_range_wide w _ Wd Rc));
      assert (Wk' : (-170141183460469231731687303715884105728 <= snd km < 170141183460469231731687303715884105728)%Z) by exact Wk;
      destruct (fold_left (addpos w s) (firstn i (fst p)) None) as [a|] eqn:Ea; cbn [option_map] in *;
      repeat (first [progress reader_run | machine_width | progress (rewrite ?centered_small in * by exact Wk')]);
      try reflexivity; try assumption;
      try (match goal with |- (0 <= 2 ^ (Z.of_nat ?w0 - 1) <= _)%Z => destruct (half_bounds w0 ltac:(assumption)); lia end);
      try (match goal with |- exists _ _, _ /\ _ = _ =>
        do 2 eexists; split; cycle 1;
          [ rewrite (addpos_next w s _ _ _ Ei), Ea; unfold addpos; rewrite (negc_decided w s _ Ok Rc);
            destruct (unbounded w (sign_number s)) eqn:Du; (first [congruence | rewrite (proj2 (Z.ltb_lt (snd km) 0)) by lia | rewrite (proj2 (Z.ltb_ge (snd km) 0)) by lia
              | rewrite (proj2 (Z.ltb_lt (2 ^ (Z.of_nat w - 1)) (snd km mod 18446744073709551616))) by lia
              | rewrite (proj2 (Z.ltb_ge (2 ^ (Z.of_nat w - 1)) (snd km mod 18446744073709551616))) by lia]); cbv iota;
            cbn [option_map]; unfold scaled;
            try (first [rewrite (proj2 (Z.eqb_eq (snd km) 1)) by lia | rewrite (proj2 (Z.eqb_neq (snd km) 1)) by lia]); cbv iota; reflexivity
          | lia ] end)
    | let st := fresh "st" in intros st (g' & n' & Ln & ->); rewrite length_map, firstn_all ]
  end.
  all: report.
Abort.
