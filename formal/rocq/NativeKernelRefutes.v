(* Checker::check of certificate.cpp and the function that starts it: a
   certificate the kernel accepts refutes the system. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import CheckedSubstitution Certificate NativeArithmeticCertificate.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelBoxes NativeKernelInterface NativeKernelCertificate NativeKernelContradiction.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition answers (s : system) (act : list constraint) (k : certificate) (r : rv) : Prop :=
  (exists w, r = RVal (VExp RUnit RStr true w) /\ Certificate.refutes s act k = true) \/
  (exists text, r = RVal (VExp RUnit RStr false (VStr text))).
(* Checker::check on a certificate node. The checker is in cell a; everything
   else of the caller is stated in M0, which lacks that cell. *)
Definition check_at (refuse : platform) (k : certificate) : Prop :=
  forall s v L ps pl a q act nodes depth g M0 N n,
  below n N -> extends M0 N -> below a M0 ->
  lookup a N = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 ps = Some v -> system_object s v -> system_fits s -> fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate k) -> fits_certificate k -> every constraint_fits act -> fits_size (List.length act) ->
  (Z.of_nat depth < 4294967296)%Z -> nodes <= max_certificate_nodes L ->
  wp (kernel refuse (here "Checker::check" 0) [RLoc (at_cell a); RLoc q; RVal (VInt (KU 32) (Z.of_nat depth))])
    (fun t r => n <= next t /\ (exists g' nodes', nodes' <= max_certificate_nodes L /\
        memory t = update a (Cell g' (checker_object ps pl act nodes')) N) /\ answers s act k r)
    (fun t x => n <= next t /\ (exists c, memory t = update a c N) /\ only_allocation x) (State N n).
Ltac cgo := repeat first [cstep | step].
Ltac crun := repeat (cgo; try (split_if; try (exfalso; congruence))).
(* A reference parameter bound to an object of the caller. *)
Lemma bound_place : forall A refuse layout t p v (k : place -> exec A) Q E N n,
  fetch N p = Some v -> (t = RAny \/ has_type t v = true) -> wp (k p) Q E (State N n) ->
  wp (bind_reference refuse layout t (RLoc p) k) Q E (State N n).
Proof.
  intros A refuse layout t p v k Q E N n G T W. unfold bind_reference. destruct T as [->|T]; [exact W|].
  assert (Hp : wp (chain (peek p) (fun v0 => if has_type t v0 || match v0 with VMoved => true | _ => false end
                                          then k p else undefined)) Q E (State N n)).
  { apply wp_chain. eapply wp_peek; [exact G|]. rewrite T. exact W. }
  destruct t; try exact Hp; exact W.
Qed.
Lemma wp_initialize_braced : forall refuse layout k l z (Q : state -> value -> Prop) E s,
  in_kind k z = true -> Q s (VInt k z) -> wp (initialize refuse layout (RInt k) (VInit [VInt l z])) Q E s.
Proof.
  intros refuse layout k l z Q E s H HQ.
  assert (R : initialize refuse layout (RInt k) (VInit [VInt l z]) = of_option (if in_kind k z then Some (VInt k z) else None)) by reflexivity.
  rewrite R, H. apply wp_ret, HQ.
Qed.
#[local] Hint Resolve certificate_copies : copies.
Ltac kstep :=
  first [ lazymatch goal with |- wp (initialize _ _ (RInt _) (VInit [VInt _ _])) _ _ _ => eapply wp_initialize_braced; [solve [range] | cbv beta iota] end
        | lazymatch goal with |- wp (bind_reference _ _ _ (RLoc _) _) _ _ _ => eapply bound_place; [fetch_tac | first [right; reflexivity | left; reflexivity] | cbv beta] end
        | cstep | step | progress (rewrite ?update_cons by lia; rewrite ?update_update) ].
Ltac kgo := repeat (repeat kstep; try (split_if; try (exfalso; congruence))).
(* The checker as it was, or with one more node counted. *)
Ltac kclose :=
  cbv beta; cbn [next memory]; split; [lia|]; split;
  [ first [ eexists _, _; split; [|symmetry; apply update_self; eassumption]; lia
          | eexists _, (S _); split; [|unfold checker_object; rewrite Nat2Z.inj_succ, <- Z.add_1_r; reflexivity]; lia
          | eexists; symmetry; apply update_self; eassumption | eexists; reflexivity ]
  | first [reflexivity | assumption | right; eexists; reflexivity] ].
Ltac kstart :=
  intros s v L ps pl a q act nodes depth g M0 N n B X Ba La Fs So Sf Fl Lf Gk Fk Fa Sa D Hn;
  assert (a < n) by (eapply B; eassumption); unfold checker_object in La; destruct So as (vs & Lv & ->);
  pose proof Fl as Fl0; pose proof Lf as Lf0; unfold enc_limits in Fl; unfold limits_fit in Lf; destruct Lf as (_ & Ld & _ & _ & _ & Lc); numerals;
  enter.
Ltac kprefix := kstart; kgo; try solve [kclose].
Ltac resume := match goal with K : forall _ _, _ -> ?Q _ _ |- ?Q _ _ => apply K; clear K; cbv beta iota end.
Ltac counted ps pl act nodes :=
  match goal with |- context [update _ (Cell _ ?o) _] => replace o with (checker_object ps pl act (S nodes))
    by (unfold checker_object; rewrite Nat2Z.inj_succ, <- Z.add_1_r; reflexivity) end.
Lemma check_farkas : forall refuse ms, check_at refuse (FarkasSum ms).
Proof.
  intros refuse ms. kprefix.
  counted ps pl act nodes.
  cbn [fits_certificate] in Fk. destruct Fk as [Sm Fm].
  assert (X' : forall c, extends M0 (update a c N)) by (intros c; eapply extends_update; eauto).
  eapply wp_pure; [eapply (contradiction_spec refuse _ _ ps pl act (S nodes) ms); eauto | |].
  - below_tac.
  - fetch_tac.
  - fetch_tac.
  - cbv beta. intros n' r Ln A. destruct A as [(w & -> & A) | (text & ->)]; kgo; cbv beta; cbn [next memory]; (split; [lia|]; split;
      [eexists _, (S nodes); split; [lia|reflexivity] |]).
    + left. exists w. split; [reflexivity|]. apply native_farkas_refines, A.
    + right. exists text. reflexivity.
  - cbv beta. intros n' e Ln A. kgo. cbv beta; cbn [next memory]. split; [lia|]. split; [eexists; reflexivity | exact A].
Qed.
(* A by-value argument which shows a constraint: the object stays, or is moved
   from. *)
Definition shows_constraint (refuse : platform) (arg : rv) (m : constraint) (N N1 : heap) : Prop :=
  forall n (Q : state -> value -> Prop) (E : state -> exception_kind -> Prop),
  (forall n', n <= n' -> Q (State N1 n') (enc_constraint m)) -> (forall n' x, n <= n' -> only_allocation x -> E (State N n') x) ->
  wp (obtain refuse arg) Q E (State N n).
Definition descend_at (refuse : platform) (k : certificate) : Prop :=
  forall s v L ps pl a q act nodes depth dp g M0 N N1 n arg m,
  below n N -> below n N1 -> extends M0 N1 -> below a M0 ->
  lookup a N1 = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 ps = Some v -> system_object s v -> system_fits s -> fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate k) -> fits_certificate k -> every constraint_fits act -> fits_size (List.length act) ->
  (Z.of_nat depth < 4294967296)%Z -> nodes <= max_certificate_nodes L ->
  shows_constraint refuse arg m N N1 -> constraint_fits m ->
  fetch N1 dp = Some (VInt (KU 32) (Z.of_nat depth)) ->
  wp (kernel refuse (here "Checker::descend" 0) [RLoc (at_cell a); arg; RLoc q; RLoc dp])
    (fun t r => n <= next t /\ (exists g' nodes', nodes' <= max_certificate_nodes L /\ memory t = update a (Cell g' (checker_object ps pl act nodes')) N1) /\ answers s (act ++ [m]) k r)
    (fun t x => n <= next t /\ (memory t = N \/ exists c, memory t = update a c N1) /\ only_allocation x) (State N n).
Lemma descend_ready : forall refuse k, check_at refuse k ->
  forall s v L ps pl a q act nodes depth dp g M0 N N1 n arg m,
  below n N -> below n N1 -> extends M0 N1 -> below a M0 ->
  lookup a N1 = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 ps = Some v -> system_object s v -> system_fits s -> fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate k) -> fits_certificate k -> every constraint_fits act -> fits_size (List.length act) ->
  (Z.of_nat depth < 4294967296)%Z -> nodes <= max_certificate_nodes L ->
  shows_constraint refuse arg m N N1 -> constraint_fits m ->
  gives N1 dp (VInt (KU 32) (Z.of_nat depth)) ->
  wp (kernel refuse (here "Checker::descend" 0) [RLoc (at_cell a); arg; RLoc q; dp])
    (fun t r => n <= next t /\ (exists g' nodes', nodes' <= max_certificate_nodes L /\ memory t = update a (Cell g' (checker_object ps pl act nodes')) N1) /\ answers s (act ++ [m]) k r)
    (fun t x => n <= next t /\ (memory t = N \/ exists c, memory t = update a c N1) /\ only_allocation x) (State N n).
Proof.
  intros refuse k IH s v L ps pl a q act nodes depth dp g M0 N N1 n arg m B B1 X Ba La Fs So Sf Fl Lf Gk Fk Fa Sa D Hn Ha Fm Fd.
  assert (a < n) by (eapply B1; eassumption). unfold checker_object in La. destruct m as [ts c]. numerals.
  enter. kgo. apply Ha; [intros n' Ln | intros n' x Ln Ax]; unfold enc_constraint; kgo.
  all: try (match goal with |- _ /\ _ /\ only_allocation _ =>
    cbv beta; cbn [next memory]; split; [lia|];
    split; [first [left; reflexivity | right; eexists; symmetry; apply update_self; exact La] | first [reflexivity | assumption]] end).
  - cbv beta; cbn [next memory]. split; [lia|]. split; [|right; eexists; reflexivity].
    eexists _, nodes. split; [exact Hn|]. symmetry. apply update_self. exact La.
  - assert (Em : map enc_constraint act ++ [enc_constraint {| terms := ts; constant := c |}] = map enc_constraint (act ++ [{| terms := ts; constant := c |}]))
      by (rewrite map_app; reflexivity).
    match goal with |- context [VObj ?C (?f :: ?g :: (?l, VVec ?t (map enc_constraint act ++ ?z)) :: ?w)] =>
      change (VObj C (f :: g :: (l, VVec t (map enc_constraint act ++ z)) :: w)) with
        (VObj C (f :: g :: (l, VVec t (map enc_constraint act ++ [enc_constraint {| terms := ts; constant := c |}])) :: w)) end.
    rewrite Em. replace (Z.of_nat depth + 1)%Z with (Z.of_nat (S depth)) by lia.
    eapply wp_mono; [eapply (IH s v L ps pl a q (act ++ [{| terms := ts; constant := c |}]) nodes (S depth) (S g) M0); eauto | |].
    + below_tac.
    + extends_tac.
    + lookup_tac.
    + apply every_app; assumption.
    + rewrite length_app, Nat.add_1_r. exact G.
    + lia.
    + cbv beta. intros [t nt] r (Lt & (g' & nodes' & Hn' & Mt) & A). cbn [memory next] in Mt, Lt. subst t.
      rewrite ?update_cons by lia. rewrite ?update_update. unfold checker_object.
      rewrite <- Em.
      destruct A as [(w & -> & A) | (text & ->)]; kgo;
        (destruct (map enc_constraint act ++ [enc_constraint {| terms := ts; constant := c |}]) as [|x xs] eqn:Ex;
          [destruct (map enc_constraint act); discriminate Ex|]);
        kgo; rewrite <- Ex, removelast_last; kgo; cbv beta; cbn [next memory]; (split; [lia|]);
        (split; [eexists _, nodes'; split; [exact Hn' | reflexivity] |]).
      * left. eexists. split; [reflexivity | exact A].
      * right. eexists. reflexivity.
    + cbv beta. intros [t nt] e (Lt & (c0 & Mt) & A). cbn [memory next] in Mt, Lt. subst t.
      rewrite ?update_cons by lia. rewrite ?update_update. kgo.
      cbv beta; cbn [next memory]. split; [lia|]. split; [right; eexists; reflexivity | exact A].
Qed.
Lemma descend_spec : forall refuse k, check_at refuse k -> descend_at refuse k.
Proof.
  intros refuse k H s v L ps pl a q act nodes depth dp g M0 N N1 n arg m.
  exact (descend_ready refuse k H s v L ps pl a q act nodes depth (RLoc dp) g M0 N N1 n arg m).
Qed.

Lemma constraint_copies : forall ts c, copying (VObj C_LinearConstraint
  [(F_terms, VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) ts)); (F_constant, V_wide c)]) = CopyOk.
Proof.
  intros ts c. apply copies_object, copies_field; [|reflexivity]. rewrite copying_vector. apply copying_all_ok, Forall_forall. reflexivity.
Qed.
#[export] Hint Resolve constraint_copies : copies.
Lemma shows_object : forall refuse p m N, fetch N p = Some (enc_constraint m) -> shows_constraint refuse (RLoc p) m N N.
Proof.
  intros refuse p [ts c] N F n Q E HQ HE. unfold enc_constraint in *. cbn [terms constant] in *. kgo; first [apply HQ; lia | apply HE; [lia | first [reflexivity | assumption]]].
Qed.
Lemma shows_moved : forall refuse p m N N1, fetch N p = Some (enc_constraint m) ->
  assign false N p (moved_from (enc_constraint m)) = Some N1 -> shows_constraint refuse (RMove p) m N N1.
Proof.
  intros refuse p [ts c] N N1 F G n Q E HQ HE. unfold enc_constraint in *. cbn [terms constant] in *. kgo.
  eapply wp_store; [exact G|]. kgo. apply HQ. lia.
Qed.
Lemma descend_here : forall refuse k, check_at refuse k ->
  forall s v L ps pl a q act nodes depth dp g M0 N n r m,
  below n N -> extends M0 N -> below a M0 ->
  lookup a N = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 ps = Some v -> system_object s v -> system_fits s -> fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate k) -> fits_certificate k -> every constraint_fits act -> fits_size (List.length act) ->
  (Z.of_nat depth < 4294967296)%Z -> nodes <= max_certificate_nodes L ->
  fetch M0 r = Some (enc_constraint m) -> constraint_fits m ->
  fetch N dp = Some (VInt (KU 32) (Z.of_nat depth)) ->
  wp (kernel refuse (here "Checker::descend" 0) [RLoc (at_cell a); RLoc r; RLoc q; RLoc dp])
    (fun t r => n <= next t /\ (exists g' nodes', nodes' <= max_certificate_nodes L /\
        memory t = update a (Cell g' (checker_object ps pl act nodes')) N) /\ answers s (act ++ [m]) k r)
    (fun t x => n <= next t /\ (exists c, memory t = update a c N) /\ only_allocation x) (State N n).
Proof.
  intros refuse k IH s v L ps pl a q act nodes depth dp g M0 N n r m B X Ba La Fs So Sf Fl Lf Gk Fk Fa Sa D Hn Fr Fm Fd.
  eapply wp_mono; [eapply (descend_spec refuse k IH s v L ps pl a q act nodes depth dp g M0 N N); eauto | |].
  - apply shows_object. eapply fetch_extends; eauto.
  - cbv beta. auto.
  - cbv beta. intros t x (Lt & [E | E] & A); (split; [exact Lt|]; split; [|exact A]); [|exact E].
    eexists. rewrite E. symmetry. apply update_self. exact La.
Qed.
Lemma descend_value : forall refuse k, check_at refuse k ->
  forall s v L ps pl a q act nodes depth g M0 N n m,
  below n N -> extends M0 N -> below a M0 ->
  lookup a N = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 ps = Some v -> system_object s v -> system_fits s -> fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate k) -> fits_certificate k -> every constraint_fits act -> fits_size (List.length act) ->
  (Z.of_nat depth < 4294967296)%Z -> nodes <= max_certificate_nodes L ->
  constraint_fits m ->
  wp (kernel refuse (here "Checker::descend" 0) [RLoc (at_cell a); RVal (enc_constraint m); RLoc q; RVal (V_index depth)])
    (fun t r => n <= next t /\ (exists g' nodes', nodes' <= max_certificate_nodes L /\
        memory t = update a (Cell g' (checker_object ps pl act nodes')) N) /\ answers s (act ++ [m]) k r)
    (fun t x => n <= next t /\ (exists c, memory t = update a c N) /\ only_allocation x) (State N n).
Proof.
  intros refuse k IH s v L ps pl a q act nodes depth g M0 N n m B X Ba La Fs So Sf Fl Lf Gk Fk Fa Sa D Hn Fm.
  eapply wp_mono; [eapply (descend_ready refuse k IH s v L ps pl a q act nodes depth (RVal (V_index depth)) g M0 N N n (RVal (enc_constraint m)) m); eauto | |].
  - intros j Q E OK _. apply wp_ret, OK, le_n.
  - reflexivity.
  - cbv beta. auto.
  - cbv beta. intros t x (Lt & [E | E] & A); (split; [exact Lt|]; split; [|exact A]); [|exact E].
    eexists. rewrite E. symmetry. apply update_self. exact La.
Qed.
Ltac case_go := repeat (repeat first [copy_once | kstep]; try (split_if; try (exfalso; congruence))).
Lemma check_cases : forall refuse i k1 k2, check_at refuse k1 -> check_at refuse k2 -> check_at refuse (DisjunctionCases i k1 k2).
Proof.
  intros refuse i k1 k2 IH1 IH2. kprefix.
  all: pose proof Sf as (_ & _ & _ & Sd & Fd); cbn [fits_certificate] in Fk; destruct Fk as (Ii & Fk1 & Fk2); numerals; try solve [split; lia].
  - destruct (nth_error (disjunctions s) i) as [[m0 m1]|] eqn:Ei; [|apply nth_error_None in Ei; lia].
    assert (Em : nth_error (map enc_disjunction (disjunctions s)) i = Some (enc_disjunction (m0, m1)))
      by (rewrite nth_error_map, Ei; reflexivity).
    pose proof (every_nth _ _ _ _ _ Fd Ei) as [Fm0 Fm1]. cbn [fst snd] in Fm0, Fm1.
    case_go; try solve [kclose].
    counted ps pl act nodes.
    assert (X' : forall c, extends M0 (update a c N)) by (intros c; eapply extends_update; eauto).
    eapply wp_mono; [eapply (descend_value refuse k1 IH1 s _ L ps pl a q3 act (S nodes) depth g M0 _ _ m0); eauto | |].
    + below_tac.
    + extends_tac.
    + lookup_tac.
    + eexists. split; [exact Lv | reflexivity].
    + lia.
    + cbv beta. intros [t nt] r (Lt & (g1 & nodes1 & Hn1 & Mt) & A). cbn [memory next] in Mt, Lt. subst t.
      rewrite ?update_cons by lia. rewrite ?update_update.
      destruct A as [(w & -> & A) | (text & ->)]; case_go; try solve [kclose].
      { 
        eapply wp_mono; [eapply (descend_value refuse k2 IH2 s _ L ps pl a q5 act nodes1 depth g1 M0 _ _ m1); eauto | |].
        + below_tac.
        + extends_tac.
        + lookup_tac.
        + eexists. split; [exact Lv | reflexivity].
        + cbv beta. intros [t nt'] r (Lt' & (g2 & nodes2 & Hn2 & Mt) & A'). cbn [memory next] in Mt, Lt'. subst t.
          rewrite ?update_cons by lia. rewrite ?update_update.
          destruct A' as [(w' & -> & A') | (text & ->)]; case_go; try solve [kclose]; cbv beta; cbn [next memory]; (split; [lia|]);
            (split; [eexists _, nodes2; split; [exact Hn2 | reflexivity] |]).
          * left. eexists. split; [reflexivity|]. eapply refutes_cases; eassumption.
          * right. eexists. reflexivity.
        + cbv beta. intros [t nt'] e (Lt' & (c0 & Mt) & A'). cbn [memory next] in Mt, Lt'. subst t.
          rewrite ?update_cons by lia. rewrite ?update_update. kgo.
          cbv beta; cbn [next memory]. split; [lia|]. split; [eexists; reflexivity | exact A']. }
      { cbv beta; cbn [next memory]. split; [lia|]. split; [eexists _, nodes1; split; [exact Hn1 | reflexivity] | right; eexists; reflexivity]. }
    + cbv beta. intros [t nt'] e (Lt' & (c0 & Mt) & A'). cbn [memory next] in Mt, Lt'. subst t.
      rewrite ?update_cons by lia. rewrite ?update_update. kgo.
      cbv beta; cbn [next memory]. split; [lia|]. split; [eexists; reflexivity | exact A'].
Qed.
Definition split_row (m : nat) (vc : nat * Z) : bool := Nat.ltb (fst vc) m && negb (Z.eqb (snd vc) 0).
Lemma collect_total : forall A B (f : A -> B) l, collect (map (fun x => Some (f x)) l) = Some (map f l).
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [map collect]. rewrite IH. reflexivity. Qed.
Ltac moved_tac :=
  match goal with |- assign _ _ _ (moved_from ?v) = _ =>
    let x := eval cbn [moved_from Pos.eqb is_scalar enc_constraint terms constant s_pair] in (moved_from v) in change (moved_from v) with x end; assign_tac.
(* The conditions of a call of descend, beside the argument. *)
Ltac descend_sides :=
  first [ eassumption | solve [below_tac] | solve [extends_tac] | solve [lookup_tac] | solve [fetch_tac] | lia
        | eexists; split; [eassumption | reflexivity] ].

(* The move changes a local cell. All six orders give the same changed heap,
   the same constraint and a reference to the same subcertificate. Carry one
   continuation through the proof of the recursive check. *)
Ltac split_arguments refuse M0 a depth p arg k :=
  match goal with |- wp _ ?K ?X (State ?M ?n) =>
    let Assign := fresh "Assign" in
    eassert (Assign : assign false M (at_cell p) (moved_from (enc_constraint arg)) = Some _)
       by (try unfold negate_plus_one; moved_tac);
    lazymatch type of Assign with _ = Some ?M' =>
      let Then := fresh "Then" in
      assert (Then : forall q j, n <= j -> fetch M0 q = Some (enc_certificate k) ->
        wp (kernel refuse (here "Checker::descend" 0)
          [RLoc (at_cell a); RVal (enc_constraint arg); RLoc q; RVal (V_index depth)])
          K X (State M' j));
      [ clear Assign
      | clear Assign; evaluate_units; kgo; first
          [ apply Then; first [lia | eassumption]
          | split; [lia|]; split; [eexists; reflexivity | assumption] ] ]
    end
  end.
Lemma check_split : forall refuse ts c k1 k2, check_at refuse k1 -> check_at refuse k2 -> check_at refuse (IntegerSplit ts c k1 k2).
Proof.
  intros refuse ts c k1 k2 IH1 IH2. kstart.
  cbn [fits_certificate] in Fk; destruct Fk as (Sk & Ik & Ck & Fk1 & Fk2). pose proof Sf as (Sn & _). numerals.
  kgo; try solve [kclose].
  counted ps pl act nodes.
  assert (X' : forall c, extends M0 (update a c N)) by (intros c'; eapply extends_update; eauto).
  eapply (wp_repeat (fun turns st => exists i g' m, turns = List.length ts - i /\
    st = State ((S (S (S (S n))), Cell 0 (VInt (KU 64) (Z.of_nat i))) ::
      (S (S (S n)), Cell g' (VObj C_LinearConstraint
        [(F_terms, VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) (firstn i ts))); (F_constant, V_wide c)])) ::
      (S (S n), Cell 0 (VPtr (Some q0))) :: (n, Cell 0 (V_index depth)) :: update a (Cell g (checker_object ps pl act (S nodes))) N) m /\
    S (S (S (S (S n)))) <= m /\ i <= List.length ts /\
    increasing (map fst (firstn i ts)) = true /\ forallb (split_row (nvars s)) (firstn i ts) = true) _ _ _ _ _ (List.length ts)).
  { exists 0, 0, (S (S (S (S (S n))))). cbn [firstn map increasing forallb Datatypes.length]. repeat split; lia. }
  intros turns st (i & g' & m & -> & -> & Hm & Hi & Hinc & Hrow).
  kgo.
  2: { assert (i = List.length ts) as -> by lia. rewrite firstn_all in *. kgo.
       match goal with |- wp _ _ _ {| memory := (?b, Cell 0 _) :: ?N0; next := _ |} => assert (Bb : below b N0) by below_tac; set (N1 := N0) in * end.
       assert (Fform : fetch N1 (member (at_cell (S (S (S n)))) F_terms) = Some (VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) ts)))
         by (subst N1; fetch_tac).
       eapply (wp_each_collected _ _ (fun vc => Some (fst vc, - snd vc)%Z) (enc_row (KI 128)) (enc_row (KI 128)) (fun m => (Z.of_nat (fst m) < 4294967296)%Z /\
             (- (9223372036854775808) <= snd m < 9223372036854775808)%Z)
           (fun m => (Z.of_nat (fst m) < 4294967296)%Z /\ (- (9223372036854775808) <= snd m <= 9223372036854775808)%Z)
           (fun v => VObj C_LinearConstraint [(F_terms, v); (F_constant, V_wide 0)]) N1 _); [exact Fform | exact Ik | apply extends_refl | exact Bb | lia | | ].
       - intros j [y w] done q1 g1 n1 K' Ej Fq [Fy Fw] Rq Ln Rd X1 HK'. cbn [fst snd] in *. kgo.
         + apply (HK' (y, - w)%Z); [reflexivity | cbn [fst snd]; lia | lia].
         + split; [lia|]. split; [eexists; reflexivity | first [reflexivity | assumption]].
       - intros ys g1 n1 Cy Ry Ly Ln. subst N1.
         rewrite (collect_total _ _ (fun vc => (fst vc, - snd vc)%Z)) in Cy. injection Cy as <-. clear Ry Ly Fform Bb.
         kgo; try solve [kclose].
         all: try solve [cbv beta; cbn [next memory]; split; [lia|]; split;
           [eexists _, (S nodes); split; [lia | reflexivity] | right; eexists; reflexivity]].
         rewrite (convert_in_kind (KI 128) (- c + 1)) by range.
         assert (Ff : constraint_fits {| terms := ts; constant := c |}).
         { unfold constraint_fits. cbn [terms constant]. numerals. split; [exact Sk|]. split; [|lia].
           apply every_forall, Forall_forall. apply every_forall in Ik. rewrite Forall_forall in Ik. intros vc I. specialize (Ik vc I). lia. }
         assert (Fg : constraint_fits (negate_plus_one {| terms := ts; constant := c |})).
         { unfold constraint_fits, negate_plus_one. cbn [terms constant]. numerals. rewrite length_map. split; [exact Sk|]. split; [|lia].
           apply every_forall, Forall_forall. apply every_forall in Ik. rewrite Forall_forall in Ik. intros vc I.
           apply in_map_iff in I as (vc0 & <- & I). specialize (Ik vc0 I). cbn [fst snd]. lia. }
         split_arguments refuse M0 a depth (S (S (S n))) {| terms := ts; constant := c |} k1. intros q1 n0 ? ?.
         eapply wp_mono; [eapply (descend_value refuse k1 IH1 s _ L ps pl a q1 act (S nodes) depth g M0 _ n0 _); [ | | | | | | | | | | | | | | | exact Ff ]; descend_sides | |].
         + cbv beta. intros [t nt] r (Lt & (g2 & nodes2 & Hn2 & Mt) & A). cbn [memory next] in Mt, Lt. subst t.
           rewrite ?update_cons by lia. rewrite ?update_update.
           destruct A as [(w & -> & A) | (text & ->)]; kgo.
           all: try solve [kclose | cbv beta; cbn [next memory]; split; [lia|]; split;
             [eexists _, nodes2; split; [exact Hn2|reflexivity] | right; eexists; reflexivity]].
           split_arguments refuse M0 a depth (S m) (negate_plus_one {| terms := ts; constant := c |}) k2. intros q2 n2 ? ?.
           eapply wp_mono; [eapply (descend_value refuse k2 IH2 s _ L ps pl a q2 act nodes2 depth g2 M0 _ n2 _); [ | | | | | | | | | | | | | | | exact Fg ]; descend_sides | |].
           * cbv beta. intros [t nt'] r (Lt' & (g3 & nodes3 & Hn3 & Mt) & A'). cbn [memory next] in Mt, Lt'. subst t.
             rewrite ?update_cons by lia. rewrite ?update_update.
             destruct A' as [(w' & -> & A') | (text & ->)]; kgo; try solve [kclose]; cbv beta; cbn [next memory]; (split; [lia|]);
               (split; [eexists _, nodes3; split; [exact Hn3 | reflexivity] |]).
             -- left. eexists. split; [reflexivity|]. apply refutes_split; [|exact A | exact A'].
                unfold increasing_vars. rewrite Hinc. exact Hrow.
             -- right. eexists. reflexivity.
           * cbv beta. intros [t nt'] e (Lt' & Mt & A'). cbn [memory next] in Mt, Lt'.
             destruct Mt as (c0 & ->); rewrite ?update_cons by lia; rewrite ?update_update; kgo;
               cbv beta; cbn [next memory]; (split; [lia|]); (split; [eexists; reflexivity | exact A']).
         + cbv beta. intros [t nt'] e (Lt' & Mt & A'). cbn [memory next] in Mt, Lt'.
           destruct Mt as (c0 & ->); rewrite ?update_cons by lia; rewrite ?update_update; kgo;
             cbv beta; cbn [next memory]; (split; [lia|]); (split; [eexists; reflexivity | exact A']). }
  destruct (nth_error ts i) as [[x z]|] eqn:Ei; [|apply nth_error_None in Ei; lia].
  pose proof (every_nth _ _ _ _ _ Ik Ei) as [Fp Fmu]; cbn [fst snd] in Fp, Fmu. numerals.
  assert (Ep : 0 < i -> exists y w, nth_error ts (i - 1) = Some (y, w) /\ (Z.of_nat y < 4294967296)%Z).
  { intros I0. destruct (nth_error ts (i - 1)) as [[y w]|] eqn:Ej; [|apply nth_error_None in Ej; lia].
    exists y, w. split; [reflexivity|]. exact (proj1 (every_nth _ _ _ _ _ Ik Ej)). }
  kgo; try solve [kclose].
  all: try (replace (Z.to_nat (Z.of_nat i - 1)) with (i - 1) by lia; destruct Ep as (y & w & Ey & Fy); [lia|]; kgo; try solve [kclose]).
  all: try solve [cbv beta; cbn [next memory]; split; [lia|]; split; [eexists _, _; split; [|reflexivity]; lia | right; eexists; reflexivity]].
  all: exists (List.length ts - S i); split; [lia|]; eexists (S i), _, _; split; [reflexivity|]; split;
    [ replace (Z.of_nat i + 1)%Z with (Z.of_nat (S i)) by lia; rewrite (firstn_snoc _ _ _ _ Ei), map_app; reflexivity |];
    split; [lia|]; split; [lia|]; split;
    [ eapply increasing_firstn; [exact Ei | exact Hinc | first [left; lia | right; eexists _, _; split; [eassumption | lia]]]
    | rewrite (firstn_snoc _ _ _ _ Ei), forallb_app, Hrow; unfold split_row; cbn [forallb fst snd andb];
      apply andb_true_intro; split; [apply andb_true_intro; split; [apply Nat.ltb_lt; lia | apply negb_true_iff, Z.eqb_neq; assumption] | reflexivity] ].
Qed.

Lemma check_all : forall refuse k, check_at refuse k.
Proof. intros refuse k. induction k; [apply check_farkas | apply check_split; assumption | apply check_cases; assumption]. Qed.
Lemma inlined_checker : inlined (here "Checker::constructor" 0). Proof. constructor. Qed.
#[export] Hint Resolve inlined_checker : inlined_functions.
Lemma constraints_copy : forall cs, copying (VVec (RClass C_LinearConstraint) (map enc_constraint cs)) = CopyOk.
Proof.
  intros cs. rewrite copying_vector. apply copying_all_ok, Forall_forall. intros [ts c] _. apply constraint_copies.
Qed.
#[export] Hint Resolve constraints_copy : copies.
(* The depth of the root is a literal, which the parameter converts. *)
Lemma check_from_zero : forall refuse p q, alike refuse (here "Checker::check" 0)
  [RLoc p; RLoc q; RVal (VInt (KI 32) 0)] [RLoc p; RLoc q; RVal (VInt (KU 32) (Z.of_nat 0))].
Proof. literal_arguments. Qed.
Lemma refutes_spec : refutes_refines.
Proof.
  unfold refutes_refines, limits_at.
  intros refuse a b c s v k L M n B Ga So Sf Gb Fk Gc.
  destruct Gc as [Lf Gc]. pose proof So as (vs & Lv & ->). enter. bind. bind. bind. kgo.
  (* A refused copy is not what the handler catches. *)
  all: try (match goal with Ax : only_allocation ?x |- match (if match ?x with _ => _ end then _ else _) with _ => _ end =>
    destruct x; try discriminate Ax; cbv iota; solve [leave; reflexivity] end).
  all: match goal with |- context [Cell 0 ?o] => change o with (checker_object p p1 (constraints s) 0) end.
  all: apply (wp_alike _ _ _ _ _ _ _ (check_from_zero refuse _ _)).
  all: pose proof Sf as (_ & Sc & Fc & _).
  all: match goal with |- wp _ _ _ {| memory := (?b, _) :: _; next := _ |} =>
    eapply wp_mono; [eapply (check_all refuse k s _ L p p1 b p0 (constraints s) 0 0 0 M2) | |] end.
  all: match goal with
    | |- forall t a, _ -> ?K t a => cbv beta; intros [t nt] r (Lt & (g2 & nodes2 & Hn2 & Mt) & A); cbn [memory next] in Mt, Lt; subst t;
        cbn [update]; rewrite ?Nat.eqb_refl; destruct A as [(w & -> & A) | (text & ->)]; kgo
    | |- forall t e, _ -> popping _ _ t e => cbv beta; intros [t nt] e (Lt & (c0 & Mt) & A); cbn [memory next] in Mt, Lt; subst t;
        cbn [update]; rewrite ?Nat.eqb_refl; destruct e; try discriminate A; kgo
    | _ => first [eassumption | solve [below_tac] | solve [extends_tac] | solve [lookup_tac] | solve [fetch_tac] | lia | idtac] end.
  all: leave.
  1, 3: left; exists w; split; [reflexivity | exact A].
  all: right; exists text; reflexivity.
Qed.
