(* The order of a group with an operand that is moved from. The evaluator of
   NativeCxxOperands asks the platform nothing there and takes the operands
   from left to right; C++ lets them be taken one after the other in any order
   ([expr.call]/8). The machine takes them in the order of the pick
   (NativeUnrMachine.Arrange) where at most one operand of the group may do
   something, and here the two are shown to agree there:

   - an operand that rests (NativeUnrSource.resting: a literal, the name of an
     object, a member that is no reference, such a name given up, a braced
     value of one value) comes to its value in no step, in every store and
     whatever follows (resting_done);
   - so the evaluator, where it has an outcome for such an operand at all, has
     that value and the store it started in (rest_returns): were it another,
     the machine would have to come from one ending to a different one;
   - with all operands but one such, every order of the group is the
     operations of that one operand, and the results are handed on as written
     (each_arranged), which is what the order as written does
     (realizes_any_order);
   - every order of the operands is that of some pick and every pick names one
     (orders_are_picks, picks_are_orders).

   NativeUnrProgram uses realizes_any_order and realizes_arrange for the groups
   of a program, and through it NativeUnrClosed.kernel_refined holds of a host
   that takes these groups in every order.

   What is not here: a group with a moved operand beside two operands that may
   do something. The machine runs it as written (NativeUnrLibrary.operands),
   and realizes_any_order is false of it as it stands. The evaluator has an
   outcome for the order as written and for no other. Let the first operand
   throw in a store in which the second has no meaning: the evaluator, which
   has not looked at the second, has the exception for its outcome, and the
   machine that takes the second first a Fault. Where both return, the second
   taken first runs at an earlier count of the clock, which numbers its cells
   and its questions to the platform, so the allocator may answer it
   otherwise. Such a group needs an evaluator that takes its order from the
   platform, as it does where nothing is moved from. NativeUnrOrderSurvey
   lists the groups of the kernel that are of this kind. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics NativeUnrMachine NativeUnrRealize.
From CppL Require NativeUnrLibrary NativeUnrMarks NativeUnrSource.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Operands that do nothing, on the machine.                                 *)

Definition gives (u : L.operand) (r : rv) : Prop := forall k : rv -> command, L.act u k = k r.

Lemma in_turn_given : forall A us rs, Forall2 gives us rs -> forall (k : list rv -> L.prog A) c, L.in_turn us k c = k rs c.
Proof.
  intros A us rs F. induction F as [|u r us rs G F IH]; intros k c; cbn [L.in_turn]; [reflexivity|].
  unfold L.sequel. rewrite G. exact (IH (fun rs => k (r :: rs)) c).
Qed.

(* The result at each position of a group. *)
Definition table (rs : list rv) (i : nat) : rv := nth i rs (RVal VUnit).
Definition noted (rs : list rv) (p : list (nat * L.operand)) : list (nat * rv) := map (fun x => (fst x, table rs (fst x))) p.
Lemma table_at : forall rs i r, nth_error rs i = Some r -> table rs i = r.
Proof. intros rs i r H. exact (nth_error_nth rs i _ H). Qed.

Lemma each_given : forall A rs p rest, Forall (fun x => gives (snd x) (table rs (fst x))) p ->
  forall got (k : list (nat * rv) -> L.prog A) c, L.each (p ++ rest) got k c = L.each rest (rev (noted rs p) ++ got) k c.
Proof.
  intros A rs p rest F. induction F as [|[i u] p G F IH]; intros got k c; cbn [L.each noted map rev app fst snd]; [reflexivity|].
  unfold L.sequel. cbn [fst snd] in G. rewrite G, IH. unfold noted. rewrite <- app_assoc. reflexivity.
Qed.
Lemma each_all_given : forall A rs p, Forall (fun x => gives (snd x) (table rs (fst x))) p ->
  forall got (k : list (nat * rv) -> L.prog A) c, L.each p got k c = k (rev (noted rs p) ++ got) c.
Proof. intros A rs p F got k c. rewrite <- (app_nil_r p) at 1. exact (each_given A rs p [] F got k c). Qed.

Lemma indexed_app : forall X (xs ys : list X) k, indexed k (xs ++ ys) = indexed k xs ++ indexed (k + List.length xs) ys.
Proof.
  intros X xs ys. induction xs as [|x xs IH]; intros k; cbn [indexed app List.length]; [rewrite Nat.add_0_r; reflexivity|].
  rewrite IH. do 3 f_equal. lia.
Qed.
Lemma Forall2_at : forall X Y (R : X -> Y -> Prop) xs ys, Forall2 R xs ys -> forall i x, nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ R x y.
Proof.
  intros X Y R xs ys F. induction F as [|x y xs ys H F IH]; intros [|i] z E; cbn [nth_error] in *; try discriminate E.
  - injection E as <-. exists y. split; [reflexivity | exact H].
  - exact (IH i z E).
Qed.
Lemma found_among : forall got i, In i (map fst got) -> exists r, found i got = Some r /\ In (i, r) got.
Proof.
  intros got i. induction got as [|[j q] got IH]; cbn [map fst found In]; [contradiction|]. intros H.
  destruct (Nat.eqb_spec i j) as [->|Ne]; [exists q; split; [reflexivity | left; reflexivity]|].
  destruct H as [H|H]; [congruence|]. destruct (IH H) as (r & Fd & I). exists r. split; [exact Fd | right; exact I].
Qed.

(* One operand may do something; those before and after it give what they
   give. In whichever order the group is taken, it is that operand's
   operations, and the results are handed on as they are written. *)
Lemma each_arranged : forall A pre v post rpre rpost p, Forall2 gives pre rpre -> Forall2 gives post rpost ->
  Permutation p (indexed 0 (pre ++ v :: post)) -> forall k : list rv -> L.prog A,
  exists H : (A -> command) -> rv -> command,
    (forall c, L.each p [] (fun got => match gathered (List.length (pre ++ v :: post)) 0 got with
                                        | Some rs => k rs | None => L.fault Control end) c = L.act v (H c))
    /\ forall c a, H c a = k (rpre ++ a :: rpost) c.
Proof.
  intros A pre v post rpre rpost p Fpre Fpost P k.
  pose (j := List.length rpre). assert (Lpre : List.length pre = j) by exact (Forall2_length Fpre).
  assert (Lpost : List.length post = List.length rpost) by exact (Forall2_length Fpost).
  rewrite indexed_app in P. cbn [indexed Nat.add] in P. rewrite Lpre in P.
  destruct (in_split (j, v) p) as (p1 & p2 & ->); [apply (Permutation_in _ (Permutation_sym P)), in_elt|].
  apply Permutation_app_inv in P.
  set (rs0 := rpre ++ RVal VUnit :: rpost).
  assert (Told : forall x, In x (p1 ++ p2) ->
    gives (snd x) (table rs0 (fst x)) /\ forall a, nth_error (rpre ++ a :: rpost) (fst x) = Some (table rs0 (fst x))).
  { intros [i w] I. apply (Permutation_in _ P) in I. cbn [fst snd]. apply in_app_or in I as [I|I]; apply indexed_in in I as [Li I].
    - rewrite Nat.sub_0_r in I. destruct (Forall2_at _ _ _ _ _ Fpre _ _ I) as (y & Ey & Gy).
      assert (Lt : i < List.length rpre) by (apply nth_error_Some; congruence).
      assert (At : forall a, nth_error (rpre ++ a :: rpost) i = Some y) by (intros a; rewrite nth_error_app1 by exact Lt; exact Ey).
      rewrite (table_at rs0 i y (At _)). split; [exact Gy | exact At].
    - destruct (Forall2_at _ _ _ _ _ Fpost _ _ I) as (y & Ey & Gy).
      assert (At : forall a, nth_error (rpre ++ a :: rpost) i = Some y).
      { intros a. rewrite nth_error_app2 by (fold j; lia). fold j. replace (i - j) with (S (i - S j)) by lia. exact Ey. }
      rewrite (table_at rs0 i y (At _)). split; [exact Gy | exact At]. }
  assert (G1 : Forall (fun x => gives (snd x) (table rs0 (fst x))) p1)
    by (apply Forall_forall; intros x I; apply Told, in_or_app; left; exact I).
  assert (G2 : Forall (fun x => gives (snd x) (table rs0 (fst x))) p2)
    by (apply Forall_forall; intros x I; apply Told, in_or_app; right; exact I).
  set (K := fun got => match gathered (List.length (pre ++ v :: post)) 0 got with Some rs => k rs | None => L.fault Control end).
  exists (fun c a => L.each p2 ((j, a) :: rev (noted rs0 p1) ++ []) K c). split.
  - intros c. rewrite (each_given _ rs0 p1 _ G1). reflexivity.
  - intros c a. rewrite (each_all_given _ rs0 p2 G2). unfold K.
    assert (G : gathered (List.length (pre ++ v :: post)) 0 (rev (noted rs0 p2) ++ (j, a) :: rev (noted rs0 p1) ++ [])
                = Some (rpre ++ a :: rpost)).
    { replace (List.length (pre ++ v :: post)) with (List.length (rpre ++ a :: rpost))
        by (rewrite !length_app; cbn [List.length]; rewrite Lpre, Lpost; reflexivity).
      apply gathered_found. intros i r Hi. cbn [Nat.add].
      assert (Seen : forall q y, In y (rev (noted rs0 q)) -> (forall x, In x q -> In x (p1 ++ p2)) ->
        nth_error (rpre ++ a :: rpost) (fst y) = Some (snd y)).
      { intros q y I Sub. apply in_rev, in_map_iff in I as (x & <- & I). cbn [fst snd]. exact (proj2 (Told x (Sub x I)) a). }
      assert (Right : forall y, In y (rev (noted rs0 p2) ++ (j, a) :: rev (noted rs0 p1) ++ []) ->
        nth_error (rpre ++ a :: rpost) (fst y) = Some (snd y)).
      { intros y I. rewrite app_nil_r in I. apply in_app_or in I as [I|[<-|I]].
        - apply (Seen p2 y I). intros x Ix. apply in_or_app. right. exact Ix.
        - cbn [fst snd]. rewrite nth_error_app2 by (fold j; lia). fold j. rewrite Nat.sub_diag. reflexivity.
        - apply (Seen p1 y I). intros x Ix. apply in_or_app. left. exact Ix. }
      destruct (found_among (rev (noted rs0 p2) ++ (j, a) :: rev (noted rs0 p1) ++ []) i) as (r' & Fd & I).
      { assert (Li : i < List.length (pre ++ v :: post)).
        { replace (List.length (pre ++ v :: post)) with (List.length (rpre ++ a :: rpost))
            by (rewrite !length_app; cbn [List.length]; rewrite Lpre, Lpost; reflexivity).
          apply nth_error_Some. congruence. }
        destruct (nth_error (pre ++ v :: post) i) as [w|] eqn:Ew; [|apply nth_error_None in Ew; lia].
        assert (Iw : In (i, w) (indexed 0 (pre ++ v :: post))) by (apply indexed_in; split; [lia | rewrite Nat.sub_0_r; exact Ew]).
        rewrite indexed_app in Iw. cbn [indexed Nat.add] in Iw. rewrite Lpre in Iw.
        rewrite app_nil_r, map_app. cbn [map fst]. rewrite !map_rev. unfold noted. rewrite !map_map. cbn [fst].
        apply in_app_or in Iw as [Iw|[Iw|Iw]].
        - assert (Ip : In (i, w) (p1 ++ p2)) by (apply (Permutation_in _ (Permutation_sym P)), in_or_app; left; exact Iw).
          apply in_app_or in Ip as [Ip|Ip]; apply in_or_app.
          + right. right. apply in_rev. rewrite rev_involutive. exact (in_map fst p1 (i, w) Ip).
          + left. apply in_rev. rewrite rev_involutive. exact (in_map fst p2 (i, w) Ip).
        - injection Iw as <- _. apply in_or_app. right. left. reflexivity.
        - assert (Ip : In (i, w) (p1 ++ p2)) by (apply (Permutation_in _ (Permutation_sym P)), in_or_app; right; exact Iw).
          apply in_app_or in Ip as [Ip|Ip]; apply in_or_app.
          + right. right. apply in_rev. rewrite rev_involutive. exact (in_map fst p1 (i, w) Ip).
          + left. apply in_rev. rewrite rev_involutive. exact (in_map fst p2 (i, w) Ip). }
      rewrite Fd. pose proof (Right _ I) as E. cbn [fst snd] in E. congruence. }
    rewrite G. reflexivity.
Qed.

(* A group of which at most one operand may do something has one that all
   the others stand around. *)
Lemma all_rest : forall us, L.working us = 0 -> Forall L.settled us -> exists rs, Forall2 gives us rs.
Proof.
  intros us. induction us as [|u us IH]; intros W F; [exists []; constructor|].
  inversion F as [|? ? Su Fs]; subst. cbn [L.working] in W. destruct (L.rests u) eqn:R; [|discriminate W].
  destruct (Su R) as [r G]. destruct (IH W Fs) as [rs Gs]. exists (r :: rs). constructor; assumption.
Qed.
Lemma one_works : forall us, L.working us <= 1 -> us <> [] -> Forall L.settled us ->
  exists pre u post rpre rpost, us = pre ++ u :: post /\ Forall2 gives pre rpre /\ Forall2 gives post rpost.
Proof.
  intros us. induction us as [|u us IH]; intros W Ne F; [contradiction Ne; reflexivity|].
  inversion F as [|? ? Su Fs]; subst. cbn [L.working] in W. destruct (L.rests u) eqn:R.
  - destruct us as [|u' us'].
    + exists [], u, [], [], []. repeat split; constructor.
    + destruct (IH W ltac:(discriminate) Fs) as (pre & w & post & rpre & rpost & E & Gp & Gq). destruct (Su R) as [r G].
      exists (u :: pre), w, post, (r :: rpre), rpost. rewrite E. repeat split; [constructor; assumption | assumption].
  - destruct (all_rest us ltac:(lia) Fs) as [rs Gs]. exists [], u, us, [], rs. repeat split; [constructor | exact Gs].
Qed.

(* ------------------------------------------------------------------------ *)
(* Every order is that of a pick.                                            *)

(* The group is taken in the order of the pick. *)
Definition any_order (us : list L.operand) : bool :=
  L.interfere us && existsb L.spends us && Nat.leb (L.working us) 1.
(* The operands in the order given, each once, their results handed on as
   they are written. *)
Definition arrangement {A} (us : list L.operand) (order : list (nat * L.operand)) (k : list rv -> L.prog A) : L.prog A :=
  L.each order [] (fun got => match gathered (List.length us) 0 got with Some rs => k rs | None => L.fault Control end).

Lemma arranged_step : forall A E enter open (us : list L.operand) (k : list rv -> L.prog A) c K s pick, any_order us = true ->
  step E enter open pick (Running (L.operands false us k c) K s)
  = Some (NativeUnrTarget.Action Control,Running (L.in_any_order pick us k c) K s).
Proof.
  intros A E enter open us k c K s pick H. unfold any_order in H. apply andb_prop in H as [H W]. apply andb_prop in H as [I S].
  unfold L.operands. rewrite I, S, W. reflexivity.
Qed.
Theorem picks_are_orders : forall A E enter open (us : list L.operand) (k : list rv -> L.prog A) c K s pick, any_order us = true ->
  exists order, Permutation order (indexed 0 us) /\
    step E enter open pick (Running (L.operands false us k c) K s) = Some (NativeUnrTarget.Action Control,Running (arrangement us order k c) K s).
Proof.
  intros A E enter open us k c K s pick H. exists (ordered (List.length us) pick (indexed 0 us)).
  split; [apply ordered_perm, indexed_length | exact (arranged_step A E enter open us k c K s pick H)].
Qed.
Theorem orders_are_picks : forall A E enter open (us : list L.operand) (k : list rv -> L.prog A) c K s order, any_order us = true ->
  Permutation order (indexed 0 us) ->
  exists pick, step E enter open pick (Running (L.operands false us k c) K s) = Some (NativeUnrTarget.Action Control,Running (arrangement us order k c) K s).
Proof.
  intros A E enter open us k c K s order H P. destruct (each_order_chosen _ _ _ P) as [pick Ep]. exists pick.
  rewrite (arranged_step A E enter open us k c K s pick H). unfold L.in_any_order, arrangement.
  rewrite indexed_length in Ep. rewrite Ep. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* What rests does nothing.                                                  *)

Section Resting.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable Mk : NativeUnrMarks.marks.
Local Abbreviation eval := (Text.eval N global layout T Mk).
Local Abbreviation resting := (Text.resting N global layout T).

Lemma resting_done : forall sc env e r, resting sc env e = Some r -> forall k : rv -> command, eval sc env e k = k r.
Proof.
  intros sc env. fix IH 1. intros e r H k.
  destruct e as [z s|b|s|c| | |x targs|a f|a f|a i|f es|t es|es|o a|o a b|a b|o a b|c a b|t a|a|cs ps rt body|i|a through cl fn];
    cbn [Text.resting] in H; try discriminate H.
  - destruct (literal_value z s) as [v|] eqn:Lv; [|discriminate H]. injection H as <-.
    cbn [Text.eval]. rewrite Lv. reflexivity.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - cbn [Text.eval]. destruct (Text.this_place env) as [p|]; [|discriminate H]. injection H as <-. reflexivity.
  - cbn [Text.eval]. destruct (String.eqb x "std::is_same_v"); [discriminate H|]. unfold Text.variable_named.
    destruct (assoc x env) as [[u p|u p|g|u|p]|]; try discriminate H; try (injection H as <-; reflexivity).
    destruct (existsb _ _).
    + destruct (Text.this_place env) as [p|]; [|discriminate H]. destruct (intern N x) as [f|]; [|discriminate H].
      destruct (member_of x (reference_fields T)); [discriminate H|]. injection H as <-. reflexivity.
    + destruct (enumerator N sc x) as [v|]; [injection H as <-; reflexivity|].
      destruct (scoped_lookup global sc x) as [v|]; [injection H as <-; reflexivity | discriminate H].
  - cbn [Text.eval]. destruct (member_of f (reference_fields T)) eqn:Rf; [discriminate H|].
    destruct (resting sc env a) as [q|] eqn:Ra; [|discriminate H]. unfold L.sequel. rewrite (IH a q Ra).
    destruct q as [w|p|p]; try discriminate H; destruct (intern N f) as [s0|]; try discriminate H; injection H as <-; reflexivity.
  - destruct f as [| | | | | |g targs| | | | | | | | | | | | | | | |]; try discriminate H.
    destruct targs; [|discriminate H]. destruct es as [|a [|? ?]]; try discriminate H.
    destruct (gives_up g && negb (Text.drops_self env a)) eqn:Gu; [|discriminate H]. apply andb_prop in Gu as [Gg Gd].
    apply negb_true_iff in Gd.
    destruct (assoc g env) eqn:Ag; [discriminate H|]. destruct (resting sc env a) as [q|] eqn:Ra; [|discriminate H]. injection H as <-.
    assert (Arg : forall (k' : list rv -> L.prog rv) c,
      L.operands false (Text.roles_in (Text.drops_self env) (Text.rests N global layout T sc env) (eval sc env) [a]) k' c = k' [q] c).
    { intros k' c. cbn [Text.roles_in]. rewrite Gd.
      assert (I : L.interfere [Text.operand_of a (Text.rests N global layout T sc env a) (eval sc env a)] = false)
        by (unfold L.interfere; cbn [L.concerned L.kind Text.operand_of]; destruct (role_of a); reflexivity).
      unfold L.operands. rewrite I. cbn [andb L.in_turn]. unfold L.sequel. cbn [L.act Text.operand_of]. rewrite (IH a q Ra).
      reflexivity. }
    unfold gives_up in Gg. apply orb_prop in Gg as [Gg|Gg]; apply String.eqb_eq in Gg; subst g;
      cbn [Text.eval]; rewrite Ag; cbn; rewrite Arg; reflexivity.
  - (* A braced value of one value: its element is the whole group, and the
       conversion of a value to a type that is no string, vector or span is
       looked up, not performed. *)
    destruct es as [|a [|? ?]]; cbn [Text.resting] in H; try discriminate H.
    destruct (Text.drops_self env a) eqn:Ds; [discriminate H|].
    destruct (resolved N sc t) as [u|] eqn:Ru; [|discriminate H].
    destruct (resting sc env a) as [[v|p|p]|] eqn:Ra; try discriminate H.
    destruct (aggregate T u 1) eqn:Ag; [|discriminate H].
    assert (Arg : forall (k' : list rv -> L.prog rv) c,
      L.operands true (Text.roles_in (Text.drops_self env) (Text.rests N global layout T sc env) (eval sc env) [a]) k' c
      = k' [RVal v] c).
    { intros k' c. cbn [Text.roles_in]. rewrite Ds. unfold L.operands. cbn [negb]. rewrite andb_false_r.
      cbn [L.in_turn]. unfold L.sequel. cbn [L.act Text.operand_of]. rewrite (IH a _ Ra). reflexivity. }
    cbn [Text.eval]. rewrite Ru, Arg. cbv beta. unfold Text.constructed. cbn [List.length]. rewrite Ag. unfold Text.construct.
    destruct u; try discriminate H;
      (destruct (coerce layout conversion_depth _ (VInit [v])) as [w|] eqn:Co; [|discriminate H]; injection H as <-;
       unfold L.obtain, L.sequel, L.done, L.initialize, L.given; cbv beta iota; rewrite Co; reflexivity).
Qed.

(* The operands NativeUnrSource says rest are settled. *)
Theorem rests_settled : forall sc env e, L.settled (Text.operand_of e (Text.rests N global layout T sc env e) (eval sc env e)).
Proof.
  intros sc env e. unfold L.settled, Text.rests. cbn [L.rests L.act Text.operand_of].
  destruct (resting sc env e) as [r|] eqn:R; [|discriminate]. intros _. exists r. exact (resting_done _ _ _ _ R).
Qed.
End Resting.

(* ------------------------------------------------------------------------ *)
(* The evaluator's outcome for the order as written is that of every order.  *)

Section Agree.
Variable platform_ : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Variable near : nat.
Local Abbreviation realizes := (realizes platform_ enter open near).
Local Abbreviation reaches := (reaches platform_ enter open).

(* An outcome the machine has to reach is the one named. *)
Definition lower {A} (o o' : option (outcome state A)) : Prop :=
  match o with Some (Returned _ _) | Some (Raised _ _) => o = o' | _ => True end.
Lemma lower_same : forall A (o : option (outcome state A)), lower o o.
Proof. intros A [[| | |]|]; cbn [lower]; first [reflexivity | exact I]. Qed.
Lemma reaches_lower : forall A (o o' : option (outcome state A)) p s, lower o o' -> reaches o' p s -> reaches o p s.
Proof. intros A o o' p s Lw R. destruct o as [[t a|t e| |]|]; cbn [lower] in Lw; try exact I; subst o'; exact R. Qed.

(* A program that hands on r in no step realizes only a computation that
   returns r in the store it started in: from the ending with r the machine
   comes to no other. *)
Lemma rest_returns : forall (m : exec rv) (p : L.prog rv) r, realizes m p -> (forall k : rv -> command, p k = k r) ->
  forall s, lower (m near s) (Some (Returned s r)).
Proof.
  intros m p r M G s. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; cbn [lower]; try exact I.
  - specialize (M Return []). rewrite G in M. unfold NativeUnrMachine.comes in M.
    inversion M as [Q x H|Q x y Go All]; subst; [reflexivity|].
    specialize (All 0 _ _ eq_refl). apply stopped_leads in All. discriminate All.
  - exfalso. specialize (M Return []). rewrite G in M. inversion M as [Q x H|Q x y Go All]; subst.
    specialize (All 0 _ _ eq_refl). apply stopped_leads in All. discriminate All.
Qed.

(* An operand as the evaluator takes it in a group. *)
Definition acting (c : bool) (u : operand) : exec rv := match c, kind u with true, Action => watched u | _, _ => act u end.
Lemma in_turn_step : forall A c u us (k : list rv -> exec A),
  in_turn c (u :: us) k = chain (acting c u) (fun r => in_turn c us (fun rs => k (r :: rs))).
Proof. reflexivity. Qed.
Definition returns (c : bool) (u : operand) (r : rv) : Prop := forall s, lower (acting c u near s) (Some (Returned s r)).

Lemma in_turn_all_rest : forall A c us rs, Forall2 (returns c) us rs ->
  forall (k : list rv -> exec A) s, lower (in_turn c us k near s) (k rs near s).
Proof.
  intros A c us rs F. induction F as [|u r us rs H F IH]; intros k s; [apply lower_same|].
  rewrite in_turn_step. unfold chain. specialize (H s).
  destruct (acting c u near s) as [[t a|t e| |]|]; cbn [lower] in H |- *; try exact I; [|discriminate H].
  injection H as -> ->. exact (IH (fun rs => k (r :: rs)) s).
Qed.
Lemma in_turn_one_works : forall A c pre u post rpre rpost, Forall2 (returns c) pre rpre -> Forall2 (returns c) post rpost ->
  forall (k : list rv -> exec A) s,
  lower (in_turn c (pre ++ u :: post) k near s) (chain (acting c u) (fun a => k (rpre ++ a :: rpost)) near s).
Proof.
  intros A c pre u post rpre rpost Fp Fq. induction Fp as [|w r pre rpre H Fp IH]; intros k s; cbn [app]; rewrite in_turn_step; unfold chain.
  - destruct (acting c u near s) as [[t a|t e| |]|]; cbn [lower]; try exact I; [|reflexivity].
    exact (in_turn_all_rest _ _ _ _ Fq (fun rs => k (a :: rs)) t).
  - specialize (H s). destruct (acting c w near s) as [[t a|t e| |]|]; cbn [lower] in H |- *; try exact I; [|discriminate H].
    injection H as -> ->. exact (IH (fun rs => k (r :: rs)) s).
Qed.

(* Whatever order the pick names. *)
Theorem realizes_any_order : forall A c (us : list operand) (vs : list L.operand),
  Forall2 (fun u v => realizes (acting c u) (L.act v)) us vs -> Forall L.settled vs -> L.working vs <= 1 -> vs <> [] ->
  forall (k : list rv -> exec A) k', (forall rs, List.length us = List.length rs -> realizes (k rs) (k' rs)) ->
  forall n, realizes (in_turn c us k) (L.in_any_order n vs k').
Proof.
  intros A c us vs F St W Ne k k' K n.
  destruct (one_works vs W Ne St) as (pre' & v & post' & rpre & rpost & -> & Gp & Gq).
  apply Forall2_app_inv_r in F as (pre & rest & Fp & Fr & ->). inversion Fr as [|u v0 post post0 Mu Fq]; subst.
  assert (Lp : forall (xs : list operand) (ys : list L.operand) rs,
    Forall2 (fun u v => realizes (acting c u) (L.act v)) xs ys -> Forall2 gives ys rs -> Forall2 (returns c) xs rs).
  { intros xs ys rs Fx. revert rs. induction Fx as [|x y xs ys M Fx IH]; intros rs G; inversion G; subst; constructor.
    - intros s. apply (rest_returns _ _ _ M). assumption.
    - apply IH. assumption. }
  destruct (each_arranged A pre' v post' rpre rpost (ordered (List.length (pre' ++ v :: post')) n (indexed 0 (pre' ++ v :: post'))) Gp Gq
    (ordered_perm _ _ _ _ (indexed_length _ _ _)) k') as (H & H1 & H2).
  intros s. apply (reaches_lower _ _ (chain (acting c u) (fun a => k (rpre ++ a :: rpost)) near s)).
  { apply in_turn_one_works; [exact (Lp _ _ _ Fp Gp) | exact (Lp _ _ _ Fq Gq)]. }
  unfold chain. specialize (Mu s). destruct (acting c u near s) as [[t a|t e| |]|]; try exact I.
  - assert (Len : List.length (pre ++ u :: post) = List.length (rpre ++ a :: rpost)).
    { rewrite !length_app. cbn [List.length]. rewrite (Forall2_length Fp), (Forall2_length Gp), (Forall2_length Fq), (Forall2_length Gq).
      reflexivity. }
    pose proof (K _ Len t) as Fk. destruct (k (rpre ++ a :: rpost) near t) as [[w b|w e| |]|]; try exact I;
      intros c0 K0; unfold L.in_any_order; rewrite H1.
    + eapply comes_trans; [exact (Mu (H c0) K0)|]. rewrite H2. exact (Fk c0 K0).
    + eapply leads_before; [apply paid_lasting | exact (Mu (H c0) K0) |]. rewrite H2. exact (Fk c0 K0).
  - intros c0 K0. unfold L.in_any_order. rewrite H1. exact (Mu (H c0) K0).
Qed.

(* What every pick's program realizes, the pick realizes. *)
Lemma realizes_arrange : forall A (m : exec A) (p : nat -> L.prog A), (forall n, realizes m (p n)) ->
  realizes m (fun c => Arrange (fun n => p n c)).
Proof.
  intros A m p M s. pose proof (fun n => M n s) as Ms. destruct (m near s) as [[t a|t e| |]|]; try exact I; intros c K.
  - eapply leads_each; [apply lasting_any | intros pick; reflexivity | intros pick; exact (Ms pick c K)].
  - eapply leads_each; [apply paid_lasting | intros pick; reflexivity | intros pick; exact (Ms pick c K)].
Qed.
End Agree.
