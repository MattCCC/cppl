(* Compare the two executions at the same scheduling code. Each argument
   keeps its original index, even across a nested call or a failing unit. *)
From Stdlib Require Import List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics
  NativeCxxSimpleCalls NativeCxxPermutations NativeKernelProgram NativeKernelCallSites
  NativeKernelBindingContinuations NativeUnrArgumentPositions.
From CppL Require NativeCxxUnits NativeCxxOrderBridge NativeUnrProgram
  NativeKernelImmediateExpression NativeUnrParameterOrder.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module U := NativeCxxUnits.
Module D := NativeUnrParameterOrder.
Module I := NativeKernelImmediateExpression.

Section Positions.
Variable f : func.
Variable args : list expr.

Local Definition convert_at j r :=
  match nth_error (fn_params f) j with Some p => D.converted f p r | None => r end.
Local Definition mapped (got : list (nat * rv)) :=
  map (fun ir => (fst ir,convert_at (fst ir) (snd ir))) got.
Local Definition suffix {A} (xs : list A) j ys := forall n, nth_error xs (j+n) = nth_error ys n.

Local Lemma advance : forall A (xs : list A) j ys,
  suffix xs j ys -> suffix xs (S j) (tl ys).
Proof.
  intros * H n. specialize (H (S n)). rewrite Nat.add_succ_r in H.
  destruct ys; [destruct n|]; exact H.
Qed.

Local Lemma collected : forall got m j ps, suffix (fn_params f) j ps ->
  gathered m j (mapped got) = option_map (D.earlier f ps) (gathered m j got).
Proof.
  intros got.
  assert (Get : forall j, found j (mapped got) = option_map (convert_at j) (found j got)).
  { induction got as [|[i r] got IH]; intros j; [reflexivity|].
    cbn [mapped map fst snd found]. destruct (Nat.eqb_spec j i) as [->|]; [reflexivity|apply IH]. }
  induction m as [|m IH]; intros j ps Suf.
  - destruct ps; reflexivity.
  - cbn [gathered]. rewrite Get, (IH _ _ (advance _ _ _ _ Suf)).
    destruct (found j got), (gathered m (S j) got); try reflexivity.
    specialize (Suf 0). rewrite Nat.add_0_r in Suf. unfold convert_at. rewrite Suf.
    destruct ps; reflexivity.
Qed.

Local Definition paired (a b : nat * operand) :=
  fst a = fst b /\ forall d s,
    act (snd a) d s = chain (act (snd b)) (fun r => ret (convert_at (fst b) r)) d s /\
    forall t r, act (snd b) d s = Some (Returned t r) -> D.ready_at f args (fst b) r.

Local Lemma execute : forall xs ys, Forall2 paired xs ys ->
  forall got (k h : list (nat * rv) -> exec rv),
  recorded (D.ready_at f args) got ->
  (forall rs, recorded (D.ready_at f args) rs -> forall d s, k (mapped rs) d s = h rs d s) ->
  forall d s, each xs (mapped got) k d s = each ys got h d s.
Proof.
  intros xs ys Pairs. induction Pairs as [|[j a] [i b] xs ys [Eq Units] Pairs IH];
    intros got k h Old K d s; [now apply K|].
  cbn [fst] in Eq. subst j. destruct (Units d s) as [Act Ready]. cbn [fst snd] in Act,Ready.
  cbn [each]. unfold chain at 1 2. rewrite Act. unfold chain.
  destruct (act b d s) as [[t r| | |]|] eqn:Step; try reflexivity.
  apply (IH ((i,r) :: got) k h); [|exact K].
  intros n v [E|In]; [injection E as <- <-; exact (Ready t r eq_refl)|exact (Old n v In)].
Qed.

Local Definition kind_of_param p :=
  (is_reference (par_type p),resolved kernel_names (scope_of f) (par_type p)).
Definition plan := map argument_mode (combine (parameter_kinds kernel_names f) args).

Variable E : platform.
Variable sc : scope.
Variable env : environment.
Local Abbreviation one := (argument_role kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env).

Local Lemma slots : forall i, kernel_function i = Some f -> 2 <= List.length args ->
  modes_for (param_kinds kernel_tables) i args = None ->
  Forall2 paired (indexed 0 (prepared (value_unit E kernel_layout) plan (map one args)))
    (indexed 0 (map one args)).
Proof.
  intros i Found Many Modes.
  assert (No : existsb needs_unit (combine (parameter_kinds kernel_names f) args) = false).
  { destruct args as [|a [|b es]]; cbn [List.length] in Many; try lia.
    unfold modes_for in Modes. rewrite (I.active_parameters _ _ Found) in Modes.
    destruct (existsb needs_unit _); [discriminate|reflexivity]. }
  unfold plan, parameter_kinds. fold kind_of_param. unfold parameter_kinds in No. fold kind_of_param in No.
  assert (All : forall es j ps, suffix args j es -> suffix (fn_params f) j ps ->
    existsb needs_unit (combine (map kind_of_param ps) es) = false ->
    Forall2 paired (indexed j (prepared (value_unit E kernel_layout)
      (map argument_mode (combine (map kind_of_param ps) es)) (map one es))) (indexed j (map one es))).
  { induction es as [|e es IH]; intros j ps Es Ps Pure.
    - destruct ps; constructor.
    - pose proof (advance _ _ _ _ Es) as NextE. pose proof (advance _ _ _ _ Ps) as NextP.
      specialize (Es 0). specialize (Ps 0). rewrite Nat.add_0_r in Es,Ps. cbn [nth_error] in Es.
      destruct ps as [|p ps].
      + constructor.
        * split; [reflexivity|]. intros d s. cbn [fst snd]. unfold convert_at. rewrite Ps.
          split; [unfold chain; destruct (act _ d s) as [[]|]; reflexivity|].
          intros t r Step q x Q. rewrite Ps in Q. discriminate.
        * exact (IH _ _ NextE NextP eq_refl).
      + cbn [map combine existsb] in Pure. apply orb_false_iff in Pure as [Unit Rest].
        cbn [map combine prepared indexed]. constructor; [|exact (IH _ _ NextE NextP Rest)].
        cbn [nth_error] in Ps. split; [reflexivity|]. intros d s. cbn [fst snd].
        unfold convert_at. rewrite Ps. unfold kind_of_param in Unit |- *.
        destruct (is_reference (par_type p)) eqn:Ref.
        * assert (M : argument_mode (true,resolved kernel_names (scope_of f) (par_type p),e) = U.ByReference).
          { destruct (resolved _ _ _) as [t|]; [destruct e|]; try reflexivity; discriminate Unit. }
          rewrite M. unfold D.converted. rewrite Ref. split; [reflexivity|].
          intros t r Step q x Q X V. congruence.
        * destruct (D.parameter_plan _ _ _ _ _ _ Found Ps Es Ref) as (t & Ty & Init).
          rewrite Modes in Init. destruct Init as [Few|(z & suf & k & -> & ->)]; [lia|].
          rewrite Ty. cbn [argument_mode]. unfold argument_role. rewrite literal_unit.
          cbn [operand_of act eval]. destruct (literal_value z suf) as [v|] eqn:Read.
          -- split.
             ++ unfold D.converted. rewrite Ref,Ty. destruct (argument_integer _ _ _ Read) as [u ->]. reflexivity.
             ++ intros st r Step q x Q X V. injection Step as <- <-.
                rewrite Ps in Q. injection Q as <-. rewrite Es in X. injection X as <-.
                exact (D.literal_inert _ _ _ _ _ _ Ref Ty Read).
          -- split; [reflexivity|intros st r Bad; discriminate]. }
  exact (All args 0 (fn_params f) (fun _ => eq_refl) (fun _ => eq_refl) No).
Qed.

(* The continuation is the actual numbered call, including the receiver
   check, not an assumed contract on the callee. *)
Theorem same_call : forall i, kernel_function i = Some f -> 2 <= List.length args ->
  modes_for (param_kinds kernel_tables) i args = None ->
  forall code c this d s,
    let k := if D.member f then call_member (kernel E) c i this else kernel E i in
    let us := map one args in
    in_any_order code (prepared (value_unit E kernel_layout) plan us) k d s =
    in_any_order code us k d s.
Proof.
  intros i Found Many Modes code c this d s k us.
  pose proof (NativeUnrProgram.same_ordered _ _ _ (List.length us) code _ _
    (slots i Found Many Modes)) as Pairs.
  unfold in_any_order. rewrite prepared_length.
  apply (execute _ _ Pairs []); [intros j v H; contradiction|].
  intros got Ready depth st. rewrite (collected got (List.length us) 0 (fn_params f) (fun _ => eq_refl)).
  destruct (gathered _ _ got) as [rs|] eqn:Get; [|reflexivity].
  pose proof (NativeUnrProgram.gathered_length _ _ _ _ Get) as Len.
  unfold us in Len. rewrite length_map in Len.
  pose proof (gathered_at _ _ _ _ _ Ready Get) as Init.
  assert (Result : forall depth t, kernel E i (D.actual (D.member f) this (D.earlier f (fn_params f) rs)) depth t =
    kernel E i (D.actual (D.member f) this rs) depth t).
  { intros fuel t. destruct fuel; [reflexivity|]. unfold kernel. cbn [kernel_at]. unfold kernel_body. rewrite Found.
    exact (D.deferred_result _ _ _ Len Init ltac:(lia) _ _ this _ _). }
  cbn [option_map]. unfold k. destruct (D.member f); [|apply Result].
  unfold call_member. apply chain_pointwise. intros v. destruct v; try reflexivity.
  destruct (Pos.eqb _ _); [exact Result|reflexivity].
Qed.
End Positions.
