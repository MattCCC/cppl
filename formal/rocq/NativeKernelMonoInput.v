From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint proposition_list vs :=
  match vs with
  | [] => Some []
  | PropPart P::tail => option_map (cons P) (proposition_list tail)
  | _ => None end.

Lemma proposition_list_exact : forall vs ps,
  proposition_list vs = Some ps <-> vs = map PropPart ps.
Proof.
  intros vs ps. split.
  - revert ps. induction vs as [|[|o|t|P] vs IH]; cbn [proposition_list]; intros ps H; try discriminate.
    + now injection H as <-.
    + destruct (proposition_list vs); [|discriminate].
      injection H as <-. cbn. f_equal. now apply IH.
  - intros ->. induction ps; [reflexivity|]. cbn [map proposition_list]. now rewrite IHps.
Qed.

Definition mono_input sc F args :=
  let check := infer_tree 16 sc F in
  match args with
  | [EId name [];EList es;x;y] =>
    if String.eqb name "f" then
      match infer_parts check es, check x, check y with
      | Some vs,Some (TermPart t),Some (TermPart u) =>
        match proposition_list vs with
        | Some ps => if Nat.leb (length ps) 2 then Some (ps,t,u) else None
        | None => None end
      | _,_,_ => None end
    else None
  | _ => None end.

Lemma mono_input_sound : forall sc F args ps t u,
  mono_input sc F args = Some (ps,t,u) ->
  exists es x y, args = [EId "f" [];EList es;x;y] /\
    infer_parts (infer_tree 16 sc F) es = Some (map PropPart ps) /\
    infer_tree 16 sc F x = Some (TermPart t) /\
    infer_tree 16 sc F y = Some (TermPart u) /\ length ps <= 2.
Proof.
  intros * H. unfold mono_input in H. cbv beta iota zeta in H.
  destruct args as [|a [|b [|x [|y [|extra tail]]]]]; try discriminate.
  all: destruct a; try discriminate; destruct l; try discriminate;
    destruct b; try discriminate.
  destruct (String.eqb _ _) eqn:Name; [|discriminate].
  apply String.eqb_eq in Name. subst.
  destruct (infer_parts _ _) eqn:Parts; [|discriminate].
  destruct (infer_tree _ _ _ x) as [[| | |]|] eqn:Left; try discriminate.
  destruct (infer_tree _ _ _ y) as [[| | |]|] eqn:Right; try discriminate.
  destruct (proposition_list _) eqn:Props; [|discriminate].
  destruct (Nat.leb _ _) eqn:Len; [|discriminate]. apply Nat.leb_le in Len.
  apply proposition_list_exact in Props. subst. injection H as <- <- <-. eauto 8.
Qed.

Definition mono_ok sc args F :=
  match mono_input sc F args with Some _ => true | None => false end.

Definition mono_unchecked id f :=
  filter (fun p => negb (mono_ok (scope_of f) (snd p) Binary32 &&
    mono_ok (scope_of f) (snd p) Binary64)) (mono_sites id f).

Theorem all_mono_checked : by_function mono_unchecked = [].
Proof. vm_compute. reflexivity. Qed.

Theorem mono_at_site : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (mono_sites id f) ->
  i = mono_id /\ forall F, exists ps x y, mono_input (scope_of f) F es = Some (ps,x,y).
Proof.
  intros * Owner Site. split.
  - apply filter_In in Site as [_ Target]. unfold calling in Target.
    now apply Pos.eqb_eq in Target.
  - assert (Good : mono_ok (scope_of f) es Binary32 && mono_ok (scope_of f) es Binary64 = true).
    { destruct (_ && _) eqn:Test; [reflexivity|]. exfalso.
      assert (Bad : In (i,es) (by_function mono_unchecked)).
      { unfold by_function. apply in_flat_map. exists (id,f). split; [exact Owner|].
        unfold mono_unchecked. apply filter_In. split; [exact Site|].
        cbn [snd]. now rewrite Test. }
      rewrite all_mono_checked in Bad. contradiction. }
    apply andb_true_iff in Good as [A B]. unfold mono_ok in *.
    intros [].
    + destruct (mono_input _ _ _) as [[[ps x] y]|] eqn:V in A; [eauto|discriminate].
    + destruct (mono_input _ _ _) as [[[ps x] y]|] eqn:V in B; [eauto|discriminate].
Qed.
