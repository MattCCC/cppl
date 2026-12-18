From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout
  NativeKernelFactTeardown NativeKernelFactScope NativeKernelPropositions NativeKernelLogic.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

From CppL Require Import NativeKernelFactFrames.

Definition row_result G H n M j (R : bool -> Prop) (s : state) ok :=
  j <= next s /\ (exists gl ga, memory s = stacks_for n gl ga G H M) /\ R ok.
Definition row_exception n M j s e :=
  j <= next s /\ (exists l a, memory s = on_top n l a M) /\ linear_exception e.

Definition verify_row E ds rev L n depth p :=
  let prop := member p F_proposition in
  formed <- kernel E (check_function "validate_proposition" 0)
     [fact_context ds rev; RLoc (at_cell n); RLoc prop; fact_limits L;
      RVal (VInt (KU 32) (Z.of_nat depth))] ;
  match formed with
  | RVal (VExp _ _ false _) => ret false
  | RVal (VExp _ _ true _) =>
      node <- load (member prop F_node) ;
      if equality_node node then
        proof <- kernel E (box_function "Box::operator*" 0) [RLoc (member p F_evidence)] ;
        checked <- next_check E (fact_context ds rev) n (S n) (RLoc prop) proof (fact_limits L) depth ;
        match checked with
        | RVal (VExp _ _ b _) => ret b
        | _ => undefined
        end
      else ret false
  | _ => undefined
  end.

Theorem validate_and_check : forall E, validate_at E -> check_under_at E ->
  forall ds rev L G H depth fs k n gl ga M j i p e,
  row_context ds L G H depth -> below n M -> S (S n) <= j -> input_proof M fs k ->
  fits_evid (NELin fs k) -> nth_error fs i = Some (p,e) ->
  wp (verify_row E ds rev L n depth (fact_row_at i))
    (row_result G H n M j (fun ok => ok = true -> fact_ok ds L G H (p,e)))
    (row_exception n M j) (State (stacks_for n gl ga G H M) j).
Proof.
  intros E Validate Under ds rev L G H depth fs k n gl ga M j i p e Ctx B Time Inp
    [_ [Fit _]] At.
  pose proof (B _ _ Inp) as Fresh.
  pose proof (every_nth _ _ _ _ _ Fit At) as [Fp Fe]. cbn [fst snd] in Fp, Fe.
  pose proof Ctx as [_ [_ [_ [_ [_ [_ [_ Depth]]]]]]].
  pose proof (shared_row_state _ rev _ _ _ _ _ gl ga _ _ Ctx B Time) as Start.
  assert (Away : away (RLoc (proposition_at i)) n (S n)).
  { change (1 <> n /\ 1 <> S n). lia. }
  destruct (fact_parts _ _ _ _ _ _ (stacked_input _ _ _ gl ga G H _ Inp B) At) as [Read _].
  unfold verify_row. apply wp_chain. eapply wp_mono;
    [exact (Validate ds L G H _ n (S n) (RLoc (proposition_at i)) _ depth p _ j Start Read Fp Away Depth)| |].
  2: { intros s x [Le [Changed Bad]]. exact (conj Le (conj (top_exception _ _ _ _ _ _ _ Changed) (or_introl Bad))). }
  intros [V m] r [Le [Frame Answer]].
  destruct (top_normal _ _ _ _ _ _ _ Frame) as (h & a & New).
  cbn [memory next] in New, Le. subst V.
  destruct Answer as [[[w ->] [P [Dec Valid]]]|[w [-> _]]].
  2: { apply wp_ret. split; [exact Le|]. split; [now exists h,a|discriminate]. }
  apply encoded_prop in Dec. subst p.
  destruct (fact_parts _ _ _ _ _ _ (stacked_input _ _ _ h a G H _ Inp B) At) as [ReadP Box].
  apply wp_chain. eapply wp_load;
    [exact (fetch_member _ _ F_node _ (enc_prop_node (native_of_prop P)) ReadP eq_refl)
    |destruct P; reflexivity|].
  rewrite eq_node_correct. destruct (is_eq P) eqn:Shape.
  2: { apply wp_ret. split; [exact Le|]. split; [now exists h,a|discriminate]. }
  pose proof (shared_row_state _ rev _ _ _ _ _ h a _ m Ctx B ltac:(lia)) as Ready.
  apply wp_chain. eapply wp_pure;
    [exact (box_star_rooted E _ _ _ _ _ Box (fun _ _ R => R) (proj1 Ready))| |].
  2: { intros l x Later Bad. split; [cbn [next]; lia|]. split; [eexists _,_; reflexivity|now left]. }
  intros l proof Later (q & -> & ReadE & Root).
  assert (AwayE : away (RLoc q) n (S n)).
  { cbn [away]. change (root q = 1) in Root. lia. }
  pose proof (shared_row_state _ rev _ _ _ _ _ h a _ l Ctx B ltac:(lia)) as Ready'.
  apply wp_chain. eapply wp_mono;
    [exact (Under ds L G H _ n (S n) (RLoc (proposition_at i)) (RLoc q) _ depth P e _ l Ready' ReadP
       (proj1 (prop_fits_iff P) Fp) Away ReadE Fe AwayE Depth)| |].
  - intros s r [More [Stack Result]]. pose proof (top_normal _ _ _ _ _ _ _ Stack) as Top.
    destruct Result as [[[v ->] [ev [D Good]]]|[v [-> _]]]; apply wp_ret;
      split; [lia| |lia|]; split; try exact Top; [|discriminate].
    intros _. exists P,ev. exact (conj (prop_of_encoded P) (conj D (conj Valid (conj Shape Good)))).
  - intros s x [More [Changed Bad]]. split; [lia|]. split; [eapply top_exception; exact Changed|exact Bad].
Qed.
