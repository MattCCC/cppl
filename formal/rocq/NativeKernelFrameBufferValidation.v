(* The validation pass through a prefix of admitted universal binders.
   A failed inner validation returns through every pop. Only a successful
   validation reaches clear, leaving the same goal live for check_under. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrameBufferStart.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition admissible (ts : list ty) := Forall (fun T => ty_ok T = true) ts.

Lemma validated_prefix : forall ts ds G Q a,
  admissible ts -> validated ds (scope_after ts G) (native_of_prop Q) a ->
  (passed a /\ valid (signature_of ds) G (quantified ts Q) = true) \/ refused a.
Proof.
  intros ts ds G Q a Types [[Pass [R [Decode OK]]]|Bad]; [|now right].
  rewrite prop_of_encoded in Decode. injection Decode as <-.
  left. split; [exact Pass|]. revert G OK. induction Types as [|T ts H Tail IH]; intros G OK.
  - exact OK.
  - cbn [quantified valid]. rewrite H. rewrite scope_cons in OK. exact (IH _ OK).
Qed.

Definition ready_goal E ds revision L P e cl s u :=
  valid (signature_of ds) [] P = true /\
  lookup 4 (memory s) = Some (Cell 0 (enc_of_prop P)) /\
  restored E ds L [] [] (input_ref 2) (input_ref 3) 0 1 (fresh_checker ds revision L P e) 6 cl 0 s u.

Definition validation_return E policy ds revision L ts Q e s t a :=
  let P := quantified ts Q in
  let V := fresh_checker ds revision L P e in
  let cl := capacity_after ts [] 0 in
  wp (pops (pop_source E) (length ts))
    (fun s' _ => next s' = next s /\
      wp (pops (pop_checker policy 0) (length ts))
        (fun t' _ => next t' = next t /\
          restored E ds L [] [] (input_ref 2) (input_ref 3) 0 1 V 6 cl 0 s' t' /\
          (refused a \/ (passed a /\
            wp (clear_source E)
              (fun v _ => v = s' /\ wp (clear_checker policy 0)
                (fun u _ => next u = next t' /\ ready_goal E ds revision L P e cl v u)
                (fun _ _ => False) t')
              (fun _ _ => False) s')))
        (fun _ _ => False) t)
    (fun _ _ => False) s.

Lemma pop_validation : forall E policy ds revision L ts Q e s t a,
  admissible ts ->
  lookup 4 (memory s) = Some (Cell 0 (enc_of_prop (quantified ts Q))) ->
  validated ds (scope_after ts []) (native_of_prop Q) a ->
  resume_calls E policy ds L [] [] (input_ref 2) (input_ref 3) 0 1
    (fresh_checker ds revision L (quantified ts Q) e) 6 ts 0 0 s t ->
  validation_return E policy ds revision L ts Q e s t a.
Proof.
  intros E policy ds rev L ts Q e s t a Types P Valid Return.
  assert (Obj : rooted_object (memory s) (input_slot 4)).
  { split; [discriminate|]. exists 0, C_Proposition,
      [(F_node, enc_prop_node (native_of_prop (quantified ts Q)))]. exact P. }
  unfold validation_return. eapply wp_mono; [exact Return| |auto].
  intros s' _ [Count [Keep Pops]]. split; [exact Count|].
  eapply wp_mono; [exact Pops| |auto]. intros t' _ [Time Live].
  split; [exact Time|]. split; [exact Live|].
  destruct (validated_prefix ts ds [] Q a Types Valid) as [[Pass Good]|Refuse]; [|now left].
  right. split; [exact Pass|].
  eapply wp_mono; [exact (clear_restored E policy _ _ _ _ _ _ _ _ _ _ _ Live)| |auto].
  intros v _ [-> [_ Clear]]. split; [reflexivity|].
  eapply wp_mono; [exact Clear| |auto]. intros u _ [Clock [_ Both]]. split; [exact Clock|].
  split; [exact Good|]. split; [exact (eq_trans (Keep _ Obj) P)|exact Both].
Qed.

Definition validate_inner policy ts :=
  kernel policy (check_function "validate_proposition" 0)
    [input_ref 2; RLoc (at_cell 0); RLoc (innermost ts (input_slot 4)); input_ref 3;
     RVal (VInt (KU 32) (Z.of_nat (length ts)))].

Definition validation_run E ds revision L ts Q e s :=
  let V := fresh_checker ds revision L (quantified ts Q) e in
  below (next s) (memory s) /\
  fetch (memory s) (innermost ts (input_slot 4)) = Some (enc_of_prop Q) /\
  exists es, layer_events E 0 0 (length ts) 5 (next s) es /\
    let f := prefix_schedule 6 es in
    let policy := scheduled E f in
    wp (checker_layers E f 0 ts (input_slot 4))
      (fun u _ => next u = 6 + length es /\
        stacks_at E s u 0 1 (scope_after ts []) [] (capacity_after ts [] 0) 0 /\
        wp (validate_inner policy ts)
          (validation_return E policy ds revision L ts Q e s)
          (fun t x => next u <= next t /\ disturbed (memory u) 0 1 t /\ only_allocation x) u)
      (fun _ _ => False) (State V 6).

Definition validation_path E ds revision L ts Q e :=
  wp (source_layers E ts (input_slot 4))
    (fun s _ => validation_run E ds revision L ts Q e s)
    (stopped_at E 0 1 ts [] [] 0 0 (input_slot 4) (input_slot 4) Q 5
      (fresh_checker ds revision L (quantified ts Q) e) 6)
    (State (fresh_source (quantified ts Q)) 5).

Theorem validate_nested : forall E ds revision L ts Q e,
  context_fits ds -> limits_fit L -> (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  prop_fits (quantified ts Q) -> fits_evid (introductions ts e) ->
  admissible ts -> length ts <= S (max_term_depth L) ->
  validation_path E ds revision L ts Q (introductions ts e).
Proof.
  intros E ds rev L ts Q e C D Limit Fit Ready Types Depth.
  destruct (inner_fits ts Q e Fit Ready) as [TG [FitQ _]].
  set (P := quantified ts Q). set (k := introductions ts e).
  destruct (fresh_inputs ds rev L P k C D Limit) as [B [Obj Start]].
  pose proof (fresh_stacks E ds rev L P k) as Live.
  assert (Ctx : every ty_fits (scope_after ts [])).
  { unfold scope_after. rewrite app_nil_r. apply every_forall, Forall_rev, every_forall. exact TG. }
  assert (Away : away (RLoc (innermost ts (input_slot 4))) 0 1).
  { cbn [away]. rewrite inner_root. split; discriminate. }
  unfold validation_path.
  eapply wp_mono; [exact (descend E 0 1 ts [] 0 Q TG [] 0 _ 5 _ 6 (input_slot 4) (input_slot 4)
    B Live Obj ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl)| |auto].
  intros s _ [Bound [Body [Original [es [W [Trace [Keep [Read [Both Run]]]]]]]]].
  split; [exact Bound|]. split; [exact Body|]. exists es. split; [exact Trace|].
  eapply wp_mono; [exact (Run _ (prefix_covers _ _))| |auto].
  intros u _ ->. split; [reflexivity|]. split; [exact Both|].
  pose proof (resume_state E ds L [] [] _ _ 0 1 _ 6 s W (6 + length es)
    (scope_after ts []) [] _ 0 Start ltac:(lia) (apart_preserved 0 1 [] [] _ _ Keep) Both Ctx I) as Inner.
  unfold validate_inner.
  eapply wp_mono; [exact (validate_spec type_of_ok describe_kind_holds _ ds L (scope_after ts []) [] (input_ref 2) 0 1
    (RLoc (innermost ts (input_slot 4))) (input_ref 3) (length ts) (native_of_prop Q) W (6 + length es)
    Inner Read (proj2 (prop_fits_iff Q) FitQ) Away ltac:(lia))| |auto].
  intros t a [Later [Frame Verdict]]. eapply pop_validation; [exact Types|exact Original|exact Verdict|].
  eapply finish_calls; [exact Start|exact Bound| |exact Later|exact Keep|exact Both|exact Frame]. lia.
Qed.
