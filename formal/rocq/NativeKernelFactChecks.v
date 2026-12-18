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

Definition verify_row_at E pc pl pa pd depth p :=
  let prop := member p F_proposition in
  formed <- kernel E (check_function "validate_proposition" 0)
     [pc; RLoc (at_cell pl); RLoc prop; pd;
      RVal (VInt (KU 32) (Z.of_nat depth))] ;
  match formed with
  | RVal (VExp _ _ false _) => ret false
  | RVal (VExp _ _ true _) =>
      node <- load (member prop F_node) ;
      if equality_node node then
        proof <- kernel E (box_function "Box::operator*" 0) [RLoc (member p F_evidence)] ;
        checked <- next_check E pc pl pa (RLoc prop) proof pd depth ;
        match checked with
        | RVal (VExp _ _ b _) => ret b
        | _ => undefined
        end
      else ret false
  | _ => undefined
  end.

Definition verify_row E ds rev L n depth p :=
  verify_row_at E (fact_context ds rev) n (S n) (fact_limits L) depth p.

(* A recursive call may change both stack generations. Preserve the
   actual caller's locations and all other objects across that call. *)
Lemma refreshed_state : forall ds L G H pc pd pl pa M n s,
  proof_state ds L G H pc pd pl pa M n -> n <= next s ->
  framed M pl pa (locals_value G) (premises_value H) s ->
  proof_state ds L G H pc pd pl pa (memory s) (next s).
Proof.
  intros * (B & [Ctx [rev C]] & [Lim D] & Size & Ne & [l Loc] & [a Pre] &
    Ty & Len & Prem & Num & Ac & Ad) Le (gl & ga & Eq).
  rewrite Eq. split.
  - repeat apply below_update. eapply below_later; eassumption.
  - destruct (lookup_framed pl pa (Cell gl (locals_value G)) (Cell ga (premises_value H)) M Ne)
      as [Ll La]. rewrite Loc in Ll. rewrite Pre in La.
    split.
    + split; [exact Ctx|]. exists rev.
      eapply gives_update_away; [exact Ac|now left|].
      eapply gives_update_away; [exact Ac|now right|exact C].
    + split.
      * split; [exact Lim|]. eapply gives_update_away; [exact Ad|now left|].
        eapply gives_update_away; [exact Ad|now right|exact D].
      * split; [exact Size|]. split; [exact Ne|]. split; [now exists gl|].
        split; [now exists ga|]. repeat (split; [assumption|]). exact Ad.
Qed.

Lemma fresh_read : forall M pl pa vl va s p v,
  framed M pl pa vl va s -> away (RLoc p) pl pa ->
  fetch M p = Some v -> fetch (memory s) p = Some v.
Proof.
  intros * (gl & ga & Eq) [Nl Na] F. rewrite Eq, !fetch_update_away by assumption. exact F.
Qed.

Lemma compose_frame : forall N pl pa vl va s s' x y, pl <> pa ->
  framed N pl pa vl va s -> framed (memory s) pl pa x y s' -> framed N pl pa x y s'.
Proof. intros * Ne (l & a & Eq) (h & k & Out). exists h,k. now rewrite Out, Eq, update_frames. Qed.

Lemma compose_disturbed : forall N pl pa vl va s s', pl <> pa ->
  framed N pl pa vl va s -> disturbed (memory s) pl pa s' -> disturbed N pl pa s'.
Proof.
  intros * Ne (l & a & Eq) (g & v & h & w & Out). exists g,v,h,w.
  now rewrite Out, Eq, update_frames.
Qed.

Theorem check_row_at : forall E, validate_at E -> check_under_at E ->
  forall ds L G H pc pd pl pa M j depth row p e,
  proof_state ds L G H pc pd pl pa M j -> (Z.of_nat depth < 4294967296)%Z ->
  away (RLoc row) pl pa -> fits_prop p -> fits_evid e ->
  fetch M (member row F_proposition) = Some (enc_prop p) ->
  fetch M (member row F_evidence) = Some (box (enc_evid e)) ->
  wp (verify_row_at E pc pl pa pd depth row)
    (framed_post M j pl pa (locals_value G) (premises_value H)
      (fun ok => ok = true -> fact_ok ds L G H (p,e)))
    (disturbed_post M j pl pa linear_exception) (State M j).
Proof.
  intros E Validate Under ds L G H pc pd pl pa M j depth row p e Start Depth Away Fp Fe Read Ev.
  pose proof Start as (_ & _ & _ & _ & Ne & _).
  unfold verify_row_at. apply wp_chain. eapply wp_mono;
    [exact (Validate ds L G H pc pl pa (RLoc (member row F_proposition)) pd depth p M j Start Read Fp Away Depth)| |].
  2: { intros s x [Le [Changed Bad]]. exact (conj Le (conj Changed (or_introl Bad))). }
  intros [V m] r [Le [Frame Answer]].
  pose proof (refreshed_state _ _ _ _ _ _ _ _ _ _ _ Start Le Frame) as Ready.
  pose proof (fresh_read _ _ _ _ _ _ (member row F_proposition) _ Frame Away Read) as ReadP.
  pose proof (fresh_read _ _ _ _ _ _ (member row F_evidence) _ Frame Away Ev) as Box.
  cbn [memory next] in Le, Ready, ReadP, Box.
  destruct Answer as [[[w ->] [P [Dec Valid]]]|[w [-> _]]].
  2: { apply wp_ret. split; [exact Le|]. split; [exact Frame|discriminate]. }
  apply encoded_prop in Dec. subst p.
  apply wp_chain. eapply wp_load;
    [exact (fetch_member _ _ F_node _ (enc_prop_node (native_of_prop P)) ReadP eq_refl)
    |destruct P; reflexivity|].
  rewrite eq_node_correct. destruct (is_eq P) eqn:Shape.
  2: { apply wp_ret. split; [exact Le|]. split; [exact Frame|discriminate]. }
  apply wp_chain. eapply wp_pure;
    [exact (box_star_rooted E _ _ _ _ _ Box (fun _ _ R => R) (proj1 Ready))| |].
  2: { intros l x Later Bad. split; [cbn [next]; lia|]. split; [|now left].
       destruct Frame as [h [k F]]. exists h, (locals_value G), k, (premises_value H). exact F. }
  intros l proof Later (q & -> & ReadE & Root).
  assert (AwayE : away (RLoc q) pl pa).
  { change (root q = root row) in Root. cbn [away]. rewrite Root. exact Away. }
  assert (Ready' : proof_state ds L G H pc pd pl pa V l).
  { destruct Ready as [B Rest]. split; [eapply below_later; eassumption|exact Rest]. }
  apply wp_chain. eapply wp_mono;
    [exact (Under ds L G H pc pl pa (RLoc (member row F_proposition)) (RLoc q) pd depth P e V l Ready' ReadP
       (proj1 (prop_fits_iff P) Fp) Away ReadE Fe AwayE Depth)| |].
  - intros s r [More [Stack Result]].
    pose proof (compose_frame _ _ _ _ _ _ _ _ _ Ne Frame Stack) as Top.
    destruct Result as [[[v ->] [ev [D Good]]]|[v [-> _]]]; apply wp_ret;
      split; [lia| |lia|]; split; try exact Top; [|discriminate].
    intros _. exists P,ev. exact (conj (prop_of_encoded P) (conj D (conj Valid (conj Shape Good)))).
  - intros s x [More [Changed Bad]]. split; [lia|].
    split; [exact (compose_disturbed _ _ _ _ _ _ _ Ne Frame Changed)|exact Bad].
Qed.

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
  assert (Away : away (RLoc (fact_row_at i)) n (S n)).
  { change (1 <> n /\ 1 <> S n). lia. }
  destruct (fact_parts _ _ _ _ _ _ (stacked_input _ _ _ gl ga G H _ Inp B) At) as [Read Box].
  eapply wp_mono; [exact (check_row_at E Validate Under _ _ _ _ _ _ _ _ _ _ depth _
    p e Start Depth Away Fp Fe Read Box)| |].
  - intros s r [Le [Fr Ans]]. exact (conj Le (conj (top_normal _ _ _ _ _ _ _ Fr) Ans)).
  - intros s x [Le [Fr Bad]]. exact (conj Le (conj (top_exception _ _ _ _ _ _ _ Fr) Bad)).
Qed.
