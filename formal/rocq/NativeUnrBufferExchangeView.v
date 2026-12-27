(* The first projection failure in a swap. A proper ancestor can only
   lose its Box owner. A failing field below an indexed destination
   must have come from the corresponding field of the other operand. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperands NativeCxxHeapLogic NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelProjectionApart
  NativeUnrTarget NativeUnrMachine NativeUnrEntry NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferReview NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions
  NativeUnrBufferBindings NativeUnrBufferStatements
  NativeUnrBufferOrigins NativeUnrBufferEmplace NativeUnrBufferUnwind NativeUnrBufferCountOrigin
  NativeUnrBufferGeneration NativeUnrBufferRecovery NativeUnrBufferRepairShape
  NativeUnrBufferStoreSites NativeUnrBufferPlacement.
From CppL Require NativeUnrContexts NativeKernelDefine NativeUnrBufferDirect NativeUnrBufferVisible
  NativeUnrBufferFirst NativeUnrBufferSelected.
From CppL Require NativeUnrBufferSwap.
Module Swap := NativeUnrBufferSwap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma strict_update : forall prefix tail w v u,
  tail <> [] -> path_set (prefix ++ tail) w v = Some u ->
  exists x y, path_get prefix v = Some x /\ path_get prefix u = Some y /\
    path_set tail w x = Some y.
Proof.
  induction prefix as [|st prefix IH]; intros tail w v u Nonempty SetAt.
  - exists v,u. now split.
  - cbn [app] in SetAt. apply path_write_parts in SetAt as (x & y & Read & Sub & Put).
    assert (Ne : prefix ++ tail <> []) by (destruct prefix; [exact Nonempty|discriminate]).
    cbn [path_get]. rewrite Read, (written_child _ _ _ _ _ _ _ Ne Read Sub Put).
    exact (IH _ _ _ _ Nonempty Sub).
Qed.

Lemma owner_lost : forall st tail w v u P, test P ->
  path_set (st::tail) w v = Some u -> P v = true -> P u = false ->
  P = subject /\ st = PField F_own /\ tail = [] /\ owner w = false /\
  exists opt, v = VObj C_Box [(F_own,VUniq opt)].
Proof.
  intros * Which Put Before After.
  apply path_write_parts in Put as (old & y & Read & Sub & Write).
  assert (Loss : view v <> view u).
  { intros Same. injection Same as _ _ S F. destruct Which as [->| ->]; congruence. }
  destruct st,v; try discriminate Read; try discriminate Write.
  2: { cbn [step_set] in Write. destruct (Nat.eqb _ _); [injection Write as <-|discriminate].
       contradiction Loss. reflexivity. }
  2: { cbn [step_set] in Write. destruct (list_set _ _ _); [injection Write as <-|discriminate].
       contradiction Loss. reflexivity. }
  2-5: first [destruct o | destruct good]; try discriminate Read; injection Write as <-;
       contradiction Loss; reflexivity.
  2: { apply row_replacement in Write as (? & ? & ? & ? & ? & ? & _ & -> & _).
       contradiction Loss. reflexivity. }
  cbn [step_set] in Write. destruct (field_set _ _ _) as [gs|] eqn:SetAt; [|discriminate].
  injection Write as <-.
  pose proof (NativeKernelDefine.field_set_keys _ _ _ _ SetAt) as Keys.
  destruct fields as [|[a h] [|t fs]]; [discriminate| |].
  2: { destruct gs as [|[b k] [|r gs]]; try discriminate Keys. now rewrite !many_fields in Loss. }
  cbn [step_get field_get field_set] in Read,SetAt. destruct (Pos.eqb f a) eqn:Eq; [|discriminate].
  apply Pos.eqb_eq in Eq. subst a. injection Read as <-. injection SetAt as <-.
  destruct Which as [->| ->]; [discriminate Before|].
  change (ordinary (view (VObj c [(f,h)])) = true) in Before.
  change (ordinary (view (VObj c [(f,y)])) = false) in After.
  rewrite object_shape in Before,After. cbn [ordinary] in Before,After.
  destruct (Pos.eqb c C_Box) eqn:Box; [|discriminate After].
  apply Pos.eqb_eq in Box. subst c. destruct h; try discriminate Before.
  cbn [owner] in Before. apply Pos.eqb_eq in Before. subst f.
  destruct tail as [|st tail].
  - injection Sub as <-. destruct (owner w) eqn:Own; [discriminate After|].
    repeat split. eexists. reflexivity.
  - apply path_write_parts in Sub as (x & z & Hit & _ & New).
    destruct st,o; try discriminate Hit. injection New as <-. discriminate After.
Qed.

Definition stripped M p q P w :=
  P = subject /\ NativeCxxValue.path p = NativeCxxValue.path q ++ [PField F_own] /\
  owner w = false /\ exists opt, fetch M q = Some (VObj C_Box [(F_own,VUniq opt)]).

Theorem projection_failure : forall M N p q P w, test P -> root p = root q ->
  assign false M p w = Some N ->
  qualifies P (fetch M q) = true -> qualifies P (fetch N q) = false ->
  stripped M p q P w \/ exists suffix,
    NativeCxxValue.path q = NativeCxxValue.path p ++ suffix /\
    qualifies P (path_get suffix (path_written (NativeCxxValue.path p) w)) = false.
Proof.
  intros * Which Root Put Before After.
  unfold stripped,fetch in *. unfold assign in Put. rewrite <- Root in Before,After |- *.
  destruct (lookup (root p) M) as [[g v]|] eqn:Here; [|discriminate Put].
  destruct (current p _); [|discriminate Put]. cbn [contents] in Put.
  destruct (path_set _ _ _) as [u|] eqn:At; [|discriminate]. injection Put as <-.
  rewrite (lookup_update_same _ _ _ _ Here) in After.
  unfold current in Before,After |- *. cbn [contents generation] in Before,After |- *.
  destruct (match version q with Some h => Nat.eqb h g | None => true end); [|discriminate After].
  assert (Diff : path_get (NativeCxxValue.path q) u <> path_get (NativeCxxValue.path q) v)
    by congruence.
  destruct (NativeUnrContexts.one_within _ _ (different_observation _ _ _ _ _ At Diff))
    as [[tail Route]|[[|st tail] Route]].
  - right. exists tail. split; [exact Route|].
    now rewrite Route, (descendant_observation _ _ _ _ _ At) in After.
  - right. exists []. rewrite app_nil_r in Route. rewrite app_nil_r. split; [now symmetry|].
    now rewrite <- Route, (path_readback _ _ _ _ At) in After.
  - left. rewrite Route in At.
    destruct (strict_update _ (st::tail) _ _ _ ltac:(discriminate) At) as (x & y & Read & New & Sub).
    rewrite Read in Before. rewrite New in After.
    destruct (owner_lost _ _ _ _ _ _ Which Sub Before After) as (-> & -> & -> & Own & opt & ->).
    exact (conj eq_refl (conj Route (conj Own (ex_intro _ opt Read)))).
Qed.

(* For non-scalars the first half must be on the same cell. The next
   actual Write therefore has to be nonstructural too. *)
Theorem exchange_failure : forall i G sigma K s p w k q P N,
  checking i -> owed i -> led i G (sigma,Running (Write false p w k) K s) ->
  root p = root q -> argument_slot i q -> test P ->
  qualifies P (fetch (memory s) q) = true -> assign false (memory s) p w = Some N ->
  qualifies P (fetch N q) = false -> exchange_at s false p w k ->
  stripped (memory s) p q P w \/
  (is_scalar w = true /\ NativeCxxValue.path q = NativeCxxValue.path p /\ P w = false) \/
  exists r x h tail,
    is_scalar w = false /\ root r = root q /\ fetch (memory s) r = Some w /\
    is_scalar x = true /\ k = Write false r x h /\
    led i G (sigma,Running k K (State N (next s))) /\
    NativeCxxValue.path q = NativeCxxValue.path p ++ tail /\
    qualifies P (path_get tail (path_written (NativeCxxValue.path p) w)) = false.
Proof.
  intros * Check Ow Run Root Slot Which Before Put After Swap.
  destruct (projection_failure _ _ _ _ _ _ Which Root Put Before After)
    as [Box|(tail & Route & Fail)]; [now left|right].
  destruct (is_scalar w) eqn:Scalar.
  - left. rewrite (canonical_path_write _ w ltac:(intro j; destruct w; try discriminate; reflexivity)) in Fail.
    destruct tail as [|st tail].
    + rewrite app_nil_r in Route. exact (conj eq_refl (conj Route Fail)).
    + cbn [path_get] in Fail. rewrite (leaf_step _ (scalar_leaf _ Scalar)) in Fail. discriminate.
  - right. destruct Swap as [(r & x & h & Read & Flag & ->)|[Bad _]].
    2: { rewrite Scalar in Bad. discriminate. }
    unfold exchange_flag in Flag. rewrite Scalar in Flag. cbn in Flag.
    symmetry in Flag. apply negb_false_iff, Nat.eqb_eq in Flag.
    assert (Same : root r = root q) by congruence.
    destruct (write_next _ _ _ _ _ _ _ _ _ Check Ow Run) as (L & Done & Next).
    rewrite Put in Done. injection Done as <-.
    pose proof (argument_write_nonstructural _ _ _ _ _ _ _ _ _ _ Check Ow Next Slot Same) as Plain.
    apply negb_false_iff in Plain. rewrite Plain in Next |- *.
    exists r,x,h,tail. exact (conj eq_refl (conj Same (conj Read
      (conj Plain (conj eq_refl (conj Next (conj Route Fail))))))).
Qed.

(* The address of a vector element ends with PIdx. The address of the
   mapped value ends with a field distinct from the tested member.
   Neither can be the owner field itself. *)
Definition separate_step st f :=
  match st with
  | PIdx _ => True
  | PField g => g <> f /\ g <> F_own
  | _ => False
  end.

Theorem indexed_field_failure : forall i G sigma K s p w k q f P N prefix st,
  let b := NativeCxxValue.member q f in
  checking i -> owed i -> led i G (sigma,Running (Write false p w k) K s) ->
  root p = root q -> argument_slot i b -> test P ->
  qualifies P (fetch (memory s) b) = true -> assign false (memory s) p w = Some N ->
  qualifies P (fetch N b) = false -> exchange_at s false p w k ->
  NativeCxxValue.path p = prefix ++ [st] -> separate_step st f ->
  exists r x h tail,
    let source := Place (root r) (version r) (NativeCxxValue.path r ++ tail) in
    is_scalar w = false /\ is_scalar x = true /\ k = Write false r x h /\
    root r = root q /\ fetch (memory s) r = Some w /\
    NativeCxxValue.path q = NativeCxxValue.path p ++ tail /\
    qualifies P (fetch (memory s) (NativeCxxValue.member source f)) = false /\
    (argument_slot i source \/ ~ NativeUnrBufferVisible.visible i r).
Proof.
  intros i G sigma K s p w k q f P N prefix st b Check Ow Run Root Slot Which Before Put After Swap Route Distinct.
  assert (Different : st <> PField f /\ st <> PField F_own).
  { split; intro Eq; subst st; cbn [separate_step] in Distinct; tauto. }
  destruct (exchange_failure _ _ _ _ _ _ _ _ b _ _ Check Ow Run Root Slot Which Before Put After Swap)
    as [(_ & Damage & _)|[(_ & Damage & _)|(r & x & h & suffix & Large & Same & Get & Small & Next & _ & Path & Fail)]].
  - rewrite Route in Damage. apply app_inj_tail in Damage. tauto.
  - rewrite Route in Damage. symmetry in Damage. apply app_inj_tail in Damage. tauto.
  - unfold b,NativeCxxValue.member in Path. cbn [NativeCxxValue.path] in Path.
    destruct suffix as [|last tail] using rev_ind.
    + rewrite app_nil_r, Route in Path. symmetry in Path. apply app_inj_tail in Path. tauto.
    + rewrite app_assoc in Path. apply app_inj_tail in Path as [Path <-].
      rewrite Route, leaf_written in Fail.
      assert (Raw : projected_write st w = w) by (destruct st; first [reflexivity|contradiction]).
      rewrite Raw in Fail. exists r,x,h,tail.
      refine (conj Large (conj Small (conj Next (conj Same (conj Get (conj Path _)))))).
      split.
      * unfold NativeCxxValue.member,fetch,current in Get |- *. cbn [root version NativeCxxValue.path].
        destruct (lookup (root r) _) as [c|]; [|discriminate Get].
        destruct (match version r with Some a => Nat.eqb a (generation c) | None => true end);
          [|discriminate Get].
        now rewrite <- app_assoc,path_get_app,Get.
      * destruct (NativeUnrBufferFirst.slot_decidable i r) as [Arg|Outside].
        -- left. eapply NativeUnrBufferSelected.projected_slot; [exact Arg|].
           split; [reflexivity|now exists tail].
        -- right. intros [High|Under]; apply Outside; [right|now left].
           split; [exact High|rewrite Same; exact (argument_clock _ _ Check Ow Slot)].
Qed.

(* The by-value vector in the two kernel swaps cannot be any of the
   reference temporaries. Account separately for the parameter bindings
   which run before the public arguments have all been installed. *)
Lemma installation_lookup : forall args s a v,
  lookup a (memory (installation s args)) = Some (Cell 0 v) ->
  lookup a (memory s) = Some (Cell 0 v) \/ In (RVal v) args.
Proof.
  induction args as [|r args IH]; intros s a v Get; [now left|].
  destruct (IH (fst (install s r)) a v Get) as [Here|InArgs]; [|right; now right].
  destruct r as [w|p|p]; [|now left|now left]. cbn [install fst memory born lookup] in Here.
  destruct (Nat.eqb _ _); [right; left; now injection Here as ->|now left].
Qed.

Theorem begin_or_parameter : forall i G sigma K s v k, checking i -> owed i ->
  led i G (sigma,Running (Begin v k) K s) ->
  next (placed i) <= next s \/ In (RVal v) (arguments i).
Proof.
  intros * Check Ow Run.
  destruct (installation_cut _ _ _ Check Ow Run) as [Early|(H & tau & c & J & Start & Path)].
  - cbn [snd] in Early. inversion Early as [c J _|x e y Step _ Next]; subst.
    + left. apply Nat.le_refl.
    + right. specialize (Step (environment i) 0). cbn [NativeUnrMachine.step perform] in Step.
      injection Step as <- <-.
      assert (Here : lookup (next s) (memory (placed i)) = Some (Cell 0 v)).
      { apply (placing_extends _ _ Next (born v s) eq_refl).
        cbn [memory born lookup]. now rewrite Nat.eqb_refl. }
      destruct (installation_lookup (arguments i) (store_at i) _ _ Here) as [Old|Param];
        [|exact Param].
      pose proof (initial_below i Check Ow _ _ Old) as Low.
      exact (False_rect _ (proj1 (Nat.lt_nge _ _) Low (proj1 (proj1
        (checking_progress _ _ _ _ _ Check Ow Run eq_refl))))).
  - left. exact (O.later_bound _ _ (proj2 (NativeUnrBufferDirect.suffix_later
      _ _ _ Check Ow Path Start))).
Qed.

Lemma no_vector_argument : forall i t xs, checking i -> owed i ->
  ~ In (RVal (VVec t xs)) (arguments i).
Proof.
  intros * Check Ow. pose proof (checking_ready _ Check Ow) as Ready.
  destruct i as [c im|x|c im|x]; try contradiction.
  1: destruct Ready as (_ & A & B & C & D & _).
  2: destruct Ready as [(_ & A & B & C & D & _) _].
  all: intros [Eq|[Eq|[Eq|[Eq|[]]]]]; specialize (A 0); specialize (B 0);
    specialize (C 0); specialize (D 0); rewrite Eq in *;
    first [discriminate A|discriminate B|discriminate C|discriminate D].
Qed.

Theorem vector_allocation : forall i z a t xs k, checking i -> owed i ->
  NativeUnrBufferDirect.allocation i z a (VVec t xs) k -> next (placed i) <= a.
Proof.
  intros * Check Ow (H & tau & J & u & Start & <- & _).
  destruct (begin_or_parameter _ _ _ _ _ _ _ Check Ow Start) as [Bound|Arg]; [exact Bound|].
  exact (False_rect _ (no_vector_argument _ _ _ Check Ow Arg)).
Qed.

(* A change away from a vector must be a structural container store. *)
Definition replaced_parameter i z a v h :=
  exists G sigma K u H tau J s b p w k y,
    let c := Running (Begin v h) K u in
    let start := (ghosted G c,(sigma,Running (h (at_cell a)) (Automatic a::K) (born v u))) in
    let write := (H,(tau,Running (Write b p w k) J s)) in
    led i G (sigma,c) /\ next u = a /\ follows i start write /\
    Swap.vector_lost i a write /\
    (b = true /\ container_value w) /\
    advances i write y /\ follows i y z.

Lemma prior_replacement : forall i z a v h, owed i ->
  Swap.conversion_before i z a v h -> replaced_parameter i z a v h.
Proof.
  intros * Ow (G & sigma & K & u & Beg & Addr & x & y & Path & Lost & Edge & Later).
  pose proof Lost as (H & tau & b & p & w & k & J & s & g & t & xs & M &
    -> & Run & Root & Whole & Look & _ & Missing & _).
  exists G,sigma,K,u,H,tau,J,s,b,p,w,k,y.
  refine (conj Beg (conj Addr (conj Path (conj Lost (conj _ (conj Edge Later)))))).
  destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Whole) as [Sized|(old & Get & Op)]; [exact Sized|].
  unfold fetch in Get. rewrite Root, Look in Get.
  destruct (current p _); [|discriminate]. unfold O.whole in Whole. rewrite Whole in Get.
  injection Get as <-. destruct (vector_change t xs b w Op) as [Sized|[_ ->]].
  - exact Sized.
  - exact (False_rect _ (Missing I)).
Qed.

(* The same frame rule covers the intermediate state and the final one,
   including the change of generation on the second store. *)
Theorem captured_effect : forall i G sigma K s j f kind body env outer ts es a n ty initial k,
  let c := evaluated (scope_of f) env (ECall (EId "std::swap" ts) es) k in
  let z := (G,(sigma,Running c K s)) in
  let h := Swap.exchange_body f kind body outer n in
  kernel_function j = Some f -> fn_body f = Some body ->
  In (ECall (EId "std::swap" ts) es) (function_expressions f) ->
  assoc "operands" env = Some (LObj Swap.term_vector (at_cell a)) ->
  assoc "std::swap" env = None ->
  checking i -> owed i -> led i G (snd z) ->
  NativeUnrBufferDirect.allocation i z a (VVec ty initial) h ->
  replaced_parameter i z a (VVec ty initial) h \/
  exists g t xs, lookup a (memory s) = Some (Cell g (VVec t xs)) /\
    (forall response,
      let H := ghosted G (Running c K s) in
      led i H (sigma,Running (Swap.ordered_exchange a (r_turn response) k) K (tick s)) /\
      Swap.exchanged i H sigma K (tick s) a g t xs k) /\
    forall q, argument_slot i q ->
      (forall idx, root (Swap.slot a g idx) <> root q) /\
      forall cl, fetch (update a cl (memory s)) q = fetch (memory s) q.
Proof.
  intros i G sigma K s j f kind body env outer ts es a n ty initial k c z h
    Found Body Here Binding Std Check Ow Run Alloc.
  destruct (Swap.captured_exchange i G sigma K s j f kind body env outer ts es a n ty initial k
    Found Body Here Binding Std Check Ow Run Alloc) as [Lost|(g & t & xs & Look & Steps)].
  - left. exact (prior_replacement _ _ _ _ _ Ow Lost).
  - right. exists g,t,xs. refine (conj Look (conj Steps _)). intros q Slot.
    pose proof (vector_allocation _ _ _ _ _ _ Check Ow Alloc) as Bound.
    pose proof (Nat.lt_neq _ _ (Nat.lt_le_trans _ _ _ (argument_clock _ _ Check Ow Slot) Bound)) as Apart.
    split; [intro idx; exact (not_eq_sym Apart)|].
    intro cl. unfold fetch. now rewrite (lookup_update_other _ _ _ _ Apart).
Qed.
