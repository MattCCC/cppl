(* Which writes can restore a projection needed by the recursive
   operand? A scalar assignment cannot change the container shapes
   along a path. Distinguish the pointer tag from its nullness. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxOperands
  NativeCxxLogic NativeCxxHeapLogic NativeKernelEncoding NativeKernelBoxes
  NativeKernelSelectorReplacement NativeKernelPathReplacement NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferReview NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferRoots
  NativeUnrBufferDefinitions NativeUnrBufferCountOrigin NativeUnrBufferOrigins
  NativeUnrBufferOperandOrigin NativeUnrBufferGeneration NativeUnrBufferRecovery
  NativeUnrBufferFirst NativeUnrBufferFactSubject.
From CppL Require NativeCxxUnits NativeCxxUnitRules NativeKernelDefine NativeUnrContexts NativeUnrBufferFields
  NativeUnrBufferActive.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition owner v := match v with VUniq _ => true | _ => false end.
Definition pointer v := match v with VPtr _ => true | _ => false end.
Definition subject v := if pointer v then false else valid_subject v.
Record shape := Shape { owns : bool; address : bool; ordinary : bool; rows : bool }.
Definition view v := Shape (owner v) (pointer v) (subject v) (facts_kind v).
Definition leaf v := match v with VUninit _ | VShared _ => true | _ => is_scalar v end.
Lemma scalar_leaf : forall w, is_scalar w = true -> leaf w = true.
Proof. intros w H. destruct w; try discriminate; reflexivity. Qed.
Definition same_leaf old w := leaf old = true /\ view old = view w.

(* Coercion is idempotent even at depth one. This avoids expanding
   nested conversions or inspecting any class layouts. *)
Lemma non_scalar : forall layout n t v w,
  coerce layout n t v = Some w -> is_scalar w = true ->
  match t with RClass _ | RPair _ _ | RVec _ | ROpt _ | RExp _ _ => False | _ => True end.
Proof.
  intros layout [|n] t v w Co S; [discriminate|].
  pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Co 0) as One.
  destruct t; try exact I; destruct w; try discriminate S; discriminate One.
Qed.

Lemma adapted : forall layout old v w, adapt layout old v = Some w ->
  is_scalar w = true -> same_leaf old w.
Proof.
  intros * Co S. unfold adapt in Co. generalize dependent conversion_depth. intros depth Co.
  destruct old; cbv beta iota zeta in Co.
  all: try match type of Co with
    | coerce _ _ (if ?c then _ else _) _ = _ => destruct c
    end.
  all: try match type of Co with
    | coerce _ _ _ _ = _ => exact (False_rect _ (non_scalar _ _ _ _ _ Co S))
    end.
  all: destruct v; try discriminate Co.
  all: try match type of Co with (if ?c then _ else _) = _ => destruct c; [|discriminate] end.
  all: injection Co as <-; first [discriminate S | split; reflexivity].
Qed.

Lemma object_shape : forall c f x,
  view (VObj c [(f,x)]) =
  Shape false false (negb (Pos.eqb c C_Box) ||
    if owner x then Pos.eqb c C_Box && Pos.eqb f F_own else false) false.
Proof. intros c f x. destruct x; reflexivity. Qed.

Lemma many_fields : forall c a h t fs,
  view (VObj c ((a,h)::t::fs)) = Shape false false (negb (Pos.eqb c C_Box)) false.
Proof.
  intros. destruct t as [g x]. destruct h; unfold view,subject,valid_subject;
    cbn [pointer plain_subject]; now rewrite orb_false_r.
Qed.

Lemma field_shape : forall c f fs gs old w,
  field_get f fs = Some old -> field_set f w fs = Some gs -> view old = view w ->
  view (VObj c fs) = view (VObj c gs).
Proof.
  intros * Read Write Eq. pose proof (NativeKernelDefine.field_set_keys _ _ _ _ Write) as Keys.
  destruct fs as [|[a h] [|t fs]]; [discriminate| |].
  - cbn [field_get field_set] in Read,Write. destruct (Pos.eqb f a); [|discriminate].
    injection Read as ->. injection Write as <-.
    rewrite !object_shape.
    pose proof (f_equal owns Eq) as Alike. cbn [view owns] in Alike. now rewrite Alike.
  - destruct gs as [|[b k] [|r gs]]; try discriminate Keys. now rewrite !many_fields.
Qed.

Lemma parent_shape : forall st v u old w,
  step_get st v = Some old -> step_set st w v = Some u -> view old = view w -> view v = view u.
Proof.
  intros * Read Write Eq. destruct st, v; try discriminate Read.
  - cbn [step_set] in Write. destruct (field_set _ _ _) as [gs|] eqn:SetAt; [|discriminate].
    injection Write as <-. exact (field_shape _ _ _ _ _ _ Read SetAt Eq).
  - cbn [step_set] in Write. destruct (Nat.eqb _ _); [|discriminate]. now injection Write as <-.
  - cbn [step_set] in Write. destruct (list_set _ _ _); [|discriminate]. now injection Write as <-.
  - destruct o; [now injection Write as <-|discriminate].
  - destruct good; [now injection Write as <-|discriminate].
  - destruct good; [discriminate|now injection Write as <-].
  - destruct o; [now injection Write as <-|discriminate].
  - destruct (row_replacement _ _ _ _ _ _ _ Write) as (? & ? & ? & ? & ? & ? & _ & -> & _).
    reflexivity.
Qed.

Lemma leaf_step : forall v, leaf v = true -> forall st, step_get st v = None.
Proof. intros v Small st. destruct v; try discriminate Small; destruct st; reflexivity. Qed.

(* Include absent projections and map rows. A row is read back as the
   canonical pair even though its representation has no field names. *)
Theorem path_views : forall path v old w u, path_get path v = Some old ->
  path_set path w v = Some u -> leaf w = true -> same_leaf old w ->
  forall q, option_map view (path_get q v) = option_map view (path_get q u).
Proof.
  induction path as [|st tail IH]; intros v old w u Get Put Scalar [Small Same] q.
  - injection Get as ->. injection Put as <-. destruct q as [|a rest]; [exact (f_equal (@Some shape) Same)|].
    cbn [path_get]. now rewrite (leaf_step _ Small), (leaf_step _ Scalar).
  - apply path_write_parts in Put as (x & y & Read & Sub & Write).
    cbn [path_get] in Get. rewrite Read in Get.
    specialize (IH _ _ _ _ Get Sub Scalar (conj Small Same)).
    destruct q as [|a rest].
    + pose proof (f_equal (fun o => match o with Some t => t | None => view x end) (IH [])) as E.
      exact (f_equal (@Some shape) (parent_shape _ _ _ _ _ Read Write E)).
    + cbn [path_get]. destruct (step_same a st) eqn:Test.
      * apply step_same_iff in Test. subst a. rewrite Read.
        assert (NotPair : forall l r, old <> VPair l r) by (intros l r Eq; subst old; discriminate).
        pose proof (NativeKernelDefine.written_row_shaped _ _ _ _ _ _ _ Read Get NotPair Sub) as Rows.
        rewrite (NativeKernelDefine.step_get_set _ _ _ _ Rows Write). apply IH.
      * rewrite (selector_sibling _ _ _ _ Write a); [reflexivity|].
        intro Eq. apply step_same_iff in Eq. congruence.
Qed.

Lemma writes_preserve : forall M p old w N, fetch M p = Some old ->
  assign false M p w = Some N -> leaf w = true -> same_leaf old w ->
  forall q, option_map view (fetch M q) = option_map view (fetch N q).
Proof.
  intros * Get Put Scalar Small q. unfold assign in Put. unfold fetch in Get |- *.
  destruct (lookup (root p) M) as [[g v]|] eqn:Here; [|discriminate Put].
  destruct (current p _) eqn:Cur; [|discriminate Put]. cbn [contents] in Put,Get.
  destruct (path_set _ _ _) as [u|] eqn:At; [|discriminate]. injection Put as <-.
  destruct (Nat.eq_dec (root q) (root p)) as [Same|Apart].
  - rewrite Same, Here, (lookup_update_same _ _ _ _ Here).
    unfold current. cbn [generation contents]. destruct (version q); [destruct (Nat.eqb _ _)|];
      first [reflexivity | exact (path_views _ _ _ _ _ Get At Scalar Small _)].
  - now rewrite (lookup_update_other _ _ _ _ Apart).
Qed.

Theorem scalar_projection : forall M p old w N, fetch M p = Some old ->
  assign false M p w = Some N -> is_scalar w = true ->
  (exists layout v, adapt layout old v = Some w) ->
  forall q, option_map view (fetch M q) = option_map view (fetch N q).
Proof.
  intros * Get Put Scalar (layout & v & Co).
  exact (writes_preserve _ _ _ _ _ Get Put (scalar_leaf _ Scalar) (adapted _ _ _ _ Co Scalar)).
Qed.

(* If a pointer actually changes, the write must name that same
   projection. It cannot reach it from the surrounding container. *)
Lemma null_store : forall M p old w N b q, root p = root b -> fetch M p = Some old ->
  assign false M p w = Some N -> is_scalar w = true ->
  fetch M b = Some (VPtr (Some q)) -> fetch N b = Some (VPtr None) ->
  NativeCxxValue.path p = NativeCxxValue.path b /\ old = VPtr (Some q) /\ w = VPtr None.
Proof.
  intros * Root Get Put Scalar First Last. unfold fetch in Get,First,Last. unfold assign in Put.
  rewrite <- Root in First,Last.
  destruct (lookup (root p) M) as [c|] eqn:Here; [|discriminate Put].
  destruct (current p c); [|discriminate Put]. destruct (current b c); [|discriminate First].
  destruct (path_set _ _ _) as [u|] eqn:At; [|discriminate]. injection Put as <-.
  rewrite (lookup_update_same _ _ _ _ Here) in Last.
  destruct (current b _); [|discriminate Last]. cbn [contents] in Last.
  destruct (NativeUnrContexts.written_over _ _ _ _ _ _ At Last)
    as [Same|[(rest & Route & Read)|(rest & Ne & Read)]]; [congruence| |].
  - rewrite (canonical_path_write _ w ltac:(intro i; destruct w; try discriminate; reflexivity)) in Read.
    destruct rest as [|st tail].
    + rewrite app_nil_r in Route. rewrite Route in First.
      split; [symmetry; exact Route|]. split; [congruence|now injection Read].
    + cbn [path_get] in Read. rewrite (leaf_step w ltac:(destruct w; try discriminate; reflexivity)) in Read. discriminate.
  - destruct rest as [|st tail]; [contradiction|destruct st; discriminate].
Qed.

Definition test (P : value -> bool) := P = facts_kind \/ P = subject.

(* The public argument encoding contains no raw pointer, including
   null. The C++ store can still contain pointers outside this image. *)
Lemma subject_at_entry : forall i b, checking i -> owed i -> argument_slot i b ->
  forall v, fetch (memory (placed i)) b = Some v -> subject v = true.
Proof.
  intros * Check Ow Slot v Here.
  destruct (Rows.checked_slot true _ _ _ _ Check Ow Slot
    (original_placed _ _ Check Ow (argument_clock _ _ Check Ow Slot)) Here) as [Tree _].
  pose proof (Tree _ (O.nodes_self _)) as Good.
  unfold subject. rewrite (checked_subject v Good). destruct v; try reflexivity. contradiction.
Qed.

Lemma refine_test : forall i x, checking i -> owed i -> led i (fst x) (snd x) ->
  repaired_at i x -> exists b P,
    argument_slot i b /\ test P /\ repaired i (root b) (tests_at b P) x.
Proof.
  intros * Check Ow Run (G & sigma & c & K & s & b & w & P & -> & Slot & Get & Which & Bad & Repair).
  destruct Which as [->| ->].
  2: { exists b,facts_kind. exact (conj Slot (conj (or_introl eq_refl) Repair)). }
  exists b,subject. split; [exact Slot|]. split; [now right|].
  refine (recover_projection _ _ _ _ _ _ _ _ subject Check Ow Run Slot Get _
    (subject_at_entry i b Check Ow Slot)).
  unfold subject. rewrite Bad. now destruct (pointer w).
Qed.

Lemma damaged_projection : forall i x, checking i -> owed i -> damaged_at i x ->
  exists G sigma c K s b w P, x = (G,(sigma,Running c K s)) /\
    argument_slot i b /\ test P /\ fetch (memory s) b = Some w /\ P w = false /\
    (forall z, fetch (memory (placed i)) b = Some z -> P z = true).
Proof.
  intros * Check Ow (G & sigma & c & K & s & b & w & P & -> & Slot & Read & Which & Bad & Initial).
  exists G,sigma,c,K,s,b,w. destruct Which as [->| ->].
  - exists subject. refine (conj eq_refl (conj Slot (conj (or_intror eq_refl)
      (conj Read (conj _ (subject_at_entry i b Check Ow Slot)))))).
    unfold subject. rewrite Bad. now destruct (pointer w).
  - exists facts_kind. exact (conj eq_refl (conj Slot (conj (or_introl eq_refl)
      (conj Read (conj Bad Initial))))).
Qed.

Definition qualifies P (v : option value) := match v with Some x => P x | None => true end.
Lemma test_fetch : forall M b P cl, lookup (root b) M = Some cl ->
  tests_at b P cl = qualifies P (fetch M b).
Proof. intros * Get. unfold fetch,tests_at. rewrite Get. now destruct (current _ _). Qed.

Lemma leaf_qualifies : forall b P M N p old w, test P ->
  fetch M p = Some old -> assign false M p w = Some N ->
  leaf w = true -> same_leaf old w ->
  qualifies P (fetch M b) = qualifies P (fetch N b).
Proof.
  intros * Which Read Put Leaf Compat.
  pose proof (writes_preserve _ _ _ _ _ Read Put Leaf Compat b) as Views.
  destruct (fetch M b) as [x|], (fetch N b) as [y|]; try discriminate Views; [|reflexivity].
  injection Views as _ _ Subj Facts. destruct Which as [->| ->]; assumption.
Qed.

Theorem repair_kind : forall b P M N p old w, test P ->
  fetch M p = Some old -> assign false M p w = Some N ->
  qualifies P (fetch M b) = false -> qualifies P (fetch N b) = true ->
  ~ (leaf w = true /\ same_leaf old w).
Proof.
  intros * Which Read Put Bad Good [Leaf Compat].
  rewrite (leaf_qualifies b _ _ _ _ _ _ Which Read Put Leaf Compat) in Bad. congruence.
Qed.

Definition shape_repair i x :=
  exists b P H sigma p old w k K s N,
    let start := (H,(sigma,Running (Write false p w k) K s)) in
    let finish := (H,(sigma,Running k K (State N (next s)))) in
    argument_slot i b /\ test P /\ led i H (snd start) /\ History.follows i x start /\
    root p = root b /\ fetch (memory s) p = Some old /\ assign false (memory s) p w = Some N /\
    qualifies P (fetch (memory s) b) = false /\ qualifies P (fetch N b) = true /\
    History.advances i start finish /\ ~ (leaf w = true /\ same_leaf old w).

Theorem actual_repair : forall i x, checking i -> owed i -> led i (fst x) (snd x) ->
  repaired_at i x -> shape_repair i x.
Proof.
  intros * Check Ow Run Damage.
  destruct (refine_test _ _ Check Ow Run Damage) as
    (b & P & Slot & Which & H & sigma & p & w & k & K & s & cl & after & N &
     Le & Along & Root & Before & Bad & Put & Later & Good & Edge).
  destruct (NativeUnrBufferActive.successful_fetch _ (Write false p w k) p (ex_intro _ N Put))
    as (old & Read).
  rewrite (test_fetch _ _ _ _ Before) in Bad. rewrite (test_fetch _ _ _ _ Later) in Good.
  exists b,P,H,sigma,p,old,w,k,K,s,N.
  refine (conj Slot (conj Which (conj Le (conj Along (conj Root (conj Read
    (conj Put (conj Bad (conj Good (conj Edge _)))))))))).
  exact (repair_kind _ _ _ _ _ _ _ Which Read Put Bad Good).
Qed.

Theorem reserve_requires_shape : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists q v h y path parent,
    let target := (G,(sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s)) in
    led i G (snd target) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    History.follows i y target /\ linear i y path /\ argument_slot i parent /\
    Lex.proof_parameter (on_path path) parent /\
    exists x after, path x after /\ (selector_write i path parent x \/ shape_repair i x).
Proof.
  intros * Check Ow Target.
  destruct (reserve_requires_write _ _ _ _ _ _ _ _ Check Ow Target)
    as (q & v & h & y & path & parent & Run & Get & Size & Call & Along & Whole & Slot & Param &
        x & after & Here & Change).
  exists q,v,h,y,path,parent.
  refine (conj Run (conj Get (conj Size (conj Call (conj Along (conj Whole
    (conj Slot (conj Param _)))))))).
  exists x,after. split; [exact Here|]. destruct Change as [Changed|Damaged]; [now left|right].
  exact (actual_repair _ _ Check Ow (proj1 (proj1 Whole _ _ Here)) (proj1 Damaged)).
Qed.
