(* A default construction replaces an already declared empty sequence
   with a header at the same generation. Only that cell changes owner. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferReturn NativeUnrBufferSize.
From CppL Require Import NativeUnrBufferClient NativeUnrBufferSimple.
From Stdlib Require Import ListDec.
From CppL Require Import NativeCxxHeapLogic NativeUnrBufferAnswers NativeUnrBufferIndex.
From CppL Require NativeUnrRun NativeUnrBufferBound NativeUnrSource NativeUnrLibrary.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition birth := Marks.Mark "FrameBuffer" Marks.Constructs [].
Lemma birth_marked : Marks.mark_at marks 83 = Some birth.
Proof. vm_compute. reflexivity. Qed.

Lemma may_start : forall G p s, startable G p s \/ ~ startable G p s.
Proof.
  intros G p s. unfold startable, once.
  assert (Dec : forall a b : option nat, {a = b} + {a <> b}) by (decide equality; apply Nat.eq_dec).
  destruct (in_dec Dec (Some (root p)) (map fst (O.grants G))) as [I|Ni]; [right; tauto|].
  destruct (NoDup_dec Nat.eq_dec (filter (Nat.eqb (root p)) (map fst (memory s)))) as [One|Many]; [|right; tauto].
  destruct (lookup (root p) (memory s)) as [[g v]|]; [destruct v|];
    try (right; intros [(? & ? & Bad) _]; discriminate Bad).
  match goal with |- context[VVec ?t ?xs] => destruct t; try (right; intros [(? & ? & Bad) _]; discriminate Bad);
    destruct xs; [left; split; [do 2 eexists; reflexivity | tauto] | right; intros [(? & ? & Bad) _]; discriminate Bad] end.
Qed.

Lemma view_keys : forall own h,
  map fst (memory (view F own h)) = map fst (memory (client h)).
Proof.
  intros own h. rewrite view_cells. cbn [memory]. rewrite map_map. reflexivity.
Qed.

Lemma also_unique : forall own a xs, NoDup (filter own xs) ->
  NoDup (filter (Nat.eqb a) xs) -> NoDup (filter (also own a) xs).
Proof.
  intros own a xs. induction xs as [|x xs IH]; [constructor|].
  cbn [filter]. intros Old One.
  unfold also at 1. destruct (Nat.eqb_spec x a) as [->|Ne].
  - rewrite Nat.eqb_refl in One. inversion One as [|? ? Nin Tail]; subst. constructor.
    + intros I. apply filter_In in I as [I _]. apply Nin, filter_In. split; [exact I|apply Nat.eqb_refl].
    + apply IH; [|exact Tail]. destruct (own a); [inversion Old|]; assumption.
  - rewrite (proj2 (Nat.eqb_neq a x)) in One by congruence.
    cbn [orb]. destruct (own x) eqn:Ox; [|exact (IH Old One)].
    inversion Old as [|? ? Nin Tail]; subst. constructor; [|exact (IH Tail One)].
    intros I. apply filter_In in I as [I _]. apply Nin, filter_In. auto.
Qed.

Lemma fresh_tidy : forall E own h a g t, tidy E own h -> once a (memory (client h)) ->
  lookup a (memory (client h)) = Some (Cell g (header F t None 0 0)) ->
  tidy E (also own a) h.
Proof.
  intros E own h a g t [(ND & Bel & Rep & Dis & Sp) Names] One L.
  assert (Cases : forall x cl, In (x,cl) (memory (client h)) -> also own a x = true ->
    (x = a /\ cl = Cell g (header F t None 0 0)) \/ own x = true).
  { intros x cl I. unfold also. destruct (Nat.eqb_spec x a) as [->|Ne]; [|auto].
    intros _. left. split; [reflexivity|]. pose proof (in_lookup _ _ _ One I). congruence. }
  split.
  - split; [exact (also_unique _ _ _ ND One)|]. split; [exact Bel|]. split.
    + intros x cl I Ox. destruct (Cases x cl I Ox) as [[-> ->]|O].
      * exists t,None,[],0. apply buffer_at_fresh. exact L.
      * exact (Rep x cl I O).
    + split.
      * intros x y cx cy tx ty b nx ny kx ky Ix Iy Ox Oy Hx Hy.
        destruct (Cases x cx Ix Ox) as [[-> ->]|X].
        { cbn [contents] in Hx. discriminate (header_names _ _ _ _ _ _ _ _ Hx). }
        destruct (Cases y cy Iy Oy) as [[-> ->]|Y].
        { cbn [contents] in Hy. discriminate (header_names _ _ _ _ _ _ _ _ Hy). }
        exact (Dis x y cx cy tx ty b nx ny kx ky Ix Iy X Y Hx Hy).
      * intros x cl tx data n cap I Ox Hx. destruct (Cases x cl I Ox) as [[-> ->]|X].
        { cbn [contents] in Hx. left. symmetry. exact (proj2 (header_capacity _ _ _ _ _ _ _ _ Hx)). }
        exact (Sp x cl tx data n cap I X Hx).
  - intros x. unfold also. destruct (Nat.eqb_spec x a) as [->|Ne].
    + intros _. exact (Bel _ _ (lookup_in _ _ _ L)).
    + exact (Names x).
Qed.

Lemma constructed : forall E own h a g t, tidy E own h -> own a = false ->
  once a (memory (client h)) -> lookup a (memory (client h)) = Some (Cell g (VVec t [])) ->
  let h' := replaced a (header F t None 0 0) h in
  tidy E (also own a) h' /\ view F (also own a) h' = view F own h.
Proof.
  intros E own [[M c] A [B m] op q] a g t [K Names] Ow One L.
  cbn [client memory] in One,L. unfold replaced. cbn [client blocks autos operation asked memory next].
  rewrite <- (update_put _ _ _ _ _ L). split.
  - apply (fresh_tidy E own _ a g t).
    + split; [exact (kept_other E own _ _ _ _ _ _ _ _ _ Ow K) | exact Names].
    + unfold once. cbn [memory client]. rewrite keys_update. exact One.
    + exact (lookup_update_same _ _ _ _ L).
  - rewrite !view_cells. cbn [client memory blocks next]. f_equal.
    rewrite (cells_updated (seen own B) (seen (also own a) B) a _ _ One).
    + apply update_same. rewrite lookup_cells, L. unfold seen. cbn [contents generation].
      unfold also. rewrite Nat.eqb_refl, Ow. cbn [orb]. rewrite view_constructed. reflexivity.
    + intros x cl _ Ne. unfold seen, also. rewrite (proj2 (Nat.eqb_neq _ _) Ne). reflexivity.
Qed.

Theorem build_frame : handles_frame 83.
Proof.
  intros own args Shape. inversion Shape as [p Wh Ow| | | | | ]; subst.
  intros i sigma k K h G Owed Fit T Le A Tags.
  set (m := Pending 83 [RLoc p] k K own h). set (E := allocator (environment i)).
  assert (Beg : Marks.mark_begins marks 83 = true) by (vm_compute; reflexivity).
  destruct (may_start G p (view F own h)) as [((g & c & L) & One & Free)|Bad].
  2: { left. exists [], (sigma,call_site m). split; [constructor|]. right.
       exists G. split; [exact Le | exact (WayStarted _ G 83 p k K _ Beg Bad)]. }
  rewrite (view_plain own h _ Ow) in L. unfold once in One. rewrite view_keys in One.
  destruct (constructed E own h _ _ _ T Ow One L) as [T' View].
  destruct (NativeUnrBufferBound.ends _ _ _ _ _ (constructor_body E (RClass c) h))
    as (gs & ns & h' & res & Run & Safe & -> & -> & ->).
  set (v := header F (RClass c) None 0 0).
  assert (Joint : joint_of (member E) m =
    Joint (member_body kernel_names E kernel_functions kernel_ops (RClass c) 83 [] BReturn) 0
      (fun h' r => match r with HVal w => Some (RVal VUnit, also own (root p), replaced (root p) w h') | _ => None end)).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold member.
    rewrite birth_marked, L. reflexivity. }
  refine (normal_frame i sigma m gs [] h (HVal v) (RVal VUnit) (also own (root p)) (replaced (root p) v h)
            _ Safe _ T' _ _ _).
  - unfold started_at. fold E. rewrite Joint. exact Run.
  - fold E. rewrite Joint. reflexivity.
  - unfold v. rewrite View. split;[|apply retains_same]. intros a cl I Ox. unfold also in Ox.
    destruct (Nat.eqb_spec a (root p)) as [->|Ne]; [|exact (Tags a cl I Ox)].
    assert (Unique : once (root p) (memory (view F own h))) by (unfold once; rewrite view_keys; exact One).
    pose proof (in_lookup _ _ _ Unique I) as Look. rewrite (view_plain own h _ Ow), L in Look.
    injection Look as <-. exists c,[]. reflexivity.
  - exists (ghosted G (call_site m)). split.
    + exact (LedNext i G (sigma,call_site m) _ (Action Control) (sigma,waiting m) Le
        (step_here i (answers i m) sigma (call_site m) (Action Control) (waiting m) eq_refl eq_refl)).
    + unfold ghosted, call_site, m. cbn [p_index p_args p_next p_frames p_held p_store O.after].
      rewrite Beg. cbn [O.objects O.grants tl In]. intros x. unfold also.
      destruct (Nat.eqb_spec x (root p)) as [->|Ne].
      * intros _. split; [left; reflexivity|exact Free].
      * intros Ox. destruct (A x Ox) as [I Free']. split; [right; exact I|exact Free'].
  - unfold v. rewrite View. exact (constructor_back i _ 83 birth p _ birth_marked eq_refl).
Qed.

Theorem build_certified : handles 83.
Proof.
  exact (handles_certificate 83 build_frame).
Qed.

Theorem after_build : handles 88 -> handles 95 -> handles 96 -> handles 97 -> stays -> m7 host.
Proof. exact (after_index build_certified). Qed.
