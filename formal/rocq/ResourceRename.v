(* Renaming logical variables, as the checker renames them for an
   assignment, a read and a call's results (docs/SPEC.md MEM-020;
   resource/src/check_terms.cpp `rename`, `mentions`; check_state.cpp
   `rename_state`, `state_mentions`), and what a renaming means: a state and a
   context renamed are read in the valuation after the step exactly as they
   were read before it, wherever the valuation after gives each renamed
   variable's target the old value. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid.

Open Scope Z_scope.

(* (from, to): every free mention of `from` becomes `to`. *)
Definition renaming : Type := list (nat * nat).

Fixpoint lookup (sg : renaming) (x : nat) : option nat :=
  match sg with
  | [] => None
  | (a, b) :: rest => if Nat.eqb a x then Some b else lookup rest x
  end.

Definition target (sg : renaming) (x : nat) : nat :=
  match lookup sg x with Some y => y | None => x end.

(* renamed_variable: a variable at or above the depth is free. *)
Definition rename_index (sg : renaming) (d i : nat) : nat :=
  if Nat.ltb i d then i else match lookup sg (i - d) with Some y => (y + d)%nat | None => i end.

Fixpoint rename_term_at (sg : renaming) (d : nat) (t : term) : term :=
  match t with
  | Var i => Var (rename_index sg d i)
  | Lit w s v => Lit w s v
  | Call f ts => Call f (map (rename_term_at sg d) ts)
  | Prim o w s ts => Prim o w s (map (rename_term_at sg d) ts)
  | Proj D i u => Proj D i (rename_term_at sg d u)
  | Elem D u x => Elem D (rename_term_at sg d u) (rename_term_at sg d x)
  | FLit F b => FLit F b
  | FPrim o T ts => FPrim o T (map (rename_term_at sg d) ts)
  end.

Fixpoint rename_prop_at (sg : renaming) (d : nat) (P : prop) : prop :=
  match P with
  | PEq T x y => PEq T (rename_term_at sg d x) (rename_term_at sg d y)
  | PAll T Q => PAll T (rename_prop_at sg (S d) Q)
  | PEx T Q => PEx T (rename_prop_at sg (S d) Q)
  | PImp A B => PImp (rename_prop_at sg d A) (rename_prop_at sg d B)
  | PAnd A B => PAnd (rename_prop_at sg d A) (rename_prop_at sg d B)
  | POr A B => POr (rename_prop_at sg d A) (rename_prop_at sg d B)
  | PFalse => PFalse
  end.

Definition rename_term (sg : renaming) (t : term) : term := rename_term_at sg 0 t.
Definition rename_prop (sg : renaming) (P : prop) : prop := rename_prop_at sg 0 P.

(* term_mentions and proposition_mentions: a free occurrence. *)
Fixpoint term_mentions (x : nat) (t : term) : bool :=
  match t with
  | Var i => Nat.eqb i x
  | Lit _ _ _ | FLit _ _ => false
  | Call _ ts | Prim _ _ _ ts | FPrim _ _ ts => existsb (term_mentions x) ts
  | Proj _ _ u => term_mentions x u
  | Elem _ u v => term_mentions x u || term_mentions x v
  end.

Fixpoint prop_mentions (x : nat) (P : prop) : bool :=
  match P with
  | PEq _ a b => term_mentions x a || term_mentions x b
  | PAll _ Q | PEx _ Q => prop_mentions (S x) Q
  | PImp A B | PAnd A B | POr A B => prop_mentions x A || prop_mentions x B
  | PFalse => false
  end.

Definition chunk_mentions (x : nat) (c : chunk) : bool :=
  term_mentions x (fp_lo (ch_fp c)) || term_mentions x (fp_hi (ch_fp c)).

Definition prov_mentions (x : nat) (p : provenance) : bool :=
  term_mentions x (pv_off p) || term_mentions x (pv_lo p) || term_mentions x (pv_hi p).

Definition extent_mentions (x : nat) (e : extent) : bool := term_mentions x (ex_leaves e).

Definition guarded_mentions (x : nat) (g : guarded) : bool :=
  prov_mentions x (gd_prov g) || existsb (chunk_mentions x) (gd_chunks g) ||
  existsb (extent_mentions x) (gd_extents g).

Definition state_mentions (R : rstate) (x : nat) : bool :=
  existsb (chunk_mentions x) (rs_chunks R) || existsb (prov_mentions x) (rs_provs R) ||
  existsb (extent_mentions x) (rs_extents R) || existsb (guarded_mentions x) (rs_guarded R).

Definition rename_chunk (sg : renaming) (c : chunk) : chunk :=
  {| ch_fp := {| fp_region := fp_region (ch_fp c); fp_gen := fp_gen (ch_fp c);
                 fp_lo := rename_term sg (fp_lo (ch_fp c)); fp_hi := rename_term sg (fp_hi (ch_fp c)) |};
     ch_perm := ch_perm c; ch_state := ch_state c; ch_version := ch_version c |}.

Definition rename_prov (sg : renaming) (p : provenance) : provenance :=
  {| pv_ptr := pv_ptr p; pv_region := pv_region p; pv_gen := pv_gen p;
     pv_off := rename_term sg (pv_off p); pv_lo := rename_term sg (pv_lo p);
     pv_hi := rename_term sg (pv_hi p); pv_stride := pv_stride p |}.

Definition rename_extent (sg : renaming) (e : extent) : extent :=
  {| ex_region := ex_region e; ex_leaves := rename_term sg (ex_leaves e); ex_storage := ex_storage e |}.

Definition rename_guarded (sg : renaming) (g : guarded) : guarded :=
  {| gd_ptr := gd_ptr g; gd_prov := rename_prov sg (gd_prov g);
     gd_chunks := map (rename_chunk sg) (gd_chunks g); gd_releases := gd_releases g;
     gd_extents := map (rename_extent sg) (gd_extents g) |}.

(* A stored leaf's holder renamed with the chunks (check_state.cpp
   rename_state). *)
Definition rename_stored (sg : renaming) (s : stored) : stored :=
  {| sd_holder := rename_chunk sg (sd_holder s); sd_opened := sd_opened s; sd_nullness := sd_nullness s;
     sd_owns := sd_owns s |}.

Definition rename_state (sg : renaming) (R : rstate) : rstate :=
  {| rs_chunks := map (rename_chunk sg) (rs_chunks R); rs_releases := rs_releases R;
     rs_guarded := map (rename_guarded sg) (rs_guarded R);
     rs_provs := map (rename_prov sg) (rs_provs R);
     rs_extents := map (rename_extent sg) (rs_extents R); rs_null := rs_null R;
     rs_stored := map (rename_stored sg) (rs_stored R) |}.

Definition rename_context (sg : renaming) (G : list prop) : list prop := map (rename_prop sg) G.

Lemma open_chunks_rename : forall M sg gs,
  open_chunks M (map (rename_guarded sg) gs) = map (rename_chunk sg) (open_chunks M gs).
Proof.
  intros M sg gs. induction gs as [|g gs IH]; [reflexivity|].
  cbn [map open_chunks flat_map] in *. unfold open_chunks in IH. rewrite IH, map_app.
  unfold is_open. cbn [gd_ptr rename_guarded gd_chunks].
  destruct (negb (is_null (mc_ptr M (gd_ptr g)))); reflexivity.
Qed.

Lemma open_releases_rename : forall M sg gs,
  open_releases M (map (rename_guarded sg) gs) = open_releases M gs.
Proof.
  intros M sg gs. induction gs as [|g gs IH]; [reflexivity|].
  cbn [map open_releases flat_map] in *. unfold open_releases in IH. rewrite IH. reflexivity.
Qed.

Section Meaning.
Context {Abs : Type} (I : interp Abs).

(* The valuation after gives each variable m selects, at its target, the
   value it had before. *)
Definition agree (sg : renaming) (rho rho' : list (val Abs)) (m : nat -> bool) : Prop :=
  forall x, m x = true -> nth (target sg x) rho' dflt = nth x rho dflt.

Lemma agree_weaken : forall sg rho rho' (m m' : nat -> bool),
  (forall x, m' x = true -> m x = true) -> agree sg rho rho' m -> agree sg rho rho' m'.
Proof. intros sg rho rho' m m' S A x H. apply A, S, H. Qed.

Lemma eval_rename_at : forall t sg (vs rho rho' : list (val Abs)),
  (forall i, term_mentions i t = true -> (length vs <= i)%nat ->
     nth (target sg (i - length vs)) rho' dflt = nth (i - length vs) rho dflt) ->
  eval Abs I (vs ++ rho') (rename_term_at sg (length vs) t) = eval Abs I (vs ++ rho) t.
Proof.
  induction t using term_ind'; intros sg vs rho rho' Ag; cbn [rename_term_at eval].
  - unfold rename_index. destruct (Nat.ltb i (length vs)) eqn:Lt.
    + apply Nat.ltb_lt in Lt. rewrite !app_nth1 by lia. reflexivity.
    + apply Nat.ltb_ge in Lt. specialize (Ag i). cbn [term_mentions] in Ag. rewrite Nat.eqb_refl in Ag.
      specialize (Ag eq_refl Lt). unfold target in Ag.
      destruct (lookup sg (i - length vs)) as [y|] eqn:L.
      * rewrite !app_nth2 by lia. replace (y + length vs - length vs)%nat with y by lia. exact Ag.
      * rewrite !app_nth2 by lia. exact Ag.
  - reflexivity.
  - f_equal. apply eval_map. rewrite Forall_forall in *. intros u Hu. apply H; [exact Hu|].
    intros j Mi Li. apply Ag; [|exact Li]. cbn [term_mentions]. apply existsb_exists. exists u. auto.
  - f_equal. apply eval_map. rewrite Forall_forall in *. intros u Hu. apply H; [exact Hu|].
    intros j Mi Li. apply Ag; [|exact Li]. cbn [term_mentions]. apply existsb_exists. exists u. auto.
  - f_equal. apply IHt. intros j Mi Li. apply Ag; [exact Mi|exact Li].
  - f_equal.
    + apply IHt1. intros j Mi Li. apply Ag; [|exact Li]. cbn [term_mentions]. rewrite Mi. reflexivity.
    + apply IHt2. intros j Mi Li. apply Ag; [|exact Li]. cbn [term_mentions]. rewrite Mi, orb_true_r. reflexivity.
  - reflexivity.
  - f_equal. apply eval_map. rewrite Forall_forall in *. intros u Hu. apply H; [exact Hu|].
    intros j Mi Li. apply Ag; [|exact Li]. cbn [term_mentions]. apply existsb_exists. exists u. auto.
Qed.

Lemma holds_rename_at : forall P sg (vs rho rho' : list (val Abs)),
  (forall x, prop_mentions (x + length vs) P = true -> nth (target sg x) rho' dflt = nth x rho dflt) ->
  (holds Abs I (vs ++ rho') (rename_prop_at sg (length vs) P) <-> holds Abs I (vs ++ rho) P).
Proof.
  induction P as [T a b|T Q IH|T Q IH|A IHA B IHB|A IHA B IHB|A IHA B IHB|];
    intros sg vs rho rho' Ag; cbn [rename_prop_at holds prop_mentions] in *.
  - assert (Ea : eval Abs I (vs ++ rho') (rename_term_at sg (length vs) a) = eval Abs I (vs ++ rho) a).
    { apply eval_rename_at. intros j Mi Li. specialize (Ag (j - length vs)%nat).
      replace (j - length vs + length vs)%nat with j in Ag by lia. apply Ag. rewrite Mi. reflexivity. }
    assert (Eb : eval Abs I (vs ++ rho') (rename_term_at sg (length vs) b) = eval Abs I (vs ++ rho) b).
    { apply eval_rename_at. intros j Mi Li. specialize (Ag (j - length vs)%nat).
      replace (j - length vs + length vs)%nat with j in Ag by lia. apply Ag. rewrite Mi, orb_true_r. reflexivity. }
    rewrite Ea, Eb. tauto.
  - split; intros H v Hv; specialize (H v Hv);
      (assert (Ag' : forall x, prop_mentions (x + length (v :: vs)) Q = true ->
                    nth (target sg x) rho' dflt = nth x rho dflt)
         by (intros x Mx; apply Ag; cbn [length] in Mx; rewrite Nat.add_succ_r in Mx; exact Mx));
      pose proof (IH sg (v :: vs) rho rho' Ag') as E; cbn [app length] in E; tauto.
  - split; intros [v [Hv H]]; exists v; split; try exact Hv;
      (assert (Ag' : forall x, prop_mentions (x + length (v :: vs)) Q = true ->
                    nth (target sg x) rho' dflt = nth x rho dflt)
         by (intros x Mx; apply Ag; cbn [length] in Mx; rewrite Nat.add_succ_r in Mx; exact Mx));
      pose proof (IH sg (v :: vs) rho rho' Ag') as E; cbn [app length] in E; tauto.
  - pose proof (IHA sg vs rho rho' (fun x Mx => Ag x (proj2 (orb_true_iff _ _) (or_introl Mx)))) as EA.
    pose proof (IHB sg vs rho rho' (fun x Mx => Ag x (proj2 (orb_true_iff _ _) (or_intror Mx)))) as EB.
    tauto.
  - pose proof (IHA sg vs rho rho' (fun x Mx => Ag x (proj2 (orb_true_iff _ _) (or_introl Mx)))) as EA.
    pose proof (IHB sg vs rho rho' (fun x Mx => Ag x (proj2 (orb_true_iff _ _) (or_intror Mx)))) as EB.
    tauto.
  - pose proof (IHA sg vs rho rho' (fun x Mx => Ag x (proj2 (orb_true_iff _ _) (or_introl Mx)))) as EA.
    pose proof (IHB sg vs rho rho' (fun x Mx => Ag x (proj2 (orb_true_iff _ _) (or_intror Mx)))) as EB.
    tauto.
  - tauto.
Qed.

Lemma value_rename : forall sg rho rho' t,
  agree sg rho rho' (fun x => term_mentions x t) ->
  value Abs I rho' (rename_term sg t) = value Abs I rho t.
Proof.
  intros sg rho rho' t A. unfold value, rename_term. f_equal.
  apply (eval_rename_at t sg [] rho rho'). intros i Mi _. cbn [length]. rewrite Nat.sub_0_r.
  apply A. exact Mi.
Qed.

Lemma eval_rename : forall sg rho rho' t,
  agree sg rho rho' (fun x => term_mentions x t) ->
  eval Abs I rho' (rename_term sg t) = eval Abs I rho t.
Proof.
  intros sg rho rho' t A. unfold rename_term.
  apply (eval_rename_at t sg [] rho rho'). intros i Mi _. cbn [length]. rewrite Nat.sub_0_r.
  apply A. exact Mi.
Qed.

Lemma holds_rename : forall sg rho rho' P,
  agree sg rho rho' (fun x => prop_mentions x P) ->
  (holds Abs I rho' (rename_prop sg P) <-> holds Abs I rho P).
Proof.
  intros sg rho rho' P A. apply (holds_rename_at P sg [] rho rho').
  intros x Mx. apply A. cbn [length] in Mx. rewrite Nat.add_0_r in Mx. exact Mx.
Qed.

Definition context_mentions (G : list prop) (x : nat) : bool := existsb (prop_mentions x) G.

(* A renamed context holds after exactly where it held before. *)
Theorem sat_rename : forall sg rho rho' G,
  agree sg rho rho' (context_mentions G) ->
  (sat I rho' (rename_context sg G) <-> sat I rho G).
Proof.
  intros sg rho rho' G A. unfold sat, rename_context. rewrite Forall_map, !Forall_forall.
  split; intros H P In; specialize (H P In);
    (assert (AP : agree sg rho rho' (fun x => prop_mentions x P))
       by (apply (agree_weaken _ _ _ _ _ (fun x Mx => proj2 (existsb_exists _ _) (ex_intro _ P (conj In Mx))) A)));
    apply (holds_rename sg rho rho' P AP); exact H.
Qed.

Lemma ichunk_rename : forall iota sg rho rho' c,
  agree sg rho rho' (fun x => chunk_mentions x c) ->
  ichunk I iota rho' (rename_chunk sg c) = ichunk I iota rho c.
Proof.
  intros iota sg rho rho' c A. unfold ichunk. cbn [rename_chunk ch_fp fp_region fp_gen fp_lo fp_hi ch_perm ch_state].
  rewrite (value_rename sg rho rho' (fp_lo (ch_fp c))), (value_rename sg rho rho' (fp_hi (ch_fp c))); [reflexivity| |].
  - apply (agree_weaken _ _ _ _ _ (fun x Mx => proj2 (orb_true_iff _ _) (or_intror Mx)) A).
  - apply (agree_weaken _ _ _ _ _ (fun x Mx => proj2 (orb_true_iff _ _) (or_introl Mx)) A).
Qed.

Lemma prov_holds_rename : forall iota sg rho rho' M p,
  agree sg rho rho' (fun x => prov_mentions x p) ->
  (prov_holds I iota rho' M (rename_prov sg p) <-> prov_holds I iota rho M p).
Proof.
  intros iota sg rho rho' M p A. unfold prov_holds, prov_mentions in *.
  cbn [rename_prov pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride].
  rewrite (value_rename sg rho rho' (pv_off p)), (value_rename sg rho rho' (pv_lo p)),
    (value_rename sg rho rho' (pv_hi p)); [tauto| | |].
  - apply (agree_weaken _ _ _ _ _ (fun x Mx => proj2 (orb_true_iff _ _) (or_intror Mx)) A).
  - apply (agree_weaken _ _ _ _ _ (fun x Mx => proj2 (orb_true_iff _ _)
             (or_introl (proj2 (orb_true_iff _ _) (or_intror Mx)))) A).
  - apply (agree_weaken _ _ _ _ _ (fun x Mx => proj2 (orb_true_iff _ _)
             (or_introl (proj2 (orb_true_iff _ _) (or_introl Mx)))) A).
Qed.

Lemma extent_holds_rename : forall iota sg rho rho' M e,
  agree sg rho rho' (fun x => extent_mentions x e) ->
  (extent_holds I iota rho' M (rename_extent sg e) <-> extent_holds I iota rho M e).
Proof.
  intros iota sg rho rho' M e A. unfold extent_holds. cbn [rename_extent ex_region ex_leaves ex_storage].
  rewrite (value_rename sg rho rho' (ex_leaves e)) by exact A. tauto.
Qed.

Lemma existsb_in : forall (A : Type) (f : A -> bool) xs x, In x xs -> f x = true -> existsb f xs = true.
Proof. intros A f xs x In H. apply existsb_exists. exists x. auto. Qed.

(* A state renamed is valid after exactly as the state was before. *)
Theorem valid_in_rename : forall iota sg rho rho' M R F,
  agree sg rho rho' (state_mentions R) ->
  valid_in I iota rho M R F -> valid_in I iota rho' M (rename_state sg R) F.
Proof.
  intros iota sg rho rho' M R F A [V (FP & FX & FN & FG)].
  assert (Ac : forall c, In c (rs_chunks R ++ open_chunks M (rs_guarded R)) ->
                 agree sg rho rho' (fun x => chunk_mentions x c)).
  { intros c Hc. refine (agree_weaken _ _ _ _ _ _ A). intros x Mx. unfold state_mentions.
    apply in_app_iff in Hc as [Hc|Hc].
    - rewrite (existsb_in _ _ _ _ Hc Mx). reflexivity.
    - destruct (in_open_chunks _ _ _ Hc) as (g & Hg & _ & Hcg).
      assert (Mg : guarded_mentions x g = true).
      { unfold guarded_mentions. rewrite (existsb_in _ _ _ _ Hcg Mx). rewrite orb_true_r. reflexivity. }
      rewrite (existsb_in _ _ _ _ Hg Mg). rewrite !orb_true_r. reflexivity. }
  assert (Ec : eff_chunks I iota rho' M (rename_state sg R) = eff_chunks I iota rho M R).
  { unfold eff_chunks. cbn [rename_state rs_chunks rs_guarded].
    rewrite open_chunks_rename, <- map_app, map_map. apply map_ext_in.
    intros c Hc. apply ichunk_rename. exact (Ac c Hc). }
  assert (Et : eff_tokens iota M (rename_state sg R) = eff_tokens iota M R).
  { unfold eff_tokens. cbn [rename_state rs_releases rs_guarded]. now rewrite open_releases_rename. }
  split; [rewrite Ec, Et; exact V|].
  unfold facts_hold. cbn [rename_state rs_provs rs_extents rs_null rs_guarded].
  split; [|split; [|split]].
  - rewrite Forall_map, Forall_forall in *. intros p Hp. refine (proj2 (prov_holds_rename iota sg rho rho' M p _) (FP p Hp)).
    refine (agree_weaken _ _ _ _ _ _ A). intros x Mx. unfold state_mentions.
    rewrite (existsb_in _ _ _ _ Hp Mx). rewrite orb_true_r. reflexivity.
  - rewrite Forall_map, Forall_forall in *. intros e He. refine (proj2 (extent_holds_rename iota sg rho rho' M e _) (FX e He)).
    refine (agree_weaken _ _ _ _ _ _ A). intros x Mx. unfold state_mentions.
    rewrite (existsb_in _ _ _ _ He Mx). rewrite orb_true_r. reflexivity.
  - exact FN.
  - rewrite Forall_map, Forall_forall in *. intros g Hg. destruct (FG g Hg) as [Same Open].
    assert (Mg : forall x, guarded_mentions x g = true -> state_mentions R x = true).
    { intros x Mx. unfold state_mentions. rewrite (existsb_in _ _ _ _ Hg Mx). rewrite orb_true_r. reflexivity. }
    split; [exact Same|]. unfold is_open. cbn [rename_guarded gd_ptr gd_prov gd_extents].
    intros O. destruct (Open O) as [Pv Xs]. split.
    + refine (proj2 (prov_holds_rename iota sg rho rho' M (gd_prov g) _) Pv). refine (agree_weaken _ _ _ _ _ _ A). intros x Mx. apply Mg.
      unfold guarded_mentions. rewrite Mx. reflexivity.
    + rewrite Forall_map, Forall_forall in *. intros e He. refine (proj2 (extent_holds_rename iota sg rho rho' M e _) (Xs e He)).
      refine (agree_weaken _ _ _ _ _ _ A). intros x Mx. apply Mg. unfold guarded_mentions.
      rewrite (existsb_in _ _ _ _ He Mx). rewrite orb_true_r. reflexivity.
Qed.

End Meaning.
