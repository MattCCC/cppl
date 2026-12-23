(* What the C++ resource checker asks and ResourceCheckScope does not list,
   because no certificate that passes the rest fails it. Asked again, it would
   refuse nothing; so that the lists stay the C++ checker's, each is proven
   from what is asked.

   saved_mentioned_nowhere, fresh_mentioned_nowhere (check_call.cpp `results`,
   `places`): the variable a result's old value is saved in, and a region the
   call binds afresh, are mentioned nowhere in the caller's state.
   ResourceCheckCall.check_call asks it of the frame. The rest of the state is
   an instance of the summary's precondition, which mentions no variable that
   no argument does and no region but those it is instantiated with.

   no_automatic_left (check_call.cpp `derive_exit`): a return or an unwind
   holds no automatic storage. It holds the contract's outcome, each region of
   which is one of the contract's, and no Acquire is of these
   (ResourceCheckProgram.check_node), or a fresh one, and these are not
   automatic (ResourceCheckScope.exit_tests).

   typed_in_scope (check_rules.cpp, check_call.cpp: in_scope before type_of): a
   term that has a type is over the variables there are.

   unspecified_in_regions (check_summary.cpp tokens_well_formed): an authority
   of unspecified form that an outcome may give back is of the summary's
   regions. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Typing Resource ResourceTerms ResourceModel ResourceValid ResourceStep ResourceRename
  ResourceJudgment ResourceInstance ResourceCall ResourceExit ResourceHandOver ResourceProgram ResourceStored
  ResourceStoredRules ResourceStoredCall ResourceCheck ResourceCheckState ResourceCheckStored ResourceCheckCall
  ResourceCheckScope ResourceCheckProgram.

Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* The variables an instance mentions.                                      *)

(* A term over the arguments ml mentions what they do. *)
Lemma subst_mentions : forall ml t x, term_mentions x (subst_term ml 0 t) = true ->
  existsb (term_mentions x) ml = true.
Proof.
  intros ml t. induction t using term_ind'; intros x Hx; cbn [subst_term term_mentions] in Hx; try discriminate Hx.
  - change (Nat.ltb i 0) with false in Hx. cbv beta iota in Hx. rewrite shift_zero, Nat.sub_0_r in Hx.
    destruct (nth_in_or_default i ml (integer 0)) as [H|H]; [exact (existsb_in _ _ _ _ H Hx)|].
    rewrite H in Hx. discriminate Hx.
  - apply existsb_exists in Hx as (u & Hu & Mu). apply in_map_iff in Hu as (t & <- & Ht).
    rewrite Forall_forall in H. exact (H t Ht x Mu).
  - apply existsb_exists in Hx as (u & Hu & Mu). apply in_map_iff in Hu as (t & <- & Ht).
    rewrite Forall_forall in H. exact (H t Ht x Mu).
  - exact (IHt x Hx).
  - apply orb_true_iff in Hx as [Hx|Hx]; [exact (IHt1 x Hx)|exact (IHt2 x Hx)].
  - apply existsb_exists in Hx as (u & Hu & Mu). apply in_map_iff in Hu as (t & <- & Ht).
    rewrite Forall_forall in H. exact (H t Ht x Mu).
Qed.

Section Instance.
Context (ml : list term) (rm : list (region * generation)) (pm : list pvar) (vm : list version) (x : nat).

Lemma chunk_instance_mentions : forall c, chunk_mentions x (vmap_chunk vm (inst_chunk ml rm c)) = true ->
  existsb (term_mentions x) ml = true.
Proof.
  intros c H. unfold chunk_mentions in H. apply orb_true_iff in H as [H|H]; exact (subst_mentions ml _ x H).
Qed.

Lemma prov_instance_mentions : forall f, prov_mentions x (inst_prov ml rm pm f) = true ->
  existsb (term_mentions x) ml = true.
Proof.
  intros f H. unfold prov_mentions in H. rewrite !orb_true_iff in H.
  destruct H as [[H|H]|H]; exact (subst_mentions ml _ x H).
Qed.

Lemma guarded_instance_mentions : forall g, guarded_mentions x (vmap_guarded vm (inst_guarded ml rm pm g)) = true ->
  existsb (term_mentions x) ml = true.
Proof.
  intros g H. unfold guarded_mentions in H. rewrite !orb_true_iff in H. destruct H as [[H|H]|H].
  - exact (prov_instance_mentions _ H).
  - apply existsb_exists in H as (c & Hc & Mc). apply in_map_iff in Hc as (c1 & <- & Hc).
    apply in_map_iff in Hc as (c2 & <- & _). exact (chunk_instance_mentions c2 Mc).
  - apply existsb_exists in H as (e & He & Me). apply in_map_iff in He as (e1 & <- & _).
    exact (subst_mentions ml _ x Me).
Qed.

(* The linear resources of an instance mention what the arguments do. *)
Lemma linear_instance_mentions : forall T,
  existsb (chunk_mentions x) (rs_chunks (vmap_state vm (inst_state ml rm pm T))) = true \/
  existsb (guarded_mentions x) (rs_guarded (vmap_state vm (inst_state ml rm pm T))) = true \/
  holders_mention (vmap_state vm (inst_state ml rm pm T)) x = true ->
  existsb (term_mentions x) ml = true.
Proof.
  intros T [H|[H|H]].
  - apply existsb_exists in H as (c & Hc & Mc). apply in_map_iff in Hc as (c1 & <- & Hc).
    apply in_map_iff in Hc as (c2 & <- & _). exact (chunk_instance_mentions c2 Mc).
  - apply existsb_exists in H as (g & Hg & Mg). apply in_map_iff in Hg as (g1 & <- & Hg).
    apply in_map_iff in Hg as (g2 & <- & _). exact (guarded_instance_mentions g2 Mg).
  - unfold holders_mention in H. apply existsb_exists in H as (s & Hs & Ms).
    apply in_map_iff in Hs as (s1 & <- & Hs). apply in_map_iff in Hs as (s2 & <- & _).
    exact (chunk_instance_mentions (sd_holder s2) Ms).
Qed.

End Instance.

(* ------------------------------------------------------------------------ *)
(* The regions a state holds.                                               *)

(* check_state.cpp holds_region: what is linear of the state names it. *)
Inductive holds_region (R : rstate) : region -> Prop :=
| HRChunk : forall c, In c (rs_chunks R) -> holds_region R (fp_region (ch_fp c))
| HRRelease : forall t, In t (rs_releases R) -> holds_region R (rl_region t)
| HRGuarded : forall g, In g (rs_guarded R) -> holds_region R (pv_region (gd_prov g))
| HRGuardedChunk : forall g c, In g (rs_guarded R) -> In c (gd_chunks g) -> holds_region R (fp_region (ch_fp c))
| HRGuardedRelease : forall g t, In g (rs_guarded R) -> In t (gd_releases g) -> holds_region R (rl_region t)
| HRGuardedExtent : forall g x, In g (rs_guarded R) -> In x (gd_extents g) -> holds_region R (ex_region x)
| HRStored : forall s, In s (rs_stored R) -> holds_region R (fp_region (ch_fp (sd_holder s))).

Lemma holds_region_perm : forall A B r, same_linear A B -> Permutation (rs_stored A) (rs_stored B) ->
  holds_region A r -> holds_region B r.
Proof.
  intros A B r (Pc & Pr & Pg) Ps H.
  destruct H as [c Hc|t Ht|g Hg|g c Hg Hc|g t Hg Ht|g x Hg Hx|s Hs].
  - exact (HRChunk B c (Permutation_in _ Pc Hc)).
  - exact (HRRelease B t (Permutation_in _ Pr Ht)).
  - exact (HRGuarded B g (Permutation_in _ Pg Hg)).
  - exact (HRGuardedChunk B g c (Permutation_in _ Pg Hg) Hc).
  - exact (HRGuardedRelease B g t (Permutation_in _ Pg Hg) Ht).
  - exact (HRGuardedExtent B g x (Permutation_in _ Pg Hg) Hx).
  - exact (HRStored B s (Permutation_in _ Ps Hs)).
Qed.

(* An instance holds the regions its state's are mapped to, *)
Lemma holds_region_instance : forall ml rm pm S r, holds_region (inst_state ml rm pm S) r ->
  exists j, holds_region S j /\ r = fst (rbase rm j).
Proof.
  intros ml rm pm S r H. destruct H as [c Hc|t Ht|g Hg|g c Hg Hc|g t Hg Ht|g x Hg Hx|s Hs].
  - apply in_map_iff in Hc as (c0 & <- & Hc). exists (fp_region (ch_fp c0)).
    split; [exact (HRChunk S c0 Hc)|reflexivity].
  - apply in_map_iff in Ht as (t0 & <- & Ht). exists (rl_region t0). split; [exact (HRRelease S t0 Ht)|reflexivity].
  - apply in_map_iff in Hg as (g0 & <- & Hg). exists (pv_region (gd_prov g0)).
    split; [exact (HRGuarded S g0 Hg)|reflexivity].
  - apply in_map_iff in Hg as (g0 & <- & Hg). apply in_map_iff in Hc as (c0 & <- & Hc). exists (fp_region (ch_fp c0)).
    split; [exact (HRGuardedChunk S g0 c0 Hg Hc)|reflexivity].
  - apply in_map_iff in Hg as (g0 & <- & Hg). apply in_map_iff in Ht as (t0 & <- & Ht). exists (rl_region t0).
    split; [exact (HRGuardedRelease S g0 t0 Hg Ht)|reflexivity].
  - apply in_map_iff in Hg as (g0 & <- & Hg). apply in_map_iff in Hx as (x0 & <- & Hx). exists (ex_region x0).
    split; [exact (HRGuardedExtent S g0 x0 Hg Hx)|reflexivity].
  - apply in_map_iff in Hs as (s0 & <- & Hs). exists (fp_region (ch_fp (sd_holder s0))).
    split; [exact (HRStored S s0 Hs)|reflexivity].
Qed.

(* and other versions change none. *)
Lemma holds_region_vmap : forall vm S r, holds_region (vmap_state vm S) r -> holds_region S r.
Proof.
  intros vm S r H. destruct H as [c Hc|t Ht|g Hg|g c Hg Hc|g t Hg Ht|g x Hg Hx|s Hs].
  - apply in_map_iff in Hc as (c0 & <- & Hc). exact (HRChunk S c0 Hc).
  - exact (HRRelease S t Ht).
  - apply in_map_iff in Hg as (g0 & <- & Hg). exact (HRGuarded S g0 Hg).
  - apply in_map_iff in Hg as (g0 & <- & Hg). apply in_map_iff in Hc as (c0 & <- & Hc).
    exact (HRGuardedChunk S g0 c0 Hg Hc).
  - apply in_map_iff in Hg as (g0 & <- & Hg). exact (HRGuardedRelease S g0 t Hg Ht).
  - apply in_map_iff in Hg as (g0 & <- & Hg). exact (HRGuardedExtent S g0 x Hg Hx).
  - apply in_map_iff in Hs as (s0 & <- & Hs). exact (HRStored S s0 Hs).
Qed.

(* The regions a state in scope holds are the scope's. *)
Lemma holds_region_scope : forall sc R r, passes (state_tests sc R) = true -> holds_region R r -> r < sc_regions sc.
Proof.
  intros sc R r H Hr. unfold passes, state_tests in H. cbn [forallb snd] in H. rewrite !andb_true_iff in H.
  destruct H as (Hc & Hl & Hg & _ & _ & _ & Hs & _). rewrite forallb_forall in Hc, Hl, Hg, Hs.
  assert (Fc : forall c, chunk_in_scope sc c = true -> fp_region (ch_fp c) < sc_regions sc).
  { intros c E. unfold chunk_in_scope, footprint_in_scope in E. rewrite !andb_true_iff in E.
    destruct E as [[[E _] _] _]. apply Nat.ltb_lt. exact E. }
  assert (Fl : forall t, release_in_scope sc t = true -> rl_region t < sc_regions sc).
  { intros t E. unfold release_in_scope in E. apply andb_true_iff in E as [E _]. apply Nat.ltb_lt. exact E. }
  destruct Hr as [c Hin|t Hin|g Hin|g c Hin Hc'|g t Hin Ht'|g x Hin Hx'|s Hin].
  - exact (Fc c (Hc c Hin)).
  - exact (Fl t (Hl t Hin)).
  - specialize (Hg g Hin). unfold guarded_in_scope, prov_in_scope in Hg. rewrite !andb_true_iff in Hg.
    destruct Hg as [[[[_ [[[[[_ E] _] _] _] _]] _] _] _]. apply Nat.ltb_lt. exact E.
  - specialize (Hg g Hin). unfold guarded_in_scope in Hg. rewrite !andb_true_iff in Hg. destruct Hg as [[[_ E] _] _].
    rewrite forallb_forall in E. exact (Fc c (E c Hc')).
  - specialize (Hg g Hin). unfold guarded_in_scope in Hg. rewrite !andb_true_iff in Hg. destruct Hg as [[_ E] _].
    rewrite forallb_forall in E. exact (Fl t (E t Ht')).
  - specialize (Hg g Hin). unfold guarded_in_scope in Hg. rewrite !andb_true_iff in Hg. destruct Hg as [_ E].
    rewrite forallb_forall in E. specialize (E x Hx'). unfold extent_in_scope in E. apply andb_true_iff in E as [E _].
    apply Nat.ltb_lt. exact E.
  - specialize (Hs s Hin). unfold stored_in_scope in Hs. rewrite !andb_true_iff in Hs.
    exact (Fc _ (proj1 (proj1 (proj1 Hs)))).
Qed.

(* ------------------------------------------------------------------------ *)
(* A call.                                                                   *)

Lemma guarded_meets_from : forall R gs cs ts hs, guarded_meets R gs cs ts hs ->
  (forall c, In c cs -> exists g, In g gs /\ In c (gd_chunks g)) /\ incl hs gs.
Proof.
  intros R gs cs ts hs H. induction H as [|g gs cs ts hs _ [IH1 IH2]|g gs cs ts hs _ _ [IH1 IH2]
                                          |g gs cs ts hs tks _ _ _ _ [IH1 IH2]].
  - split; [intros c []|intros g []].
  - split; [|intros h [<-|Hh]; [left; reflexivity|right; exact (IH2 h Hh)]].
    intros c Hc. destruct (IH1 c Hc) as (g' & Hg & Hcg). exists g'. split; [right; exact Hg|exact Hcg].
  - split; [|intros h Hh; right; exact (IH2 h Hh)].
    intros c Hc. destruct (IH1 c Hc) as (g' & Hg & Hcg). exists g'. split; [right; exact Hg|exact Hcg].
  - split; [|intros h Hh; right; exact (IH2 h Hh)].
    intros c Hc. apply in_app_or in Hc as [Hc|Hc]; [exists g; split; [left; reflexivity|exact Hc]|].
    destruct (IH1 c Hc) as (g' & Hg & Hcg). exists g'. split; [right; exact Hg|exact Hcg].
Qed.

Section Call.
Context (R S : rstate) (given : list release) (Rf : rstate).
Hypothesis Over : hand_over_b R S = Some (given, Rf).

Lemma hand_over_facts : rs_provs Rf = rs_provs R /\ rs_extents Rf = rs_extents R.
Proof.
  pose proof Over as H. unfold hand_over_b in H.
  destruct (consume_all chunk_eqb (rs_chunks S) (rs_chunks R)) as [c1|]; [|discriminate H].
  destruct (take_tokens (rs_releases S) (rs_releases R)) as [[g t1]|]; [|discriminate H].
  destruct (consume_all stored_eqb (rs_stored S) (rs_stored R)) as [ss|]; [|discriminate H].
  destruct (hand_guarded R (rs_guarded S) c1 t1 (rs_guarded R)) as [[[[cs ts] hs] [[c' t'] h']]|]; [|discriminate H].
  cbv beta iota in H. destruct (facts_within_b S R); [|discriminate H]. injection H as _ <-. split; reflexivity.
Qed.

(* A chunk, a guarded resource and a stored leaf of the caller's is handed
   over or stays. *)
Lemma hand_over_chunk : forall c, In c (rs_chunks R) ->
  In c (rs_chunks S) \/ (exists g, In g (rs_guarded S) /\ In c (gd_chunks g)) \/ In c (rs_chunks Rf).
Proof.
  intros c Hc. destruct (hand_over_b_ok R S given Rf Over) as [(cs & ts & hs & Gm & _ & Pc & _) _].
  apply (Permutation_in _ Pc) in Hc. apply in_app_or in Hc as [Hc|Hc]; [left; exact Hc|].
  apply in_app_or in Hc as [Hc|Hc]; right; [left; exact (proj1 (guarded_meets_from _ _ _ _ _ Gm) c Hc)|right; exact Hc].
Qed.

Lemma hand_over_guarded : forall g, In g (rs_guarded R) -> In g (rs_guarded S) \/ In g (rs_guarded Rf).
Proof.
  intros g Hg. destruct (hand_over_b_ok R S given Rf Over) as [(cs & ts & hs & Gm & _ & _ & _ & Pg & _) _].
  apply (Permutation_in _ Pg) in Hg.
  apply in_app_or in Hg as [Hg|Hg]; [left; exact (proj2 (guarded_meets_from _ _ _ _ _ Gm) g Hg)|right; exact Hg].
Qed.

Lemma hand_over_stored : forall s, In s (rs_stored R) -> In s (rs_stored S) \/ In s (rs_stored Rf).
Proof.
  intros s Hs. destruct (hand_over_b_ok R S given Rf Over) as [_ Ps]. exact (in_app_or _ _ _ (Permutation_in _ Ps Hs)).
Qed.

Lemma hand_over_mentions : forall x, state_mentions R x = true ->
  state_mentions Rf x = true \/ existsb (chunk_mentions x) (rs_chunks S) = true \/
  existsb (guarded_mentions x) (rs_guarded S) = true.
Proof.
  intros x M. destruct hand_over_facts as [Ep Ex]. unfold state_mentions in M |- *. rewrite Ep, Ex.
  rewrite !orb_true_iff in M. destruct M as [[[M|M]|M]|M].
  - apply existsb_exists in M as (c & Hc & Mc). destruct (hand_over_chunk c Hc) as [Hs|[(g & Hg & Hcg)|Hf]].
    + right. left. exact (existsb_in _ _ _ _ Hs Mc).
    + right. right. apply (existsb_in _ _ _ g Hg). unfold guarded_mentions.
      rewrite (existsb_in _ _ _ _ Hcg Mc), orb_true_r. reflexivity.
    + left. rewrite (existsb_in _ _ _ _ Hf Mc). reflexivity.
  - left. rewrite M, orb_true_r. reflexivity.
  - left. rewrite M, orb_true_r. reflexivity.
  - apply existsb_exists in M as (g & Hg & Mg). destruct (hand_over_guarded g Hg) as [Hs|Hf].
    + right. right. exact (existsb_in _ _ _ _ Hs Mg).
    + left. rewrite (existsb_in _ _ _ _ Hf Mg), !orb_true_r. reflexivity.
Qed.

Lemma hand_over_regions : forall r, holds_region R r ->
  (exists t, In t (rs_releases R) /\ rl_region t = r) \/ holds_region S r \/ holds_region Rf r.
Proof.
  intros r H. destruct H as [c Hc|t Ht|g Hg|g c Hg Hc|g t Hg Ht|g x Hg Hx|s Hs].
  - right. destruct (hand_over_chunk c Hc) as [Hs|[(g & Hg & Hcg)|Hf]].
    + left. exact (HRChunk S c Hs).
    + left. exact (HRGuardedChunk S g c Hg Hcg).
    + right. exact (HRChunk Rf c Hf).
  - left. exists t. split; [exact Ht|reflexivity].
  - right. destruct (hand_over_guarded g Hg) as [H|H]; [left; exact (HRGuarded S g H)|right; exact (HRGuarded Rf g H)].
  - right. destruct (hand_over_guarded g Hg) as [H|H];
      [left; exact (HRGuardedChunk S g c H Hc)|right; exact (HRGuardedChunk Rf g c H Hc)].
  - right. destruct (hand_over_guarded g Hg) as [H|H];
      [left; exact (HRGuardedRelease S g t H Ht)|right; exact (HRGuardedRelease Rf g t H Ht)].
  - right. destruct (hand_over_guarded g Hg) as [H|H];
      [left; exact (HRGuardedExtent S g x H Hx)|right; exact (HRGuardedExtent Rf g x H Hx)].
  - right. destruct (hand_over_stored s Hs) as [H|H]; [left; exact (HRStored S s H)|right; exact (HRStored Rf s H)].
Qed.

End Call.

(* What an accepted call asked, of the hand-over it computed. *)
Lemma check_call_parts : forall tbl nreg sm G R inst k args ptrs rs svs prs ow outs,
  check_call tbl nreg sm G R inst (OCall k args ptrs rs svs prs) = Some (ow, outs) ->
  exists ins given Rf, inst = Some ins /\
    hand_over_b R (vmap_state (in_versions ins) (inst_state (args ++ in_logical ins)
                     (combine (in_regions ins) (in_generations ins)) ptrs (sm_pre sm))) = Some (given, Rf) /\
    call_lengths_b sm args (in_logical ins) ptrs rs svs prs ins = true /\
    call_vars_b nreg G R Rf args (in_logical ins) ptrs rs svs prs (in_fresh ins)
      (combine (in_regions ins) (in_generations ins)) = true /\
    call_stored_b Rf svs prs (in_fresh ins) = true.
Proof.
  intros tbl nreg sm G R inst k args ptrs rs svs prs ow outs H. cbn [check_call] in H.
  destruct inst as [ins|]; [|discriminate H]. cbv beta iota zeta in H.
  destruct (hand_over_b R _) as [[given Rf]|] eqn:Eh in H; [|discriminate H]. cbv beta iota in H.
  split_if H B. rewrite !andb_true_iff in B. destruct B as [[[[[L _] V] _] _] Cs].
  exists ins, given, Rf. split; [reflexivity|]. split; [exact Eh|]. split; [exact L|]. split; [exact V|exact Cs].
Qed.

(* check_call.cpp results: the variable an accepted call saves a result's old
   value in is mentioned nowhere in the caller's state. *)
Theorem saved_mentioned_nowhere : forall tbl nreg sm G R inst k args ptrs rs svs prs ow outs,
  check_call tbl nreg sm G R inst (OCall k args ptrs rs svs prs) = Some (ow, outs) ->
  forall s, In s svs -> state_mentions R s = false /\ holders_mention R s = false.
Proof.
  intros tbl nreg sm G R inst k args ptrs rs svs prs ow outs H s Hs.
  destruct (check_call_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (ins & given & Rf & -> & Eh & _ & V & Cs). clear H.
  unfold call_vars_b in V. rewrite !andb_true_iff in V. destruct V as [[[[[_ V] _] _] _] _].
  rewrite forallb_forall in V. specialize (V s Hs). rewrite !andb_true_iff in V. destruct V as [[[_ Mf] _] Ma].
  apply negb_true_iff in Mf, Ma. destruct (call_stored_b_ok _ _ _ _ Cs) as (Mh & _). specialize (Mh s Hs).
  set (rm := combine (in_regions ins) (in_generations ins)) in *.
  split; apply not_true_iff_false; intros M;
    apply (eq_true_false_abs (existsb (term_mentions s) (args ++ in_logical ins))); try exact Ma;
    apply (linear_instance_mentions _ rm ptrs (in_versions ins) s (sm_pre sm)).
  - destruct (hand_over_mentions _ _ _ _ Eh s M) as [E|[E|E]]; [rewrite E in Mf; discriminate Mf|left; exact E|].
    right. left. exact E.
  - right. right. unfold holders_mention in M, Mh |- *. apply existsb_exists in M as (l & Hl & Ml).
    destruct (hand_over_stored _ _ _ _ Eh l Hl) as [Hl'|Hl'];
      [exact (existsb_in _ (fun s0 => chunk_mentions s (sd_holder s0)) _ _ Hl' Ml)|].
    rewrite (existsb_in _ (fun s0 => chunk_mentions s (sd_holder s0)) _ _ Hl' Ml) in Mh. discriminate Mh.
Qed.

(* A region that is neither held nor named by a fact. *)
Lemma free_of_region : forall R r, ~ holds_region R r -> (forall f, In f (rs_provs R) -> pv_region f <> r) ->
  (forall x, In x (rs_extents R) -> ex_region x <> r) -> region_free_b R r = true /\ stored_free_b R r = true.
Proof.
  intros R r N Np Nx.
  assert (D : forall q, (q = r -> False) -> negb (Nat.eqb q r) = true)
    by (intros q Hq; apply negb_true_iff; apply Nat.eqb_neq; exact Hq).
  unfold region_free_b, stored_free_b. rewrite !andb_true_iff, !forallb_forall.
  split; [split; [split; [split; [split|]|]|]|].
  - intros c Hc. apply D. intros <-. exact (N (HRChunk R c Hc)).
  - intros t Ht. apply D. intros <-. exact (N (HRRelease R t Ht)).
  - intros g Hg. rewrite !andb_true_iff, !forallb_forall. split; [split; [split|]|].
    + apply D. intros <-. exact (N (HRGuarded R g Hg)).
    + intros c Hc. apply D. intros <-. exact (N (HRGuardedChunk R g c Hg Hc)).
    + intros t Ht. apply D. intros <-. exact (N (HRGuardedRelease R g t Hg Ht)).
    + intros x Hx. apply D. intros <-. exact (N (HRGuardedExtent R g x Hg Hx)).
  - intros f Hf. apply D. exact (Np f Hf).
  - intros x Hx. apply D. exact (Nx x Hx).
  - intros s Hs. apply D. intros <-. exact (N (HRStored R s Hs)).
Qed.

(* check_call.cpp places: a region an accepted call binds afresh is mentioned
   nowhere in the caller's state, for a summary whose precondition is of its
   regions (ResourceCheckScope.summary_tests). *)
Theorem fresh_mentioned_nowhere : forall tbl nreg sm G R ins k args ptrs rs svs prs ow outs sc,
  check_call tbl nreg sm G R (Some ins) (OCall k args ptrs rs svs prs) = Some (ow, outs) ->
  passes (state_tests sc (sm_pre sm)) = true -> sc_regions sc = sm_regions sm ->
  forall r, In r (in_fresh ins) -> region_free_b R r = true /\ stored_free_b R r = true.
Proof.
  intros tbl nreg sm G R ins k args ptrs rs svs prs ow outs sc H Sc Er r Hr.
  destruct (check_call_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (ins' & given & Rf & E & Eh & L & V & Cs). clear H.
  injection E as <-. unfold call_vars_b in V. rewrite !andb_true_iff in V. destruct V as [[[_ Vm] Vf] Vt].
  rewrite forallb_forall in Vm, Vt. specialize (Vm r Hr). apply andb_true_iff in Vm as [Vm _]. apply not_in_b in Vm.
  apply regions_in_b_ok in Vf. destruct Vf as (Fc & Fl & Fg & Fp & Fx). rewrite Forall_forall in Fc, Fl, Fg, Fp, Fx.
  destruct (call_stored_b_ok _ _ _ _ Cs) as (_ & _ & Fs). destruct (hand_over_facts _ _ _ _ Eh) as [Ep Ex].
  assert (Nf : forall q, negb (existsb (Nat.eqb q) (in_fresh ins)) = true -> q = r -> False)
    by (intros q Hq ->; exact (not_in_b _ _ Hq Hr)).
  apply free_of_region.
  - intros Hold. destruct (hand_over_regions _ _ _ _ Eh r Hold) as [(t & Ht & Et)|[Hs|Hf]].
    + exact (Nf _ (Vt t Ht) Et).
    + apply holds_region_vmap in Hs. apply holds_region_instance in Hs as (j & Hj & ->).
      apply (holds_region_scope sc _ _ Sc) in Hj. rewrite Er in Hj. apply Vm. unfold rbase.
      apply in_map. apply nth_In. unfold call_lengths_b in L. rewrite !andb_true_iff in L.
      destruct L as [[[[[_ L4] L5] _] _] _]. apply Nat.eqb_eq in L4, L5. rewrite length_combine. lia.
    + destruct Hf as [c Hc|t Ht|g Hg|g c Hg Hc|g t Hg Ht|g x Hg Hx|s Hs].
      * exact (Nf _ (Fc c Hc) eq_refl).
      * exact (Nf _ (Fl t Ht) eq_refl).
      * exact (Nf _ (proj1 (Fg g Hg)) eq_refl).
      * destruct (Fg g Hg) as (_ & Gc & _). rewrite Forall_forall in Gc. exact (Nf _ (Gc c Hc) eq_refl).
      * destruct (Fg g Hg) as (_ & _ & Gl & _). rewrite Forall_forall in Gl. exact (Nf _ (Gl t Ht) eq_refl).
      * destruct (Fg g Hg) as (_ & _ & _ & Gx). rewrite Forall_forall in Gx. exact (Nf _ (Gx x Hx) eq_refl).
      * exact (Fs s Hs Hr).
  - intros f Hf. rewrite <- Ep in Hf. exact (Nf _ (Fp f Hf)).
  - intros x Hx. rewrite <- Ex in Hx. exact (Nf _ (Fx x Hx)).
Qed.

(* ------------------------------------------------------------------------ *)
(* An exit.                                                                  *)

Lemma exit_region : forall k fresh j, j < k + List.length fresh ->
  fst (rbase (after_regions (own_regions k) fresh) j) < k \/
  In (fst (rbase (after_regions (own_regions k) fresh) j)) fresh.
Proof.
  intros k fresh j Lt. unfold rbase, after_regions, own_regions.
  assert (M : forall (l : list region) i,
             fst (nth i (map (fun r => (r, 0)) l) (0, 0) : region * generation) = nth i l 0)
    by (intros l i; exact (f_equal fst (map_nth (fun r : region => (r, 0)) l 0 i))).
  destruct (Nat.lt_ge_cases j k) as [L|G].
  - left. rewrite app_nth1 by (rewrite length_map, length_seq; exact L). rewrite M, seq_nth by exact L. exact L.
  - right. rewrite app_nth2 by (rewrite length_map, length_seq; exact G). rewrite length_map, length_seq, M.
    apply nth_In. lia.
Qed.

(* What an exit holds, by its contract's outcome S. *)
Lemma exit_holds : forall sm ml fresh pm S R sc r, same_linear R (exit_state sm ml fresh pm S) ->
  Permutation (rs_stored R) (rs_stored (exit_state sm ml fresh pm S)) -> List.length fresh = sm_fresh sm ->
  passes (state_tests sc S) = true -> sc_regions sc = sm_regions sm + sm_fresh sm ->
  holds_region R r -> r < sm_regions sm \/ In r fresh.
Proof.
  intros sm ml fresh pm S R sc r Hl Hs L Sc Er Hr. apply (holds_region_perm _ _ _ Hl Hs) in Hr.
  destruct (holds_region_instance _ _ _ _ _ Hr) as (j & Hj & ->). apply exit_region. rewrite L, <- Er.
  exact (holds_region_scope _ _ _ Sc Hj).
Qed.

Lemma passes_app : forall a b, passes (a ++ b) = passes a && passes b.
Proof. intros a b. unfold passes. apply forallb_app. Qed.

Lemma passes_flat_map : forall (A : Type) (f : A -> tests) l x, passes (flat_map f l) = true -> In x l ->
  passes (f x) = true.
Proof.
  intros A f l x. induction l as [|y ys IH]; intros H Hx; [contradiction Hx|]. cbn [flat_map] in H.
  rewrite passes_app in H. apply andb_true_iff in H as [H1 H2]. destruct Hx as [<-|Hx]; [exact H1|exact (IH H2 Hx)].
Qed.

Lemma in_combine_at : forall (A B : Type) (l : list A) (l' : list B) n x y, nth_error l n = Some x ->
  nth_error l' n = Some y -> In (x, y) (combine l l').
Proof.
  intros A B l. induction l as [|a l IH]; intros l' n x y Hx Hy; [destruct n; discriminate Hx|].
  destruct l' as [|b l']; [destruct n; discriminate Hy|]. destruct n as [|n]; cbn [nth_error] in Hx, Hy; cbn [combine].
  - injection Hx as <-. injection Hy as <-. left. reflexivity.
  - right. exact (IH l' n x y Hx Hy).
Qed.

Section Exit.
Context (sig : nat -> option (list ty * ty)) (oracle : nat -> list prop -> prop -> bool) (P : program)
  (fc : function_certificate).
Hypothesis Checked : check_program sig oracle P = true.
Hypothesis Of_program : In fc (pg_functions P).

Lemma checked_node : forall n nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
  exists np ow outs, nth_error (fc_nodes fc) n = Some np /\ check_node P fc (n_op nd) np = Some (ow, outs).
Proof.
  intros n nd Hn. pose proof (check_program_core sig oracle P Checked) as H. unfold check_core in H.
  apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H. specialize (H fc Of_program).
  unfold check_function in H. rewrite !andb_true_iff in H. destruct H as [[_ H] _]. rewrite forallb_forall in H.
  assert (L : n < List.length (fn_nodes (fc_program fc))) by (apply nth_error_Some; rewrite Hn; discriminate).
  specialize (H n (proj2 (in_seq _ _ _) (conj (Nat.le_0_l n) L))). unfold check_node_full in H. rewrite Hn in H.
  destruct (nth_error (fc_nodes fc) n) as [np|]; [|discriminate H].
  apply andb_true_iff in H as [_ H]. destruct (check_node P fc (n_op nd) np) as [[ow outs]|] eqn:E; [|discriminate H].
  exists np, ow, outs. split; [reflexivity|exact E].
Qed.

Lemma checked_tests : passes (certificate_tests sig P fc) = true.
Proof.
  pose proof (proj2 (andb_prop _ _ Checked)) as H. unfold scope_tests in H. rewrite !passes_app in H.
  rewrite !andb_true_iff in H. exact (passes_flat_map _ _ _ fc (proj2 (proj2 H)) Of_program).
Qed.

(* No Acquire of the function names a region of its contract. *)
Lemma automatic_above : forall r, In r (automatic_regions (fc_program fc)) -> sm_regions (contract_of fc) <= r.
Proof.
  intros r Hr. unfold automatic_regions in Hr. apply in_flat_map in Hr as (nd & Hnd & Hr).
  destruct (in_at _ _ _ Hnd) as [n Hn]. destruct (checked_node n nd Hn) as (np & ow & outs & _ & E).
  unfold check_node in E. destruct (n_op nd); try contradiction Hr.
  destruct (sm_regions (contract_of fc) <=? r0) eqn:Le; [|discriminate E]. apply Nat.leb_le in Le.
  destruct s; try contradiction Hr; destruct Hr as [<-|[]]; exact Le.
Qed.

(* check_call.cpp derive_exit: a return or an unwind of a checked program, but
   for an unwind the contract has no outcome for (it is unreachable), holds
   no automatic storage of the function. *)
Theorem no_automatic_left : forall n nd np, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
  nth_error (fc_nodes fc) n = Some np ->
  (exists ts qs, n_op nd = OReturn ts qs) \/ (n_op nd = OUnwind /\ sm_exceptional (contract_of fc) <> None) ->
  forall r, In r (automatic_regions (fc_program fc)) -> ~ holds_region (ns_resources (np_input np)) r.
Proof.
  intros n nd np Hn Hnp Ex r Hr H. pose proof (automatic_above r Hr) as Above.
  destruct (checked_node n nd Hn) as (np' & ow & outs & Hnp' & En). rewrite Hnp in Hnp'. injection Hnp' as <-.
  pose proof checked_tests as T. unfold certificate_tests in T. rewrite !passes_app in T.
  rewrite !andb_true_iff in T. destruct T as [Tf [Tn _]].
  specialize (passes_flat_map _ _ _ (nd, np) Tn (in_combine_at _ _ _ _ _ _ _ Hn Hnp)) as Tp. cbn [fst snd] in Tp.
  unfold proof_tests in Tp. rewrite !passes_app, !andb_true_iff in Tp. destruct Tp as (_ & _ & Tp).
  unfold function_tests in Tf. rewrite !passes_app, !andb_true_iff in Tf. destruct Tf as (Ts & _).
  unfold summary_tests in Ts. rewrite !passes_app, !andb_true_iff in Ts. destruct Ts as (_ & _ & _ & Sn & _ & Se).
  unfold summary_state_tests in Sn. rewrite passes_app, andb_true_iff in Sn. destruct Sn as [Sn _].
  (* The fresh regions given back are not automatic. *)
  assert (Fresh : passes (exit_tests (fc_program fc) np) = true -> In r (exit_fresh (np_instantiation np)) -> False).
  { intros Te Hf. unfold exit_tests, passes in Te. cbn [forallb snd] in Te. rewrite !andb_true_iff in Te.
    destruct Te as (_ & _ & Te & _). rewrite forallb_forall in Te. specialize (Te r Hf).
    rewrite !andb_true_iff in Te. exact (not_in_b _ _ (proj2 Te) Hr). }
  destruct Ex as [(ts & qs & Eo)|[Eo No]]; rewrite Eo in En, Tp; cbn [check_node] in En.
  - destruct (check_exit (contract_of fc) (ns_resources (np_input np)) (np_instantiation np) (OReturn ts qs))
      as [ow'|] eqn:Ec; [|discriminate En].
    unfold return_tests in Tp. rewrite passes_app, andb_true_iff in Tp. destruct Tp as [Te _].
    cbn [check_exit] in Ec. split_if Ec B. rewrite !andb_true_iff in B. destruct B as [[[[[_ _] L] Sl] _] Ss].
    apply Nat.eqb_eq in L.
    destruct (exit_holds _ _ _ _ _ _ _ r (same_linear_b_ok _ _ Sl) (same_stored_b_ok _ _ Ss) L Sn eq_refl H)
      as [Lt|Hf]; [exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Lt Above))|exact (Fresh Te Hf)].
  - destruct (check_exit (contract_of fc) (ns_resources (np_input np)) (np_instantiation np) OUnwind)
      as [ow'|] eqn:Ec; [|discriminate En].
    unfold unwind_tests in Tp. cbn [check_exit] in Ec. change (fn_contract (fc_program fc)) with (contract_of fc) in *.
    destruct (sm_exceptional (contract_of fc)) as [oc|]; [|contradiction (No eq_refl)].
    rewrite passes_app, andb_true_iff in Se. destruct Se as [Se _]. unfold summary_state_tests in Se.
    rewrite passes_app, andb_true_iff in Se. destruct Se as [Se _].
    split_if Ec B. rewrite !andb_true_iff in B. destruct B as [[[L Sl] _] Ss]. apply Nat.eqb_eq in L.
    destruct (exit_holds _ _ _ _ _ _ _ r (same_linear_b_ok _ _ Sl) (same_stored_b_ok _ _ Ss) L Se eq_refl H)
      as [Lt|Hf]; [exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Lt Above))|exact (Fresh Tp Hf)].
Qed.

End Exit.

(* ------------------------------------------------------------------------ *)
(* Terms and authorities.                                                    *)

(* A term that has a type is over the variables there are. *)
Theorem typed_in_scope : forall sig tys t T, type_of sig tys t = Some T -> term_in_scope (List.length tys) t = true.
Proof.
  intros sig tys t.
  (* The operands of an operation, each typed. *)
  assert (Ops : forall ts,
             Forall (fun u => forall T, type_of sig tys u = Some T -> term_in_scope (List.length tys) u = true) ts ->
             (forall u, In u ts -> exists T, type_of sig tys u = Some T) ->
             forallb (term_in_scope (List.length tys)) ts = true).
  { intros ts F E. apply forallb_forall. intros u Hu. rewrite Forall_forall in F. destruct (E u Hu) as [T HT].
    exact (F u Hu T HT). }
  induction t using term_ind'; intros T0 E; cbn [term_in_scope].
  - cbn [type_of] in E. destruct (nth_error tys i) eqn:N; [|discriminate E]. apply Nat.ltb_lt. apply nth_error_Some.
    rewrite N. discriminate.
  - reflexivity.
  - apply (Ops ts H). cbn [type_of] in E. destruct (sig d) as [[ps R]|]; [|discriminate E].
    match type of E with (if ?b then _ else _) = _ => destruct b eqn:G; [|discriminate E] end. clear E H.
    revert ps G. induction ts as [|u ts IH]; intros ps G v Hv; [contradiction Hv|].
    destruct ps as [|p ps]; [discriminate G|]. apply andb_true_iff in G as [G1 G2].
    destruct Hv as [<-|Hv]; [exists p; exact (teq_true _ _ G1)|exact (IH ps G2 v Hv)].
  - apply (Ops ts H). cbn [type_of] in E. destruct (negb (ty_ok (TInt w s))); [discriminate E|]. clear H.
    destruct o; destruct ts as [|a [|b [|c [|d ts]]]]; try discriminate E; intros v Hv;
      repeat match type of E with
             | (if ?b then _ else _) = _ => destruct b eqn:?; [|discriminate E]
             | match type_of sig tys ?u with _ => _ end = _ => destruct (type_of sig tys u) eqn:?; [|discriminate E]
             end;
      repeat match goal with
             | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
             | H : teq _ _ = true |- _ => apply teq_true in H
             end;
      cbn [In] in Hv; repeat (destruct Hv as [<-|Hv]; [eexists; eassumption|]); contradiction Hv.
  - cbn [type_of] in E. destruct D; try discriminate E.
    match type of E with (if ?b then _ else _) = _ => destruct b eqn:G; [|discriminate E] end.
    apply andb_true_iff in G as [_ G]. exact (IHt _ (teq_true _ _ G)).
  - cbn [type_of] in E. match type of E with (if ?b then _ else _) = _ => destruct b eqn:G; [|discriminate E] end.
    apply andb_true_iff in G as [_ G]. destruct (type_of sig tys t2) as [X|] eqn:E2; [|discriminate E].
    rewrite (IHt1 _ (teq_true _ _ G)), (IHt2 _ eq_refl). reflexivity.
  - reflexivity.
  - apply (Ops tsf H). cbn [type_of] in E. clear H.
    destruct tsf as [|v1 [|v2 [|v3 ts]]]; destruct fo; destruct Tf; try discriminate E; intros v Hv;
      repeat match type of E with
             | (if ?b then _ else _) = _ => destruct b eqn:?; [|discriminate E]
             | match type_of sig tys ?u with _ => _ end = _ => destruct (type_of sig tys u) eqn:?; [|discriminate E]
             end;
      repeat match goal with
             | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
             | H : teq _ _ = true |- _ => apply teq_true in H
             end;
      cbn [In] in Hv; repeat (destruct Hv as [<-|Hv]; [eexists; eassumption|]); contradiction Hv.
Qed.

(* An authority of unspecified form that an outcome may give back is of a
   region of the summary's, as the authority required is. *)
Theorem unspecified_in_regions : forall sm t sc, token_wf sm true t = true -> rl_form t = Unspecified ->
  passes (state_tests sc (sm_pre sm)) = true -> rl_region t < sc_regions sc.
Proof.
  intros sm t sc H U Sc. unfold token_wf in H. rewrite U in H. cbn [negb rform_eqb orb andb] in H.
  exact (holds_region_scope sc _ _ Sc (HRRelease _ _ (mem_b_in _ release_eqb_eq _ _ H))).
Qed.
