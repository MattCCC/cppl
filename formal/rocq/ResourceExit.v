(* The exit rule of a checked function (docs/SPEC.md MEM-019; derive_exit of
   resource/src/check_call.cpp): what the state at a Return or Unwind node
   owes to the function's own contract, and that it establishes the contract's
   outcome in the callee's view the summary is stated in.

   At a Return with result terms ts and pointer results qs, the contract's
   normal outcome is instantiated with logical variable j (a parameter or
   ghost) as itself and the result terms after them, region j of the contract
   as the function's region j, the contract's fresh regions as the function's
   regions `fresh`, pointer parameter i as itself and the pointer results
   after them; the held state arrives at that instantiated outcome
   (same_linear, facts_within), and its facts are owed. An Unwind does the
   same with the exceptional outcome and no results; with no exceptional
   outcome it owes false. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceInstance ResourceCall.

Local Open Scope nat_scope.

Definition sm_params (sm : summary) : nat := List.length (sm_logical sm) + List.length (sm_ghosts sm).

Definition params_ml (np : nat) : list term := map Var (seq 0 np).

Definition own_regions (n : nat) : list (region * generation) := map (fun j => (j, 0%nat)) (seq 0 n).

Definition exit_state (sm : summary) (ml : list term) (fresh : list region) (pm : list pvar) (S : rstate) : rstate :=
  inst_state ml (after_regions (own_regions (sm_regions sm)) fresh) pm S.

Definition exit_rule (sm : summary) (R : rstate) (op : operation) (ow : list (option prop)) : Prop :=
  match op with
  | OReturn ts qs =>
      exists fresh,
        List.length ts = List.length (sm_logical_results sm) /\ List.length qs = sm_pointer_results sm /\
        List.length fresh = sm_fresh sm /\
        same_linear R (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs)
                                  (oc_state (sm_normal sm))) /\
        facts_within (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs)
                                 (oc_state (sm_normal sm))) R /\
        ow = map (fun P => Some (subst_prop (params_ml (sm_params sm) ++ ts) 0 P)) (oc_facts (sm_normal sm))
  | OUnwind =>
      (exists oc fresh, sm_exceptional sm = Some oc /\ List.length fresh = sm_fresh sm /\
         same_linear R (exit_state sm (params_ml (sm_params sm)) fresh (seq 0 (sm_pointers sm)) (oc_state oc)) /\
         facts_within (exit_state sm (params_ml (sm_params sm)) fresh (seq 0 (sm_pointers sm)) (oc_state oc)) R /\
         ow = map (fun P => Some (subst_prop (params_ml (sm_params sm)) 0 P)) (oc_facts oc)) \/
      (sm_exceptional sm = None /\ ow = [Some PFalse])
  | _ => False
  end.

Lemma exit_rule_op : forall sm R op ow, exit_rule sm R op ow -> (exists ts qs, op = OReturn ts qs) \/ op = OUnwind.
Proof.
  intros sm R op ow H. destruct op; cbn [exit_rule] in H; try contradiction;
    [left; do 2 eexists; reflexivity|right; reflexivity].
Qed.

Section Exit.
Context {Abs : Type} (I : interp Abs).

(* What a body that ends at a Return or Unwind node gives its caller: the edge
   kind, the result values and pointers, the memory and the next block. *)
Definition exit_result (rho : list (val Abs)) (M : machine) (op : operation) (e : edge_kind) (vs : list (val Abs))
    (ps' : list pval) (mem' : nat -> option allocation) (next' : nat) : Prop :=
  match op with
  | OReturn ts qs =>
      e = ENormal /\ vs = map (eval Abs I rho) ts /\ ps' = map (mc_ptr M) qs /\ mem' = mc_mem M /\ next' = mc_next M
  | OUnwind => e = EExceptional /\ vs = [] /\ ps' = [] /\ mem' = mc_mem M /\ next' = mc_next M
  | _ => False
  end.

Lemma params_eval : forall (rho vs : list (val Abs)) np, List.length vs = np ->
  (forall i, (i < np)%nat -> nth i rho dflt = nth i vs dflt) -> map (eval Abs I rho) (params_ml np) = vs.
Proof.
  intros rho vs np L H. unfold params_ml. rewrite map_map. apply (nth_ext _ _ dflt dflt).
  - rewrite length_map, length_seq. lia.
  - intros n Hn. rewrite length_map, length_seq in Hn.
    rewrite (nth_map_lt _ _ (fun x => eval Abs I rho (Var x)) (seq 0 np) n 0%nat) by (rewrite length_seq; exact Hn).
    rewrite seq_nth by exact Hn. cbn [eval]. apply H. exact Hn.
Qed.

Lemma exit_sat : forall (rho : list (val Abs)) ml facts,
  owed_all I rho (map (fun P => Some (subst_prop ml 0 P)) facts) -> sat I (map (eval Abs I rho) ml) facts.
Proof.
  intros rho ml facts Ow. apply (proj1 (sat_subst I rho ml facts)).
  unfold owed_all in Ow. rewrite Forall_map in Ow. unfold sat. rewrite Forall_map. exact Ow.
Qed.

(* The held state at an exit, arriving at the instantiated outcome, gives the
   outcome valid in the callee's view: the parameters and ghosts as given,
   the results after them, the pointer parameters as given and the pointer
   results after them, the contract's regions interpreted as at entry. *)
Lemma exit_valid : forall sm (vals gh : list (val Abs)) ps iota iota' rho M F R S ts qs fresh,
  List.length vals + List.length gh = sm_params sm -> List.length ps = sm_pointers sm ->
  guarded_wf S -> ptrs_in (fun i => i < sm_pointers sm + List.length qs)%nat S ->
  (forall i, (i < sm_params sm)%nat -> nth i rho dflt = nth i (vals ++ gh) dflt) ->
  (forall i, (i < sm_pointers sm)%nat -> mc_ptr M i = nth i ps PNull) ->
  (forall j, (j < sm_regions sm)%nat -> iota' j = iota j) ->
  valid_in I iota' rho M R F ->
  same_linear R (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs) S) ->
  facts_within (exit_state sm (params_ml (sm_params sm) ++ ts) fresh (seq 0 (sm_pointers sm) ++ qs) S) R ->
  exists iota'', fresh_ok (sm_regions sm) iota iota'' /\
    valid_in I iota'' (vals ++ gh ++ map (eval Abs I rho) ts) (cmach (ps ++ map (mc_ptr M) qs) (mc_mem M) (mc_next M)) S F.
Proof.
  intros sm vals gh ps iota iota' rho M F R S ts qs fresh Lvg Lp Wf Ps Pa Pp Ki V Same Within.
  unfold exit_state in Same, Within.
  pose proof (valid_in_arrive I iota' rho M R _ F Same Within V) as V1.
  pose proof (inst_valid_from I iota' rho M _ _ _ S F Wf V1) as V2.
  rewrite map_app, (params_eval rho (vals ++ gh) (sm_params sm)) in V2;
    [|rewrite length_app; exact Lvg|exact Pa].
  rewrite <- app_assoc in V2.
  exists (rcompose iota' (after_regions (own_regions (sm_regions sm)) fresh)). split.
  - intros j Hj. unfold rcompose.
    assert (Hl : (j < List.length (own_regions (sm_regions sm)))%nat)
      by (unfold own_regions; rewrite length_map, length_seq; exact Hj).
    rewrite (rbase_after_lt _ fresh j Hl). unfold rbase, own_regions.
    rewrite (nth_map_lt _ _ (fun j0 => (j0, 0%nat)) (seq 0 (sm_regions sm)) j 0%nat) by (rewrite length_seq; exact Hj).
    rewrite seq_nth by exact Hj. cbn [fst snd]. rewrite Nat.add_0_r, Nat.add_0_l, (Ki j Hj).
    destruct (iota j); reflexivity.
  - refine (valid_in_ext I _ _ _ (cview M (seq 0 (sm_pointers sm) ++ qs)) _ S F _ _ _ V2).
    + apply regions_in_all. intros r. reflexivity.
    + refine (ptrs_in_impl _ _ _ _ Ps). intros i Hi. cbv beta in Hi |- *. cbn [cview cmach mc_ptr].
      destruct (Nat.lt_ge_cases i (sm_pointers sm)) as [Lt|Ge].
      * rewrite (app_nth1 ps) by lia. rewrite (app_nth1 (seq 0 (sm_pointers sm))) by (rewrite length_seq; exact Lt).
        rewrite seq_nth by exact Lt. rewrite Nat.add_0_l. symmetry. exact (Pp i Lt).
      * rewrite (app_nth2 ps) by lia. rewrite (app_nth2 (seq 0 (sm_pointers sm))) by (rewrite length_seq; lia).
        rewrite length_seq, Lp. assert (T1 : i - sm_pointers sm < List.length qs) by lia.
        rewrite (nth_map_lt _ _ (mc_ptr M) qs (i - sm_pointers sm) 0%nat _ T1). reflexivity.
    + reflexivity.
Qed.

(* MEM-019 for a checked function's own exits: the state at a Return or
   Unwind node that satisfies the exit rule gives what `meets` asks of an end
   of the callee (ResourceCall.meets), with the memory and next block of the
   machine at the exit. *)
Theorem exit_post : forall sm (vals gh : list (val Abs)) ps iota iota' rho M F R op ow e vs ps' mem' next',
  List.length vals = List.length (sm_logical sm) -> List.length gh = List.length (sm_ghosts sm) ->
  List.length ps = sm_pointers sm ->
  guarded_wf (oc_state (sm_normal sm)) ->
  ptrs_in (fun i => i < sm_pointers sm + sm_pointer_results sm)%nat (oc_state (sm_normal sm)) ->
  (forall oc, sm_exceptional sm = Some oc ->
     guarded_wf (oc_state oc) /\ ptrs_in (fun i => i < sm_pointers sm)%nat (oc_state oc)) ->
  (forall i, (i < sm_params sm)%nat -> nth i rho dflt = nth i (vals ++ gh) dflt) ->
  (forall i, (i < sm_pointers sm)%nat -> mc_ptr M i = nth i ps PNull) ->
  (forall j, (j < sm_regions sm)%nat -> iota' j = iota j) ->
  valid_in I iota' rho M R F -> owed_all I rho ow ->
  exit_rule sm R op ow -> exit_result rho M op e vs ps' mem' next' ->
  mem' = mc_mem M /\ next' = mc_next M /\
  ((e = ENormal /\ exists iota'', fresh_ok (sm_regions sm) iota iota'' /\
      valid_in I iota'' (vals ++ gh ++ vs) (cmach (ps ++ ps') mem' next') (oc_state (sm_normal sm)) F /\
      sat I (vals ++ gh ++ vs) (oc_facts (sm_normal sm))) \/
   (e = EExceptional /\ exists oc, sm_exceptional sm = Some oc /\ exists iota'', fresh_ok (sm_regions sm) iota iota'' /\
      valid_in I iota'' (vals ++ gh) (cmach ps mem' next') (oc_state oc) F /\ sat I (vals ++ gh) (oc_facts oc))).
Proof.
  intros sm vals gh ps iota iota' rho M F R op ow e vs ps' mem' next' Lv Lg Lp Gn Pn Ex Pa Pp Ki V Ow X Res.
  assert (Lvg : List.length vals + List.length gh = sm_params sm) by (unfold sm_params; lia).
  destruct op; cbn [exit_rule exit_result] in X, Res; try contradiction.
  - destruct Res as (-> & -> & -> & -> & ->). split; [reflexivity|]. split; [reflexivity|].
    left. split; [reflexivity|].
    destruct X as (fresh & Lt & Lq & Lf & Same & Within & ->).
    rewrite <- Lq in Pn.
    destruct (exit_valid sm vals gh ps iota iota' rho M F R _ _ _ fresh Lvg Lp Gn Pn Pa Pp Ki V Same Within)
      as (iota'' & Fo & Vx).
    exists iota''. split; [exact Fo|]. split; [exact Vx|].
    pose proof (exit_sat rho _ _ Ow) as Sx.
    rewrite map_app, (params_eval rho (vals ++ gh) (sm_params sm)) in Sx;
      [|rewrite length_app; exact Lvg|exact Pa].
    rewrite <- app_assoc in Sx. exact Sx.
  - destruct Res as (-> & -> & -> & -> & ->). split; [reflexivity|]. split; [reflexivity|].
    right. split; [reflexivity|].
    destruct X as [(oc & fresh & Eoc & Lf & Same & Within & ->)|(En & ->)].
    + exists oc. split; [exact Eoc|]. destruct (Ex oc Eoc) as [Go Po].
      rewrite <- (app_nil_r (params_ml (sm_params sm))), <- (app_nil_r (seq 0 (sm_pointers sm))) in Same, Within.
      assert (Po' : ptrs_in (fun i => i < sm_pointers sm + List.length (@nil pvar))%nat (oc_state oc))
        by (refine (ptrs_in_impl _ _ _ _ Po); intros i Hi; cbv beta in Hi |- *; cbn [List.length]; lia).
      destruct (exit_valid sm vals gh ps iota iota' rho M F R _ [] [] fresh Lvg Lp Go Po' Pa Pp Ki V Same Within)
        as (iota'' & Fo & Vx).
      cbn [map] in Vx. rewrite !app_nil_r in Vx.
      exists iota''. split; [exact Fo|]. split; [exact Vx|].
      pose proof (exit_sat rho _ _ Ow) as Sx.
      rewrite (params_eval rho (vals ++ gh) (sm_params sm)) in Sx; [exact Sx|rewrite length_app; exact Lvg|exact Pa].
    + exfalso. unfold owed_all in Ow. inversion Ow as [|? ? H0 _]. exact H0.
Qed.

(* A Return or Unwind node has no transition: whatever it owes, it is sound
   with any outcomes and keeps everything. *)
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Lemma exit_sound_in : forall keep G R op ow, ((exists ts ps, op = OReturn ts ps) \/ op = OUnwind) ->
  rule_sound_in I call_defined call_step keep G R op ow [].
Proof.
  intros keep G R op ow H iota rho M F Ok V SG _. split.
  - destruct H as [(ts & ps & ->)| ->]; exact Logic.I.
  - intros e rho' M' St. destruct H as [(ts & ps & ->)| ->]; inversion St.
Qed.

End Exit.
