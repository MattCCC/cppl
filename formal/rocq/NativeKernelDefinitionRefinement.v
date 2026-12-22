(* Context::define, run from its source, keeps the statements of
   NativeObligations: every run on a Context of admitted definitions and
   a Definition object that lies in the memory of the machine ends, and it ends
   by appending the definition the object is, by refusing it, or by a failure
   to get storage that the platform gave. A Definition that is moved from may
   lie in the cell of the Context, beside it: the cell then holds what the
   move left, with the Context replaced by the extended one. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing NativeTypeAdmission NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxRepresentation NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation NativeKernelInterface NativeKernelDepth EvidenceReplay ContextAdmission NativeObligations.
From CppL Require NativeCxxFrames NativeKernelDefine NativeKernelSoundness NativeKernelProjectionApart.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The members of a Definition object in memory are in range. *)
Lemma definition_object_fits : forall E id name Ps R t,
  representable E kernel_underlying (definition_object id name Ps R t) ->
  fits_index id /\ fits_size (String.length name) /\ fits_size (List.length Ps) /\ every fits_type Ps /\
  fits_type R /\ fits_term t.
Proof.
  intros E id name Ps R t Rp. destruct Rp as ((R1 & _) & R2 & (R3 & R4) & R5 & R6 & _). rewrite length_map in R3.
  split; [apply index_fits, R1|]. split; [exact (text_fits E _ R2)|]. split; [exact (array_fits E _ _ R3)|].
  split; [exact (elements_fit_all E _ enc_type _ _ (type_fits E) R4)|].
  split; [exact (type_fits E _ R5) | exact (term_fits' E _ R6)].
Qed.

Lemma hosted_representable : forall x v, hosted x v -> representable (host x) kernel_underlying v.
Proof. intros x v H. exact (Forall_inv (native_representable _ _ _ _ H)). Qed.

(* A caller's argument is the object passed to a by-value parameter. *)
Lemma argument_passes : forall s v r, argument_is s v r -> NativeKernelDefine.passes (memory s) r v.
Proof.
  intros s v [w|p|p] H; specialize (H 0); cbn [read NativeKernelDefine.passes] in *.
  - injection H as ->. reflexivity.
  - unfold load in H. destruct (fetch (memory s) p) as [w|]; [|discriminate].
    destruct w; try discriminate; injection H as ->; reflexivity.
  - unfold load in H. destruct (fetch (memory s) p) as [w|]; [|discriminate].
    destruct w; try discriminate; injection H as ->; reflexivity.
Qed.

Lemma define_point_is : define_point = context_function "Context::define" 0.
Proof. vm_compute. reflexivity. Qed.

(* Initializing the parameter leaves a Context that the argument is apart
   from as it was, in a cell of the same version: a Definition moved from
   another cell leaves the cell as it was, and one moved from beside the
   Context changes the cell but not what its place reads. *)
Lemma passed_apart : forall M arg a g v0 q u,
  lookup a M = Some (Cell g v0) -> path_get q v0 = Some u ->
  (forall p, arg = RMove p -> apart p (Place a None q)) ->
  exists v1, path_get q v1 = Some u /\
    forall M', NativeKernelDefine.passed M arg M' -> lookup a M' = Some (Cell g v1).
Proof.
  intros M [w|p|p] a g v0 q u La Fq Apart.
  - exists v0. split; [exact Fq|]. intros M' H. cbn [NativeKernelDefine.passed] in H. subst M'. exact La.
  - exists v0. split; [exact Fq|]. intros M' H. cbn [NativeKernelDefine.passed] in H. subst M'. exact La.
  - specialize (Apart p eq_refl). unfold apart in Apart. cbn [root path] in Apart.
    destruct (Nat.eq_dec (root p) a) as [Same|Other].
    + destruct (path_set (path p) VMoved v0) as [v1|] eqn:Sv.
      * exists v1. split.
        -- rewrite (NativeKernelProjectionApart.apart_write_frame (path p) VMoved v0 v1 q (Apart Same) Sv). exact Fq.
        -- intros M' H. cbn [NativeKernelDefine.passed] in H. unfold assign in H. rewrite Same in H. rewrite La in H.
           cbn [contents generation] in H. destruct (current p (Cell g v0)); [|discriminate H].
           rewrite Sv in H. injection H as <-. exact (NativeCxxFrames.update_same a (Cell g v1) M (Cell g v0) La).
      * exists v0. split; [exact Fq|]. intros M' H. cbn [NativeKernelDefine.passed] in H. unfold assign in H.
        rewrite Same in H. rewrite La in H. cbn [contents generation] in H.
        destruct (current p (Cell g v0)); [|discriminate H]. rewrite Sv in H. discriminate H.
    + exists v0. split; [exact Fq|]. intros M' H.
      assert (N : forall p', RMove p = RMove p' -> root p' <> a) by (intros p' E; injection E as <-; exact Other).
      rewrite (NativeKernelDefine.passed_keeps M (RMove p) M' a H N). exact La.
Qed.

(* The guarantee of define, for an extension. The cell of the Context holds
   v1 once the parameter is initialized, and then v1 with the Context at its
   place replaced. *)
Lemma extension_guarantee : forall x, extendable x ->
  wp (kernel (host x) define_point [RLoc (context_place x); definition_argument x])
    (fun s res =>
       (exists d revision' g g' v1 v' M',
          res = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\
          NativeKernelDefine.passed (memory (store_before x)) (definition_argument x) M' /\
          lookup (context_cell x) M' = Some (Cell g v1) /\
          path_set (context_path x) (enc_context (context_definitions x ++ [d]) revision') v1 = Some v' /\
          memory s = update (context_cell x) (Cell g' v') M' /\
          fetch (memory s) (context_place x) = Some (enc_context (context_definitions x ++ [d]) revision') /\
          denoted x d /\
          admits (rows_of (context_definitions x)) (ReplayDefinition (def_id d) (def_parameters d) (def_result d) (def_body d)) /\
          NativeKernelDefine.fresh_revision (next (store_before x)) revision' /\ next (store_before x) <= next s) \/
       (exists e M',
          res = RVal (VExp RUnit (RClass C_CoreError) false e) /\
          NativeKernelDefine.passed (memory (store_before x)) (definition_argument x) M' /\ memory s = M' /\
          fetch (memory s) (context_place x) = Some (context_before x) /\ next (store_before x) <= next s))
    (fun s e => only_allocation e /\
       exists M', NativeKernelDefine.passed (memory (store_before x)) (definition_argument x) M' /\ memory s = M' /\
         fetch (memory s) (context_place x) = Some (context_before x) /\ next (store_before x) <= next s)
    (store_before x).
Proof.
  intros x (B & F & Ad & Arg & Apart & Pc & Pd).
  apply hosted_representable, context_member_fits in Pc.
  apply hosted_representable, definition_object_fits in Pd. destruct Pd as (Fi & Fn & Fl & Fp & FR & Ft).
  apply argument_passes in Arg.
  destruct x as [refuse low dep [M n] a q ds rev id name Ps R t arg].
  unfold context_place, context_before, given_definition in *.
  cbn [host host_low_byte_first host_depth store_before context_cell context_path context_definitions context_revision
    given_id given_name given_parameters given_result given_body definition_argument memory next] in *.
  unfold fetch in F. cbn [root version path current] in F. destruct (lookup a M) as [[g v0]|] eqn:La; [|discriminate].
  cbn [contents] in F.
  destruct (passed_apart M arg a g v0 q _ La F Apart) as (v1 & F1 & La1).
  rewrite define_point_is.
  eapply wp_mono;
    [exact (NativeKernelDefine.define_refines refuse a q g v1 arg ds rev id name Ps R t M n B La1 F1 Pc Arg
              Fi Fn Fl Fp FR Ft Ad) | |].
  - intros s res [(d & r' & g' & v' & M' & Hr & Pd & Pv & Em & Ef & Ei & En & Ep & ER & Eb & _ & Ads & _ & Fr & Hn)
                 | (e & M' & Hr & _ & Pd & Em & _ & Ef & Hn)].
    + left. exists d, r', g, g', v1, v', M'.
      exact (conj Hr (conj Pd (conj (La1 M' Pd) (conj Pv (conj Em (conj Ef
               (conj (conj Ei (conj En (conj Ep (conj ER Eb)))) (conj Ads (conj Fr Hn))))))))).
    + right. exists e, M'. exact (conj Hr (conj Pd (conj Em (conj Ef Hn)))).
  - intros s e (A & M' & Pd & Em & _ & Ef & Hn). split; [exact A|]. exists M'. exact (conj Pd (conj Em (conj Ef Hn))).
Qed.

Lemma handed_over_passed : forall x M,
  NativeKernelDefine.passed (memory (store_before x)) (definition_argument x) M -> handed_over x M.
Proof. intros x M H. unfold handed_over. destruct (definition_argument x); exact H. Qed.

(* Every run of define ends as NativeObligations says. *)
Theorem source_definition_refinement : native_definition_refinement.
Proof.
  intros x Hx. unfold run_define. destruct (kernel _ _ _ _ _) as [o|] eqn:Run; [|exact I].
  destruct (extension_guarantee x Hx) as [o' [[N Ends] H]].
  pose proof (kernel_deeper _ _ _ _ _ (Nat.max (host_depth x) N) _ (Nat.le_max_l _ _) Run) as Run'.
  rewrite (Ends (Nat.max (host_depth x) N) (Nat.le_max_r _ _)) in Run'. injection Run' as <-.
  destruct o' as [after r|after e| |]; try contradiction; cbn [extends_well].
  - destruct H as [(d & r' & g & g' & v1 & v' & M' & Hr & Pd & Lc & Pv & Em & Ef & Dn & Ads & (k & -> & Hk) & Hn)
                 | (e & M' & Hr & Pd & Em & Ef & Hn)].
    + split; [exact Hn|]. exists M'. split; [exact (handed_over_passed x M' Pd)|]. left.
      exists d, k, g, v1, g', v'. exact (conj Hr (conj Dn (conj Ads (conj Lc (conj Pv (conj Em (conj Ef Hk))))))).
    + split; [exact Hn|]. exists M'. split; [exact (handed_over_passed x M' Pd)|]. right.
      exists e. exact (conj Hr (conj Em Ef)).
  - destruct H as [A (M' & Pd & Em & Ef & Hn)]. split; [exact A|].
    split; [exact (NativeKernelSoundness.failure_caused _ _ _ _ _ _ _ Run A)|]. split; [exact Hn|].
    split; [subst M'; exact (handed_over_passed x _ Pd) | exact Ef].
Qed.

(* Every run of define ends at some depth, and at every larger one. *)
Theorem source_definition_terminates : native_definition_terminates.
Proof.
  intros x Hx. destruct (extension_guarantee x Hx) as [o [[N Ends] _]]. exists N. intros more.
  rewrite (Ends (N + more) (Nat.le_add_r N more)). discriminate.
Qed.
