(* arithmetic_system of kernel/src/linear.cpp against the model's translation. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSpanPlaces NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearConstraints
  NativeKernelLinearTranslation NativeKernelLinearMembers NativeKernelLinearSystem NativeKernelLinearSystemRefuted LinearConsistency NativeKernelLinearValues.
From CppL Require Import NativeKernelBuilderTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

(* Span arguments, as in NativeKernelFacts. *)
Definition window (before vs after : list value) : list value := before ++ vs ++ after.
Arguments window : simpl never.
Definition span_value (M : heap) (v : value) (vs : list value) : Prop :=
  exists p t before after, v = VSpan p (List.length before) (List.length vs) /\ fetch M p = Some (VVec t (window before vs after)).
(* A span argument: a vector of the caller, or a span over part of one. *)
Definition shown (M : heap) (a : rv) (vs : list value) : Prop :=
  (exists p t, a = RLoc p /\ fetch M p = Some (VVec t vs)) \/
  (exists p first t before after, gives M a (VSpan p first (List.length vs)) /\ List.length before = first /\
     fetch M p = Some (VVec t (before ++ vs ++ after))).
Lemma shown_shows : forall M a vs, shown M a vs -> shows M a vs.
Proof.
  intros M a vs [(p & t & -> & F) | (p & first & t & before & after & G & L & F)].
  - left. exists t. exact F.
  - right. exists p, first, t, before, after. auto.
Qed.

Lemma wp_initialize_known : forall refuse layout t v w (Q : state -> value -> Prop) E s,
  initialize refuse layout t v = ret w -> Q s w -> wp (initialize refuse layout t v) Q E s.
Proof. intros refuse layout t v w Q E s H K. rewrite H. apply wp_ret, K. Qed.
Lemma wp_initialize_vector : forall refuse layout u vs ds (Q : state -> value -> Prop) E s,
  initialize refuse layout (RVec u) (VInit vs) = (acquire refuse ds ;; ret (VVec u vs)) ->
  wp (acquire refuse ds ;; ret (VVec u vs)) Q E s -> wp (initialize refuse layout (RVec u) (VInit vs)) Q E s.
Proof. intros refuse layout u vs ds Q E s H K. rewrite H. exact K. Qed.

Lemma wp_into_span : forall refuse layout M a vs (Q : state -> value -> Prop) E s,
  shown M a vs -> extends M (memory s) -> (forall v, span_value M v vs -> Q s v) ->
  wp (into refuse layout RSpan a) Q E s.
Proof.
  intros refuse layout M a vs Q E s Sh X K.
  destruct Sh as [(p & t & -> & F) | (p & first & t & before & after & G & L & F)].
  - unfold into. cbv beta iota. apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity | ].
    cbv beta iota. apply wp_chain.
    pose proof F as F'. unfold fetch in F'. destruct (lookup (root p) M) as [c|] eqn:Lc; [|discriminate].
    destruct (current p c) eqn:C; [|discriminate].
    eapply wp_part_at; [apply X; exact Lc | exact C | ]. cbv beta. apply wp_ret. apply K.
    exists (Place (root p) (version (extend (generation c) p (PIdx 0))) (path p)), t, [], [].
    split; [reflexivity|]. unfold window. rewrite app_nil_r. cbn [app].
    unfold fetch. cbn [root version path extend is_dynamic]. rewrite Lc.
    match goal with |- context [current ?q c] => replace (current q c) with true; [exact F'|] end.
    revert C. unfold current. cbn [version]. destruct (version p); intros C; [exact (eq_sym C) | symmetry; apply Nat.eqb_refl].
  - subst first. destruct a as [v|q|q]; cbn [gives] in G; [subst v | | contradiction].
    + unfold into. cbv beta iota. apply wp_chain. unfold obtain. cbv beta iota. apply wp_ret. cbv beta.
      eapply wp_initialize_known; [reflexivity|]. apply K. exists p, t, before, after. split; [reflexivity | exact F].
    + unfold into. cbv beta iota. apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity | ].
      cbv beta iota. apply wp_ret. apply K. exists p, t, before, after. split; [reflexivity | exact F].
Qed.

Lemma wp_part_known : forall M p v st (Q : state -> place -> Prop) E s,
  fetch M p = Some v -> extends M (memory s) ->
  (forall c, lookup (root p) M = Some c -> current p c = true -> path_get (path p) (contents c) = Some v ->
     Q s (extend (generation c) p st)) ->
  wp (part p st) Q E s.
Proof.
  intros M p v st Q E s F X K. unfold fetch in F. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c) eqn:C; [|discriminate].
  apply (wp_part_at p st c); [exact (X _ _ L) | exact C | exact (K c eq_refl C F)].
Qed.
Lemma path_get_app : forall p q v, path_get (p ++ q) v = match path_get p v with Some w => path_get q w | None => None end.
Proof. induction p as [|st p IH]; intros q v; cbn [List.app path_get]; [reflexivity|]. destruct (step_get st v); [apply IH | reflexivity]. Qed.
Lemma fetch_window : forall M p c t before vs after i x k,
  lookup (root p) M = Some c -> current p c = true -> path_get (path p) (contents c) = Some (VVec t (window before vs after)) ->
  nth_error vs i = Some x -> k = List.length before + i ->
  fetch M (Place (root p) (version (extend (generation c) p (PIdx 0))) (path p ++ [PIdx k])) = Some x.
Proof.
  intros M p c t before vs after i x k L C P N ->. unfold fetch. cbn [root version path extend is_dynamic]. rewrite L.
  match goal with |- context [current ?q c] => replace (current q c) with true end.
  - rewrite path_get_app, P. cbn [path_get step_get]. unfold window. rewrite nth_error_app2 by lia.
    replace (List.length before + i - List.length before) with i by lia.
    rewrite nth_error_app1 by (apply nth_error_Some; congruence). rewrite N. reflexivity.
  - revert C. unfold current. cbn [version]. destruct (version p); intros C; [exact (eq_sym C) | symmetry; apply Nat.eqb_refl].
Qed.

(* A loop over a span held in a cell: each element is an object of the caller. *)
Lemma wp_span_each : forall (I : nat -> state -> Prop) M0 c g sp t before vs after body Q E s,
  lookup c (memory s) = Some (Cell g (VSpan sp (List.length before) (List.length vs))) ->
  fetch M0 sp = Some (VVec t (window before vs after)) -> extends M0 (memory s) -> I 0 s ->
  (forall i x q s', nth_error vs i = Some x -> fetch M0 q = Some x -> root q = root sp -> I i s' ->
     wp (body q) (fun u (k : control) => match k with
       | CBreak => Q u CNext | CReturn r => Q u (CReturn r) | CNext | CContinue => I (S i) u end) E s') ->
  (forall s', I (List.length vs) s' -> Q s' CNext) ->
  wp (ps <- elements (RLoc (at_cell c)); for_each ps body) Q E s.
Proof.
  intros I M0 c g sp t before vs after body Q E s Lc F X I0 Hb He.
  apply wp_chain. unfold elements. apply wp_chain.
  eapply wp_load; [unfold fetch, at_cell; cbn [root version path]; rewrite Lc; reflexivity | reflexivity|]. cbv beta iota.
  apply wp_chain. eapply wp_part_at; [exact Lc | reflexivity|]. cbv beta iota.
  cbn [contents]. rewrite (backed_span_places _ _ _ _ _ F).
  apply wp_chain. eapply wp_part_known; [exact F | exact X|]. intros c' L' C' P'. apply wp_ret.
  eapply (wp_for_each I); [exact I0 | | rewrite length_map, length_seq; exact He].
  intros i q s' N Ii. rewrite nth_error_map, nth_error_seq in N.
  destruct (Nat.ltb_spec i (List.length vs)); [|discriminate]. injection N as <-.
  destruct (nth_error vs i) as [x|] eqn:Nx; [|apply nth_error_None in Nx; lia].
  apply (Hb i x); [exact Nx | | reflexivity | exact Ii].
  eapply fetch_window; [exact L' | exact C' | exact P' | exact Nx | lia].
Qed.

Lemma every_firstn_S : forall A (P : A -> Prop) l i x, every P (firstn i l) -> nth_error l i = Some x -> P x ->
  every P (firstn (S i) l).
Proof. intros A P l i x H N Px. rewrite (firstn_snoc _ _ _ _ N). apply every_app; assumption. Qed.

Lemma builder_of_empty : forall pc pl lv,
  builder_of (enc_builder pc pl lv fuel_bound [] Linear.empty [] [] [] []) pc pl lv fuel_bound Linear.empty.
Proof.
  intros pc pl lv. exists [], [], [], [], []. cbn [svars Linear.empty List.length combine map].
  split; [reflexivity|]. split; [reflexivity|].
  repeat split; try constructor; cbn [In find_var find_value mem_div find_range svarmap svalues sdivs sranges Linear.empty];
    intros; try contradiction; try discriminate; try tauto.
  all: try (apply consistent_empty).
  all: try (unfold fits_size; cbn; lia).
  all: try (cbn; lia).
Qed.

Lemma builder_at_new : forall N c0 g pc pl q first t before after ds L G revision,
  lookup c0 N = Some (Cell g (enc_builder pc pl (VSpan q first (List.length G)) fuel_bound [] Linear.empty [] [] [] [])) ->
  root pc < c0 -> fetch N pc = Some (enc_context ds revision) -> context_fits ds ->
  root pl < c0 -> fetch N pl = Some (enc_limits L) -> limits_fit L ->
  root q < c0 -> List.length before = first -> fetch N q = Some (VVec t (before ++ map enc_ty (rev G) ++ after)) ->
  fits_size (List.length G) -> every ty_fits G -> builder_at N c0 ds L G fuel_bound Linear.empty.
Proof.
  intros. unfold builder_at. exists g, (enc_builder pc pl (VSpan q first (List.length G)) fuel_bound [] Linear.empty [] [] [] []),
    pc, pl, (VSpan q first (List.length G)), revision, q, first, t, before, after.
  split; [assumption|]. split; [apply builder_of_empty|]. tauto.
Qed.

Lemma facts_snoc : forall sig body G nf l S Fs F,
  Linear.facts sig body G nf l S (Fs ++ [F]) =
  match Linear.facts sig body G nf l S Fs with Some S1 => Linear.fact sig body G nf l S1 F | None => None end.
Proof.
  intros sig body G nf l S Fs F. revert S. induction Fs as [|F0 Fs IH]; intros S; cbn [app Linear.facts].
  - destruct (Linear.fact sig body G nf l S F); reflexivity.
  - destruct (Linear.fact sig body G nf l S F0); [apply IH | reflexivity].
Qed.

Lemma eventually_facts_step : forall sig body G nf Fs i Fi St St',
  eventually (fun l => Linear.facts sig body G nf l Linear.empty (firstn i Fs)) St ->
  eventually (fun l => Linear.fact sig body G nf l St Fi) St' -> nth_error Fs i = Some Fi ->
  eventually (fun l => Linear.facts sig body G nf l Linear.empty (firstn (S i) Fs)) St'.
Proof.
  intros sig body G nf Fs i Fi St St' [l1 H1] [l2 H2] N. exists (Nat.max l1 l2). intros l' Hl.
  rewrite (firstn_snoc _ _ _ _ N), facts_snoc, (H1 l') by lia. apply H2. lia.
Qed.

Definition system_of (St : Linear.state) : system :=
  {| nvars := List.length (svars St); constraints := scons St; disjunctions := sdisj St |}.
Lemma take_object : forall St hints, List.length hints = List.length (svars St) ->
  system_object (canonical_system (system_of St)) (enc_system (enc_vars (svars St) hints) (map canonical (scons St)) (map canonical_pair (sdisj St))).
Proof.
  intros St hints H. exists (enc_vars (svars St) hints). unfold enc_vars. rewrite length_map, length_combine, H, Nat.min_id.
  split; reflexivity.
Qed.
Lemma take_fits : forall St, state_fits St -> system_fits (canonical_system (system_of St)).
Proof.
  intros St (A1 & A2 & A3 & A4 & A5 & A6 & _). unfold system_fits, canonical_system, system_of; cbn [nvars constraints disjunctions].
  rewrite !length_map. split; [exact A1|]. split; [exact A5|]. split.
  - apply every_forall. apply every_forall in A3. apply Forall_map. exact A3.
  - split; [exact A6|]. apply every_forall. apply every_forall in A4. apply Forall_map. exact A4.
Qed.

Lemma eventually_system : forall sig body G nf Fs P St St',
  eventually (fun l => Linear.facts sig body G nf l Linear.empty (firstn (List.length (map enc_of_prop Fs)) Fs)) St ->
  eventually (fun l => Linear.refuted sig body G nf l St P) St' ->
  exists l, forall l', l <= l' -> arithmetic_system_at sig body G nf l' Fs P = Some (system_of St').
Proof.
  intros sig body G nf Fs P St St' [l1 H1] [l2 H2]. rewrite length_map, firstn_all in H1.
  exists (Nat.max l1 l2). intros l' Hl. unfold arithmetic_system_at. rewrite (H1 l'), (H2 l') by lia. reflexivity.
Qed.


(* Entering a function: its parameters stay to be bound, its statements to be run. *)
Declare Reduction residual_params := lazy -[
  kernel ret undefined diverge raise chain catching quiet with_cell destroying acquire load peek store part read located
  copy obtain moved_from initialize into bind_reference store_converted assign_from truthy equality binary compound prefix_unary cast pointee
  subscript holds get_if get_alternative visit_instances map_emplace map_find map_erase map_subscript call_method observe to_string
  make_unique make_shared ordering bit_width limit_max extremum overflowing swap merge repeat for_each elements members_of
  then_ anchor run_groups select_default switch recursive kernel_layout coerce blank fresh has_type
  field_access member truth dereference arrow index_any call_member finish with_order construct
  by_order map_compare compared_find compared_emplace natural_order
  VBool VSize enc_ty enc_of_term enc_of_prop op_number fop_number sign_number fmt_number declare exec_stmt].
Ltac bind_system :=
  lazymatch goal with |- pure (kernel_body ?refuse ?call ?i [?a; ?b'; ?c; ?d; ?e]) ?M ?n ?P ?X =>
    let bd := constr:(fun x y z w v => kernel_body refuse call i [x; y; z; w; v]) in
    let r := eval residual_params in bd in let r := eval cbv beta in (r a b' c d e) in change (pure r M n P X) end.
Ltac enter_params := apply pure_enter; bind_system.
Ltac run_body := lazymatch goal with |- pure ?m ?M ?n ?P ?X => let r := eval residual in m in change (pure r M n P X) end.

Lemma pure_cell_at : forall A v (k : place -> exec A) M n P X,
  pure (k (at_cell n)) ((n, Cell 0 v) :: M) (S n) P X -> pure (with_cell v k) M n P X.
Proof.
  intros A v k M n P X K. apply wp_cell. eapply wp_mono; [exact K | |].
  - intros [m u] x [Em [Hu Hx]]. cbn in *. subst. cbn. repeat split; [cbn; lia | exact Hx].
  - intros [m u] x [Em [Hu Hx]]. cbn in *. subst. cbn. repeat split; [cbn; lia | exact Hx].
Qed.

(* A reference parameter: the caller's object, or a temporary that lives for the call. *)
Lemma pure_declare_ref : forall N layout refuse A sc t x r env (k : environment -> exec A) u v M n P X,
  resolved N sc t = Some u -> is_reference t = true -> below n M -> gives M r v ->
  initialize refuse layout u v = ret v -> has_type u v = true ->
  (forall M' p n', below n' M' -> n <= n' -> extends M M' -> fetch M' p = Some v -> pure (k ((x, BRef u p) :: env)) M' n' P X) ->
  pure (@declare N layout refuse A sc t x r env k) M n P X.
Proof.
  intros N layout refuse A sc t x r env k u v M n P X R I B G In T K. unfold declare. rewrite R, I.
  eapply pure_bind_reference; [exact B | exact G | exact In | right; exact T | exact K].
Qed.

Lemma pure_into_span : forall A refuse layout M n r vs (k : place -> exec A) P X,
  below n M -> shown M r vs ->
  (forall sp t before after, fetch M sp = Some (VVec t (window before vs after)) ->
     pure (k (at_cell n)) ((n, Cell 0 (VSpan sp (List.length before) (List.length vs))) :: M) (S n) P X) ->
  pure (v <- into refuse layout RSpan r; with_cell v k) M n P X.
Proof.
  intros A refuse layout M n r vs k P X B Sh K. unfold pure. apply wp_chain.
  eapply wp_into_span; [exact Sh | apply extends_refl |]. intros v (sp & t & before & after & -> & F).
  apply pure_cell_at. eapply K. exact F.
Qed.

(* A span parameter: the caller's vector or span, or a temporary vector that lives for the call. *)
Lemma pure_declare_span : forall N layout refuse A sc t x r env (k : environment -> exec A) vs M n P X,
  resolved N sc t = Some RSpan -> is_reference t = false -> below n M -> shows M r vs ->
  (forall M' n' sp f u before after, below n' M' -> n <= n' -> extends M M' ->
     fetch M' sp = Some (VVec u (window before vs after)) -> List.length before = f ->
     pure (k ((x, BObj RSpan (at_cell n')) :: env)) ((n', Cell 0 (VSpan sp f (List.length vs))) :: M') (S n') P X) ->
  pure (@declare N layout refuse A sc t x r env k) M n P X.
Proof.
  intros N layout refuse A sc t x r env k vs M n P X R I B Sh K. unfold declare. rewrite R, I.
  destruct Sh as [(u & G) | (p & first & u & before & after & G & L & F)].
  - destruct r as [w|q|q]; cbn [gives] in G; [subst w | | contradiction].
    + apply pure_cell_at. apply pure_into_span with (vs := vs).
      * apply below_cons; [eapply below_later; [exact B | lia] | lia].
      * left. exists (at_cell n), u. split; [reflexivity|]. unfold at_cell. rewrite fetch_here. reflexivity.
      * intros sp u' before after F. apply (K _ _ sp _ u' before after); auto.
        -- apply below_cons; [eapply below_later; [exact B | lia] | lia].
        -- eapply extends_cons; [apply extends_refl | exact B | lia].
    + apply pure_into_span with (vs := vs); [exact B | left; exists q, u; split; [reflexivity | exact G] |].
      intros sp u' before after F. apply (K _ _ sp _ u' before after); auto using extends_refl.
  - assert (Sh : shown M r vs) by (right; exists p, first, u, before, after; auto).
    assert (H : pure (v <- into refuse layout RSpan r; with_cell v (fun p0 => k ((x, BObj RSpan p0) :: env))) M n P X).
    { apply pure_into_span with (vs := vs); [exact B | exact Sh |].
      intros sp u' before' after' F'. apply (K _ _ sp _ u' before' after'); auto using extends_refl. }
    destruct r as [w|q|q]; cbn [gives] in G; [subst w | exact H | contradiction]. exact H.
Qed.

Lemma shows_extends : forall M M' r vs, shows M r vs -> extends M M' -> shows M' r vs.
Proof.
  intros M M' r vs [[t G] | (p & f & t & before & after & G & Lb & F)] X.
  - left. exists t. eapply gives_extends; eauto.
  - right. exists p, f, t, before, after. repeat split; [eapply gives_extends; eauto | exact Lb | eapply fetch_extends; eauto].
Qed.
Lemma initialize_object : forall refuse layout c fs, initialize refuse layout (RClass c) (VObj c fs) = ret (VObj c fs).
Proof. intros. unfold initialize. cbn. rewrite Pos.eqb_refl. reflexivity. Qed.
Lemma lookup_of_fetch : forall M c v, fetch M (at_cell c) = Some v -> exists g, lookup c M = Some (Cell g v).
Proof.
  intros M c v F. unfold fetch, at_cell in F. cbn [root path version] in F. destruct (lookup c M) as [[g w]|]; [|discriminate].
  cbn in F. exists g. congruence.
Qed.
Ltac decl_ref v := lazymatch goal with |- pure (@declare ?N ?l ?rf ?A ?sc ?t ?x ?r ?env ?k) ?M ?n ?P ?X =>
  let o := eval vm_compute in (resolved N sc t) in lazymatch o with Some ?u =>
  refine (pure_declare_ref N l rf A sc t x r env k u v M n P X _ _ _ _ _ _ _); [vm_compute; reflexivity | vm_compute; reflexivity | ..] end end.
Ltac decl_span vs := lazymatch goal with |- pure (@declare ?N ?l ?rf ?A ?sc ?t ?x ?r ?env ?k) ?M ?n ?P ?X =>
  refine (pure_declare_span N l rf A sc t x r env k vs M n P X _ _ _ _ _); [vm_compute; reflexivity | vm_compute; reflexivity | ..] end.
(* The empty, unallocated buffer has no backing object. The caller
   need not provide an object at any distinguished address. *)
Definition fact_argument (allow : Prop) M r vs :=
  shows M r vs \/ (allow /\ vs = [] /\ r = RVal null_span).

Lemma fact_argument_extends : forall allow M M' r vs,
  fact_argument allow M r vs -> extends M M' -> fact_argument allow M' r vs.
Proof.
  intros allow M M' r vs [Sh|Empty] X.
  - left. eapply shows_extends; eauto.
  - now right.
Qed.

Definition fact_origin M sp v :=
  fetch M sp = Some v \/ (sp = null_origin /\ v = VUnit).
Definition fact_window (allow : Prop) sp v u before vs after :=
  v = VVec u (window before vs after) \/
  (allow /\ sp = null_origin /\ before = [] /\ vs = []).

Lemma origin_below : forall M n sp v, below n M -> 0 < n -> fact_origin M sp v -> root sp < n.
Proof.
  intros M n sp v B Pos [F|[-> _]]; [exact (fetch_root_below _ _ _ _ B F)|exact Pos].
Qed.

Lemma pure_declare_facts : forall allow N layout refuse A sc t x r env (k : environment -> exec A) vs M n P X,
  resolved N sc t = Some RSpan -> is_reference t = false -> below n M -> fact_argument allow M r vs ->
  (forall M' n' sp u before after v, below n' M' -> n <= n' -> extends M M' ->
     fact_origin M' sp v -> fact_window allow sp v u before vs after ->
     pure (k ((x, BObj RSpan (at_cell n')) :: env))
       ((n', Cell 0 (VSpan sp (List.length before) (List.length vs))) :: M') (S n') P X) ->
  pure (@declare N layout refuse A sc t x r env k) M n P X.
Proof.
  intros allow N layout refuse A sc t x r env k vs M n P X R I B [Sh|[Ok [-> ->]]] K.
  - eapply pure_declare_span; [exact R|exact I|exact B|exact Sh|].
    intros M' n' sp f u before after Bound Later Ext Read <-.
    eapply K; [exact Bound|exact Later|exact Ext|left; exact Read|now left].
  - unfold declare. rewrite R, I. unfold pure.
    apply wp_chain_ret.
    apply pure_cell_at. exact (K M n null_origin RUnit [] [] VUnit B (le_n _) (extends_refl _) (or_intror (conj eq_refl eq_refl))
      (or_intror (conj Ok (conj eq_refl (conj eq_refl eq_refl))))).
Qed.

Lemma wp_fact_each : forall (I : nat -> state -> Prop) M0 c g sp t before vs after v body Q E s,
  lookup c (memory s) = Some (Cell g (VSpan sp (List.length before) (List.length vs))) ->
  fact_origin M0 sp v -> fact_window True sp v t before vs after -> extends M0 (memory s) -> I 0 s ->
  (forall i x q s', nth_error vs i = Some x -> fetch M0 q = Some x -> root q = root sp -> I i s' ->
     wp (body q) (fun u (k : control) => match k with
       | CBreak => Q u CNext | CReturn r => Q u (CReturn r) | CNext | CContinue => I (S i) u end) E s') ->
  (forall s', I (List.length vs) s' -> Q s' CNext) ->
  wp (ps <- elements (RLoc (at_cell c)); for_each ps body) Q E s.
Proof.
  intros I M0 c g sp t before vs after v body Q E s L F [->|[_ [-> [-> ->]]]] X Start Step Done.
  - destruct F as [F|[_ Bad]]; [eapply wp_span_each; eassumption|discriminate].
  - apply wp_chain. unfold elements. apply wp_chain.
    eapply wp_load; [exact (fetch_cell _ _ _ _ L)|reflexivity|]. apply wp_chain.
    eapply wp_part_at; [exact L|reflexivity|]. apply wp_ret, wp_ret, Done, Start.
Qed.

(* The five parameters of arithmetic_system are a reference, a span,
   two references and another span. *)
Lemma pure_fact_params : forall allow N l rf A sc t1 x1 t2 x2 t3 x3 t4 x4 t5 x5 a b c d e (K : environment -> exec A)
    u1 u3 u4 v1 vs2 v3 v4 vs5 M n P X,
  resolved N sc t1 = Some u1 -> is_reference t1 = true -> resolved N sc t2 = Some RSpan -> is_reference t2 = false ->
  resolved N sc t3 = Some u3 -> is_reference t3 = true -> resolved N sc t4 = Some u4 -> is_reference t4 = true ->
  resolved N sc t5 = Some RSpan -> is_reference t5 = false ->
  below n M -> gives M a v1 -> initialize rf l u1 v1 = ret v1 -> has_type u1 v1 = true -> fact_argument allow M b vs2 ->
  gives M c v3 -> initialize rf l u3 v3 = ret v3 -> has_type u3 v3 = true ->
  gives M d v4 -> initialize rf l u4 v4 = ret v4 -> has_type u4 v4 = true -> shows M e vs5 ->
  (forall M' pa nb pF tF bF aF vf pc pd ne pG tG bG aG, below ne M' -> n <= nb -> nb < ne -> extends M M' ->
     fetch M' pa = Some v1 -> fetch M' (at_cell nb) = Some (VSpan pF (List.length bF) (List.length vs2)) ->
     fact_origin M' pF vf -> fact_window allow pF vf tF bF vs2 aF ->
     fetch M' pc = Some v3 -> fetch M' pd = Some v4 ->
     fetch M' pG = Some (VVec tG (window bG vs5 aG)) ->
     pure (K [(x5, BObj RSpan (at_cell ne)); (x4, BRef u4 pd); (x3, BRef u3 pc); (x2, BObj RSpan (at_cell nb)); (x1, BRef u1 pa)])
       ((ne, Cell 0 (VSpan pG (List.length bG) (List.length vs5))) :: M') (S ne) P X) ->
  pure (@declare N l rf A sc t1 x1 a [] (fun e1 => @declare N l rf A sc t2 x2 b e1 (fun e2 =>
        @declare N l rf A sc t3 x3 c e2 (fun e3 => @declare N l rf A sc t4 x4 d e3 (fun e4 =>
        @declare N l rf A sc t5 x5 e e4 (fun e5 => K e5)))))) M n P X.
Proof.
  intros allow N l rf A sc t1 x1 t2 x2 t3 x3 t4 x4 t5 x5 a b c d e K u1 u3 u4 v1 vs2 v3 v4 vs5 M n P X
    R1 I1 R2 I2 R3 I3 R4 I4 R5 I5 B Ga In1 T1 Sb Gc In3 T3 Gd In4 T4 Se H.
  eapply pure_declare_ref; [exact R1 | exact I1 | exact B | exact Ga | exact In1 | exact T1 |].
  intros M1 pa n1 B1 L1 X1 Fa.
  eapply pure_declare_facts; [exact R2 | exact I2 | exact B1 | eapply fact_argument_extends; [exact Sb | exact X1] |].
  intros M2 nb pF tF bF aF vf B2 L2 X2 FF Win.
  set (C := (nb, Cell 0 (VSpan pF (List.length bF) (List.length vs2)))).
  assert (B2' : below (S nb) (C :: M2)) by (apply below_cons; [eapply below_later; [exact B2 | lia] | lia]).
  assert (X2' : extends M2 (C :: M2)) by (eapply extends_cons; [apply extends_refl | exact B2 | lia]).
  assert (X0 : extends M (C :: M2)) by (eapply extends_trans; [exact X1|]; eapply extends_trans; [exact X2 | exact X2']).
  eapply pure_declare_ref; [exact R3 | exact I3 | exact B2' | eapply gives_extends; [exact Gc | exact X0] | exact In3 | exact T3 |].
  intros M3 pc n3 B3 L3 X3 Fc.
  eapply pure_declare_ref; [exact R4 | exact I4 | exact B3 | eapply gives_extends; [exact Gd | eapply extends_trans; [exact X0 | exact X3]] | exact In4 | exact T4 |].
  intros M4 pd n4 B4 L4 X4 Fd.
  eapply pure_declare_span; [exact R5 | exact I5 | exact B4 | eapply shows_extends; [exact Se | eapply extends_trans; [exact X0|]; eapply extends_trans; [exact X3 | exact X4]] |].
  intros M5 ne pG fG tG bG aG B5 L5 X5 FG LG. subst fG.
  assert (X35 : extends M3 M5) by (eapply extends_trans; [exact X4 | exact X5]).
  assert (XC5 : extends (C :: M2) M5) by (eapply extends_trans; [exact X3 | exact X35]).
  assert (Fb : fetch M5 (at_cell nb) = Some (VSpan pF (List.length bF) (List.length vs2)))
    by (eapply fetch_extends; [|exact XC5]; unfold C, at_cell; rewrite fetch_here; reflexivity).
  pose proof (fetch_root_below _ _ _ _ B5 Fb) as Rb. cbn [root at_cell] in Rb.
  assert (X05 : extends M M5) by (eapply extends_trans; [exact X0 | exact XC5]).
  assert (Fa5 : fetch M5 pa = Some v1)
    by (eapply fetch_extends; [exact Fa|]; eapply extends_trans; [exact X2|]; eapply extends_trans; [exact X2' | exact XC5]).
  assert (FF5 : fact_origin M5 pF vf).
  { destruct FF as [FF|Empty]; [left|now right].
    eapply fetch_extends; [|exact XC5]; eapply fetch_extends; [exact FF | exact X2']. }
  assert (Fc5 : fetch M5 pc = Some v3) by (eapply fetch_extends; [exact Fc | exact X35]).
  assert (Fd5 : fetch M5 pd = Some v4) by (eapply fetch_extends; [exact Fd | exact X5]).
  apply (H M5 pa nb pF tF bF aF vf pc pd ne pG tG bG aG); first [assumption | lia].
Qed.
Lemma pure_params : forall N l rf A sc t1 x1 t2 x2 t3 x3 t4 x4 t5 x5 a b c d e (K : environment -> exec A)
    u1 u3 u4 v1 vs2 v3 v4 vs5 M n P X,
  resolved N sc t1 = Some u1 -> is_reference t1 = true -> resolved N sc t2 = Some RSpan -> is_reference t2 = false ->
  resolved N sc t3 = Some u3 -> is_reference t3 = true -> resolved N sc t4 = Some u4 -> is_reference t4 = true ->
  resolved N sc t5 = Some RSpan -> is_reference t5 = false ->
  below n M -> gives M a v1 -> initialize rf l u1 v1 = ret v1 -> has_type u1 v1 = true -> shows M b vs2 ->
  gives M c v3 -> initialize rf l u3 v3 = ret v3 -> has_type u3 v3 = true ->
  gives M d v4 -> initialize rf l u4 v4 = ret v4 -> has_type u4 v4 = true -> shows M e vs5 ->
  (forall M' pa nb pF tF bF aF pc pd ne pG tG bG aG, below ne M' -> n <= nb -> nb < ne -> extends M M' ->
     fetch M' pa = Some v1 -> fetch M' (at_cell nb) = Some (VSpan pF (List.length bF) (List.length vs2)) ->
     fetch M' pF = Some (VVec tF (window bF vs2 aF)) -> fetch M' pc = Some v3 -> fetch M' pd = Some v4 ->
     fetch M' pG = Some (VVec tG (window bG vs5 aG)) ->
     pure (K [(x5, BObj RSpan (at_cell ne)); (x4, BRef u4 pd); (x3, BRef u3 pc); (x2, BObj RSpan (at_cell nb)); (x1, BRef u1 pa)])
       ((ne, Cell 0 (VSpan pG (List.length bG) (List.length vs5))) :: M') (S ne) P X) ->
  pure (@declare N l rf A sc t1 x1 a [] (fun e1 => @declare N l rf A sc t2 x2 b e1 (fun e2 =>
        @declare N l rf A sc t3 x3 c e2 (fun e3 => @declare N l rf A sc t4 x4 d e3 (fun e4 =>
        @declare N l rf A sc t5 x5 e e4 (fun e5 => K e5)))))) M n P X.
Proof.
  intros N l rf A sc t1 x1 t2 x2 t3 x3 t4 x4 t5 x5 a b c d e K u1 u3 u4 v1 vs2 v3 v4 vs5 M n P X
    R1 I1 R2 I2 R3 I3 R4 I4 R5 I5 B Ga In1 T1 Sb Gc In3 T3 Gd In4 T4 Se H.
  eapply (pure_fact_params False N l rf A sc t1 x1 t2 x2 t3 x3 t4 x4 t5 x5 a b c d e K
    u1 u3 u4 v1 vs2 v3 v4 vs5 M n P X); try assumption; [now left|].
  intros M' pa nb pF tF bF aF v pc pd ne pG tG bG aG B' L R X' Fa Fb FF [->|[Bad _]] Fc Fd FG;
    [destruct FF as [FF|[_ Bad]]; [eapply H; eassumption|discriminate]|contradiction].
Qed.

Ltac enter_arguments v1 vs2 v3 v4 vs5 := lazymatch goal with
  |- pure (@declare ?N ?l ?rf ?A ?sc ?t1 ?x1 ?a [] (fun e1 => @declare _ _ _ _ _ ?t2 ?x2 ?b e1 (fun e2 =>
        @declare _ _ _ _ _ ?t3 ?x3 ?c e2 (fun e3 => @declare _ _ _ _ _ ?t4 ?x4 ?d e3 (fun e4 =>
        @declare _ _ _ _ _ ?t5 ?x5 ?e e4 (fun e5 => @?K e5)))))) ?M ?n ?P ?X =>
  let o1 := eval vm_compute in (resolved N sc t1) in let o3 := eval vm_compute in (resolved N sc t3) in
  let o4 := eval vm_compute in (resolved N sc t4) in
  lazymatch o1 with Some ?u1 => lazymatch o3 with Some ?u3 => lazymatch o4 with Some ?u4 =>
  refine (pure_fact_params True N l rf A sc t1 x1 t2 x2 t3 x3 t4 x4 t5 x5 a b c d e K u1 u3 u4 v1 vs2 v3 v4 vs5 M n P X
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);
  [vm_compute; reflexivity .. | | | | | | | | | | | | | ] end end end end.
(* The only direct shows premise in arithmetic_system_refines concerns
   the facts. All other premises and the result are unchanged. *)
Definition arithmetic_with_empty : Prop :=
  ltac:(let T := eval unfold arithmetic_system_refines in arithmetic_system_refines in
        let F := eval pattern shows in T in
        lazymatch F with ?P _ => exact (P (fact_argument True)) end).


(* Keep the captured fact loop, the goal branch and all parameter
   bindings. Factor out admission and the two Builder entries. *)
Declare Reduction residual_system := lazy -[
  kernel ret undefined diverge raise chain catching quiet with_cell destroying acquire load peek store part read located
  copy obtain moved_from initialize into bind_reference store_converted assign_from truthy equality binary compound prefix_unary cast pointee
  subscript holds get_if get_alternative visit_instances map_emplace map_find map_erase map_subscript call_method observe to_string
  make_unique make_shared ordering bit_width limit_max extremum overflowing swap merge repeat for_each elements members_of
  then_ anchor run_groups select_default switch recursive kernel_layout coerce blank fresh has_type
  field_access member truth dereference arrow index_any call_member finish with_order construct
  by_order map_compare compared_find compared_emplace natural_order
  VBool VSize enc_ty enc_of_term enc_of_prop op_number fop_number sign_number fmt_number declare range_over spanned NativeCxxOperands.among NativeCxxOperands.watched].

Definition translation_program (E : NativeCxxPlatform.platform) :
    method -> method -> method -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d e =>
          kernel_body E (kernel E) (here "arithmetic_system" 0) [a;b;c;d;e]) in
        let body := eval residual_system in src in
        let gate := constr:(kernel E (here "admit_arithmetic_equality" 0)) in
        let fact := constr:(call_member (kernel E) C_Builder (here "Builder::fact" 0)) in
        let refute := constr:(call_member (kernel E) C_Builder (here "Builder::refuted" 0)) in
        let lifted := eval pattern gate, fact, refute in body in
        lazymatch lifted with ?f _ _ _ =>
          exact (fun admission add negate => f admission
            (call_member (fun _ => add) C_Builder (here "Builder::fact" 0))
            (call_member (fun _ => negate) C_Builder (here "Builder::refuted" 0))) end).

Definition translation_dispatch E admit_eq add negate (args : list rv) :=
  match args with
  | [a;b;c;d;e] => translation_program E admit_eq add negate a b c d e
  | _ => undefined
  end.

Definition system_dispatch E admit_eq := translation_dispatch E admit_eq
  (kernel E (here "Builder::fact" 0)) (kernel E (here "Builder::refuted" 0)).

Definition admission_contract (admission : NativeCxxPlatform.platform -> list rv -> exec rv) :=
  forall refuse pa pb pc pd ds G P L M n,
  below n M -> context_at M (RLoc pa) ds -> span_argument M pb G -> fetch M pc = Some (enc_of_prop P) -> prop_fits P ->
  limits_at M (RLoc pd) L ->
  pure (admission refuse [RLoc pa; pb; RLoc pc; RLoc pd]) M n
    (fun res => (res = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ admitted P) \/
                (exists v, res = RVal (VExp RUnit (RClass C_CoreError) false v) /\ core_error v)) only_allocation.

Definition translation_with (admission add negate : NativeCxxPlatform.platform -> method) : Prop :=
  forall refuse a b c d e ds Fs P L G M n,
  below n M -> context_at M a ds -> fact_argument True M b (map enc_of_prop Fs) -> gives M c (enc_of_prop P) ->
  limits_at M d L -> locals_at M e G -> fits_size (List.length Fs) -> every prop_fits Fs -> prop_fits P ->
  pure (translation_dispatch refuse (admission refuse) (add refuse) (negate refuse) [a; b; c; d; e]) M n
    (fun r => (exists s v, r = RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) true v) /\ system_object (canonical_system s) v /\
                 system_fits (canonical_system s) /\
                 exists l, forall l', (l <= l')%nat ->
                   arithmetic_system_at (signature_of ds) (body_of ds) G (S (max_term_depth L)) l' Fs P = Some s) \/
              (exists v, r = RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) false v) /\ core_error v))
    (fun e => only_allocation e \/ e = SubstitutionFailure).

Definition system_with admission := translation_with admission
  (fun E => kernel E (here "Builder::fact" 0)) (fun E => kernel E (here "Builder::refuted" 0)).

Definition translates ds L G (call : method) (run : nat -> Linear.state -> prop -> option Linear.state) :=
  forall N n c0 r St a P,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_prop P) -> apart c0 a -> prop_fits P ->
  wp (call [RLoc (at_cell c0);a])
    (ends_well ds L G N n c0 r RUnit (fun v St' => v = VUnit /\ eventually (fun l => run l St P) St'))
    (ends_badly N n c0 r) (State N n).

Lemma original_system_dispatch : forall E a b c d e,
  system_dispatch E (kernel E (here "admit_arithmetic_equality" 0)) [a;b;c;d;e] =
  kernel_body E (kernel E) (here "arithmetic_system" 0) [a;b;c;d;e].
Proof.
  reflexivity.
Qed.

(* The model reads the variable count. A native caller also needs to
   account for the stored objects, including the terms in the variables. *)
Definition emitted_system s v :=
  system_object s v /\ exists vs hints,
    List.length vs = List.length hints /\
    v = enc_system (enc_vars vs hints) (constraints s) (disjunctions s).

Lemma emitted_by_take : forall St hints, List.length hints = List.length (svars St) ->
  emitted_system (canonical_system (system_of St))
    (enc_system (enc_vars (svars St) hints) (map canonical (scons St)) (map canonical_pair (sdisj St))).
Proof.
  intros * Length. split; [now apply take_object|].
  exists (svars St),hints. exact (conj (eq_sym Length) eq_refl).
Qed.

Definition translation_emits (admission add negate : NativeCxxPlatform.platform -> method) : Prop :=
  ltac:(let T := eval unfold translation_with in (translation_with admission add negate) in
        let lifted := eval pattern system_object in T in
        lazymatch lifted with ?P _ => exact (P emitted_system) end).

Definition arithmetic_emits : Prop :=
  ltac:(let T := eval unfold arithmetic_with_empty in arithmetic_with_empty in
        let lifted := eval pattern system_object in T in
        lazymatch lifted with ?P _ => exact (P emitted_system) end).

Section Main.
Hypothesis type_of_ok : type_of_refines.
Hypothesis normal_ok : normalize_refines.
Hypothesis value_ok : forall ds L G refuse r, value_at_level ds L G refuse r.
Hypothesis truth_ok : forall ds L G, truth_refines ds L G.

Lemma translation_emits_from_calls : forall admission add negate, admission_contract admission ->
  (forall ds L G E, translates ds L G (add E)
    (Linear.fact (signature_of ds) (body_of ds) G (S (max_term_depth L)))) ->
  (forall ds L G E, translates ds L G (negate E)
    (Linear.refuted (signature_of ds) (body_of ds) G (S (max_term_depth L)))) ->
  translation_emits admission add negate.
Proof using Type.
  intros admission add negate Gate Add Negate.
  intros refuse a b c d e ds Fs P L G M0 n0 B0 Ca Sb Pc Ld Le FsS FsF PF.
  destruct Ca as (Cf & rv & Ga). destruct Ld as (Lf & Gd). destruct Le as (Gs & Gf & Se).
  cbv beta iota delta [translation_dispatch translation_program].
  enter_arguments (enc_context ds rv) (map enc_of_prop Fs) (enc_of_prop P) (enc_limits L) (map enc_ty (rev G));
    [exact B0 | exact Ga | apply initialize_object | cbn; first [reflexivity | apply Pos.eqb_refl] | exact Sb
    | exact Pc | unfold enc_of_prop, enc_prop; apply initialize_object | unfold enc_of_prop, enc_prop; cbn; first [reflexivity | apply Pos.eqb_refl]
    | exact Gd | apply initialize_object | cbn; first [reflexivity | apply Pos.eqb_refl] | exact Se | ].
  intros M pa nb pF tF bF aF vf pc pd n pG tG bG aG B Lnb Rb X0 Fa Fb FF Win Pc' Fd FG. cbv beta.
  clear Pc Ga Gd Sb Se. rename Pc' into Pc. destruct (lookup_of_fetch _ _ _ Fb) as (gb & Lkb).
  pose proof (fetch_root_below _ _ _ _ B Fa). pose proof (fetch_root_below _ _ _ _ B Fd).
  pose proof (fetch_root_below _ _ _ _ B Pc). pose proof (origin_below _ _ _ _ B ltac:(lia) FF). pose proof (fetch_root_below _ _ _ _ B FG).
  run_body. fold (at_cell nb). fold (at_cell n).
  rewrite length_map, length_rev in *.
  pose proof (origin_below _ _ _ _ B ltac:(lia) FF). pose proof (fetch_root_below _ _ _ _ B FG).
  pose proof Lf as (Ls1 & Ls2 & Ls3 & Ls4 & Ls5 & Ls6). unfold fits_size, fits_index, fits_word in *.
  Ltac sizes := match goal with |- (_ <= _ <= _)%Z => lia end.
  Ltac goes := repeat progress (go; try sizes).
  goes.
  Ltac split_ltb := match goal with |- wp (if (?x <? ?y)%Z then _ else _) _ _ _ => destruct (Z.ltb_spec x y) end.
  Ltac ends := first
    [ uncaught_storage; leave; cbv beta; left; reflexivity
    | leave; cbv beta; right; eexists; split; [reflexivity | unfold core_error; do 2 eexists; refine (conj _ eq_refl); first [lia | eassumption]]
    | leave; cbv beta; left; reflexivity ].
  Ltac split_eqb := match goal with |- wp (if (?x =? ?y)%Z then _ else _) _ _ _ => destruct (Z.eqb_spec x y) end.
  split_ltb.
  all: goes.
  all: try ends.
  all: try split_eqb.
  all: goes.
  all: try ends.
  all: lazymatch goal with |- wp (ps <- elements (RLoc (at_cell ?c)); for_each ps _) _ _ (State ?Ms ?ns) =>
    eapply (wp_fact_each (fun i u => memory u = Ms /\ ns <= next u /\ every admitted (firstn i Fs)) M c _ pF tF bF (map enc_of_prop Fs) aF vf);
    [ cbn [memory]; rewrite length_map; repeat (apply lookup_there; [|lia]); exact Lkb | exact FF | exact Win | cbn [memory]; extends_tac | cbn [memory next]; split; [reflexivity | split; [lia | exact Logic.I]]
    | intros ?i ?x ?q [?Mu ?nu] ?Nx ?Fq ?Rq (?EM & ?Ln & ?Ad); cbn [memory next] in *; subst
    | intros [?Mu ?nu] (?EM & ?Ln & ?Ad); cbn [memory next] in *; subst ] end.
  all: try match goal with Nx : nth_error (map enc_of_prop ?Fs0) ?i = Some ?x |- _ =>
         rewrite nth_error_map in Nx; destruct (nth_error Fs0 i) as [Fi|] eqn:NFi; [|discriminate]; injection Nx as <- end.
  all: try match goal with Fq : fetch ?M0 ?q = Some (enc_of_prop _), B0 : below _ ?M0 |- _ => pose proof (fetch_root_below _ _ _ _ B0 Fq) end.
  all: goes.
  Ltac admit_call admission Gate ds G L := lazymatch goal with |- wp (admission _ (RLoc ?pa :: ?view :: RLoc ?q :: RLoc ?pd :: nil)) _ _ ?s =>
    eapply wp_pure; [eapply (Gate _ pa view q pd ds G _ L);
      [ cbn [memory next]; below_tac
      | split; [assumption | eexists; cbn [gives memory]; repeat rewrite fetch_there by (cbn [root at_cell]; lia); eassumption]
      | do 5 eexists; split; [reflexivity|];
        split; [reflexivity|]; split; [cbn [memory]; repeat rewrite fetch_there by (cbn [root at_cell]; lia); unfold window in *; eassumption|]; split; assumption
      | cbn [memory]; repeat rewrite fetch_there by (cbn [root at_cell]; lia); eassumption
      | first [eapply every_nth; eassumption | assumption]
      | split; [assumption | cbn [gives memory]; repeat rewrite fetch_there by (cbn [root at_cell]; lia); eassumption] ]
    | let n := fresh "n" in let u := fresh "u" in let L := fresh "L" in let Y := fresh "Y" in intros n u L Y; cbv beta in Y
    | cbv beta; intros ] end.
  all: try admit_call admission Gate ds G L.
  all: try match goal with Y : (_ = RVal _ /\ admitted _) \/ _ |- _ => destruct Y as [(-> & AdF) | (ev & -> & (ke & se & Hke & ->))] end.
  all: goes.
  all: try ends.
  all: try (cbn [memory next]; split; [reflexivity | split; [lia | eapply every_firstn_S; eassumption]]).
  all: try match goal with H : only_allocation ?e |- _ => destruct e; try discriminate H; cbv iota end.
  all: cbv beta iota.
  all: goes.
  all: try ends.
  Ltac load_caller Pc := eapply wp_load; [cbn [memory];
    eapply fetch_member; [repeat rewrite fetch_there by (cbn [root at_cell]; lia); exact Pc | unfold enc_of_prop; cbn [native_of_prop enc_prop enc_prop_node step_get field_get Pos.eqb]; reflexivity]
    | reflexivity | cbv beta iota].
  all: destruct P as [T0 x y|T0 Q|T0 Q|Q R|Q R|Q R|].
  all: load_caller Pc.
  all: goes.
  all: try admit_call admission Gate ds G L.
  all: try match goal with Y : (_ = RVal _ /\ admitted _) \/ _ |- _ => destruct Y as [(-> & AdP) | (ev & -> & (ke & se & Hke & ->))] end.
  all: try match goal with H : only_allocation ?e |- _ => destruct e; try discriminate H; cbv iota end.
  all: cbv beta iota.
  all: goes.
  all: try ends.
  all: try match goal with H : admitted _ |- _ => cbn [admitted] in H; try contradiction end.
  all: try (lazymatch goal with |- wp (kernel _ _ (_ :: RVal (VSpan _ _ _) :: _ :: nil)) _ _ _ => enter end).
  all: goes.
  all: try (lazymatch goal with |- wp (kernel _ _ nil) _ _ _ => enter end).
  all: goes.
  all: lazymatch goal with |- wp (ps <- elements (RLoc (at_cell ?c)); for_each ps _) _ _ (State ((?c0, Cell ?g0 ?b0) :: ?Mb) ?ns) =>
    assert (BA0 : builder_at ((c0, Cell g0 b0) :: Mb) c0 ds L G fuel_bound Linear.empty)
      by (eapply builder_at_new; [cbn [lookup]; rewrite Nat.eqb_refl; reflexivity | ..];
          first [cbn [root]; lia | repeat rewrite fetch_there by (cbn [root]; lia); eassumption | eassumption | reflexivity
                | unfold window in FG; repeat rewrite fetch_there by (cbn [root]; lia); exact FG]);
    eapply (wp_fact_each (fun i u => exists cell St, memory u = (c0, cell) :: Mb /\ ns <= next u /\
              builder_at (memory u) c0 ds L G fuel_bound St /\
              eventually (fun l => Linear.facts (signature_of ds) (body_of ds) G (S (max_term_depth L)) l Linear.empty (firstn i Fs)) St)
              M c _ pF tF bF (map enc_of_prop Fs) aF vf);
    [ cbn [memory]; rewrite length_map; repeat (apply lookup_there; [|lia]); first [cbn [lookup]; rewrite Nat.eqb_refl; reflexivity | exact Lkb]
    | exact FF | exact Win | cbn [memory]; extends_tac
    | cbn [memory next]; do 2 eexists; split; [reflexivity|]; split; [lia|]; split; [exact BA0 | exists 0; intros; reflexivity]
    | intros ?i ?x ?q [?Mu ?nu] ?Nx ?Fq ?Rq (?cell & ?St & ?EM & ?Ln & ?BAi & ?Evi); cbn [memory next] in *; subst
    | intros [?Mu ?nu] (?cell & ?St & ?EM & ?Ln & ?BAi & ?Evi); cbn [memory next] in *; subst ] end.
  all: try match goal with Nx : nth_error (map enc_of_prop ?Fs0) ?i = Some ?x |- _ =>
         rewrite nth_error_map in Nx; destruct (nth_error Fs0 i) as [Fi|] eqn:NFi; [|discriminate]; injection Nx as <- end.
  all: try match goal with Fq : fetch ?M0 ?q = Some (enc_of_prop _), B0 : below _ ?M0 |- _ => pose proof (fetch_root_below _ _ _ _ B0 Fq) end.
  all: try match goal with BAi : builder_at ((?c0, ?cell) :: _) ?c0 _ _ _ _ _ |- _ =>
         is_var cell; let Lk := fresh "Lk" in
         destruct (builder_at_open _ _ _ _ _ _ _ BAi) as (?gb & ?pcb & ?plb & ?lvb & ?varsb & ?vtb & ?xtb & ?dtb & ?rtb & Lk & _);
         cbn [lookup] in Lk; rewrite Nat.eqb_refl in Lk; injection Lk as -> end.
  all: goes.
  all: try match goal with Ad : every admitted (firstn _ ?Fs0) |- _ => rewrite length_map, firstn_all in Ad end.
  Ltac entry_side := first
    [ cbn [memory next]; below_tac | cbn [next]; lia | assumption
    | cbn [gives memory]; repeat rewrite fetch_there by (cbn [root at_cell]; lia); eassumption
    | cbn [memory]; assumption
    | cbn [apart]; lia
    | eapply every_nth; eassumption
    | cbn [admitted]; first [exact Logic.I | assumption] ].
  Ltac entry_call spec := lazymatch goal with |- wp (_ (RLoc (at_cell ?c0) :: RLoc _ :: nil)) _ _ ?s =>
    eapply (wp_method _ _ _ _ _ (memory s) (next s) c0); [eapply spec; entry_side | | |] end.
  all: try entry_call (Add ds L G refuse).
  Ltac after_entry := first
    [ let u := fresh "u" in let Mu := fresh "Mu" in intros ?cell u ?v ?St' Mu ?nu ?BAn ?Gd; destruct u as [?Mm ?nn]; cbn [memory next update] in *;
      rewrite Nat.eqb_refl in Mu; subst
    | let u := fresh "u" in let Mu := fresh "Mu" in intros ?cell u ?v Mu ?nu ?Ce ?Lv; destruct u as [?Mm ?nn]; cbn [memory next update] in *;
      rewrite Nat.eqb_refl in Mu; subst
    | let u := fresh "u" in let Mu := fresh "Mu" in intros ?cell u ?e Mu ?nu ?Oa ?Lv; destruct u as [?Mm ?nn]; cbn [memory next update] in *;
      rewrite Nat.eqb_refl in Mu; subst ].
  all: try (lazymatch goal with |- forall _ : cell, _ => after_entry end).
  all: try match goal with Hc : core_error _ |- _ => destruct Hc as (?kc & ?sc & ?Hkc & ->) end.
  all: goes.
  all: try ends.
  all: try (match goal with Gd : _ = VUnit /\ eventually _ _ |- exists _ _, _ => destruct Gd as [_ Gd];
         do 2 eexists; cbn [memory next]; split; [reflexivity|]; split; [lia|]; split; [eassumption|];
         eapply eventually_facts_step; eassumption end).
  all: try match goal with H : only_allocation ?e |- _ => destruct e; try discriminate H; cbv iota end.
  all: cbv beta iota.
  all: goes.
  all: try ends.
  all: try entry_call (Negate ds L G refuse).
  all: try (lazymatch goal with |- forall _ : cell, _ => after_entry end).
  all: try match goal with Hc : core_error _ |- _ => destruct Hc as (?kc & ?sc & ?Hkc & ->) end.
  all: cbv beta iota.
  all: goes.
  all: try ends.
  all: try match goal with BAi : builder_at ((?c0, ?cell) :: _) ?c0 _ _ _ _ ?Sx |- _ =>
         is_var cell; pose proof (builder_state_fits _ _ _ _ _ _ _ BAi) as SFx; let Lk := fresh "Lk" in
         destruct (builder_at_parts _ _ _ _ _ _ _ BAi) as (?gb & ?pcb & ?plb & ?lvb & ?hintsb & ?vtb & ?xtb & ?dtb & ?rtb & Lk & (?Hlen & _) & _);
         cbn [lookup] in Lk; rewrite Nat.eqb_refl in Lk; injection Lk as -> end.
  all: goes.
  all: try (lazymatch goal with |- wp (kernel _ _ (RLoc (at_cell _) :: nil)) _ _ _ => enter end).
  all: unfold enc_builder in *.
  all: goes.
  all: unfold enc_system.
  all: goes.
  all: try (leave; cbv beta; left; eexists (system_of _), _; split; [reflexivity|];
         split; [apply emitted_by_take; eassumption|]; split; [apply take_fits; eassumption|];
         eapply eventually_system; [eassumption | match goal with Gd : _ = VUnit /\ ?E |- _ => exact (proj2 Gd) end]).
  all: try match goal with H : only_allocation ?e |- _ => destruct e; try discriminate H; cbv iota end.
  all: cbv beta iota.
  all: goes.
  all: try ends.
Qed.

Lemma translation_from_calls : forall admission add negate, admission_contract admission ->
  (forall ds L G E, translates ds L G (add E)
    (Linear.fact (signature_of ds) (body_of ds) G (S (max_term_depth L)))) ->
  (forall ds L G E, translates ds L G (negate E)
    (Linear.refuted (signature_of ds) (body_of ds) G (S (max_term_depth L)))) ->
  translation_with admission add negate.
Proof using Type.
  intros admission add negate Gate Add Negate refuse a b c d e ds Fs P L G M n B C F A D E S T U.
  refine (pure_weaken _ _ _ _ _ _ _ _
    (translation_emits_from_calls admission add negate Gate Add Negate
      refuse a b c d e ds Fs P L G M n B C F A D E S T U) _ (fun _ ex => ex)).
  intros r [(sys & v & Eq & [Shape _] & More)|Fail]; [left|now right].
  exists sys,v. exact (conj Eq (conj Shape More)).
Qed.

Lemma arithmetic_system_dispatch : forall admission, admission_contract admission -> system_with admission.
Proof using normal_ok value_ok truth_ok.
  intros admission Gate. unfold system_with. apply translation_from_calls; [exact Gate| |].
  - intros ds L G E. exact (fact_at ds L G E normal_ok (value_ok ds L G E) (truth_ok ds L G E)).
  - intros ds L G E. exact (refuted_at ds L G E normal_ok (value_ok ds L G E) (truth_ok ds L G E)).
Qed.

Lemma arithmetic_system_emits : arithmetic_emits.
Proof.
  intros refuse a b c d e ds Fs P L G M n B C F A D E S T U.
  apply pure_enter. rewrite <- original_system_dispatch.
  refine (translation_emits_from_calls (fun rf => kernel rf (here "admit_arithmetic_equality" 0))
    (fun rf => kernel rf (here "Builder::fact" 0)) (fun rf => kernel rf (here "Builder::refuted" 0))
    (fun rf => admit_at_given rf type_of_ok) _ _
    refuse a b c d e ds Fs P L G M n B C F A D E S T U).
  - intros ds' L' G' E'. exact (fact_at ds' L' G' E' normal_ok (value_ok ds' L' G' E') (truth_ok ds' L' G' E')).
  - intros ds' L' G' E'. exact (refuted_at ds' L' G' E' normal_ok (value_ok ds' L' G' E') (truth_ok ds' L' G' E')).
Qed.

Lemma arithmetic_system_ranges : arithmetic_with_empty.
Proof.
  intros refuse a b c d e ds Fs P L G M n B C F A D E S T U.
  pose proof (arithmetic_system_dispatch
    (fun rf => kernel rf (here "admit_arithmetic_equality" 0))
    (fun rf => admit_at_given rf type_of_ok) refuse a b c d e ds Fs P L G M n B C F A D E S T U) as Run.
  apply pure_enter. rewrite <- original_system_dispatch. exact Run.
Qed.

Lemma arithmetic_system_holds : arithmetic_system_refines.
Proof.
  intros refuse a b c d e ds Fs P L G M n B C F A D E S T U.
  exact (arithmetic_system_ranges refuse a b c d e ds Fs P L G M n B C (or_introl F) A D E S T U).
Qed.
End Main.
