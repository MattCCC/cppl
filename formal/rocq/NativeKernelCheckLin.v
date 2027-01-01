(* Linear arithmetic in check_under. The loop checks each fact before the
   certificate is run on the system built from exactly that prefix. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear LinearCanonical Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.
(* lia without what it would only walk through: the continuations of the code,
   and the disequalities, on each of which it splits. Only a disequality can
   follow from another one. *)
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.

Lemma lin_part_known : forall M p v st (Q : state -> place -> Prop) E s,
  fetch M p = Some v -> extends M (memory s) ->
  (forall c, lookup (root p) M = Some c -> current p c = true -> path_get (path p) (contents c) = Some v ->
     Q s (extend (generation c) p st)) ->
  wp (part p st) Q E s.
Proof.
  intros M p v st Q E s F X K. unfold fetch in F. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c) eqn:C; [|discriminate].
  apply (wp_part_at p st c); [exact (X _ _ L) | exact C | exact (K c eq_refl C F)].
Qed.
Lemma lin_path_get_app : forall p q v, path_get (p ++ q) v = match path_get p v with Some w => path_get q w | None => None end.
Proof. induction p as [|st p IH]; intros q v; cbn [List.app path_get]; [reflexivity|]. destruct (step_get st v); [apply IH | reflexivity]. Qed.
Lemma lin_fetch_elem : forall M p c t vs i x,
  lookup (root p) M = Some c -> current p c = true -> path_get (path p) (contents c) = Some (VVec t vs) ->
  nth_error vs i = Some x ->
  fetch M (Place (root p) (version (extend (generation c) p (PIdx 0))) (path p ++ [PIdx i])) = Some x.
Proof.
  intros M p c t vs i x L C P N. unfold fetch. cbn [root version path extend is_dynamic]. rewrite L.
  match goal with |- context [current ?q c] => replace (current q c) with true end.
  - rewrite lin_path_get_app, P. cbn [path_get step_get]. rewrite N. reflexivity.
  - revert C. unfold current. cbn [version]. destruct (version p); intros C; [exact (eq_sym C) | symmetry; apply Nat.eqb_refl].
Qed.

(* A loop over a vector that is a part of an object of the caller. *)
Lemma wp_vec_each : forall (I : nat -> state -> Prop) M0 p t vs body Q E s,
  fetch M0 p = Some (VVec t vs) -> extends M0 (memory s) -> I 0 s ->
  (forall i x q s', nth_error vs i = Some x -> fetch M0 q = Some x -> root q = root p -> I i s' ->
     wp (body q) (fun u (k : control) => match k with
       | CBreak => Q u CNext | CReturn r => Q u (CReturn r) | CNext | CContinue => I (S i) u end) E s') ->
  (forall s', I (List.length vs) s' -> Q s' CNext) ->
  wp (ps <- elements (RLoc p); for_each ps body) Q E s.
Proof.
  intros I M0 p t vs body Q E s F X I0 Hb He.
  apply wp_chain. unfold elements. apply wp_chain.
  eapply wp_load; [eapply fetch_extends; [exact F | exact X] | reflexivity |]. cbv beta iota.
  apply wp_chain. eapply lin_part_known; [exact F | exact X |]. intros c' L' C' P'. apply wp_ret.
  eapply (wp_for_each I); [exact I0 | | rewrite length_map, length_seq; exact He].
  intros i q s' N Ii. rewrite nth_error_map, nth_error_seq in N.
  destruct (Nat.ltb_spec i (List.length vs)); [|discriminate]. injection N as <-.
  destruct (nth_error vs i) as [x|] eqn:Nx; [|apply nth_error_None in Nx; lia].
  apply (Hb i x); [exact Nx | | reflexivity | exact Ii].
  eapply lin_fetch_elem; eassumption.
Qed.

(* The facts of linear arithmetic, read and checked one by one. *)
Fixpoint decode_facts (fs : list (native_prop * native_evid)) : option (list (prop * evid certificate)) :=
  match fs with
  | [] => Some []
  | (P, a) :: fs =>
      match prop_of_native P, evid_of_native a, decode_facts fs with
      | Some P, Some a, Some fs => Some ((P, a) :: fs) | _, _, _ => None end
  end.
Lemma evid_of_lin : forall fs k, evid_of_native (NELin fs k) = option_map (fun fs => ELin fs k) (decode_facts fs).
Proof. intros fs k. cbn [evid_of_native]. f_equal. all: induction fs as [|[P a] fs IH]; cbn; try reflexivity; try (rewrite IH; reflexivity). Qed.
Fixpoint facts_check sig nf (lin : list ty -> list prop -> prop -> certificate -> bool) G H (fs : list (prop * evid certificate)) : bool :=
  match fs with
  | [] => true
  | (F, ef) :: fs' => valid sig G F && is_eq F && chk sig nf certificate lin G H F ef && facts_check sig nf lin G H fs'
  end.
Lemma chk_lin : forall sig nf lin G H P fs k,
  chk sig nf certificate lin G H P (ELin fs k) = is_eq_or_false P && facts_check sig nf lin G H fs && lin G (map fst fs) P k.
Proof. intros. cbn [chk]. f_equal. all: try f_equal. all: induction fs as [|[F e] fs IH]; cbn; try reflexivity; try (rewrite IH; reflexivity). Qed.
Definition fact_ok (ds : list definition) (L : core_limits) (G : list ty) (H : list (prop * nat)) (f : native_prop * native_evid) : Prop :=
  exists F e, prop_of_native (fst f) = Some F /\ evid_of_native (snd f) = Some e /\
    valid (signature_of ds) G F = true /\ is_eq F = true /\ checks ds L G H F e.
Lemma facts_ok : forall ds L G H fs, Forall (fact_ok ds L G H) fs ->
  exists mfs, decode_facts fs = Some mfs /\ map fst fs = map native_of_prop (map fst mfs) /\
    exists l, forall l', l <= l' -> facts_check (signature_of ds) (normal_of ds L) (linear_at ds L l') G H mfs = true.
Proof.
  intros ds L G H fs A. induction A as [|[Fn en] fs (F & e & PF & EE & V & Q & l1 & K) _ (mfs & D & M & l2 & K2)].
  - exists []. split; [reflexivity|]. split; [reflexivity|]. exists 0. reflexivity.
  - exists ((F, e) :: mfs). cbn [decode_facts fst snd] in *. rewrite PF, EE, D. split; [reflexivity|].
    split; [cbn [map fst]; apply encoded_prop in PF; congruence|].
    exists (l1 + l2). intros l' Hl. cbn [facts_check]. rewrite V, Q, (K l'), (K2 l') by lia. reflexivity.
Qed.
Lemma lin_checks : forall ds L G H P fs k Fs,
  Forall (fact_ok ds L G H) fs -> map native_of_prop Fs = map fst fs -> is_eq_or_false P = true ->
  (exists l, forall l', l <= l' -> linear_at ds L l' G Fs P k = true) ->
  exists e, evid_of_native (NELin fs k) = Some e /\ checks ds L G H P e.
Proof.
  intros ds L G H P fs k Fs A MF EP (l1 & K1). destruct (facts_ok _ _ _ _ _ A) as (mfs & D & M & l2 & K2).
  assert (Fs = map fst mfs) as ->.
  { rewrite <- MF in M. clear -M. revert mfs M. induction Fs as [|F Fs IH]; intros [|[F' e] mfs] M; cbn in M; try discriminate; try reflexivity.
    injection M as M1 M2. assert (F = F') as -> by (apply (f_equal prop_of_native) in M1; rewrite !prop_of_encoded in M1; congruence). rewrite (IH _ M2). reflexivity. }
  exists (ELin mfs k). rewrite evid_of_lin, D. split; [reflexivity|].
  exists (l1 + l2). intros l' Hl. unfold checks. rewrite chk_lin, EP, (K2 l'), (K1 l') by lia. reflexivity.
Qed.

Lemma lin_fact_size : forall fs k i Fn en, nth_error fs i = Some (Fn, en) -> native_evid_size en < native_evid_size (NELin fs k).
Proof.
  intros fs k. cbn [native_evid_size]. induction fs as [|[F e] fs IH]; intros [|i] Fn en N; cbn in N; try discriminate.
  - injection N as -> ->. lia.
  - specialize (IH i Fn en N). lia.
Qed.

(* The state of the loop over the facts after i of them. *)
Definition lin_inv (ds : list definition) (L : core_limits) (G : list ty) (H : list (prop * nat))
    (fs : list (native_prop * native_evid)) (pl pa : nat) (M2 : heap) (top : heap) (c5 : nat) (t : rty) (n0 i : nat) (s : state) : Prop :=
  exists Fs g gl ga, List.length Fs = i /\ map native_of_prop Fs = map fst (firstn i fs) /\ every prop_fits Fs /\
    Forall (fact_ok ds L G H) (firstn i fs) /\ n0 <= next s /\ below (next s) (memory s) /\
    memory s = (c5, Cell g (VVec t (map enc_of_prop Fs))) :: top ++ update pl (Cell gl (locals_value G)) (update pa (Cell ga (premises_value H)) M2).

(* rebase, also for facts stated on the frames of an earlier step. *)
#[local] Ltac rebase ::=
  rewrite ?update_cons by lia; rewrite ?update_frames, ?update_frames_premises, ?update_frames_locals, ?update_update by congruence;
  lazymatch goal with |- wp _ _ _ (State ?Mem _) =>
    let Mn := base_of Mem in
    lazymatch Mn with
    | update _ _ _ =>
        let Mo := lazymatch Mn with update _ _ (update _ _ ?Mo) => Mo | update _ _ ?Mo => Mo end in
        repeat match goal with
        | Bo : below ?k Mo |- _ => lazymatch goal with _ : below k Mn |- _ => fail | _ => idtac end;
            assert (below k Mn) by (repeat apply below_update; exact Bo)
        end;
        repeat match goal with
        | F : fetch ?M0 ?p = Some ?v |- _ =>
            lazymatch M0 with Mn => fail | Mem => fail | _ => idtac end;
            first [ let F' := fresh "F" in
                    assert (F' : fetch Mn p = Some v) by
                      (rewrite !fetch_update_away by (cbn [root at_cell member] in *; first [lia | congruence]);
                       first [exact F | refine (fetch_extends M0 _ p _ F _); extends_tac
                             | lazymatch M0 with update _ _ (update _ _ Mo) =>
                                 rewrite !fetch_update_away in F by (cbn [root at_cell member] in *; first [lia | congruence]); exact F end]);
                    clear F
                  | let F' := fresh "F" in assert (F' : fetch Mem p = Some v) by (refine (fetch_extends M0 _ p _ F _); extends_tac); clear F
                  | clear F ]
        end
    | _ => idtac
    end
  | _ => idtac
  end.

From CppL Require Import NativeKernelCheckTargets NativeKernelChildCases NativeKernelChildDrive.

#[local] Ltac enter_seven ::= enter_checked.
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_frame IH VIH ds L H pl pa next_case.

Section Cases.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Hypothesis arithmetic_system_ok : arithmetic_system_refines.
Hypothesis refutes_ok : refutes_refines.
Let type_of_rule := rule type_of_ok.
Let describe_kind_rule := rule describe_kind_ok.
Let describe_in_context_rule := rule describe_in_context_ok.
Let arithmetic_system_rule := rule arithmetic_system_ok.
Let refutes_rule := rule refutes_ok.
Let validate_ok := validate_spec type_of_ok describe_kind_ok.
#[local] Hint Resolve type_of_rule describe_kind_rule describe_in_context_rule is_supported_type_spec : kernel_specs.
#[local] Hint Resolve arithmetic_system_rule refutes_rule : kernel_specs.
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
#[local] Hint Extern 1 (locals_at _ _ _) => eapply locals_here; [lookup_tac | assumption | assumption] : kernel_specs.
#[local] Hint Extern 1 (context_at _ _ _) => split; [eassumption | eexists; gives_tac] : kernel_specs.
#[local] Hint Extern 1 (limits_at _ _ _) => split; [eassumption | gives_tac] : kernel_specs.

Ltac lin_loop ds L G H fs pl pa :=
  lazymatch goal with
  | |- wp (ps <- elements (RLoc (member ?q ?f)); for_each ps _) _ _
          {| memory := (?c5, {| generation := _; contents := VVec ?t [] |}) :: (?c4, ?C4) :: (?c3, ?C3) :: ?M2; next := ?n0 |} =>
      lazymatch goal with F : fetch ?M1 q = Some (VObj _ ((f, VVec _ _) :: _)) |- _ =>
        eapply (wp_vec_each (lin_inv ds L G H fs pl pa M2 [(c4, C4); (c3, C3)] c5 t n0) M1);
        [ eapply fetch_member; [exact F | reflexivity] | cbn [memory]; extends_tac | | | ] end
  end.

Lemma lin_firstn : forall A (xs : list A) i x, nth_error xs i = Some x -> firstn (S i) xs = firstn i xs ++ [x].
Proof.
  intros A xs. induction xs as [|y ys IH]; intros [|i] x N; cbn in N; try discriminate.
  - injection N as <-. reflexivity.
  - change (y :: firstn (S i) ys = y :: (firstn i ys ++ [x])). f_equal. apply IH, N.
Qed.

Lemma checked_lin : forall refuse child external j, child_cases child j ->
  calls_system external -> calls_checker external ->
  forall fs k, native_evid_size (NELin fs k) <= j -> frame_case (checking_body refuse child external) (NELin fs k).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros refuse child external j IH System Checker fs k Z. under_prefix.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: try (unfold limits_fit, fits_index, fits_word in *; lia).
  all: lin_loop ds L G H fs pl pa.
  (* The loop body: one fact. *)
  all: lazymatch goal with |- forall (_ : nat) (_ : value), _ => idtac | _ => shelve end.
  all: intros i x qf sf Nx Fx Rq (Fs & gf & gl' & ga' & Li & MF & PFs & OKs & Ln & Bs & EM);
     destruct sf as [Ms ns]; cbn [memory next List.app] in *; subst Ms;
     rewrite nth_error_map in Nx; destruct (nth_error fs i) as [[Fn en]|] eqn:Ni; [|discriminate]; injection Nx as <-;
     pose proof (lin_fact_size fs k i Fn en Ni) as Sz; pose proof (every_nth _ _ _ _ _ H19 Ni) as [FFn Fen]; cbn [fst snd] in *.
  all: assert (root qf <> pl /\ root qf <> pa) as [Rql Rqa] by (cbn [root member at_cell] in *; split; congruence).
  all: rebase.
  all: match goal with Fq : fetch ?Mq ?q0 = Some (VObj _ [(?f1, ?a1); (?f2, ?a2)]) |- _ => is_var q0;
         lazymatch a1 with enc_prop _ => idtac end;
         pose proof (fetch_member Mq q0 f1 _ a1 Fq eq_refl);
         pose proof (fetch_member Mq q0 f2 _ a2 Fq eq_refl) end.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: match goal with W : checks _ _ _ _ ?A ?ka |- _ =>
    exists (Fs ++ [A]), (S gf), gl1, ga1;
    split; [rewrite length_app, Li; cbn [List.length]; lia|];
    rewrite (lin_firstn _ _ _ _ Ni); split; [rewrite !map_app, MF; reflexivity|];
    split; [apply every_app; [exact PFs | apply prop_fits_iff; exact FFn]|];
    split; [apply Forall_app; split; [exact OKs|]; constructor; [exists A, ka; cbn [fst snd]; repeat split; first [apply prop_of_encoded | assumption] | constructor]|];
    cbn [memory next]; split; [lia|]; split; [below_tac | rewrite map_app; reflexivity]
  end.
  Optimize Proof.
  Unshelve.
  1,3: exists [], 1; eexists _, _; cbn [memory next map firstn every List.length app];
    split; [reflexivity|]; split; [reflexivity|]; split; [exact I|]; split; [apply Forall_nil|];
    split; [lia|]; split; [below_tac|]; rewrite (update_self pa) by lookup_tac; rewrite (update_self pl) by lookup_tac; reflexivity.
  all: intros [Ms ns] (Fs & gf & gl' & ga' & Li & MF & PFs & OKs & Ln & Bs & EM);
    cbn [memory next List.app] in *; subst Ms;
    rewrite length_map in Li, MF, OKs; rewrite firstn_all in MF, OKs.
  Optimize Heap.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: eapply wp_part_at; [cbn [memory root at_cell]; lookup_tac | reflexivity |].
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: rebase.
  all: lazymatch goal with |- wp (?ext _ _ [_; _; ?b; _; _]) _ _ _ => let X := value_at b in let X := prop_of_value X in
    eapply wp_pure;
    [ eapply (System refuse _ _ _ _ _ ds Fs X L G);
      [ below_tac | split; [assumption | eexists; gives_tac]
      | eapply shows_view; unfold fetch; cbn [memory root at_cell path version lookup current generation contents path_get];
        rewrite !Nat.eqb_refl; reflexivity
      | gives_tac
      | split; [assumption|gives_tac]
      | cbn [root at_cell generation version path]; eapply locals_current_span; [lookup_tac | assumption | assumption]
      | rewrite Li; assumption | exact PFs | first [prop_fits_tac | fits_tac]]
    | intros mSys rSys LSys [(sys & obj & -> & So & Sf & lSys & ADefs) | (vcore & -> & Ce)]
    | intros mSys xSys LSys XS ] end.
  Optimize Proof.
  all: fgo; try solve [close_disturbed | close_rejected].
  all: eapply wp_pure;
    [ eapply (Checker refuse _ _ _ _ obj k L);
      [ below_tac | gives_tac | exact So | exact Sf | gives_tac | fits_tac
      | split; [assumption|gives_tac] ]
    | result_tac; shapes
    | cbv beta; intros ].
  all: fgo; try solve [close_disturbed | close_rejected].
  all: destruct Y as [(wc & -> & Ck) | (text & ->)].
  all: fgo; try solve [close_disturbed | close_rejected].
  Optimize Proof.
  all: close_framed; left; split; [eexists; reflexivity|];
    eapply (lin_checks ds L G H _ fs k Fs); [exact OKs | exact MF | reflexivity | ];
    exists lSys; intros l' Hl; unfold linear_at, lin_ok_at_normal; rewrite (ADefs l' Hl); apply check_certificate_canonical, Ck.
Qed.

Lemma under_lin : forall refuse j, under_below refuse j ->
  forall fs k, native_evid_size (NELin fs k) <= j -> under_case refuse (NELin fs k).
Proof.
  intros refuse j IH fs k Z.
  exact (direct_case refuse _ (checked_lin refuse _ _ j (direct_children _ _ IH)
    arithmetic_system_ok refutes_ok fs k Z)).
Qed.
End Cases.
