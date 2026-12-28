From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.
Set Printing Width 150.
Definition pointed (M : heap) (v : value) (p : place) (r : rv) : Prop :=
  exists q, r = RVal (VPtr (Some q)) /\ fetch M q = Some v /\ root q = root p.

(* The proposition of the model that an object of the kernel encodes. *)
Ltac boxed v := lazymatch v with box ?a => a | VObj _ [(_, VUniq (Some ?a))] => a end.
Ltac type_of_value v := lazymatch v with enc_ty ?T => T | enc_type (encode_native_type ?T) => T end.
Ltac term_of_value v := lazymatch v with enc_of_term ?x => x | enc_term (native_of_term ?x) => x end.
Ltac prop_of_value v :=
  lazymatch v with
  | enc_of_prop ?X => X
  | enc_prop (native_of_prop ?X) => X
  | VObj _ [(_, VAlt 5 _)] => constr:(PFalse)
  | VObj _ [(_, VAlt 0 (VObj _ [(_, ?T); (_, ?x); (_, ?y)]))] =>
      let T := type_of_value T in let x := term_of_value x in let y := term_of_value y in constr:(PEq T x y)
  | VObj _ [(_, VAlt 1 (VObj _ [(_, ?T); (_, ?b)]))] =>
      let T := type_of_value T in let B := boxed b in let B := prop_of_value B in constr:(PAll T B)
  | VObj _ [(_, VAlt 6 (VObj _ [(_, ?T); (_, ?b)]))] =>
      let T := type_of_value T in let B := boxed b in let B := prop_of_value B in constr:(PEx T B)
  | VObj _ [(_, VAlt 2 (VObj _ [(_, ?a); (_, ?b)]))] =>
      let A := boxed a in let A := prop_of_value A in let B := boxed b in let B := prop_of_value B in constr:(PImp A B)
  | VObj _ [(_, VAlt 3 (VObj _ [(_, ?a); (_, ?b)]))] =>
      let A := boxed a in let A := prop_of_value A in let B := boxed b in let B := prop_of_value B in constr:(PAnd A B)
  | VObj _ [(_, VAlt 4 (VObj _ [(_, ?a); (_, ?b)]))] =>
      let A := boxed a in let A := prop_of_value A in let B := boxed b in let B := prop_of_value B in constr:(POr A B)
  end.
Ltac value_at r :=
  lazymatch r with
  | RVal ?v => v
  | RLoc ?q =>
      lazymatch goal with
      | _ : fetch _ q = Some ?v |- _ => v
      | |- wp _ _ _ (State ?Mem _) =>
          lazymatch q with at_cell ?k => lazymatch Mem with context [(k, {| generation := _; contents := ?v |})] => v end end
      end
  end.
Ltac evid_of_value v := lazymatch v with enc_evid ?x => x | VObj _ [(_, enc_evid_node ?x)] => x end.
Ltac open_results ::=
  repeat match goal with
  | Y : expects _ _ _ ?r |- _ =>
      let a := fresh "a" in let Ra := fresh "Ra" in let e := fresh "e" in let Ce := fresh "Ce" in
      destruct Y as [(a & -> & Ra) | (e & -> & Ce)]
  | Y : some_text ?r |- _ => let s := fresh "s" in destruct Y as (s & ->)
  | Y : states _ ?r |- _ => let F := fresh "F" in destruct Y as [-> F]
  | Ce : core_error ?e |- _ => let k := fresh "k" in let s := fresh "s" in let Kb := fresh "Kb" in
      destruct Ce as (k & s & Kb & ->)
  | A : ty_fits ?T /\ _ |- _ =>
      let FT := fresh "FT" in let u := fresh "u" in let Eu := fresh "Eu" in let Tu := fresh "Tu" in
      destruct A as (FT & u & Eu & Tu)
  end.
(* Reduce only at the head of the code, so that the rest of it stays shared. *)
Ltac head_reduce :=
  lazymatch goal with
  | |- wp ?m ?Q ?E ?s => let m' := eval lazy head beta iota zeta in m in change (wp m' Q E s)
  | |- _ => lazy head beta iota zeta
  end.
Ltac fstep ::=
  try lazymatch goal with |- wp _ _ _ (State ((?a, ?c) :: ?M) ?k) =>
    lazymatch goal with _ : below _ ((a, c) :: M) |- _ => idtac | _ => let B := fresh "B" in assert (B : below k ((a, c) :: M)) by below_tac end end;
  lazymatch goal with
  | |- wp (chain (ret _) _) _ _ _ => apply wp_chain_ret; head_reduce
  | HK : forall t a, _ -> ?K t a |- ?K _ _ => apply HK; clear HK K; head_reduce
  | |- wp (bind_reference _ _ _ (RLoc _) _) _ _ _ => eapply bound_place; [fetch_tac | right; reflexivity | ]
  | |- wp (bind_reference _ _ _ _ _) (framed_post _ _ _ _ _ _ _) _ _ => bind_framed
  | |- wp (chain (elements (RLoc (at_cell _))) _) _ _ _ => elements_step
  | |- wp (for_each _ _) _ _ _ => elements_step
  | |- wp (call_method _ _ MPopBack (RLoc (at_cell _)) []) _ _ _ =>
      first [eapply wp_pop_locals; [lookup_tac|] | eapply wp_pop_premises; [lookup_tac|]]; rebase
  | |- wp (copy _ _) _ _ _ => first [copy_once | step]
  | |- _ =>
      first
        [ step
        | progress open_results
        | match goal with Y : pointed _ _ _ _ |- _ =>
            let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in destruct Y as (q & -> & F & R); try rebase end
        | match goal with Y : rooted _ _ _ _ |- _ =>
            let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in destruct Y as (q & -> & F & R); try rebase end
        | lazymatch goal with
          | |- context [(map enc_ty (rev ?G) ++ [enc_type (encode_native_type ?T)])%list] =>
              change (enc_type (encode_native_type T)) with (enc_ty T); rewrite locals_push; rebase
          | |- context [(map enc_ty (rev ?G) ++ [VObj ?c [(?f, enc_type_node (?e ?T))]])%list] =>
              change (VObj c [(f, enc_type_node (e T))]) with (enc_ty T); rewrite locals_push; rebase
          | |- context [(map enc_ty (rev ?G) ++ [enc_ty ?T])%list] => rewrite locals_push; rebase
          | |- context [(map enc_assumption (rev ?H) ++ [VObj ?c [(?f1, ?v); (?f2, VInt (KU 64) ?z)]])%list] =>
              let A := prop_of_value v in
              let z' := eval fold (@rev ty) in z in
              let G := lazymatch z' with context [List.length (map enc_ty (rev ?G))] => G end in
              replace z with (Z.of_nat (List.length G))
                by (change z with z'; rewrite length_map, length_rev, Z.mod_small; [reflexivity | numerals; lia]);
              change (VObj c [(f1, v); (f2, VInt (KU 64) (Z.of_nat (List.length G)))]) with (enc_assumption (A, List.length G));
              rewrite premises_push; rebase
          end
        | lazymatch goal with |- context [extend ?g ?p ?st] =>
            let q := eval unfold extend, is_dynamic, at_cell in (extend g p st) in
            let q := eval cbn [root version path List.app] in q in change (extend g p st) with q end
        | lazymatch goal with |- context [NativeTypeAdmission.admit_native_type ?T] =>
            let U := fresh "U" in let AT := fresh "AT" in
            destruct (NativeTypeAdmission.admit_native_type T) as [U|] eqn:AT;
            [ let Tok := fresh "Tok" in apply admitted_raw_type in AT as [-> Tok];
              try (match goal with F : fits_type (encode_native_type U) |- _ => apply ty_fits_iff in F end) | ] end
        | rebase; step
        | fold_members; step ]
  end.
Definition under_case (refuse : platform) (e : native_evid) : Prop :=
  forall ds L G H pc pl pa b c pd depth P N n,
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives N c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel refuse (check_function "check_under" 0)
        [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (framed_post N n pl pa (locals_value G) (premises_value H) (checked_under ds L G H P e))
    (disturbed_post N n pl pa substitution_fails) (State N n).

(* enter for a function of seven parameters. *)
Ltac enter_seven := enter.
(* The recursion of check_under descends on the size of the evidence. *)
Definition under_below (refuse : platform) (j : nat) : Prop :=
  forall ds L G H pc pl pa b c pd depth P e N n, native_evid_size e < j ->
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives N c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel refuse (check_function "check_under" 0)
        [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (fun t r => n <= next t /\ framed N pl pa (locals_value G) (premises_value H) t /\ checked_under ds L G H P e r)
    (fun t x => n <= next t /\ disturbed N pl pa t /\ substitution_fails x)
    (State N n).
Lemma call_under_below : forall refuse j, under_below refuse j ->
  forall ds L G H pc pl pa b c pd depth P e N n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  native_evid_size e < j ->
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives N c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  (forall gl ga m r, n <= m -> checked_under ds L G H P e r ->
     Q (State (update pl (Cell gl (locals_value G)) (update pa (Cell ga (premises_value H)) N)) m) r) ->
  (forall gl vl ga va m x, n <= m -> substitution_fails x ->
     E (State (update pl (Cell gl vl) (update pa (Cell ga va) N)) m) x) ->
  wp (kernel refuse (check_function "check_under" 0)
        [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd; RVal (VInt (KU 32) (Z.of_nat depth))]) Q E (State N n).
Proof.
  intros refuse j V ds L G H pc pl pa b c pd depth P e N n Q E Z S Gb Fb Ab Gc Fc Ac D KQ KE.
  eapply wp_mono; [exact (V ds L G H pc pl pa b c pd depth P e N n Z S Gb Fb Ab Gc Fc Ac D) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.
Lemma validate_at_below : forall refuse j, validate_at refuse -> validate_below refuse j.
Proof. intros refuse j V ds L G H pc pl pa b pd depth P N n _. apply V. Qed.
Ltac under_prefix :=
  intros ds L G H pc pl pa b c pd depth P N n St Gb FP Ab Gc Fc Ac Dp;
  destruct St as (B & [Fds [revision Gx]] & [FL Gd] & Dmax & Npa & [gl Ll] & [ga La] & FG & LG & FH & LH & Ax & Ad);
  assert (pl < n) by (eapply B; eassumption); assert (pa < n) by (eapply B; eassumption);
  pose proof Fc as FCs; cbn [fits_evid] in FCs; repeat match type of FCs with _ /\ _ => let F := fresh "FC" in destruct FCs as [F FCs] end;
  enter_seven; bind_framed; fgo;
  try solve [close_framed; refused_tac | close_disturbed].

Lemma index_value_unsigned : forall b j, index_value (VInt (KU b) (Z.of_nat j)) = Some j.
Proof. intros. cbn [index_value]. rewrite (proj2 (Z.leb_le 0 _)) by lia. rewrite Nat2Z.id. reflexivity. Qed.
Lemma every_nth : forall A (P : A -> Prop) l k x, every P l -> nth_error l k = Some x -> P x.
Proof.
  intros A P l k x E N. apply every_forall in E. rewrite Forall_forall in E. apply E. eapply nth_error_In. exact N.
Qed.
(* The least bound above all those of the checked sub-evidence. *)
Ltac bound_of_checks :=
  let rec go acc :=
    match goal with
    | K : forall l', ?l <= l' -> _ |- _ => lazymatch acc with context [l] => fail | _ => go constr:(l + acc) end
    | _ => acc
    end in go constr:(0).
(* The lemma tables, at types the model has and at types it has not. *)
Definition enc_optional_native (o : option native_prop) : value := VOpt (RClass C_Proposition) (option_map enc_prop o).
Definition undecoded_row_refines (i : positive) : Prop := forall refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_type ts) ->
  fits_index k -> fits_size (List.length ts) -> every fits_type ts -> collect (map type_of_native ts) = None ->
  pure (kernel refuse i [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_native o) /\
       match o with Some Q => fits_prop Q /\ prop_of_native Q = None | None => True end) only_allocation.
Definition float_undecoded_refines : Prop := undecoded_row_refines (float_fact_function "float_row" 0).
Definition int_undecoded_refines : Prop := undecoded_row_refines (int_fact_function "int_row" 0).
Lemma decoded_types : forall ts us, collect (map type_of_native ts) = Some us -> map encode_native_type us = ts.
Proof. intros ts us. apply collect_maps. rewrite Forall_forall. intros T _ U E. exact (encoded_type _ _ E). Qed.
Lemma types_decode : forall us, collect (map type_of_native (map encode_native_type us)) = Some us.
Proof. intros. apply collect_identity. rewrite Forall_forall. intros. apply type_of_encoded. Qed.
Lemma shows_vector : forall M b t vs, gives M b (VVec t vs) -> shows M b vs.
Proof. intros. left. exists t. assumption. Qed.
Lemma shows_types : forall M b t us, gives M b (VVec t (map enc_type (map encode_native_type us))) -> shows M b (map enc_ty us).
Proof. intros M b t us G. left. exists t. rewrite map_map in G. exact G. Qed.
#[export] Hint Extern 1 (shows _ _ (map enc_ty _)) => eapply shows_types; gives_tac : kernel_specs.
#[export] Hint Extern 1 (shows _ _ (map enc_type _)) => eapply shows_vector; gives_tac : kernel_specs.
(* A parameter initialized from a vector sees the current generation, even
   if its extent is zero. No element at index zero needs to be present. *)
Lemma wp_vector_part : forall p t vs (Q : state -> place -> Prop) E s,
  fetch (memory s) p = Some (VVec t vs) ->
  (forall q, fetch (memory s) (Place (root p) (version q) (path p)) = Some (VVec t vs) ->
    Q s q) -> wp (part p (PIdx 0)) Q E s.
Proof.
  intros p t vs Q E s F K. unfold fetch in F.
  destruct (lookup (root p) (memory s)) as [c|] eqn:Lc; [|discriminate].
  destruct (current p c) eqn:C; [|discriminate].
  eapply wp_part_at; [exact Lc|exact C|]. apply K.
  unfold fetch. cbn [root path]. rewrite Lc.
  match goal with |- context [current ?q c] => replace (current q c) with true; [exact F|] end.
  revert C. unfold current. cbn [version extend is_dynamic]. destruct (version p);
    intros C; [exact (eq_sym C)|symmetry; apply Nat.eqb_refl].
Qed.

Lemma shows_view : forall M p t vs, fetch M p = Some (VVec t vs) ->
  shows M (RVal (VSpan p 0 (List.length vs))) vs.
Proof.
  intros M p t vs F. right. exists p,0,t,[],[]. split; [reflexivity|].
  split; [reflexivity|]. cbn [app]. now rewrite app_nil_r.
Qed.

#[export] Hint Extern 0 (shows _ (RVal (VSpan ?p _ _)) _) =>
  match goal with F : fetch _ p = Some (VVec _ _) |- _ =>
    first [exact (shows_view _ _ _ _ F) | rewrite map_map in F; exact (shows_view _ _ _ _ F)] end : kernel_specs.

Ltac row_view :=
  let q := fresh "view" in let F := fresh "View" in
  eapply wp_vector_part; [cbn [memory]; fetch_tac|intros q F; cbn [memory] in F].

Lemma every_types_fit : forall us, every fits_type (map encode_native_type us) -> every ty_fits us.
Proof. induction us as [|T us IH]; cbn [map every]; [tauto|]. rewrite ty_fits_iff. tauto. Qed.
#[export] Hint Extern 2 (every ty_fits _) => apply every_types_fit; fits_tac : kernel_specs.
Lemma fits_size_types : forall us, fits_size (List.length (map encode_native_type us)) -> fits_size (List.length us).
Proof. intros us F. rewrite length_map in F. exact F. Qed.
#[export] Hint Extern 2 (fits_size (List.length _)) => apply fits_size_types; assumption : kernel_specs.
Lemma native_prop_compares_left : forall A Q, fits_prop A -> prop_fits Q ->
  decides (same_value (enc_of_prop Q) (enc_prop A)) (native_of_prop Q = A).
Proof. intros. apply prop_compares; [apply prop_fits_iff; assumption | assumption]. Qed.
#[export] Hint Resolve native_prop_compares_left : comparisons.
Ltac open_results ::=
  repeat match goal with
  | Y : expects _ _ _ ?r |- _ =>
      let a := fresh "a" in let Ra := fresh "Ra" in let e := fresh "e" in let Ce := fresh "Ce" in
      destruct Y as [(a & -> & Ra) | (e & -> & Ce)]
  | Y : some_text ?r |- _ => let s := fresh "s" in destruct Y as (s & ->)
  | Y : states _ ?r |- _ => let F := fresh "F" in destruct Y as [-> F]
  | Y : exists o : option prop, ?r = RVal (enc_optional_prop o) /\ _ |- _ =>
      let o := fresh "o" in let Ro := fresh "Ro" in let Fo := fresh "Fo" in
      destruct Y as (o & -> & Ro); destruct o as [o|]; [destruct Ro as [Fo Ro] | clear Ro];
      cbn [enc_optional_prop option_map]
  | Y : exists o : option native_prop, ?r = RVal (enc_optional_native o) /\ _ |- _ =>
      let o := fresh "o" in let Ro := fresh "Ro" in let Fo := fresh "Fo" in
      destruct Y as (o & -> & Ro); destruct o as [o|]; [destruct Ro as [Fo Ro] | clear Ro];
      cbn [enc_optional_native option_map]
  | Ce : core_error ?e |- _ => let k := fresh "k" in let s := fresh "s" in let Kb := fresh "Kb" in
      destruct Ce as (k & s & Kb & ->)
  | A : ty_fits ?T /\ _ |- _ =>
      let FT := fresh "FT" in let u := fresh "u" in let Eu := fresh "Eu" in let Tu := fresh "Tu" in
      destruct A as (FT & u & Eu & Tu)
  end.
Ltac open_checks :=
  repeat match goal with K : checks _ _ _ _ _ ?k |- _ => let l := fresh "l" in destruct K as [l K] end.
Ltac close_checks :=
  open_checks;
  let s := bound_of_checks in exists s; let l' := fresh "l'" in let Hl := fresh "Hl" in intros l' Hl;
  cbn [chk];
  repeat match goal with K : forall l', ?l <= l' -> chk _ _ _ _ _ _ _ ?e = true |- context [chk _ _ _ _ _ _ _ ?e] =>
    rewrite (K l') by lia end;
  repeat match goal with
  | E : nth_error ?H ?k = Some _ |- context [nth_error ?H ?k] => rewrite E
  | E : valid _ _ ?X = true |- context [valid _ _ ?X] => rewrite E
  | E : type_of _ _ ?u = Some _ |- context [type_of _ _ ?u] => rewrite E
  | E : float_row ?k ?ts = Some _ |- context [float_row ?k ?ts] => rewrite E
  | E : int_row ?k ?ts = Some _ |- context [int_row ?k ?ts] => rewrite E
  end;
  cbn [teq andb]; rewrite ?prop_eqb_refl, ?ty_eqb_refl, ?term_eqb_refl; cbn [andb]; reflexivity.
Ltac close_passed :=
  close_framed; left; split; [eexists; reflexivity|]; eexists; split;
  [ cbn [evid_of_native]; rewrite ?type_of_encoded, ?prop_of_encoded, ?term_of_encoded, ?types_decode;
    repeat match goal with
    | E : prop_of_native ?X = Some _ |- context [prop_of_native ?X] => rewrite E
    | E : term_of_native ?X = Some _ |- context [term_of_native ?X] => rewrite E
    | E : evid_of_native ?X = Some _ |- context [evid_of_native ?X] => rewrite E
    end; reflexivity
  | close_checks ].
Ltac report_undefined := try lazymatch goal with |- wp (fun _ => Some Undefined) _ _ _ => idtac "UNDEF"; try (match goal with H : ?T |- _ => lazymatch type of T with Prop => lazymatch T with context [fetch] => fail | context [lookup] => fail | context [below] => fail | _ => idtac H ":" T; fail end end end) end.
Ltac use_decisions :=
  repeat match goal with D : (?b = true <-> _), E : ?b = true |- _ => apply D in E; clear D end;
  repeat match goal with
  | E : checked_pshift _ _ _ _ = Some _ |- _ => apply checked_pshift_refines in E
  | E : checked_pinst _ _ _ _ = Some _ |- _ => apply checked_pinst_refines in E
  end;
  subst.
(* A run of check_under inside another, at the proposition and evidence that
   its arguments read. *)
(* The fit of a part of a proposition whose encoding fits. *)
Ltac prop_fits_tac :=
  first [ lazymatch goal with |- term_fits _ => apply term_fits_iff; assumption end
        | lazymatch goal with |- ty_fits _ => apply ty_fits_iff; assumption end
        | lazymatch goal with |- prop_fits _ => apply prop_fits_iff; assumption end
        | match goal with F : fits_prop (native_of_prop ?X) |- _ =>
            let F' := fresh "F" in pose proof (proj1 (prop_fits_iff X) F) as F'; cbn [prop_fits] in F' |- *; tauto end ].
#[export] Hint Extern 3 (prop_fits _) => prop_fits_tac : comparisons kernel_specs.
#[export] Hint Extern 3 (ty_fits _) => prop_fits_tac : comparisons kernel_specs.
#[export] Hint Extern 3 (term_fits _) => prop_fits_tac : comparisons kernel_specs.
#[export] Hint Extern 3 (prop_fits _) => prop_fits_tac : copies.
#[export] Hint Extern 3 (fits_prop _) => fits_tac : copies.
Lemma model_prop_copies : forall P, prop_fits P -> copying (enc_of_prop P) = CopyOk.
Proof. intros. apply prop_copies, prop_fits_iff. assumption. Qed.
Lemma model_term_copies : forall t, term_fits t -> copying (enc_of_term t) = CopyOk.
Proof. intros. apply term_copies, term_fits_iff. assumption. Qed.
#[export] Hint Resolve model_prop_copies model_term_copies : copies.
Lemma fetch_reframed : forall pl pa cl ca N p v, fetch N p = Some v -> root p <> pl -> root p <> pa ->
  fetch (update pl cl (update pa ca N)) p = Some v.
Proof. intros. rewrite !fetch_update_away by assumption. assumption. Qed.
(* After a nested check: the facts about the store of the call, in the store
   it returned, written as the goal will be. *)
Ltac reframe :=
  lazymatch goal with |- context [State (update ?pl ?cl (update ?pa ?ca ?N)) _] =>
    repeat match goal with
    | F : fetch ?M0 ?p = Some ?v |- _ => let Nb := base_of N in first [constr_eq M0 N | constr_eq M0 Nb];
        let F' := fresh "F" in
        assert (F' : fetch (update pl cl (update pa ca N)) p = Some v) by
          (apply fetch_reframed; [first [exact F | refine (fetch_extends M0 _ p _ F _); extends_tac] | ..]; cbn [root at_cell member] in *; first [lia | congruence]);
        clear F;
        rewrite ?update_cons in F' by lia;
        rewrite ?update_frames, ?update_frames_premises, ?update_frames_locals, ?update_update in F' by congruence
    | B : below ?k ?M0 |- _ => let Nb := base_of N in first [constr_eq M0 N | constr_eq M0 Nb];
        let B' := fresh "B" in
        assert (B' : below k (update pl cl (update pa ca N))) by (repeat apply below_update; exact B); clear B;
        rewrite ?update_cons in B' by lia;
        rewrite ?update_frames, ?update_frames_premises, ?update_frames_locals, ?update_update in B' by congruence
    end
  end.
Ltac rebase ::=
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
                       first [exact F | refine (fetch_extends M0 _ p _ F _); extends_tac]);
                    clear F
                  | let F' := fresh "F" in assert (F' : fetch Mem p = Some v) by (refine (fetch_extends M0 _ p _ F _); extends_tac); clear F
                  | clear F ]
        end
    | _ => idtac
    end
  | _ => idtac
  end.
Ltac under_ih IH ds L pl pa :=
  lazymatch goal with |- wp (kernel _ _ [_; _; _; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  lazymatch goal with |- wp _ _ _ (State ?N ?k) => let B := fresh "B" in assert (B : below k N) by below_tac end;
  lazymatch goal with |- wp (kernel _ _ [_; _; _; ?b; ?c; _; _]) _ _ _ =>
    let X := value_at b in let X := prop_of_value X in let Y := value_at c in let Y := evid_of_value Y in
    eapply (call_under_below _ _ IH ds L _ _ _ pl pa _ _ _ _ X Y) end; [cbn [native_evid_size] in *; lia | proof_state_tac | gives_tac | first [fits_tac | prop_fits_tac] | away_tac | gives_tac | fits_tac | away_tac | lia | |];
  [ let gl := fresh "gl" in let ga := fresh "ga" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl ga m r Lm V
  | let gl := fresh "gl" in let ga := fresh "ga" in let vl := fresh "vl" in let va := fresh "va" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl ga va m x Lm V ].
Ltac under_call IH ds L pl pa :=
  under_ih IH ds L pl pa;
  [ reframe; fstep; rebase;
    lazymatch goal with V : checked_under _ _ _ _ _ _ ?r |- _ =>
      let w := fresh "w" in let Ew := fresh "Ew" in let k := fresh "k" in let Ek := fresh "Ek" in let K := fresh "K" in
      let v := fresh "v" in let Ev := fresh "Ev" in let Rv := fresh "Rv" in
      destruct V as [[[w Ew] (k & Ek & K)] | (v & Ev & Rv)]; subst r end
  | exc_tac ].
(* Evidence the kernel decoded stands for the model's object from now on. *)
Ltac use_decodes :=
  repeat match goal with
  | E : prop_of_native ?A = Some ?Q |- _ => is_var A; apply encoded_prop in E; subst A
  | E : type_of_native ?T = Some ?U |- _ => is_var T; apply encoded_type in E; subst T
  | E : term_of_native ?t = Some ?u |- _ => is_var t; apply encoded_term in E; subst t
  end;
  repeat match goal with F : fetch _ _ = Some (enc_prop (native_of_prop ?X)) |- _ =>
    change (enc_prop (native_of_prop X)) with (enc_of_prop X) in F end;
  repeat match goal with F : fetch _ _ = Some (enc_term (native_of_term ?X)) |- _ =>
    change (enc_term (native_of_term X)) with (enc_of_term X) in F end.
(* The checker looks into a proposition the evidence restated: its shape. *)
Ltac open_restated :=
  lazymatch goal with |- wp (load (member ?q _)) _ _ _ =>
    match goal with
    | _ : fetch _ q = Some (enc_of_prop ?X) |- _ => is_var X; destruct X; known_members
    | _ : fetch _ q = Some (enc_prop (native_of_prop ?X)) |- _ =>
      is_var X; destruct X; known_members end end.
Ltac close_disturbed ::=
  unfold disturbed_post; cbn [next memory]; split; [lia|]; split;
  [ first [ eapply disturbed_self; lookup_tac | eexists _, _, _, _; reflexivity
          | lazymatch goal with |- disturbed _ ?pl ?pa _ =>
              unfold disturbed; cbn [memory]; rewrite (update_commutes pa pl) by congruence; eexists _, _, _, _; reflexivity end
          | eapply disturbed_locals; lookup_tac | eapply disturbed_premises; [congruence | lookup_tac] ]
  | cbv beta; unfold only_allocation, substitution_fails in *;
    first [reflexivity | assumption | left; assumption | right; assumption | left; reflexivity | right; reflexivity
          | match goal with O : overflows _ ?x |- _ \/ ?x = _ => destruct O as [O | [O _]]; [left | right]; exact O end ] ].
(* A table row that the model cannot read is never the goal, which it can. *)
Ltac close_undecoded :=
  exfalso; match goal with X : prop_of_native (native_of_prop _) = None |- _ => rewrite prop_of_encoded in X; discriminate end.
Ltac advance_under IH VIH ds L H pl pa next_case :=
  use_decodes; fgo; try solve [close_disturbed | close_rejected | use_decisions; close_passed | use_decisions; close_undecoded];
  try (first [ progress use_decodes; next_case IH VIH ds L H pl pa | lazymatch goal with
       | |- wp (kernel _ 321%positive _) _ _ _ => under_call IH ds L pl pa; next_case IH VIH ds L H pl pa
       | |- wp (kernel ?r 320%positive _) _ _ _ => validate_call (VIH r) ds L H pl pa; next_case IH VIH ds L H pl pa
       | |- wp (load (member _ _)) _ _ _ => open_restated; next_case IH VIH ds L H pl pa
       end]).
Ltac stop_under IH VIH ds L H pl pa := idtac.
Ltac under_step IH VIH ds L H pl pa :=
  advance_under IH VIH ds L H pl pa stop_under.
Ltac udrive IH VIH ds L H pl pa :=
  advance_under IH VIH ds L H pl pa udrive.
Lemma native_prop_compares : forall A Q, fits_prop A -> prop_fits Q ->
  decides (same_value (enc_prop A) (enc_of_prop Q)) (A = native_of_prop Q).
Proof. intros. apply prop_compares; [assumption | apply prop_fits_iff; assumption]. Qed.
Lemma model_prop_compares : forall P Q, prop_fits P -> prop_fits Q ->
  decides (same_value (enc_of_prop P) (enc_of_prop Q)) (P = Q).
Proof.
  intros P Q FP FQ. eapply decides_iff; [apply prop_compares; apply prop_fits_iff; assumption|].
  split; [|intros ->; reflexivity]. intros E. apply (f_equal prop_of_native) in E. rewrite !prop_of_encoded in E. congruence.
Qed.
#[export] Hint Resolve any_type_compares native_prop_compares model_prop_compares : comparisons.
Abbreviation proposition_header name nth :=
  ltac:(function_number "kernel/include/cppl/kernel/proposition.hpp" name nth) (only parsing).
Lemma inlined_falsity : inlined (proposition_header "Proposition::falsity" 0). Proof. constructor. Qed.
Lemma inlined_implication : inlined (proposition_header "Proposition::implication" 0). Proof. constructor. Qed.
Lemma inlined_equality : inlined (proposition_header "Proposition::equality" 0). Proof. constructor. Qed.
Lemma inlined_exists : inlined (proposition_header "Proposition::exists" 0). Proof. constructor. Qed.
#[export] Hint Resolve inlined_falsity inlined_implication inlined_equality inlined_exists : inlined_functions.
Ltac proof_state_tac ::=
  unfold proof_state; repeat match goal with |- _ /\ _ => split end;
  first [ below_tac | (split; [assumption | eexists; gives_tac]) | (split; [assumption | gives_tac]) | lia | assumption
        | (eexists; lookup_tac) | (cbn [away]; split; cbn [root at_cell member] in *; first [assumption | congruence | lia])
        | (cbn [every premise_fits fst snd]; repeat split; first [assumption | fits_tac])
        | (cbn [List.length]; rewrite ?length_rev in *; first [assumption | fits_tac]) ].
Ltac validate_ih IH ds L H pl pa ::=
  lazymatch goal with |- wp (kernel _ _ [_; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  let X := lazymatch goal with |- wp (kernel _ _ [_; _; ?b; _; _]) _ _ _ =>
    let v := value_at b in lazymatch v with enc_prop ?X => X | VObj _ [(_, enc_prop_node ?X)] => X end end in
  eapply (call_validate _ (S (native_prop_size X)) (validate_at_below _ _ IH) ds L _ H _ pl pa _ _ _ X); [lia | proof_state_tac | gives_tac | fits_tac | away_tac | lia | |];
  [ let gl := fresh "gl" in let ga := fresh "ga" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl ga m r Lm V
  | let gl := fresh "gl" in let ga := fresh "ga" in let vl := fresh "vl" in let va := fresh "va" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl ga va m x Lm V ].
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
Lemma box_arrow_pointed : forall refuse p v M0 M n,
  fetch M0 p = Some (box v) -> extends M0 M -> below n M ->
  pure (kernel refuse (box_function "Box::operator->" 0) [RLoc p]) M n (pointed M0 v p) only_allocation.
Proof.
  intros refuse p v M0 M n F X B. enter. go.
  all: try lazymatch goal with Y : rooted _ _ _ ?r |- _ => destruct Y as (q & -> & Fq & Rq) end.
  all: go. all: leave; eexists; split; [reflexivity | split; [eassumption | first [assumption | congruence]]].
Qed.
#[export] Hint Resolve box_arrow_pointed | 0 : kernel_specs.
