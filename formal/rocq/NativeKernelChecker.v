(* The checker of the kernel from its source: check.cpp and the Acceptance of
   check.hpp, run by NativeCxxSemantics. validate_proposition accepts exactly
   the propositions that `valid` accepts, check_under accepts only evidence
   that `chk` accepts, and the public check returns an Acceptance only for the
   proposition it was given, after both. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions NativeKernelEvidence NativeTypeAdmission
  NativeKernelCertificate NativeKernelSizes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Abbreviation acceptance_function name nth :=
  ltac:(function_number "kernel/include/cppl/kernel/check.hpp" name nth) (only parsing).
Abbreviation C_Assumption := ltac:(kernel_symbol "Assumption") (only parsing).
Abbreviation F_proposition := ltac:(kernel_symbol "proposition") (only parsing).
Abbreviation F_binders := ltac:(kernel_symbol "binders") (only parsing).
Abbreviation F_proposition_ := ltac:(kernel_symbol "proposition_") (only parsing).
Abbreviation F_revision_ := ltac:(kernel_symbol "revision_") (only parsing).
Abbreviation F_valid_ := ltac:(kernel_symbol "valid_") (only parsing).

(* The texts of context.cpp, whose source the other components do not cover. *)
Definition describe_kind_refines : Prop :=
  describes (context_function "describe" 0) (VEnum E_CoreErrorKind) (fun _ => True).
Definition describe_in_context_refines : Prop := forall refuse a b ds t M n,
  below n M -> context_at M a ds -> gives M b (enc_term t) -> fits_term t ->
  pure (kernel refuse (context_function "describe" 1) [a; b]) M n some_text only_allocation.

(* The proof context: binders outermost first and premises oldest first, as
   the kernel keeps them; the model lists both innermost first. *)
Definition enc_assumption (h : prop * nat) : value :=
  VObj C_Assumption [(F_proposition, enc_of_prop (fst h)); (F_binders, VInt (KU 64) (Z.of_nat (snd h)))].
Definition locals_value (G : list ty) : value := VVec (RClass C_Type) (map enc_ty (rev G)).
Definition premises_value (H : list (prop * nat)) : value := VVec (RClass C_Assumption) (map enc_assumption (rev H)).
Definition premise_fits (h : prop * nat) : Prop := prop_fits (fst h) /\ fits_size (snd h).

(* What the model decides, with the fuels the kernel's limits give. *)
Definition normal_of (ds : list definition) (L : core_limits) : term -> term :=
  norm (signature_of ds) (body_of ds) (S (max_term_depth L)).
Definition linear_at (ds : list definition) (L : core_limits) (l : nat) :=
  lin_ok_at_normal (S (max_term_depth L)) l check_certificate (signature_of ds) (body_of ds).
Definition checks (ds : list definition) (L : core_limits) (G : list ty) (H : list (prop * nat)) (P : prop)
    (k : evid certificate) : Prop :=
  exists l, forall l', l <= l' -> chk (signature_of ds) (normal_of ds L) certificate (linear_at ds L l') G H P k = true.

(* Results. A rejection claims nothing but its shape. *)
Definition rejection (v : value) : Prop :=
  exists k s, (0 <= k < 5)%Z /\ v = VObj C_Rejection [(F_kind, VEnum E_RejectionKind k); (F_detail, VStr s)].
Definition refused (r : rv) : Prop := exists v, r = RVal (VExp RUnit (RClass C_Rejection) false v) /\ rejection v.
Definition passed (r : rv) : Prop := exists w, r = RVal (VExp RUnit (RClass C_Rejection) true w).
Definition validated (ds : list definition) (G : list ty) (P : native_prop) (r : rv) : Prop :=
  (passed r /\ exists Q, prop_of_native P = Some Q /\ valid (signature_of ds) G Q = true) \/ refused r.
Definition checked_under (ds : list definition) (L : core_limits) (G : list ty) (H : list (prop * nat)) (P : prop)
    (e : native_evid) (r : rv) : Prop :=
  (passed r /\ exists k, evid_of_native e = Some k /\ checks ds L G H P k) \/ refused r.

(* The buffers are the only objects the checker changes; a structural change
   moves their generation on, and an exception may leave them changed. *)
Definition away (r : rv) (pl pa : nat) : Prop :=
  match r with RLoc p | RMove p => root p <> pl /\ root p <> pa | RVal _ => True end.
Definition framed (N : heap) (pl pa : nat) (vl va : value) (t : state) : Prop :=
  exists gl ga, memory t = update pl (Cell gl vl) (update pa (Cell ga va) N).
Definition disturbed (N : heap) (pl pa : nat) (t : state) : Prop :=
  exists gl vl ga va, memory t = update pl (Cell gl vl) (update pa (Cell ga va) N).
Definition proof_state (ds : list definition) (L : core_limits) (G : list ty) (H : list (prop * nat))
    (pc pd : rv) (pl pa : nat) (N : heap) (n : nat) : Prop :=
  below n N /\ context_at N pc ds /\ limits_at N pd L /\ (Z.of_nat (max_term_depth L) < 4294967295)%Z /\
  pl <> pa /\ (exists g, lookup pl N = Some (Cell g (locals_value G))) /\
  (exists g, lookup pa N = Some (Cell g (premises_value H))) /\
  every ty_fits G /\ fits_size (List.length G) /\ every premise_fits H /\ fits_size (List.length H) /\
  away pc pl pa /\ away pd pl pa.

Definition validate_at (refuse : platform) : Prop :=
  forall ds L G H pc pl pa b pd depth P N n,
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_prop P) -> fits_prop P -> away b pl pa ->
  (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel refuse (check_function "validate_proposition" 0)
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (fun t r => n <= next t /\ framed N pl pa (locals_value G) (premises_value H) t /\ validated ds G P r)
    (fun t x => n <= next t /\ disturbed N pl pa t /\ only_allocation x)
    (State N n).
(* The same for propositions below a size, the measure of its recursion. *)
Definition validate_below (refuse : platform) (j : nat) : Prop :=
  forall ds L G H pc pl pa b pd depth P N n, native_prop_size P < j ->
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_prop P) -> fits_prop P -> away b pl pa ->
  (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel refuse (check_function "validate_proposition" 0)
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (fun t r => n <= next t /\ framed N pl pa (locals_value G) (premises_value H) t /\ validated ds G P r)
    (fun t x => n <= next t /\ disturbed N pl pa t /\ only_allocation x)
    (State N n).

Definition check_under_at (refuse : platform) : Prop :=
  forall ds L G H pc pl pa b c pd depth P e N n,
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives N c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel refuse (check_function "check_under" 0)
        [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (fun t r => n <= next t /\ framed N pl pa (locals_value G) (premises_value H) t /\ checked_under ds L G H P e r)
    (fun t x => n <= next t /\ disturbed N pl pa t /\ substitution_fails x)
    (State N n).

(* The Acceptance object. *)
Definition acceptance (P : value) (revision : option nat) (b : bool) : value :=
  VObj C_Acceptance [(F_proposition_, P); (F_revision_, VShared revision); (F_valid_, VBool b)].
Definition accepted_object (Q : prop) (revision : option nat) (v : value) : Prop :=
  v = acceptance (enc_of_prop Q) revision true.

(* Frames. *)
Lemma lookup_update_away : forall a c b M, b <> a -> lookup b (update a c M) = lookup b M.
Proof.
  intros a c b M Ne. induction M as [|[x d] M IH]; [reflexivity|]. cbn [update lookup].
  destruct (Nat.eqb_spec a x) as [->|Ax]; cbn [lookup].
  - destruct (Nat.eqb_spec b x); [congruence | reflexivity].
  - destruct (Nat.eqb b x); [reflexivity | exact IH].
Qed.
Lemma fetch_update_away : forall a c p M, root p <> a -> fetch (update a c M) p = fetch M p.
Proof. intros a c p M Ne. unfold fetch. rewrite lookup_update_away by exact Ne. reflexivity. Qed.
Lemma gives_update_away : forall a c r v M pl pa, away r pl pa -> (a = pl \/ a = pa) -> gives M r v -> gives (update a c M) r v.
Proof.
  intros a c [w|p|p] v M pl pa A E G; cbn [gives away] in *; [exact G | | exact G].
  rewrite fetch_update_away; [exact G | destruct A; destruct E; congruence].
Qed.
Lemma lookup_update_here : forall a c M, lookup a (update a c M) = match lookup a M with Some _ => Some c | None => None end.
Proof.
  intros a c M. induction M as [|[x d] M IH]; [reflexivity|]. cbn [update lookup].
  destruct (Nat.eqb_spec a x) as [->|Ax]; cbn [lookup]; [rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb_spec a x); [congruence | exact IH].
Qed.
Lemma lookup_framed : forall pl pa cl ca M, pl <> pa ->
  lookup pl (update pl cl (update pa ca M)) = match lookup pl M with Some _ => Some cl | None => None end /\
  lookup pa (update pl cl (update pa ca M)) = match lookup pa M with Some _ => Some ca | None => None end.
Proof.
  intros pl pa cl ca M Ne. rewrite lookup_update_here, (lookup_update_away pl), lookup_update_here by congruence.
  rewrite lookup_update_away by exact Ne. split; reflexivity.
Qed.
Lemma update_frames : forall pl pa cl ca cl' ca' M, pl <> pa ->
  update pl cl (update pa ca (update pl cl' (update pa ca' M))) = update pl cl (update pa ca M).
Proof. intros. rewrite (update_commutes pa pl) by congruence. rewrite update_update. rewrite update_update. reflexivity. Qed.
Lemma update_frames_premises : forall pl pa ca cl' ca' M, pl <> pa ->
  update pa ca (update pl cl' (update pa ca' M)) = update pl cl' (update pa ca M).
Proof. intros. rewrite (update_commutes pa pl) by congruence. rewrite update_update. reflexivity. Qed.

(* The posts of the buffers' users, relative to the store at the call. *)
Definition framed_post {A} (N : heap) (n pl pa : nat) (vl va : value) (R : A -> Prop) : state -> A -> Prop :=
  fun s a => n <= next s /\ framed N pl pa vl va s /\ R a.
Definition disturbed_post (N : heap) (n pl pa : nat) (X : exception_kind -> Prop) : state -> exception_kind -> Prop :=
  fun s x => n <= next s /\ disturbed N pl pa s /\ X x.

Lemma framed_self : forall N pl pa gl ga vl va, lookup pl N = Some (Cell gl vl) -> lookup pa N = Some (Cell ga va) ->
  forall m, framed N pl pa vl va (State N m).
Proof. intros. exists gl, ga. cbn [memory]. rewrite (update_self pa), (update_self pl); auto. Qed.
Lemma framed_cell : forall A v (k : place -> exec A) (R : A -> Prop) X N n pl pa vl va,
  pl < n -> pa < n ->
  wp (k (at_cell n)) (framed_post ((n, Cell 0 v) :: N) (S n) pl pa vl va R)
    (disturbed_post ((n, Cell 0 v) :: N) (S n) pl pa X) (State ((n, Cell 0 v) :: N) (S n)) ->
  wp (with_cell v k) (framed_post N n pl pa vl va R) (disturbed_post N n pl pa X) (State N n).
Proof.
  intros A v k R X N n pl pa vl va Hl Ha W. unfold framed_post, disturbed_post in *. apply wp_cell.
  eapply wp_mono; [exact W | |].
  - intros [M m] a [Hm [(gl & ga & E) Hr]]. cbn [memory next] in *. subst M.
    rewrite !update_cons by lia. cbn [popping memory next]. split; [reflexivity|].
    split; [lia|]. split; [exists gl, ga; reflexivity | exact Hr].
  - intros [M m] a [Hm [(gl & vl' & ga & va' & E) Hr]]. cbn [memory next] in *. subst M.
    rewrite !update_cons by lia. cbn [popping memory next]. split; [reflexivity|].
    split; [lia|]. split; [exists gl, vl', ga, va'; reflexivity | exact Hr].
Qed.
Lemma framed_reference : forall A refuse layout t r v (k : place -> exec A) (R : A -> Prop) X N n pl pa vl va,
  below n N -> pl < n -> pa < n -> gives N r v -> away r pl pa -> initialize refuse layout t v = ret v ->
  (t = RAny \/ has_type t v = true) ->
  (forall M p m, below m M -> n <= m -> extends N M -> fetch M p = Some v -> root p <> pl -> root p <> pa -> pl < m -> pa < m ->
     wp (k p) (framed_post M m pl pa vl va R) (disturbed_post M m pl pa X) (State M m)) ->
  wp (bind_reference refuse layout t r k) (framed_post N n pl pa vl va R) (disturbed_post N n pl pa X) (State N n).
Proof.
  intros A refuse layout t r v k R X N n pl pa vl va B Hl Ha G Aw I T K. destruct r as [w|p|p]; cbn in G, Aw.
  - subst w. unfold bind_reference. rewrite I. apply wp_chain_ret. apply framed_cell; [exact Hl | exact Ha|].
    apply K.
    + apply below_cons; [eapply below_later; eauto | lia].
    + lia.
    + eapply extends_cons; eauto using extends_refl.
    + apply fetch_here.
    + cbn. lia.
    + cbn. lia.
    + lia.
    + lia.
  - destruct Aw as [A1 A2]. assert (W : wp (k p) (framed_post N n pl pa vl va R) (disturbed_post N n pl pa X) (State N n))
      by (apply K; auto using extends_refl).
    unfold bind_reference. destruct T as [->|T]; [exact W|].
    assert (Hp : wp (chain (peek p) (fun v0 => if has_type t v0 || match v0 with VMoved => true | _ => false end
                                            then k p else undefined)) (framed_post N n pl pa vl va R)
                   (disturbed_post N n pl pa X) (State N n)).
    { apply wp_chain. eapply wp_peek; [exact G|]. rewrite T. exact W. }
    destruct t; try exact Hp; exact W.
  - contradiction.
Qed.
Lemma bound_place : forall A refuse layout t p v (k : place -> exec A) Q E N n,
  fetch N p = Some v -> (t = RAny \/ has_type t v = true) -> wp (k p) Q E (State N n) ->
  wp (bind_reference refuse layout t (RLoc p) k) Q E (State N n).
Proof.
  intros A refuse layout t p v k Q E N n G T W. unfold bind_reference. destruct T as [->|T]; [exact W|].
  assert (Hp : wp (chain (peek p) (fun v0 => if has_type t v0 || match v0 with VMoved => true | _ => false end
                                          then k p else undefined)) Q E (State N n)).
  { apply wp_chain. eapply wp_peek; [exact G|]. rewrite T. exact W. }
  destruct t; try exact Hp; exact W.
Qed.

(* reject. *)
Lemma reject_spec : forall refuse k s M n, below n M ->
  pure (kernel refuse (check_function "reject" 0) [RVal (VEnum E_RejectionKind k); RVal (VStr s)]) M n
    (yields (VUnexpected (VObj C_Rejection [(F_kind, VEnum E_RejectionKind k); (F_detail, VStr s)]))) only_allocation.
Proof. intros refuse k s M n B. enter. go. leave. reflexivity. Qed.
#[export] Hint Resolve reject_spec : kernel_specs.
#[local] Hint Resolve is_supported_type_spec : kernel_specs.

(* A run of validate_proposition or check_under inside another. *)
Lemma call_validate : forall refuse j, validate_below refuse j ->
  forall ds L G H pc pl pa b pd depth P N n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  native_prop_size P < j ->
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_prop P) -> fits_prop P -> away b pl pa ->
  (Z.of_nat depth < 4294967296)%Z ->
  (forall gl ga m r, n <= m -> validated ds G P r ->
     Q (State (update pl (Cell gl (locals_value G)) (update pa (Cell ga (premises_value H)) N)) m) r) ->
  (forall gl vl ga va m x, n <= m -> only_allocation x ->
     E (State (update pl (Cell gl vl) (update pa (Cell ga va) N)) m) x) ->
  wp (kernel refuse (check_function "validate_proposition" 0)
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))]) Q E (State N n).
Proof.
  intros refuse j V ds L G H pc pl pa b pd depth P N n Q E Z S Gb Fb Ab D KQ KE.
  eapply wp_mono; [exact (V ds L G H pc pl pa b pd depth P N n Z S Gb Fb Ab D) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.
Lemma call_under : forall refuse, check_under_at refuse ->
  forall ds L G H pc pl pa b c pd depth P e N n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives N c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  (forall gl ga m r, n <= m -> checked_under ds L G H P e r ->
     Q (State (update pl (Cell gl (locals_value G)) (update pa (Cell ga (premises_value H)) N)) m) r) ->
  (forall gl vl ga va m x, n <= m -> substitution_fails x ->
     E (State (update pl (Cell gl vl) (update pa (Cell ga va) N)) m) x) ->
  wp (kernel refuse (check_function "check_under" 0)
        [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd; RVal (VInt (KU 32) (Z.of_nat depth))]) Q E (State N n).
Proof.
  intros refuse V ds L G H pc pl pa b c pd depth P e N n Q E S Gb Fb Ab Gc Fc Ac D KQ KE.
  eapply wp_mono; [exact (V ds L G H pc pl pa b c pd depth P e N n S Gb Fb Ab Gc Fc Ac D) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.
Lemma disturbed_self : forall N pl pa gl ga vl va m, lookup pl N = Some (Cell gl vl) -> lookup pa N = Some (Cell ga va) ->
  disturbed N pl pa (State N m).
Proof. intros. exists gl, vl, ga, va. cbn [memory]. rewrite (update_self pa), (update_self pl); auto. Qed.

(* What the other components need of the proof context. *)
Lemma locals_here : forall M pl g G, lookup pl M = Some (Cell g (locals_value G)) -> every ty_fits G ->
  fits_size (List.length G) -> locals_at M (RLoc (at_cell pl)) G.
Proof.
  intros M pl g G Lk F S. split; [exact S|]. split; [exact F|]. left. exists (RClass C_Type). cbn [gives].
  eapply fetch_cell. exact Lk.
Qed.
(* A span argument prepared from the live FrameBuffer points at exactly
   this generation, including when G is empty. *)
Lemma locals_current_span : forall M pl g G, lookup pl M = Some (Cell g (locals_value G)) ->
  every ty_fits G -> fits_size (List.length G) ->
  locals_at M (RVal (VSpan (Place pl (Some g) []) 0 (List.length (map enc_ty (rev G))))) G.
Proof.
  intros M pl g G Lk F S. split; [exact S|]. split; [exact F|]. right.
  exists (Place pl (Some g) []), 0, (RClass C_Type), [], [].
  split; [reflexivity|]. split; [reflexivity|]. cbn [List.app]. rewrite app_nil_r.
  unfold fetch. cbn [root]. rewrite Lk. unfold current. cbn [version generation].
  rewrite Nat.eqb_refl. reflexivity.
Qed.

#[export] Hint Extern 1 (locals_at _ (RVal (VSpan _ _ _)) _) =>
  cbn [root at_cell generation version path];
  eapply locals_current_span; [lookup_tac | assumption | assumption] : kernel_specs.

(* The last entry of a buffer goes. *)
Lemma wp_pop_last : forall refuse layout pl g t xs x M n (Q : state -> rv -> Prop) E,
  lookup pl M = Some (Cell g (VVec t (xs ++ [x]))) ->
  Q (State (update pl (Cell (S g) (VVec t xs)) M) n) (RVal VUnit) ->
  wp (call_method refuse layout MPopBack (RLoc (at_cell pl)) []) Q E (State M n).
Proof.
  intros refuse layout pl g t xs x M n Q E Lk K. cbn [call_method located]. apply wp_chain.
  eapply wp_load; [cbn [memory]; eapply fetch_cell; exact Lk | reflexivity |].
  destruct (xs ++ [x])%list as [|y ys] eqn:Ex; [destruct xs; discriminate|].
  apply wp_chain. eapply wp_store.
  - unfold assign. cbn [root at_cell]. rewrite Lk. cbn [current version at_cell path path_set]. rewrite <- Ex, removelast_last.
    reflexivity.
  - apply wp_ret. exact K.
Qed.
Lemma locals_push : forall T G, map enc_ty (rev G) ++ [enc_ty T] = map enc_ty (rev (T :: G)).
Proof. intros. cbn [rev]. rewrite map_app. reflexivity. Qed.
Lemma premises_push : forall h H, map enc_assumption (rev H) ++ [enc_assumption h] = map enc_assumption (rev (h :: H)).
Proof. intros. cbn [rev]. rewrite map_app. reflexivity. Qed.
Lemma locals_last : forall T G, locals_value (T :: G) = VVec (RClass C_Type) (map enc_ty (rev G) ++ [enc_ty T]).
Proof. intros. unfold locals_value. rewrite locals_push. reflexivity. Qed.
Lemma premises_last : forall h H,
  premises_value (h :: H) = VVec (RClass C_Assumption) (map enc_assumption (rev H) ++ [enc_assumption h]).
Proof. intros. unfold premises_value. rewrite premises_push. reflexivity. Qed.
Lemma wp_pop_locals : forall refuse layout pl g T G M n (Q : state -> rv -> Prop) E,
  lookup pl M = Some (Cell g (locals_value (T :: G))) ->
  Q (State (update pl (Cell (S g) (locals_value G)) M) n) (RVal VUnit) ->
  wp (call_method refuse layout MPopBack (RLoc (at_cell pl)) []) Q E (State M n).
Proof. intros. eapply wp_pop_last; [rewrite <- locals_last; eassumption | exact H0]. Qed.
Lemma wp_pop_premises : forall refuse layout pa g h H M n (Q : state -> rv -> Prop) E,
  lookup pa M = Some (Cell g (premises_value (h :: H))) ->
  Q (State (update pa (Cell (S g) (premises_value H)) M) n) (RVal VUnit) ->
  wp (call_method refuse layout MPopBack (RLoc (at_cell pa)) []) Q E (State M n).
Proof. intros. eapply wp_pop_last; [rewrite <- premises_last; eassumption | exact H1]. Qed.

(* A box's object lies in the box's own cell. *)
Abbreviation box_function name nth := ltac:(function_number "kernel/include/cppl/kernel/box.hpp" name nth) (only parsing).
Definition rooted (M : heap) (v : value) (p : place) (r : rv) : Prop :=
  exists q, r = RLoc q /\ fetch M q = Some v /\ root q = root p.
Lemma box_get_rooted : forall refuse p v M0 M n,
  fetch M0 p = Some (box v) -> extends M0 M -> below n M ->
  pure (kernel refuse (box_function "Box::get" 0) [RLoc p]) M n (rooted M0 v p) only_allocation.
Proof.
  intros refuse p v M0 M n F X B. enter. go.
  match goal with R : root ?q = root (member p _) |- returns _ _ _ _ (RLoc ?q) =>
    leave; exists q; split; [reflexivity|]; split; [assumption | rewrite R; reflexivity] end.
Qed.
#[local] Hint Resolve box_get_rooted | 0 : kernel_specs.
Lemma box_star_rooted : forall refuse p v M0 M n,
  fetch M0 p = Some (box v) -> extends M0 M -> below n M ->
  pure (kernel refuse (box_function "Box::operator*" 0) [RLoc p]) M n (rooted M0 v p) only_allocation.
Proof.
  intros refuse p v M0 M n F X B. enter. go.
  all: lazymatch goal with Y : rooted _ _ _ ?r |- _ => destruct Y as (q & -> & Fq & Rq) end. go. leave. eexists; eauto.
Qed.
#[local] Hint Resolve box_star_rooted | 0 : kernel_specs.
Lemma admitted_raw_type : forall T U, NativeTypeAdmission.admit_native_type T = Some U ->
  T = encode_native_type U /\ ty_ok U = true.
Proof.
  intros T U A. pose proof (admitted_native_type_valid _ _ A) as V. apply admitted_native_type_inverse in A. auto.
Qed.

(* Running the checker: the buffers change only by pushes and pops. *)
Lemma update_frames_locals : forall pl pa cl ca cl' M, pl <> pa ->
  update pl cl (update pa ca (update pl cl' M)) = update pl cl (update pa ca M).
Proof. intros. rewrite (update_commutes pa pl) by congruence. rewrite update_update. reflexivity. Qed.
Lemma ty_type_compares : forall U T, ty_fits U -> fits_type T ->
  decides (same_value (enc_ty U) (enc_type T)) (encode_native_type U = T).
Proof. intros. apply type_compares; [apply ty_fits_iff; assumption | assumption]. Qed.
#[local] Hint Resolve ty_type_compares : comparisons.
Lemma framed_locals : forall N pl pa gl ga vl va m, lookup pa N = Some (Cell ga va) ->
  framed N pl pa vl va (State (update pl (Cell gl vl) N) m).
Proof. intros. exists gl, ga. cbn [memory]. rewrite (update_self pa); auto. Qed.
Lemma framed_premises : forall N pl pa gl ga vl va m, pl <> pa -> lookup pl N = Some (Cell gl vl) ->
  framed N pl pa vl va (State (update pa (Cell ga va) N) m).
Proof. intros. exists gl, ga. cbn [memory]. rewrite (update_self pl (Cell gl vl) (update pa _ N)); auto. rewrite lookup_update_away; auto. Qed.
Lemma disturbed_locals : forall N pl pa gl ga vl va m, lookup pa N = Some (Cell ga va) ->
  disturbed N pl pa (State (update pl (Cell gl vl) N) m).
Proof. intros. exists gl, vl, ga, va. cbn [memory]. rewrite (update_self pa); auto. Qed.
Lemma disturbed_premises : forall N pl pa gl ga vl va m, pl <> pa -> lookup pl N = Some (Cell gl vl) ->
  disturbed N pl pa (State (update pa (Cell ga va) N) m).
Proof. intros. exists gl, vl, ga, va. cbn [memory]. rewrite (update_self pl (Cell gl vl) (update pa _ N)); auto. rewrite lookup_update_away; auto. Qed.

Ltac bind_framed :=
  eapply framed_reference; [below_tac | lia | lia | gives_tac | assumption | reflexivity
    | first [right; reflexivity | left; reflexivity] | ];
  let M := fresh "M" in let p := fresh "p" in let m := fresh "m" in let B := fresh "B" in let L := fresh "L" in
  let X := fresh "X" in let F := fresh "F" in let R1 := fresh "R" in let R2 := fresh "R" in
  let H1 := fresh "H" in let H2 := fresh "H" in
  intros M p m B L X F R1 R2 H1 H2;
  repeat match goal with Xe : extends ?N0 M, Lk : lookup ?a ?N0 = Some ?c |- _ =>
    lazymatch goal with _ : lookup a M = Some c |- _ => fail | _ => idtac end; pose proof (Xe a c Lk) end.
Ltac elements_step :=
  lazymatch goal with
  | |- wp (chain (elements (RLoc (at_cell _))) _) _ _ _ => apply wp_chain; unfold elements
  | |- wp (for_each _ _) _ _ _ =>
      lazymatch goal with |- wp (for_each ?ps ?f) ?Q ?E ?s =>
        let ps1 := eval cbn [map seq List.length] in ps in let ps2 := eval unfold extend, is_dynamic in ps1 in
        let ps3 := eval cbn [root version path at_cell List.app] in ps2 in change (wp (for_each ps3 f) Q E s); cbn [for_each] end
  end.
Ltac fold_members :=
  repeat match goal with
  | |- context [Place ?a ?b (?c ++ [PField ?f])%list] =>
      match a with context [?q] => lazymatch type of q with place => is_var q;
        change (Place a b (c ++ [PField f])%list) with (member q f) in * end end
  end.
Ltac base_of M := lazymatch M with (_ :: ?M') => base_of M' | _ => M end.
(* After a buffer changed: the facts about the caller's objects, in the new store. *)
Ltac rebase :=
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
            lazymatch M0 with Mn => fail | _ => idtac end;
            first [ let F' := fresh "F" in
                    assert (F' : fetch Mn p = Some v) by
                      (rewrite !fetch_update_away by (cbn [root at_cell member] in *; first [lia | congruence]);
                       first [exact F | refine (fetch_extends M0 _ p _ F _); extends_tac]);
                    clear F
                  | clear F ]
        end
    | _ => idtac
    end
  | _ => idtac
  end.
Ltac open_results :=
  repeat match goal with
  | Y : expects _ _ _ ?r |- _ =>
      let a := fresh "a" in let Ra := fresh "Ra" in let e := fresh "e" in let Ce := fresh "Ce" in
      destruct Y as [(a & -> & Ra) | (e & -> & Ce)]
  | Y : some_text ?r |- _ => let s := fresh "s" in destruct Y as (s & ->)
  | Ce : core_error ?e |- _ => let k := fresh "k" in let s := fresh "s" in let Kb := fresh "Kb" in
      destruct Ce as (k & s & Kb & ->)
  | A : ty_fits ?T /\ _ |- _ =>
      let FT := fresh "FT" in let u := fresh "u" in let Eu := fresh "Eu" in let Tu := fresh "Tu" in
      destruct A as (FT & u & Eu & Tu)
  end.
Ltac fstep :=
  open_results;
  match goal with Y : rooted _ _ _ _ |- _ =>
    let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in destruct Y as (q & -> & F & R); try rebase | _ => idtac end;
  lazymatch goal with
  | |- wp (bind_reference _ _ _ (RLoc _) _) _ _ _ => eapply bound_place; [fetch_tac | right; reflexivity | ]
  | |- wp (bind_reference _ _ _ _ _) (framed_post _ _ _ _ _ _ _) _ _ => bind_framed
  | |- wp (chain (elements (RLoc (at_cell _))) _) _ _ _ => elements_step
  | |- wp (for_each _ _) _ _ _ => elements_step
  | |- wp (call_method _ _ MPopBack (RLoc (at_cell _)) []) _ _ _ =>
      first [eapply wp_pop_locals; [lookup_tac|] | eapply wp_pop_premises; [lookup_tac|]]; rebase
  | |- context [(map enc_ty (rev ?G) ++ [enc_type (encode_native_type ?T)])%list] =>
      change (enc_type (encode_native_type T)) with (enc_ty T); rewrite locals_push; rebase
  | |- context [(map enc_ty (rev ?G) ++ [VObj ?c [(?f, enc_type_node (?e ?T))]])%list] =>
      change (VObj c [(f, enc_type_node (e T))]) with (enc_ty T); rewrite locals_push; rebase
  | |- wp (part (at_cell _) (PIdx 0)) _ _ _ =>
      eapply wp_part_at; [cbn [root at_cell memory]; lookup_tac | reflexivity
        | cbn [extend is_dynamic root version path at_cell generation List.app]; cbv beta iota ]
  | |- wp (copy _ _) _ _ _ => first [copy_once | step]
  | |- context [extend ?g ?p ?st] =>
      let q := eval unfold extend, is_dynamic, at_cell in (extend g p st) in
      let q := eval cbn [root version path List.app] in q in change (extend g p st) with q
  | |- context [NativeTypeAdmission.admit_native_type ?T] =>
      let U := fresh "U" in let AT := fresh "AT" in
      destruct (NativeTypeAdmission.admit_native_type T) as [U|] eqn:AT;
      [ let Tok := fresh "Tok" in apply admitted_raw_type in AT as [-> Tok];
        try (match goal with F : fits_type (encode_native_type U) |- _ => apply ty_fits_iff in F end) | ]
  | |- _ => first [step | rebase; step | fold_members; step]
  end.
Ltac fgo := repeat (repeat fstep; try (split_if; try (exfalso; congruence))).
Ltac fgo_plain := repeat fstep.
Ltac proof_state_tac :=
  unfold proof_state; repeat match goal with |- _ /\ _ => split end;
  first [ below_tac | (split; [assumption | eexists; gives_tac]) | (split; [assumption | gives_tac]) | lia | assumption
        | (eexists; lookup_tac) | (cbn [away]; split; cbn [root at_cell member] in *; first [assumption | congruence | lia])
        | (cbn [every]; split; assumption) | (cbn [List.length]; rewrite ?length_rev in *; assumption) ].
Ltac away_tac := cbn [away]; split; cbn [root at_cell member] in *; first [assumption | congruence | lia].
Ltac validate_ih IH ds L H pl pa :=
  lazymatch goal with |- wp (kernel _ _ [_; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  let X := lazymatch goal with |- wp (kernel _ _ [_; _; RLoc ?q; _; _]) _ _ _ =>
    lazymatch goal with _ : fetch _ q = Some (VObj _ [(_, enc_prop_node ?X)]) |- _ => X end end in
  eapply (call_validate _ _ IH ds L _ H _ pl pa _ _ _ X); [cbn [native_prop_size] in *; lia | proof_state_tac | gives_tac | fits_tac | away_tac | lia | |];
  [ let gl := fresh "gl" in let ga := fresh "ga" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl ga m r Lm V
  | let gl := fresh "gl" in let ga := fresh "ga" in let vl := fresh "vl" in let va := fresh "va" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl ga va m x Lm V ].
Ltac close_framed :=
  unfold framed_post; cbn [next memory]; split; [lia|]; split;
  [ first [ eapply framed_self; lookup_tac | eexists _, _; reflexivity
          | lazymatch goal with |- framed _ ?pl ?pa _ _ _ =>
              unfold framed; cbn [memory]; rewrite (update_commutes pa pl) by congruence; eexists _, _; reflexivity end
          | eapply framed_locals; lookup_tac | eapply framed_premises; [congruence | lookup_tac] ] | ].
Ltac close_disturbed :=
  unfold disturbed_post; cbn [next memory]; split; [lia|]; split;
  [ first [ eapply disturbed_self; lookup_tac | eexists _, _, _, _; reflexivity
          | lazymatch goal with |- disturbed _ ?pl ?pa _ =>
              unfold disturbed; cbn [memory]; rewrite (update_commutes pa pl) by congruence; eexists _, _, _, _; reflexivity end
          | eapply disturbed_locals; lookup_tac | eapply disturbed_premises; [congruence | lookup_tac] ]
  | cbv beta; unfold only_allocation, substitution_fails in *;
    first [reflexivity | assumption | left; assumption | right; assumption | left; reflexivity | right; reflexivity] ].
Ltac refused_tac := right; eexists; split; [reflexivity|]; first [assumption | eexists _, _; split; [|reflexivity]; lia].
Ltac close_rejected := close_framed; refused_tac.
Ltac close_valid :=
  close_framed; left; split; [eexists; reflexivity|]; eexists; split;
  [ cbn [prop_of_native]; rewrite ?type_of_encoded;
    repeat match goal with E : prop_of_native ?X = Some _ |- context [prop_of_native ?X] => rewrite E end; reflexivity
  | cbn [valid]; repeat match goal with
      | E : valid _ _ ?X = true |- context [valid _ _ ?X] => rewrite E
      | E : ty_ok ?X = true |- context [ty_ok ?X] => rewrite E end; reflexivity ].
Ltac close_equality :=
  repeat match goal with D : (?b = true <-> _), E : ?b = true |- _ => apply D in E; clear D end;
  repeat match goal with E : encode_native_type ?a = ?T |- _ => is_var T; subst T end;
  repeat match goal with E : encode_native_type ?a = encode_native_type ?c |- _ =>
    apply (f_equal type_of_native) in E; rewrite !type_of_encoded in E; injection E as E; subst end;
  close_framed; left; split; [eexists; reflexivity|]; eexists; split;
  [ cbn [prop_of_native]; rewrite ?type_of_encoded;
    repeat match goal with E : term_of_native ?X = Some _ |- context [term_of_native ?X] => rewrite E end; reflexivity
  | cbn [valid]; repeat match goal with E : type_of _ _ ?u = Some _ |- context [type_of _ _ ?u] => rewrite E end;
    cbn [teq]; rewrite ?ty_eqb_refl; reflexivity ].
Ltac exc_tac :=
  rewrite ?update_cons by lia; rewrite ?update_frames, ?update_frames_premises, ?update_frames_locals, ?update_update by congruence; fgo; close_disturbed.
Ltac validate_call IH ds L H pl pa :=
  validate_ih IH ds L H pl pa;
  [ fstep; rebase;
    lazymatch goal with V : validated _ _ _ ?r |- _ =>
      let w := fresh "w" in let Ew := fresh "Ew" in let A := fresh "A" in let EA := fresh "EA" in let VA := fresh "VA" in
      let v := fresh "v" in let Ev := fresh "Ev" in let Rv := fresh "Rv" in
      destruct V as [[[w Ew] (A & EA & VA)] | (v & Ev & Rv)]; subst r end
  | exc_tac ].
Ltac vdrive IH ds L H pl pa :=
  fgo; open_results; fgo; try solve [close_disturbed | close_rejected | close_valid | close_equality];
  try (match goal with |- context [NativeTypeAdmission.admit_native_type ?T] =>
         let U := fresh "U" in let AT := fresh "AT" in
         destruct (NativeTypeAdmission.admit_native_type T) as [U|] eqn:AT;
         [ let Tok := fresh "Tok" in apply admitted_raw_type in AT as [-> Tok] | ];
         vdrive IH ds L H pl pa end);
  try (lazymatch goal with |- wp (kernel _ 320%positive _) _ _ _ =>
         validate_call IH ds L H pl pa; vdrive IH ds L H pl pa end).

Definition validate_case (refuse : platform) (P : native_prop) : Prop :=
  forall ds L G H pc pl pa b pd depth N n,
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_prop P) -> fits_prop P -> away b pl pa ->
  (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel refuse (check_function "validate_proposition" 0)
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (framed_post N n pl pa (locals_value G) (premises_value H) (validated ds G P))
    (disturbed_post N n pl pa only_allocation) (State N n).

Ltac validate_prefix :=
  intros ds L G H pc pl pa b pd depth N n St Gb FP Ab Dp;
  destruct St as (B & [Fds [revision Gc]] & [FL Gd] & Dmax & Npa & [gl Ll] & [ga La] & FG & LG & FH & LH & Ac & Ad);
  assert (pl < n) by (eapply B; eassumption); assert (pa < n) by (eapply B; eassumption);
  pose proof FP as FPs; cbn [fits_prop] in FPs; repeat match type of FPs with _ /\ _ => let F := fresh "FP" in destruct FPs as [F FPs] end;
  enter; bind_framed; fgo;
  try solve [close_framed; refused_tac | close_disturbed].

(* lia, without the continuations of the code, which are large and never
   arithmetic: zify would walk through them on every call. *)
#[local] Ltac lia ::= repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X end; Zify.zify; xlia zchecker.
Section Validation.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.

Let type_of_rule := rule type_of_ok.
Let describe_kind_rule := rule describe_kind_ok.

#[local] Hint Resolve type_of_rule describe_kind_rule is_supported_type_spec : kernel_specs.
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
#[local] Hint Extern 1 (locals_at _ _ _) => eapply locals_here; [lookup_tac | assumption | assumption] : kernel_specs.
#[local] Hint Extern 1 (context_at _ _ _) => split; [eassumption | eexists; gives_tac] : kernel_specs.
#[local] Hint Extern 1 (limits_at _ _ _) => split; [eassumption | gives_tac] : kernel_specs.



Lemma validate_implies : forall refuse j, validate_below refuse j ->
  forall P Q, native_prop_size (NImp P Q) <= j -> validate_case refuse (NImp P Q).
Proof. intros refuse j IH P Q Z. validate_prefix. vdrive IH ds L H pl pa. Qed.
Lemma validate_and : forall refuse j, validate_below refuse j ->
  forall P Q, native_prop_size (NAnd P Q) <= j -> validate_case refuse (NAnd P Q).
Proof. intros refuse j IH P Q Z. validate_prefix. vdrive IH ds L H pl pa. Qed.
Lemma validate_or : forall refuse j, validate_below refuse j ->
  forall P Q, native_prop_size (NOr P Q) <= j -> validate_case refuse (NOr P Q).
Proof. intros refuse j IH P Q Z. validate_prefix. vdrive IH ds L H pl pa. Qed.
Lemma validate_falsity : forall refuse j, validate_below refuse j -> validate_case refuse NFalse.
Proof. intros refuse j IH. validate_prefix. vdrive IH ds L H pl pa. Qed.
Lemma validate_forall : forall refuse j, validate_below refuse j ->
  forall T P, native_prop_size (NAll T P) <= j -> validate_case refuse (NAll T P).
Proof. intros refuse j IH T P Z. validate_prefix. vdrive IH ds L H pl pa. Qed.
Lemma validate_exists : forall refuse j, validate_below refuse j ->
  forall T P, native_prop_size (NEx T P) <= j -> validate_case refuse (NEx T P).
Proof. intros refuse j IH T P Z. validate_prefix. vdrive IH ds L H pl pa. Qed.
Lemma validate_equality : forall refuse j, validate_below refuse j -> forall T x y, validate_case refuse (NEq T x y).
Proof. intros refuse j IH T x y. validate_prefix. vdrive IH ds L H pl pa.
Qed.
Lemma validate_spec : forall refuse, validate_at refuse.
Proof.
  intros refuse.
  assert (Hj : forall j, validate_below refuse j).
  { induction j as [|j IH]; intros ds L G H pc pl pa b pd depth P N n Z S Gb FP Ab D; [lia|].
    assert (W : validate_case refuse P).
    { destruct P; cbn [native_prop_size] in Z;
        first [ eapply validate_implies | eapply validate_and | eapply validate_or | eapply validate_falsity
              | eapply validate_forall | eapply validate_exists | eapply validate_equality ];
        first [exact IH | cbn [native_prop_size]; lia]. }
    exact (W ds L G H pc pl pa b pd depth N n S Gb FP Ab D). }
  intros ds L G H pc pl pa b pd depth P N n. apply (Hj (S (native_prop_size P))). lia.
Qed.
End Validation.
