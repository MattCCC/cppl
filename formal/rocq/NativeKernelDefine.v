(* Context::define (kernel/src/context.cpp) and append_definition
   (kernel/include/cppl/kernel/context.hpp), run from their source on every
   Definition object a caller can give: any identifier and name, raw types and
   a native term that need not denote anything of the model, passed as a
   temporary, copied from an lvalue or moved from an xvalue. On every platform
   and with any allocation refused, define either appends a definition that
   ContextAdmission.admits over the definitions already there, under a new
   revision, or leaves the context as it was. So every Context that define
   builds from an empty one holds an admitted list of definitions. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize Linear NativeContextAdmission NativeTypeAdmission NativeExecution
  NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees
  NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelTerms NativeKernelDescriptions
  NativeKernelSubstitution NativeKernelContext NativeKernelPrimitiveTypes NativeKernelNormalization NativeKernelSizes
  NativeKernelGuardEntry NativeKernelGuardDefineEntry NativeKernelDefinitions NativeKernelFloatTypes EvidenceReplay ContextAdmission.
From CppL Require NativeObligations.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* The argument.                                                             *)

(* A Definition object as a caller may build it: raw types and a native term. *)
Definition raw_definition (id : nat) (name : string) (Ps : list raw_type) (R : raw_type) (t : native_term) : value :=
  VObj C_Definition
    [(F_id, VObj C_DefId [(F_value, V_index id)]); (F_name, VStr name);
     (F_parameters, VVec (RClass C_Type) (map enc_type Ps)); (F_result, enc_type R); (F_body, enc_term t)].

(* The argument of a by-value parameter: a temporary, an lvalue that is copied,
   or an xvalue that is moved from. *)
Definition passes (M : heap) (r : rv) (v : value) : Prop :=
  match r with RVal w => w = v | RLoc p | RMove p => fetch M p = Some v end.
(* The store once the parameter is initialized. A temporary and a copied
   lvalue leave it as it was; a move leaves the caller's object moved from. *)
Definition passed (M : heap) (r : rv) (M' : heap) : Prop :=
  match r with RVal _ | RLoc _ => M' = M | RMove p => assign false M p VMoved = Some M' end.

Lemma field_set_keys : forall f w fs fs', field_set f w fs = Some fs' -> map fst fs' = map fst fs.
Proof.
  intros f w fs. induction fs as [|[g v] fs IH]; intros fs' H; cbn [field_set] in H; [discriminate|].
  destruct (Pos.eqb f g); [injection H as <-; reflexivity|].
  destruct (field_set f w fs) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
  cbn [map]. rewrite (IH l eq_refl). reflexivity.
Qed.
Lemma field_set_some : forall f w fs u, field_get f fs = Some u -> exists fs', field_set f w fs = Some fs'.
Proof.
  intros f w fs. induction fs as [|[g v] fs IH]; intros u H; cbn [field_get field_set] in *; [discriminate|].
  destruct (Pos.eqb f g); [eexists; reflexivity|]. destruct (IH u H) as [l E]. rewrite E. eexists; reflexivity.
Qed.
Lemma list_set_some : forall A i (a : A) l u, nth_error l i = Some u -> exists l', list_set i a l = Some l'.
Proof.
  intros A i a. induction i as [|i IH]; intros [|x l] u H; cbn [nth_error list_set] in *; try discriminate.
  - eexists; reflexivity.
  - destruct (IH l u H) as [l' E]. rewrite E. eexists; reflexivity.
Qed.
(* A write below a member keeps the members of an object. *)
Lemma path_set_member : forall f q w c fs v', path_set (PField f :: q) w (VObj c fs) = Some v' ->
  exists fs', v' = VObj c fs' /\ map fst fs' = map fst fs.
Proof.
  intros f q w c fs v' H. cbn [path_set step_get] in H. destruct (field_get f fs) as [u|]; [|discriminate].
  destruct (path_set q w u) as [u'|]; [|discriminate]. cbn [step_set] in H.
  destruct (field_set f u' fs) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
  exists l. split; [reflexivity | exact (field_set_keys _ _ _ _ E)].
Qed.
Lemma step_set_some : forall st v u w, step_get st v = Some u ->
  (forall i, st = PRow i -> exists c x a y b, w = VObj c [(x, a); (y, b)]) -> exists v', step_set st w v = Some v'.
Proof.
  intros st v u w G R. destruct st, v; cbn [step_get step_set] in *; try discriminate.
  - destruct (field_get f fields) eqn:E; [|discriminate]. destruct (field_set_some f w fields v E) as [l Hl].
    rewrite Hl. eexists; reflexivity.
  - destruct (Nat.eqb i i0); [eexists; reflexivity | discriminate].
  - destruct (list_set_some _ i w xs u G) as [l Hl]. rewrite Hl. eexists; reflexivity.
  - destruct o; [eexists; reflexivity | discriminate].
  - destruct good; [eexists; reflexivity | discriminate].
  - destruct good; [discriminate | eexists; reflexivity].
  - destruct o; [eexists; reflexivity | discriminate].
  - destruct (R i eq_refl) as (c & x & a & y & b & ->).
    destruct (nth_error rows i) eqn:E; [|discriminate]. destruct (list_set_some _ i (a, b) rows p E) as [l Hl].
    rewrite Hl. eexists; reflexivity.
Qed.
(* A place that reads an object other than a pair can be written with any value. *)
Lemma path_set_some : forall q v u w, path_get q v = Some u ->
  (forall x y, u <> VPair x y) -> exists v', path_set q w v = Some v'.
Proof.
  induction q as [|st q IH]; intros v u w G N; [eexists; reflexivity|]. cbn [path_get path_set] in *.
  destruct (step_get st v) as [u0|] eqn:S0; [|discriminate].
  destruct (IH u0 u w G N) as [u' E]. rewrite E. apply (step_set_some st v u0 u' S0).
  intros i ->. destruct v; cbn [step_get] in S0; try discriminate.
  destruct (nth_error rows i) as [[a b]|]; cbn [option_map] in S0; [|discriminate]. injection S0 as <-.
  destruct q as [|st' q'].
  - cbn [path_get] in G. injection G as <-. exfalso. exact (N a b eq_refl).
  - destruct st'; cbn [path_get step_get] in G; try discriminate.
    unfold VPair in E. destruct (path_set_member f q' w s_pair [(s_first, a); (s_second, b)] u' E) as (fs' & -> & K).
    destruct fs' as [|[x a'] [|[y b'] [|]]]; cbn in K; try discriminate. exists s_pair, x, a', y, b'. reflexivity.
Qed.
Lemma assign_some : forall b M p v w, fetch M p = Some v -> (forall x y, v <> VPair x y) ->
  exists c, assign b M p w = Some (update (root p) c M).
Proof.
  intros b M p v w F N. unfold fetch in F. unfold assign. destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (path_set_some _ _ _ w F N) as [v' E]. rewrite E.
  eexists; reflexivity.
Qed.

Lemma passed_update : forall M p M', passed M (RMove p) M' -> exists c, M' = update (root p) c M.
Proof.
  intros M p M' H. cbn [passed] in H. unfold assign in H. destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (path_set (path p) VMoved (contents c)); [|discriminate].
  injection H as <-. eexists; reflexivity.
Qed.
(* The cells a parameter's initialization leaves as they were. *)
Lemma passed_keeps : forall M r M' a, passed M r M' -> (forall p, r = RMove p -> root p <> a) -> lookup a M' = lookup a M.
Proof.
  intros M [w|p|p] M' a H N; cbn [passed] in H; try (subst; reflexivity).
  destruct (passed_update M p M' H) as [c ->]. specialize (N p eq_refl).
  destruct (lookup (root p) M) as [d|] eqn:L.
  - rewrite (lookup_update _ _ _ _ _ L). destruct (Nat.eqb_spec a (root p)); [congruence | reflexivity].
  - unfold assign in H. rewrite L in H. discriminate.
Qed.
Lemma passed_below : forall M r M' n, passed M r M' -> below n M -> below n M'.
Proof.
  intros M [w|p|p] M' n H B; cbn [passed] in H; try (subst; exact B).
  destruct (passed_update M p M' H) as [c ->]. apply below_update, B.
Qed.

(* Initializing the parameter: a copy may be refused, a move cannot. *)
Lemma wp_obtain_passed : forall refuse r v M n (Q : state -> value -> Prop) E,
  passes M r v -> proper v = true -> copying v = CopyOk -> is_scalar v = false -> moved_from v = VMoved ->
  (forall x y, v <> VPair x y) ->
  (forall M' n', passed M r M' -> n <= n' -> Q (State M' n') v) ->
  (forall x, only_allocation x -> passed M r M -> E (State M (S n)) x) ->
  wp (obtain refuse r) Q E (State M n).
Proof.
  intros refuse [w|p|p] v M n Q E G P C S Mv N HQ HE; cbn [passes] in G.
  - subst w. cbn [obtain]. apply wp_ret. apply HQ; [reflexivity | lia].
  - cbn [obtain]. apply wp_chain. eapply wp_load; [exact G | exact P |].
    apply wp_copy; [exact C | apply HQ; [reflexivity | lia] | apply HQ; [reflexivity | lia] | intros x X; apply HE; [exact X | reflexivity]].
  - cbn [obtain]. apply wp_chain. eapply wp_load; [exact G | exact P |]. rewrite S, Mv.
    destruct (assign_some false M p v VMoved G N) as [c A]. apply wp_chain. eapply wp_store; [exact A|].
    apply wp_ret. apply HQ; [exact A | lia].
Qed.

Lemma raw_definition_copies : forall id name Ps R t, every fits_type Ps -> fits_type R -> fits_term t ->
  copying (raw_definition id name Ps R t) = CopyOk.
Proof.
  intros id name Ps R t Fp FR Ft. unfold raw_definition.
  copy_with ltac:(first [apply type_copies; assumption | apply term_copies; assumption
                        | eapply copies_vector_all; [apply type_copies | exact Fp]]).
Qed.

(* ------------------------------------------------------------------------ *)
(* The model's admission of what define has checked.                         *)

(* Parameters that each pass validate_type are the encodings of model types. *)
Lemma admitted_all : forall Ps, (forall j T, j < List.length Ps -> nth_error Ps j = Some T -> exists U, admit_native_type T = Some U) ->
  exists Us, Ps = map encode_native_type Us /\ map admit_native_type Ps = map Some Us /\ Forall (fun T => ty_ok T = true) Us.
Proof.
  induction Ps as [|P Ps IH]; intros H; [exists []; repeat split; constructor|].
  destruct (H 0 P ltac:(cbn; lia) eq_refl) as [U A]. destruct (IH (fun j T L E => H (S j) T ltac:(cbn; lia) E)) as (Us & E & AP & Ok).
  destruct (admitted_type _ _ A) as [EP OkU]. exists (U :: Us). split; [cbn; congruence|]. split; [cbn; rewrite A, AP; reflexivity|].
  constructor; assumption.
Qed.

(* The kernel looks a definition up as the model's replay does. *)
Lemma replay_lookup_rows : forall ds id, replay_lookup (NativeObligations.rows_of ds) id =
  option_map (fun d => ReplayDefinition (def_id d) (def_parameters d) (def_result d) (def_body d)) (definition_of ds id).
Proof.
  intros ds id. unfold definition_of. induction ds as [|x ds IH]; [reflexivity|]. cbn [NativeObligations.rows_of map replay_lookup find].
  rewrite Nat.eqb_sym. destruct (Nat.eqb (def_id x) id); [reflexivity | exact IH].
Qed.
Lemma replay_sig_rows : forall ds d, replay_sig (NativeObligations.rows_of ds) d = signature_of ds d.
Proof.
  intros ds d. unfold replay_sig, signature_of. rewrite replay_lookup_rows. destruct (definition_of ds d); reflexivity.
Qed.
Lemma admits_from : forall ds id Us UR u, definition_of ds id = None -> Forall (fun T => ty_ok T = true) Us -> ty_ok UR = true ->
  type_of (signature_of ds) (rev Us) u = Some UR ->
  admits (NativeObligations.rows_of ds) (ReplayDefinition id Us UR u).
Proof.
  intros ds id Us UR u N Ok OkR Ty. cbn [admits]. split; [rewrite replay_lookup_rows, N; reflexivity|].
  split; [exact Ok|]. split; [exact OkR|].
  eapply accepted_type_extension; [|exact Ty]. intros d ps R E. rewrite replay_sig_rows. exact E.
Qed.

(* ------------------------------------------------------------------------ *)
(* Writing below a place.                                                    *)

(* A write below the end of a path writes what lies at the path. *)
Lemma path_set_app : forall q r w v, path_set (q ++ r) w v =
  match path_get q v with
  | Some u => match path_set r w u with Some u' => path_set q u' v | None => None end
  | None => None
  end.
Proof.
  induction q as [|st q IH]; intros r w v; cbn [app path_get path_set].
  - destruct (path_set r w v); reflexivity.
  - destruct (step_get st v) as [u0|]; [|reflexivity]. rewrite IH.
    destruct (path_get q u0) as [u|]; [|reflexivity]. destruct (path_set r w u) as [u'|]; [|reflexivity].
    reflexivity.
Qed.

(* A member or an element reads back what was written there, and a second
   write there replaces the first. *)
Lemma field_get_set : forall f w fs fs', field_set f w fs = Some fs' -> field_get f fs' = Some w.
Proof.
  intros f w fs. induction fs as [|[g v] fs IH]; intros fs' H; cbn [field_set] in H; [discriminate|].
  destruct (Pos.eqb_spec f g) as [->|N].
  - injection H as <-. cbn. rewrite Pos.eqb_refl. reflexivity.
  - destruct (field_set f w fs) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
    cbn [field_get]. rewrite (proj2 (Pos.eqb_neq _ _) N). exact (IH l eq_refl).
Qed.
Lemma field_set_set : forall f x y fs fs', field_set f y fs = Some fs' -> field_set f x fs' = field_set f x fs.
Proof.
  intros f x y fs. induction fs as [|[g v] fs IH]; intros fs' H; cbn [field_set] in H; [discriminate|].
  destruct (Pos.eqb_spec f g) as [->|N].
  - injection H as <-. cbn. rewrite Pos.eqb_refl. reflexivity.
  - destruct (field_set f y fs) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
    cbn [field_set]. rewrite (proj2 (Pos.eqb_neq _ _) N). rewrite (IH l eq_refl). reflexivity.
Qed.
Lemma list_get_set : forall A i (x : A) l l', list_set i x l = Some l' -> nth_error l' i = Some x.
Proof.
  intros A i x. induction i as [|i IH]; intros [|y l] l' H; cbn [list_set] in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (list_set i x l) as [m|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-. exact (IH l m E).
Qed.
Lemma list_set_set : forall A i (x y : A) l l', list_set i y l = Some l' -> list_set i x l' = list_set i x l.
Proof.
  intros A i x y. induction i as [|i IH]; intros [|z l] l' H; cbn [list_set] in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (list_set i y l) as [m|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
    cbn [list_set]. rewrite (IH l m E). reflexivity.
Qed.

(* The value one step down after it was written, and a second write there. A
   row of a map is written from a pair, which it reads back as one. *)
Definition row_shaped (st : step) (w : value) : Prop :=
  forall i, st = PRow i -> exists a b, w = VPair a b.
Lemma step_get_set : forall st x v v', row_shaped st x -> step_set st x v = Some v' -> step_get st v' = Some x.
Proof.
  intros st x v v' R H. destruct st, v; cbn [step_set] in H; try discriminate.
  - destruct (field_set f x fields) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
    cbn [step_get]. exact (field_get_set _ _ _ _ E).
  - destruct (Nat.eqb_spec i i0) as [<-|]; [|discriminate]. injection H as <-. cbn. rewrite Nat.eqb_refl. reflexivity.
  - destruct (list_set i x xs) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
    cbn [step_get]. exact (list_get_set _ _ _ _ _ E).
  - destruct o; [injection H as <-; reflexivity | discriminate].
  - destruct good; [injection H as <-; reflexivity | discriminate].
  - destruct good; [discriminate | injection H as <-; reflexivity].
  - destruct o; [injection H as <-; reflexivity | discriminate].
  - destruct (R i eq_refl) as (a & b & ->). unfold VPair in H.
    destruct (list_set i (a, b) rows) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
    cbn [step_get]. rewrite (list_get_set _ _ _ _ _ E). reflexivity.
Qed.
Lemma step_set_set : forall st x y v v', row_shaped st y -> step_set st y v = Some v' -> step_set st x v' = step_set st x v.
Proof.
  intros st x y v v' R H. destruct st, v; cbn [step_set] in H; try discriminate.
  - destruct (field_set f y fields) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
    cbn [step_set]. rewrite (field_set_set _ _ _ _ _ E). reflexivity.
  - destruct (Nat.eqb_spec i i0) as [<-|]; [|discriminate]. injection H as <-. reflexivity.
  - destruct (list_set i y xs) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
    cbn [step_set]. rewrite (list_set_set _ _ _ _ _ _ E). reflexivity.
  - destruct o; [injection H as <-; reflexivity | discriminate].
  - destruct good; [injection H as <-; reflexivity | discriminate].
  - destruct good; [discriminate | injection H as <-; reflexivity].
  - destruct o; [injection H as <-; reflexivity | discriminate].
  - destruct (R i eq_refl) as (a & b & ->). unfold VPair in H.
    destruct (list_set i (a, b) rows) as [l|] eqn:E; cbn [option_map] in H; [|discriminate]. injection H as <-.
    cbn [step_set]. destruct x as [| | | c fs | | | | | | | | | | | | | | | | |]; try reflexivity.
    destruct fs as [|[f1 a1] [|[f2 b1] [|]]]; try reflexivity. rewrite (list_set_set _ _ _ _ _ _ E). reflexivity.
Qed.
Lemma written_row_shaped : forall st v u0 q u w u0', step_get st v = Some u0 -> path_get q u0 = Some u ->
  (forall x y, u <> VPair x y) -> path_set q w u0 = Some u0' -> row_shaped st u0'.
Proof.
  intros st v u0 q u w u0' S G N P i ->. destruct v; cbn [step_get] in S; try discriminate.
  destruct (nth_error rows i) as [[a b]|]; cbn [option_map] in S; [|discriminate]. injection S as <-.
  destruct q as [|st' q'].
  - cbn [path_get] in G. injection G as <-. exfalso. exact (N a b eq_refl).
  - destruct st'; cbn [path_get step_get] in G; try discriminate.
    unfold VPair in P. destruct (path_set_member f q' w s_pair [(s_first, a); (s_second, b)] u0' P) as (fs' & -> & K).
    destruct fs' as [|[x a'] [|[y b'] [|]]]; cbn in K; try discriminate. injection K as -> ->. exists a', b'. reflexivity.
Qed.
Lemma path_get_set : forall q v u w v', path_get q v = Some u -> (forall x y, u <> VPair x y) ->
  path_set q w v = Some v' -> path_get q v' = Some w.
Proof.
  induction q as [|st q IH]; intros v u w v' G N P; cbn [path_get path_set] in *.
  - congruence.
  - destruct (step_get st v) as [u0|] eqn:S0; [|discriminate].
    destruct (path_set q w u0) as [u0'|] eqn:P0; [|discriminate].
    rewrite (step_get_set st u0' v v' (written_row_shaped st v u0 q u w u0' S0 G N P0) P).
    exact (IH u0 u w u0' G N P0).
Qed.
Lemma path_set_set : forall q v u w1 w2 v1, path_get q v = Some u -> (forall x y, u <> VPair x y) ->
  path_set q w1 v = Some v1 -> path_set q w2 v1 = path_set q w2 v.
Proof.
  induction q as [|st q IH]; intros v u w1 w2 v1 G N P; cbn [path_get path_set] in *.
  - reflexivity.
  - destruct (step_get st v) as [u0|] eqn:S0; [|discriminate].
    destruct (path_set q w1 u0) as [u0'|] eqn:P0; [|discriminate].
    pose proof (written_row_shaped st v u0 q u w1 u0' S0 G N P0) as R.
    rewrite (step_get_set st u0' v v1 R P). rewrite (IH u0 u w1 w2 u0' G N P0).
    destruct (path_set q w2 u0); [|reflexivity]. exact (step_set_set st _ u0' v v1 R P).
Qed.

(* A write to a member of an object that lies at the path q of a cell. *)
Lemma assign_frame : forall b a g v0 q u u' f w v1 M,
  lookup a M = Some (Cell g v0) -> path_get q v0 = Some u -> path_set [PField f] w u = Some u' -> path_set q u' v0 = Some v1 ->
  assign b M (member (Place a None q) f) w = Some (update a (Cell (if b then S g else g) v1) M).
Proof.
  intros b a g v0 q u u' f w v1 M L G S P. unfold member. cbn [root version path]. eapply assign_cell; [exact L|].
  rewrite path_set_app, G, S. exact P.
Qed.

(* A write to a member of the context at the path q of the cell a: the cell
   takes the new object, which reads the context at q as written. *)
Ltac frame_write :=
  lazymatch goal with |- wp (store ?b (member (Place ?a None ?q) ?f) ?w) _ _ _ =>
    match goal with La : lookup a ?N = Some (Cell ?g ?v), Fq : path_get q ?v = Some ?u |- _ =>
      let u' := eval cbn [enc_context path_set step_get step_set field_get field_set Pos.eqb option_map] in (path_set [PField f] w u) in
      lazymatch u' with Some ?x =>
        let v1 := fresh "v" in let P := fresh "P" in
        destruct (path_set_some q v u x Fq ltac:(unfold enc_context, VPair; intros ? ? E; discriminate E)) as [v1 P];
        eapply wp_store;
        [ repeat (apply assign_there; [cbn [root member]; lia | ]); eapply (assign_frame _ a g v q u x f w v1 N);
          [exact La | exact Fq | reflexivity | exact P]
        | rewrite ?update_update; cbv beta iota ];
        let La' := fresh "La" in let Fq' := fresh "Fq" in let F' := fresh "F" in
        assert (La' : lookup a (update a (Cell (if b then S g else g) v1) N) = Some (Cell (if b then S g else g) v1))
          by (eapply update_same; exact La);
        assert (Fq' : path_get q v1 = Some x)
          by (eapply path_get_set; [exact Fq | unfold enc_context, VPair; intros ? ? E; discriminate E | exact P]);
        assert (F' : fetch (update a (Cell (if b then S g else g) v1) N) (Place a None q) = Some x)
          by (rewrite (fetch_cell_path _ _ _ _ _ La'); exact Fq');
        cbv iota in La', F'
      end
    end
  end.

(* ------------------------------------------------------------------------ *)
(* Context::define.                                                          *)

(* What define leaves in the store M of its parameter, where the context is
   the object at the path q of the object v0 of the cell a: the definition
   appended under the counter's next token, or an error and the store as it
   was. *)
Definition defines_at (M : heap) (a : nat) (q : list step) (v0 : value) (ds : list definition) (id : nat) (name : string)
    (Ps : list raw_type) (R : raw_type) (t : native_term) (n : nat) (s : state) (r : rv) : Prop :=
  n <= next s /\
  ((r = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\
    exists d g k v2, def_id d = id /\ def_name d = name /\ map admit_native_type Ps = map Some (def_parameters d) /\
      admit_native_type R = Some (def_result d) /\ term_of_native t = Some (def_body d) /\
      admits (NativeObligations.rows_of ds) (ReplayDefinition id (def_parameters d) (def_result d) (def_body d)) /\
      context_fits (ds ++ [d]) /\ n <= k /\ path_set q (enc_context (ds ++ [d]) (Some k)) v0 = Some v2 /\
      memory s = update a (Cell g v2) M) \/
   ((exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e) /\ core_error e) /\ memory s = M)).

Section Core.
Hypothesis float_literal_type_ok : float_literal_type_refines.
Hypothesis float_primitive_type_ok : float_primitive_type_refines.

(* The cell a holds v0 once the parameter is initialized: what it held
   before, or, where the argument is moved from that cell, what the move
   left there. *)
Lemma define_core_at : forall refuse a q g v0 arg ds r id name Ps R t M n,
  below n M -> (forall M', passed M arg M' -> lookup a M' = Some (Cell g v0)) ->
  path_get q v0 = Some (enc_context ds r) -> context_fits ds ->
  passes M arg (raw_definition id name Ps R t) ->
  fits_index id -> fits_size (String.length name) -> fits_size (List.length Ps) -> every fits_type Ps -> fits_type R ->
  fits_term t ->
  wp (kernel refuse (context_function "Context::define" 0) [RLoc (Place a None q); arg])
    (fun s res => exists M', passed M arg M' /\ defines_at M' a q v0 ds id name Ps R t n s res)
    (fun s e => exists M', passed M arg M' /\ returns M' n only_allocation s e) (State M n).
Proof.
  intros refuse a q g v0 arg ds r id name Ps R t M n B La Fq Hds G Fi Fn Fl Fp FR Ft.
  apply wp_enter. change (context_function "Context::define" 0) with NativeObligations.define_point. rewrite define_body_binds. crun.
  (* The parameter: a copy, a move or the temporary itself. *)
  eapply wp_obtain_passed;
    [exact G | reflexivity | apply raw_definition_copies; assumption | reflexivity | reflexivity
    | unfold raw_definition, VPair; intros x y E; discriminate E | | ].
  2: { intros x X Pm. exists M. split; [exact Pm|]. unfold returns; cbn [memory next]; split; [reflexivity | split; [lia | exact X]]. }
  intros M1 n1 Pd L1. repeat lazymatch goal with |- wp (with_cell _ _) _ _ _ => fail | |- _ => step end.
  assert (B1 : below n1 M1) by (eapply passed_below; [exact Pd | eapply below_later; [exact B | exact L1]]).
  assert (La1 : lookup a M1 = Some (Cell g v0)) by exact (La M1 Pd).
  assert (F : fetch M1 (Place a None q) = Some (enc_context ds r)) by (rewrite (fetch_cell_path _ _ _ _ _ La1); exact Fq).
  pose proof (B1 _ _ La1) as Ha.
  eapply (wp_mono _ _ (defines_at M1 a q v0 ds id name Ps R t n) _ (returns M1 n only_allocation));
    [| intros s res H; exists M1; split; [exact Pd | exact H] | intros s e H; exists M1; split; [exact Pd | exact H]].
  clear B La G. lazymatch goal with |- wp (with_cell _ ?k) ?Q ?E ?s => change (wp (with_cell (raw_definition id name Ps R t) k) Q E s) end.
  unfold raw_definition. numerals.
  (* The identifier is held, or the guard lets the definition through. *)
  apply wp_cell; cbv beta. eapply (define_enters_whole refuse (Place a None q) _ ds r id name Ps R t);
    [ below_tac | fetch_tac | unfold NativeObligations.definition_object; fetch_tac | exact Fi | exact Fp | exact FR | exact Ft
    | intros m x Lm Ox; split; [reflexivity | leave; exact Ox]
    | intros m text Lm _; split; [reflexivity|]; unfold defines_at; cbn [next memory]; split; [lia|]; right;
      split; [eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia] | reflexivity]
    | intros m Lm Old; unfold define_rest, define_result; run_statements; crun ].
  (* validate_type on each parameter, until one is refused. *)
  all: try match goal with |- wp (ps <- elements (RLoc ?q); _) _ _ (State ?N ?k) =>
    eapply (wp_each_element (fun i s => memory s = N /\ k <= next s /\ forall j T, j < i -> nth_error Ps j = Some T ->
       exists U, admit_native_type T = Some U) N);
    [ fetch_tac | cbn [memory]; extends_tac | split; [reflexivity | split; [cbn; lia | intros; lia]]
    | let i := fresh "i" in let v := fresh "v" in let q := fresh "q" in let s := fresh "s" in let Hi := fresh "Hi" in
      let Fq := fresh "Fq" in let Rq := fresh "Rq" in let Hm := fresh "Hm" in let Hk := fresh "Hk" in let Hb := fresh "Hb" in
      let m := fresh "m" in let k' := fresh "k" in let x := fresh "x" in let Ex := fresh "Ex" in
      intros i v q s Hi Fq Rq (Hm & Hk & Hb); destruct s as [m k']; cbn [memory next] in Hm, Hk; subst m;
      rewrite nth_error_map in Hi; destruct (nth_error Ps i) as [x|] eqn:Ex; [|discriminate]; injection Hi as <-;
      pose proof (every_nth _ _ _ _ _ Fp Ex) as FTx;
      destruct (admit_native_type x) as [Ux|] eqn:Ax; crun
    | let s := fresh "s" in let Hm := fresh "Hm" in let Hk := fresh "Hk" in let Hb := fresh "Hb" in let m := fresh "m" in
      let k' := fresh "k" in
      intros s (Hm & Hk & Hb); destruct s as [m k']; cbn [memory next] in Hm, Hk; subst m ] end.
  all: try match goal with |- memory _ = _ /\ _ <= next _ /\ _ =>
    split; [reflexivity|]; split; [cbn [next]; lia|];
    let j := fresh "j" in let T := fresh "T" in let Lj := fresh "Lj" in let Ej := fresh "Ej" in intros j T Lj Ej;
    match goal with
    | Ex : nth_error ?l ?i = Some ?x, Ax : admit_native_type ?x = Some _,
      Hb : forall j T, j < ?i -> _ |- _ =>
        destruct (Nat.eq_dec j i) as [->|Nj];
        [rewrite Ex in Ej; injection Ej as <-; eexists; exact Ax | apply (Hb j T); [lia | exact Ej]]
    end end.
  (* Every parameter passed: they are model types; then the result type. *)
  all: try match goal with Hb : forall j T, j < List.length (map enc_type ?P) -> _ |- _ =>
      rewrite length_map in Hb; destruct (admitted_all P Hb) as (Us & -> & APs & OkUs) end.
  all: try match goal with _ : Forall _ ?Us |- _ =>
    assert (FUs : every ty_fits Us) by (apply every_forall; apply every_forall in Fp; rewrite Forall_map in Fp;
                                        eapply Forall_impl; [intros T H; apply ty_fits_iff, H | exact Fp]);
    assert (FUr : every ty_fits (rev Us)) by (apply every_rev, FUs);
    assert (FUl : fits_size (List.length (rev Us))) by (rewrite length_rev; rewrite length_map in Fl; exact Fl);
    rewrite ?map_map;
    destruct (admit_native_type R) as [UR|] eqn:AR; [destruct (admitted_type _ _ AR) as [-> OkR]|] end.
  all: crun.
  (* The body is typed over the context as it stands, with the default limits. *)
  all: try lazymatch goal with |- wp (part (member _ _) (PIdx 0)) _ _ _ =>
    eapply wp_part_at; [cbn [root at_cell member memory]; lookup_tac | reflexivity
      | cbn [extend is_dynamic root version path at_cell member generation List.app]; cbv beta iota; crun] end.
  all: lazymatch goal with |- wp (kernel _ _ [RLoc ?pa; RVal (VSpan _ 0 _); RLoc ?pb; RLoc ?pl; RVal (VInt ?l ?z)]) _ _ (State ?N ?k) =>
    eapply wp_pure;
    [ eapply (type_of_impl_rule float_literal_type_ok float_primitive_type_ok _ t _ _ _ _ l z ds r (rev Us)
               (Limits 1048576%Z 512 256 64 256 (2 ^ 14)) N k);
      [ below_tac | gives_tac | assumption
      | rewrite rev_involutive; cbn [extend is_dynamic member root at_cell generation version path List.app];
        eapply (span_shows_value _ _ _ _ [] []); [rewrite app_nil_r; cbn [List.app]; fetch_tac | reflexivity]
      | assumption | assumption | gives_tac | assumption
      | gives_tac | unfold limits_fit, fits_word, fits_index; repeat split; cbn; lia | eauto with kernel_specs ]
    | result_tac; shapes | cbv beta; intros ] | _ => idtac end.
  all: crun.
  (* append_definition: the token first, then push_back, then the token is kept. *)
  all: try match goal with |- wp (kernel _ 51%positive _) _ _ _ => enter end. all: crun.
  all: try (apply wp_shared_tag; cbn [memory next]; crun).
  (* push_back writes the definitions, then the token is kept: both are members of the context at q. *)
  all: try (frame_write; crun).
  all: try (frame_write; crun).
  (* The refusals leave the store as the parameter left it. *)
  all: try (unfold defines_at; cbn [next memory]; split; [lia|]; right; split;
            [eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia] | reflexivity]).
  (* The definition appended is the one given, and the model admits it. *)
  all: unfold defines_at; cbn [next memory]; split; [lia|]; left; split; [reflexivity|].
  all: match goal with HT : typed _ _ _ ?T, D : ?b = true <-> encode_native_type ?T = encode_native_type _, D0 : ?b = true,
                       P1 : path_set ?q ?x1 ?v0 = Some ?v1, P2 : path_set ?q ?x2 ?v1 = Some ?v2, Fq : path_get ?q ?v0 = Some _ |- _ =>
         let u := fresh "u" in let Tu := fresh "Tu" in let Ty := fresh "Ty" in let E := fresh "E" in
         destruct HT as (_ & u & Tu & Ty); pose proof (proj1 D D0) as E; apply native_ty_injective in E; subst T;
         rewrite (path_set_set q v0 _ x1 x2 v1 Fq ltac:(unfold enc_context, VPair; intros ? ? E; discriminate E) P1) in P2;
         match goal with |- context [VShared (Some ?k)] => exists (Def id name Us UR u); eexists; exists k, v2 end;
         cbn [def_id def_name def_parameters def_result def_body];
         split; [reflexivity|]; split; [reflexivity|]; split; [exact APs|]; split; [exact AR|]; split; [exact Tu|];
         split; [apply admits_from; assumption|];
         split; [split; [unfold fits_size in *; rewrite length_app; cbn [List.length]; rewrite ?length_map in *; lia
                        | apply every_app; [exact (proj2 Hds)|];
                          unfold definition_fits; cbn [def_id def_name def_parameters def_result def_body];
                          rewrite length_map in Fl; unfold fits_index, fits_size; numerals;
                          split; [lia|]; split; [lia|]; split; [lia|]; split; [exact FUs|];
                          split; [apply ty_fits_iff; assumption | apply term_fits_iff; rewrite (encoded_term _ _ Tu); assumption]] |];
         split; [lia|];
         split; [ rewrite <- P2; f_equal; unfold enc_context; rewrite map_app; cbn [map]; unfold enc_definition;
                  cbn [def_id def_name def_parameters def_result def_body]; unfold enc_of_term; rewrite (encoded_term _ _ Tu); reflexivity
                | reflexivity ]
       end.
Qed.
End Core.

(* ------------------------------------------------------------------------ *)
(* Revisions.                                                                *)

(* A revision made from the counter at or after n. The machine makes every
   token from the counter and moves the counter on, so no object of a store
   whose tokens are all below n carries it: NativeKernelTokens derives that
   for the stores the functions of the kernel leave. *)
Definition fresh_revision (n : nat) (r : option nat) : Prop := exists k, r = Some k /\ n <= k.

(* ------------------------------------------------------------------------ *)
(* The theorems.                                                             *)

(* A Context object that holds the definitions ds under the revision
   `revision`, at the path q of the object v0 of the cell a: the whole cell
   (q = [], at_cell a) or a member of an object there, so a place that carries
   no version. A place through an element, an optional or an owning pointer
   carries one, and the model ends it once define writes the vector of
   definitions. And any Definition object a caller can pass: a temporary, an
   lvalue (copied at the call), or an xvalue (moved from at the call). v0 is
   what the cell a holds once the parameter is initialized, with the Context
   in it: so an xvalue is neither the Context nor a part of it nor an object
   that holds it, but it may lie in the same cell, beside the Context, where
   v0 has it moved from. define either admits the definition the object
   denotes and appends it under a fresh revision, or refuses it with a
   CoreError; an exception is only a refused allocation, and then the Context
   is as it was. Every other object of the caller is as it was, except that an
   xvalue is left moved from on every outcome. *)
Theorem define_refines : forall refuse a q g v0 arg ds revision id name Ps R t M n,
  below n M ->
  (forall M', passed M arg M' -> lookup a M' = Some (Cell g v0)) ->
  path_get q v0 = Some (enc_context ds revision) -> context_fits ds ->
  passes M arg (raw_definition id name Ps R t) ->
  fits_index id -> fits_size (String.length name) -> fits_size (List.length Ps) -> every fits_type Ps -> fits_type R ->
  fits_term t ->
  admitted (NativeObligations.rows_of ds) ->
  wp (kernel refuse (context_function "Context::define" 0) [RLoc (Place a None q); arg])
    (fun s res =>
       (exists d revision' g' v' M',
          res = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\
          passed M arg M' /\ path_set q (enc_context (ds ++ [d]) revision') v0 = Some v' /\
          memory s = update a (Cell g' v') M' /\
          fetch (memory s) (Place a None q) = Some (enc_context (ds ++ [d]) revision') /\
          def_id d = id /\ def_name d = name /\
          map admit_native_type Ps = map Some (def_parameters d) /\ admit_native_type R = Some (def_result d) /\
          t = native_of_term (def_body d) /\ term_of_native t = Some (def_body d) /\
          admits (NativeObligations.rows_of ds) (ReplayDefinition (def_id d) (def_parameters d) (def_result d) (def_body d)) /\
          context_fits (ds ++ [d]) /\ fresh_revision n revision' /\ n <= next s) \/
       (exists e M',
          res = RVal (VExp RUnit (RClass C_CoreError) false e) /\ core_error e /\
          passed M arg M' /\ memory s = M' /\ lookup a (memory s) = Some (Cell g v0) /\
          fetch (memory s) (Place a None q) = Some (enc_context ds revision) /\ n <= next s))
    (fun s e => only_allocation e /\
       exists M', passed M arg M' /\ memory s = M' /\ lookup a (memory s) = Some (Cell g v0) /\
         fetch (memory s) (Place a None q) = Some (enc_context ds revision) /\ n <= next s)
    (State M n).
Proof.
  intros refuse a q g v0 arg ds revision id name Ps R t M n B La Fq Hds G Fi Fn Fl Fp FR Ft _.
  assert (NP : forall x y, enc_context ds revision <> VPair x y) by (unfold enc_context, VPair; intros x y E; discriminate E).
  eapply wp_mono;
    [exact (define_core_at float_literal_type_refines_proof float_primitive_type_refines_proof
              refuse a q g v0 arg ds revision id name Ps R t M n B La Fq Hds G Fi Fn Fl Fp FR Ft) | |].
  - intros s res (M' & Pd & Hn & [(-> & d & g' & k & v2 & Ei & En & Ep & Er & Eb & Ad & Fd & Lk & Pv & Em) | ((e & -> & Ce) & Em)]).
    + left. exists d, (Some k), g', v2, M'. subst id name.
      pose proof (La M' Pd) as L'.
      split; [reflexivity|]. split; [exact Pd|]. split; [exact Pv|]. split; [exact Em|].
      split; [rewrite Em, (fetch_cell_path a g' v2 q _ (update_same a (Cell g' v2) M' _ L'));
              exact (path_get_set _ _ _ _ _ Fq NP Pv)|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Ep|]. split; [exact Er|].
      split; [symmetry; apply encoded_term, Eb|]. split; [exact Eb|]. split; [exact Ad|]. split; [exact Fd|].
      split; [exists k; split; [reflexivity | exact Lk] | exact Hn].
    + right. exists e, M'. split; [reflexivity|]. split; [exact Ce|]. split; [exact Pd|]. split; [exact Em|].
      assert (L' : lookup a (memory s) = Some (Cell g v0)) by (rewrite Em; exact (La M' Pd)).
      split; [exact L'|]. split; [rewrite (fetch_cell_path _ _ _ _ _ L'); exact Fq | exact Hn].
  - intros s e (M' & Pd & Em & Hn & X). split; [exact X|]. exists M'. split; [exact Pd|]. split; [exact Em|].
    assert (L' : lookup a (memory s) = Some (Cell g v0)) by (rewrite Em; exact (La M' Pd)).
    split; [exact L'|]. split; [rewrite (fetch_cell_path _ _ _ _ _ L'); exact Fq | exact Hn].
Qed.

(* Hence define keeps the definitions of a Context admitted. *)
Corollary define_keeps_admitted : forall refuse a q g v0 arg ds revision id name Ps R t M n,
  below n M ->
  (forall M', passed M arg M' -> lookup a M' = Some (Cell g v0)) ->
  path_get q v0 = Some (enc_context ds revision) -> context_fits ds ->
  passes M arg (raw_definition id name Ps R t) ->
  fits_index id -> fits_size (String.length name) -> fits_size (List.length Ps) -> every fits_type Ps -> fits_type R ->
  fits_term t ->
  admitted (NativeObligations.rows_of ds) ->
  wp (kernel refuse (context_function "Context::define" 0) [RLoc (Place a None q); arg])
    (fun s res => exists ds' revision', fetch (memory s) (Place a None q) = Some (enc_context ds' revision') /\
       context_fits ds' /\ admitted (NativeObligations.rows_of ds'))
    (fun s e => fetch (memory s) (Place a None q) = Some (enc_context ds revision))
    (State M n).
Proof.
  intros refuse a q g v0 arg ds revision id name Ps R t M n B La Fq Hds G Fi Fn Fl Fp FR Ft Ad.
  eapply wp_mono;
    [exact (define_refines refuse a q g v0 arg ds revision id name Ps R t M n B La Fq Hds G Fi Fn Fl Fp FR Ft Ad) | |].
  - intros s res [(d & r' & g' & v' & M' & _ & _ & _ & _ & F & _ & _ & _ & _ & _ & _ & A & Fd & _)
                 | (e & M' & _ & _ & _ & _ & _ & F & _)].
    + exists (ds ++ [d])%list, r'. split; [exact F|]. split; [exact Fd|].
      unfold NativeObligations.rows_of in *. rewrite map_app. cbn [map]. apply admitted_more; assumption.
    + exists ds, revision. split; [exact F|]. split; [exact Hds | exact Ad].
  - intros s e (_ & M' & _ & _ & _ & F & _). exact F.
Qed.

(* The default-constructed Context holds no definitions, which are admitted. *)
Lemma empty_context_admitted : admitted (NativeObligations.rows_of []) /\ context_fits [].
Proof. split; [constructor | split; [unfold fits_size; cbn; lia | exact I]]. Qed.
