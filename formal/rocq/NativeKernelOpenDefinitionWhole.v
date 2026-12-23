(* The guarded `Context::define` on whole definitions: the last statement of
   NativeKernelOpenDefinition, proved.

   All walks answer true, and the statements after the guard are those of the
   pinned text. They are run here as NativeKernelDefine runs the pinned text
   (`pinned_rest_ends`), from any counter the guard leaves, so the guarantee is
   the same: define appends the definition the object is, admitted under a new
   revision, or refuses it, or gets no storage; the Context changes in the
   first case only (`candidate_definition_refinement`, `definition_keeps_whole`).

   With the refusal of gaps every call ends, whatever Definition the caller
   built (`every_definition_terminates`), and a Context that held admitted
   definitions still does (`every_definition_keeps_admitted`): no gap gets into
   a Context. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize Linear NativeContextAdmission NativeTypeAdmission NativeExecution
  NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxRepresentation
  NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees
  NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelTerms NativeKernelDescriptions
  NativeKernelSubstitution NativeKernelContext NativeKernelPrimitiveTypes NativeKernelNormalization NativeKernelSizes
  NativeKernelDefinitions NativeKernelFloatTypes EvidenceReplay ContextAdmission NativeKernelRepresentation NativeKernelSoundness
  NativeKernelDefine NativeKernelDefinitionRefinement NativeObligations
  NativeKernelOpenObjects NativeKernelOpenDefinition NativeKernelGuardDefineText NativeKernelGuardDefineRun NativeKernelGuardDefineEntry NativeKernelOpenDefinitionRefusal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* The statements after the guard.                                          *)

(* They run with the parameter in the cell n1, on the store M1 that making it
   left, where the Context is the object at the path q of the object v0 of the
   cell a and does not hold the identifier. The script is that of
   NativeKernelDefine.define_core_at after its test of the identifier. *)
Lemma pinned_rest_ends : forall refuse a q g v0 ds r id name Ps R t M1 n1 n m,
  below n1 M1 -> n <= n1 -> n1 < m -> lookup a M1 = Some (Cell g v0) ->
  path_get q v0 = Some (enc_context ds r) -> context_fits ds ->
  fits_index id -> fits_size (String.length name) -> fits_size (List.length Ps) -> every fits_type Ps -> fits_type R ->
  fits_term t -> definition_of ds id = None ->
  wp (pinned_rest refuse (Place a None q) (at_cell n1))
    (fun s c => wp (returned define_kind c) (popping n1 (defines_at M1 a q v0 ds id name Ps R t n)) (popping n1 (returns M1 n only_allocation)) s)
    (popping n1 (returns M1 n only_allocation)) (State ((n1, Cell 0 (raw_definition id name Ps R t)) :: M1) m).
Proof.
  intros refuse a q g v0 ds r id name Ps R t M1 n1 n m B1 L1 Lm La1 Fq Hds Fi Fn Fl Fp FR Ft Old.
  assert (F : fetch M1 (Place a None q) = Some (enc_context ds r)) by (rewrite (fetch_cell_path _ _ _ _ _ La1); exact Fq).
  pose proof (B1 _ _ La1) as Ha. unfold raw_definition.
  lazymatch goal with |- wp ?m ?Q ?E ?s => let r := eval residual in m in change (wp r Q E s) end.
  numerals. crun.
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
  all: try lazymatch goal with |- wp (kernel _ _ [RLoc ?pa; RLoc ?pv; RLoc ?pb; RLoc ?pl; RVal (VInt ?l ?z)]) _ _ (State ?N ?k) =>
    eapply wp_pure;
    [ eapply (type_of_impl_rule float_literal_type_refines_proof float_primitive_type_refines_proof _ t _ _ _ _ l z ds r (rev Us)
               (Limits 1048576%Z 512 256 64 256 (2 ^ 14)) N k);
      [ below_tac | gives_tac | assumption
      | left; eexists; cbn [gives]; rewrite rev_involutive; fetch_tac
      | assumption | assumption | gives_tac | assumption
      | gives_tac | unfold limits_fit, fits_word, fits_index; repeat split; cbn; lia | eauto with kernel_specs ]
    | result_tac; shapes | cbv beta; intros ] end.
  all: crun.
  (* append_definition: the token first, then push_back, then the token is kept. *)
  all: try match goal with |- wp (kernel _ 51%positive _) _ _ _ => enter end. all: crun.
  all: try (apply wp_shared_tag; cbn [memory next]; crun).
  (* Both writes are to members of the context at q. *)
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

(* ------------------------------------------------------------------------ *)
(* A call.                                                                  *)

(* NativeKernelDefine.define_core_at, of the candidate. *)
Lemma candidate_define_at : forall refuse a q g v0 arg ds r id name Ps R t M n,
  below n M -> (forall M', passed M arg M' -> lookup a M' = Some (Cell g v0)) ->
  path_get q v0 = Some (enc_context ds r) -> context_fits ds ->
  passes M arg (raw_definition id name Ps R t) ->
  fits_index id -> fits_size (String.length name) -> fits_size (List.length Ps) -> every fits_type Ps -> fits_type R ->
  fits_term t ->
  wp (candidate refuse define_point [RLoc (Place a None q); arg])
    (fun s res => exists M', passed M arg M' /\ defines_at M' a q v0 ds id name Ps R t n s res)
    (fun s e => exists M', passed M arg M' /\ returns M' n only_allocation s e) (State M n).
Proof.
  intros refuse a q g v0 arg ds r id name Ps R t M n B La Fq Hds G Fi Fn Fl Fp FR Ft.
  destruct (fits_walk_definition id name Ps R t Fp FR Ft) as [W E]. rewrite <- (walked_definition _ W) in E.
  change (definition_object id name Ps R t) with (raw_definition id name Ps R t) in E. rewrite <- E in G.
  eapply (guarded_call refuse (Place a None q) arg _ ds r M n); [exact B | exact G | exact Fi | | | |].
  - intros M' Pd. rewrite (fetch_cell_path _ _ _ _ _ (La M' Pd)). exact Fq.
  - intros M' m x Pd Lm X. exists M'. split; [exact Pd|]. unfold returns. auto.
  - intros M' m text Pd Lm _. exists M'. split; [exact Pd|]. split; [exact Lm|]. right. split; [|reflexivity].
    eexists. split; [reflexivity|]. apply error_of_core. lia.
  - intros M' k m Pd Lk Lm Bk Old. apply (guard_lets_through refuse _ (at_cell k) (any_of_definition id name Ps R t)); [below_tac | fetch_tac | exact W |].
    intros m' Lm'. rewrite E.
    assert (Keep : forall s res, popping k (defines_at M' a q v0 ds id name Ps R t n) s res ->
                                 popping k (fun s res => exists M', passed M arg M' /\ defines_at M' a q v0 ds id name Ps R t n s res) s res).
    { intros s res. unfold popping. destruct (memory s) as [|[b c] h]; [auto|]. intros [Eb H]. split; [exact Eb|]. exists M'. exact (conj Pd H). }
    assert (KeepX : forall s e, popping k (returns M' n only_allocation) s e ->
                                popping k (fun s e => exists M', passed M arg M' /\ returns M' n only_allocation s e) s e).
    { intros s e. unfold popping. destruct (memory s) as [|[b c] h]; [auto|]. intros [Eb H]. split; [exact Eb|]. exists M'. exact (conj Pd H). }
    eapply wp_mono;
      [exact (pinned_rest_ends refuse a q g v0 ds r id name Ps R t M' k n m' Bk Lk ltac:(lia) (La M' Pd) Fq Hds Fi Fn Fl Fp FR Ft Old) | | exact KeepX].
    intros s c H. eapply wp_mono; [exact H | exact Keep | exact KeepX].
Qed.

(* ------------------------------------------------------------------------ *)
(* The guarantee.                                                           *)

(* NativeObligations.run_define, of the candidate. *)
Definition candidate_run_define (x : extension) : option (outcome state rv) :=
  candidate (host x) candidate_define_point [RLoc (context_place x); definition_argument x] (host_depth x) (store_before x).
Lemma extension_ends : forall x, extendable x -> exists o,
  ends (candidate (host x) candidate_define_point [RLoc (context_place x); definition_argument x]) (store_before x) o /\
  match o with
  | Returned _ _ => extends_well x (Some o)
  | Raised after e => storage_failure e = true /\ next (store_before x) <= next after /\ handed_over x (memory after) /\
      fetch (memory after) (context_place x) = Some (context_before x)
  | Undefined | Terminated => False
  end.
Proof.
  intros x (B & F & _ & Arg & Apart & Pc & Pd). rewrite (proj1 candidate_define_is_there).
  apply hosted_representable, context_member_fits in Pc. apply hosted_representable, definition_object_fits in Pd. destruct Pd as (Fi & Fn & Fl & Fp & FR & Ft).
  apply argument_passes in Arg. pose proof (handed_over_passed x) as Over.
  destruct x as [refuse low dep [M n] a q ds rev id name Ps R t arg]. unfold context_place, context_before, given_definition in *.
  cbn [host host_low_byte_first host_depth store_before context_cell context_path context_definitions context_revision
    given_id given_name given_parameters given_result given_body definition_argument memory next] in *.
  unfold fetch in F. cbn [root version path current] in F. destruct (lookup a M) as [[g v0]|] eqn:La; [|discriminate F]. cbn [contents] in F.
  destruct (passed_apart M arg a g v0 q _ La F Apart) as (v1 & F1 & La1).
  assert (NP : forall x y, enc_context ds rev <> VPair x y) by (unfold enc_context, VPair; intros x y E; discriminate E).
  destruct (candidate_define_at refuse a q g v1 arg ds rev id name Ps R t M n B La1 F1 Pc Arg Fi Fn Fl Fp FR Ft) as [o [Ends H]].
  exists o. split; [exact Ends|]. destruct o as [s res|s e| |]; try exact H; destruct H as (M' & Pd & H); pose proof (La1 M' Pd) as Lc.
  - destruct H as [Hn H]. cbn [extends_well]. unfold context_place, context_before, denoted.
    cbn [host store_before context_cell context_path context_definitions context_revision given_id given_name given_parameters given_result given_body memory next].
    split; [exact Hn|]. exists M'. split; [exact (Over M' Pd)|].
    destruct H as [(-> & d & g' & k & v2 & Ei & En & Ep & ER & Eb & Ad & _ & Lk & Pv & Em) | ((e & -> & _) & Em)].
    + left. exists d, k, g, v1, g', v2. split; [reflexivity|]. split; [exact (conj Ei (conj En (conj Ep (conj ER (eq_sym (encoded_term _ _ Eb))))))|].
      split; [rewrite Ei; exact Ad|]. split; [exact Lc|]. split; [exact Pv|]. split; [exact Em|]. split; [|exact Lk].
      rewrite Em, (fetch_cell_path a g' v2 q _ (update_same a (Cell g' v2) M' _ Lc)). exact (path_get_set _ _ _ _ _ F1 NP Pv).
    + right. exists e. split; [reflexivity|]. split; [exact Em|]. rewrite Em, (fetch_cell_path _ _ _ _ _ Lc). exact F1.
  - destruct H as (Em & Hn & X). split; [exact X|]. split; [exact Hn|]. rewrite Em. split; [exact (Over M' Pd)|].
    rewrite (fetch_cell_path _ _ _ _ _ Lc). exact F1.
Qed.

(* NativeObligations.native_definition_refinement, of the candidate. *)
Theorem candidate_definition_refinement : forall x, extendable x -> extends_well x (candidate_run_define x).
Proof.
  intros x Hx. unfold candidate_run_define. destruct (candidate _ _ _ _ _) as [o'|] eqn:E; [|exact I].
  destruct (extension_ends x Hx) as [o [[N R] H]].
  pose proof (candidate_deeper _ _ _ _ _ (Nat.max (host_depth x) N) _ (Nat.le_max_l _ _) E) as E'.
  rewrite (R (Nat.max (host_depth x) N) (Nat.le_max_r _ _)) in E'. injection E' as ->.
  destruct o' as [s r|s e| |]; try exact H. destruct H as (A & H). split; [exact A|]. split; [|exact H].
  destruct (candidate_refused _ _ _ _ _ _ _ E A) as (op & i & ds & S). exact (serve_failure _ op ds i e S).
Qed.
Theorem definition_keeps_whole : native_definition_keeps_whole.
Proof. intros x Hx W. exact (candidate_definition_refinement (whole_extension x) (whole_extension_extendable x Hx W)). Qed.

(* ------------------------------------------------------------------------ *)
(* Every Definition, whole or not.                                          *)

Theorem every_definition_terminates : forall x, open_extendable x -> exists d, forall more,
  candidate (open_host x) candidate_define_point [RLoc (open_context_place x); open_definition_argument x] (d + more) (open_store x) <> None.
Proof.
  intros x Hx. destruct (walk_definition (open_given x)) eqn:W; [|exact (definition_terminates_on_gaps x Hx W)].
  destruct (extension_ends (whole_extension x) (whole_extension_extendable x Hx W)) as [o [[N R] _]]. exists N. intros more E.
  specialize (R (N + more) (Nat.le_add_r N more)). exact (eq_ind (Some o) (fun o => match o with None => False | Some _ => True end) I None (eq_trans (eq_sym R) E)).
Qed.
(* What the Context holds after a call that returned is admitted. *)
Theorem every_definition_keeps_admitted : forall x after r, open_extendable x -> open_run_define x = Some (Returned after r) ->
  exists ds revision, fetch (memory after) (open_context_place x) = Some (enc_context ds revision) /\ admitted (rows_of ds).
Proof.
  intros x after r Hx Run. pose proof Hx as (_ & _ & Ad & _). destruct (walk_definition (open_given x)) eqn:W.
  - pose proof (definition_keeps_whole x Hx W) as H. rewrite Run in H. cbn [extends_well] in H.
    destruct H as [_ [M [_ [(d & revision & g & v & g' & v' & _ & _ & A & _ & _ & _ & F & _) | (e & _ & _ & F)]]]].
    + exists (open_held x ++ [d])%list, (Some revision). split; [exact F|]. unfold rows_of. rewrite map_app. cbn [map]. apply admitted_more; [exact Ad | exact A].
    + exists (open_held x), (open_held_revision x). exact (conj F Ad).
  - pose proof (definition_refuses_gaps x Hx W) as H. rewrite Run in H. destruct H as (_ & _ & F).
    exists (open_held x), (open_held_revision x). exact (conj F Ad).
Qed.
