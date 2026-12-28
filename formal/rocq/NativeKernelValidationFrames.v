(* Public validation runs before the premise buffer exists. Preserve its
   single-buffer specification while dispatching all recursive validations
   and both equality sides through the selected type query. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxHeapLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions NativeKernelEvidence NativeTypeAdmission
  NativeKernelChecker NativeKernelSizes NativeKernelValidation NativeCxxPlatform NativeCxxOperandSelection
  NativeKernelBranchOrder NativeKernelWalkInputs NativeKernelMotiveInput.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Abbreviation validation_id := (check_function "validate_proposition" 0) (only parsing).
Definition validation_program (E : platform) :
    (list rv -> exec rv) -> (list rv -> exec rv) -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d e => kernel_body E (kernel E) validation_id [a;b;c;d;e]) in
        let body := eval residual in src in
        let self := constr:(kernel E validation_id) in
        let ask := constr:(kernel E (context_function "type_of" 0)) in
        let lifted := eval pattern ask, self in body in
        lazymatch lifted with ?f _ _ => exact f end).

Definition validation_layer E order child args :=
  match args with
  | [a;b;c;d;e] => validation_program E (type_target E order) child a b c d e
  | _ => undefined
  end.

Lemma original_validation : forall E a b c d e,
  validation_layer E None (kernel E validation_id) [a;b;c;d;e] =
    kernel_body E (kernel E) validation_id [a;b;c;d;e].
Proof.
  intros. let source := constr:(fun x y z u v => kernel_body E (kernel E) validation_id [x;y;z;u;v]) in
  let body := eval residual in source in
  let call := eval cbv beta in (body a b c d e) in
  exact (@eq_refl _ call).
Qed.

Fixpoint validation_frames E pick h : list rv -> exec rv :=
  match h with
  | 0 => fun _ => diverge
  | S k => validation_layer E (Some pick) (validation_frames E pick k)
  end.

Definition validation_case (check : list rv -> exec rv) (P : native_prop) : Prop :=
  forall ds L G pc pl b pd depth N n,
  alone_state ds L G pc pd pl N n -> gives N b (enc_prop P) -> fits_prop P -> away b pl pl -> (Z.of_nat depth < 4294967296)%Z ->
  wp (check
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (framed_post N n pl pl (locals_value G) (locals_value G) (validated ds G P))
    (disturbed_post N n pl pl only_allocation) (State N n).
Definition validation_below (check : list rv -> exec rv) (j : nat) : Prop :=
  forall P, native_prop_size P < j -> validation_case check P.

Lemma invoke_validation : forall check j, validation_below check j ->
  forall ds L G pc pl b pd depth P N n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  native_prop_size P < j ->
  alone_state ds L G pc pd pl N n -> gives N b (enc_prop P) -> fits_prop P -> away b pl pl ->
  (Z.of_nat depth < 4294967296)%Z ->
  (forall gl m r, n <= m -> validated ds G P r -> Q (State (update pl (Cell gl (locals_value G)) N) m) r) ->
  (forall gl vl m x, n <= m -> only_allocation x -> E (State (update pl (Cell gl vl) N) m) x) ->
  wp (check
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))]) Q E (State N n).
Proof.
  intros check j V ds L G pc pl b pd depth P N n Q E Z S Gb Fb Ab D KQ KE.
  eapply wp_mono; [exact (V P Z ds L G pc pl b pd depth N n S Gb Fb Ab D) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. rewrite update_update. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. rewrite update_update. auto.
Qed.

Local Ltac enter_layer :=
  lazymatch goal with
  | |- wp (validation_layer ?E ?order ?child [?a;?b;?c;?d;?e]) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [validation_layer validation_program] in
      (validation_layer E order child [a;b;c;d;e]) in
    lazymatch term with context [type_target E order _] => idtac end;
    lazymatch term with context [child _] => change (wp term Q X s) end
  end.

#[local] Opaque type_target.
#[local] Ltac fgo ::=
  repeat (repeat (lazymatch goal with
    | |- context [admit_native_type ?T] =>
      is_var T; let U := fresh "U" in let AT := fresh "AT" in
      destruct (admit_native_type T) as [U|] eqn:AT;
      [ let Tok := fresh "Tok" in let Eq := fresh "Eq" in
        apply admitted_raw_type in AT as [Eq Tok]; subst T;
        match goal with F : fits_type (encode_native_type U) |- _ => apply ty_fits_iff in F end | ]
    | |- wp (part (at_cell _) (PIdx 0)) _ _ _ =>
      eapply wp_part_at; [cbn [memory root at_cell]; lookup_tac | reflexivity |]
    | |- wp (load (Place _ _ [PIdx _])) _ _ (State ((_,Cell _ (VVec _ _))::_) _) =>
      eapply wp_load; [cbn [memory]; unfold fetch; cbn [root]; rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity | reflexivity |]
    | |- wp (type_target _ _ _) _ _ _ =>
      first [branch_step | rebase; branch_step | fold_members; branch_step]
    | Y : rooted _ _ _ _ |- wp (?child _) _ _ _ =>
      tryif is_var child then
        let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in
        destruct Y as (q & -> & F & R); try rebase
      else fstep
    | |- wp (?child _) _ _ _ => tryif is_var child then fail else fstep
    | _ => fstep end); try (split_if; try (exfalso; congruence))).
Local Ltac validate_ih IH ds L H pl pa ::=
  lazymatch goal with |- wp (_ [_; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  let X := lazymatch goal with |- wp (_ [_; _; RLoc ?q; _; _]) _ _ _ =>
    lazymatch goal with _ : fetch _ q = Some (VObj _ [(_, enc_prop_node ?X)]) |- _ => X end end in
  eapply (invoke_validation _ _ IH ds L _ _ pl _ _ _ X); [cbn [native_prop_size] in *; lia | alone_state_tac | gives_tac | fits_tac | away_tac | lia | |];
  [ let gl := fresh "gl" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl m r Lm V
  | let gl := fresh "gl" in let vl := fresh "vl" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl m x Lm V ].
Local Ltac validator_prefix :=
  intros ds L G pc pl b pd depth N n St Gb FP Ab Dp;
  destruct St as (B & [Fds [revision Gc]] & [FL Gd] & Dmax & [gl Ll] & FG & LG & Ac & Ad);
  assert (pl < n) by (eapply B; eassumption);
  pose proof FP as FPs; cbn [fits_prop] in FPs; repeat match type of FPs with _ /\ _ => let F := fresh "FP" in destruct FPs as [F FPs] end;
  enter_layer; bind_framed; fgo;
  try solve [close_framed; refused_tac | close_disturbed].

#[local] Ltac lia ::=
  first [frame_order |
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker].
#[local] Unset Lia Cache.
#[local] Set Default Proof Using "All".

Section Validation.
Hypothesis describe_kind_ok : describe_kind_refines.

Let describe_kind_rule := rule describe_kind_ok.

#[local] Hint Resolve describe_kind_rule is_supported_type_spec : kernel_specs.
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
#[local] Hint Resolve ty_type_compares : comparisons.
#[local] Hint Extern 1 (locals_at _ _ _) => eapply locals_here; [lookup_tac | assumption | assumption] : kernel_specs.
#[local] Hint Extern 1 (context_at _ _ _) => split; [eassumption | eexists; gives_tac] : kernel_specs.
#[local] Hint Extern 1 (limits_at _ _ _) => split; [eassumption | gives_tac] : kernel_specs.

Local Ltac validation_steps IH ds L H pl pa :=
  fgo; open_results; fgo; try solve [close_disturbed | close_rejected | close_valid | close_equality];
  try (match goal with |- context [NativeTypeAdmission.admit_native_type ?T] =>
         let U := fresh "U" in let AT := fresh "AT" in
         destruct (NativeTypeAdmission.admit_native_type T) as [U|] eqn:AT;
         [ let Tok := fresh "Tok" in apply admitted_raw_type in AT as [-> Tok] | ];
         validation_steps IH ds L H pl pa end);
  try (lazymatch goal with |- wp (?child _) _ _ _ => is_var child;
         validate_call IH ds L H pl pa; validation_steps IH ds L H pl pa end).

Local Lemma layer_equal : forall E order child j, validation_below child j ->
  forall T x y, native_prop_size (NEq T x y) <= j ->
  validation_case (validation_layer E order child) (NEq T x y).
Proof. intros E order child j IH T x y Z.
  validator_prefix. all: validation_steps IH ds L (@nil (prop * nat)) pl pl.
Qed.

Local Lemma layer_all : forall E order child j, validation_below child j ->
  forall T P, native_prop_size (NAll T P) <= j ->
  validation_case (validation_layer E order child) (NAll T P).
Proof. intros E order child j IH T P Z.
  validator_prefix. all: validation_steps IH ds L (@nil (prop * nat)) pl pl.
Qed.

Local Lemma layer_implies : forall E order child j, validation_below child j ->
  forall P R, native_prop_size (NImp P R) <= j ->
  validation_case (validation_layer E order child) (NImp P R).
Proof. intros E order child j IH P R Z.
  validator_prefix. all: validation_steps IH ds L (@nil (prop * nat)) pl pl.
Qed.

Local Lemma layer_and : forall E order child j, validation_below child j ->
  forall P R, native_prop_size (NAnd P R) <= j ->
  validation_case (validation_layer E order child) (NAnd P R).
Proof. intros E order child j IH P R Z.
  validator_prefix. all: validation_steps IH ds L (@nil (prop * nat)) pl pl.
Qed.

Local Lemma layer_or : forall E order child j, validation_below child j ->
  forall P R, native_prop_size (NOr P R) <= j ->
  validation_case (validation_layer E order child) (NOr P R).
Proof. intros E order child j IH P R Z.
  validator_prefix. all: validation_steps IH ds L (@nil (prop * nat)) pl pl.
Qed.

Local Lemma layer_false : forall E order child j, validation_below child j ->
  native_prop_size NFalse <= j ->
  validation_case (validation_layer E order child) NFalse.
Proof. intros E order child j IH Z.
  validator_prefix. all: validation_steps IH ds L (@nil (prop * nat)) pl pl.
Qed.

Local Lemma layer_exists : forall E order child j, validation_below child j ->
  forall T P, native_prop_size (NEx T P) <= j ->
  validation_case (validation_layer E order child) (NEx T P).
Proof. intros E order child j IH T P Z.
  validator_prefix. all: validation_steps IH ds L (@nil (prop * nat)) pl pl.
Qed.

Lemma validation_step : forall E order child j,
  validation_below child j -> forall P, native_prop_size P <= j ->
  validation_case (validation_layer E order child) P.
Proof.
  intros E order child j IH P Z. destruct P;
    first [ eapply layer_equal | eapply layer_all | eapply layer_implies | eapply layer_and
          | eapply layer_or | eapply layer_false | eapply layer_exists ]; first [exact IH | exact Z].
Qed.

Theorem validate_with_queries : forall E pick h, validation_below (validation_frames E pick h) h.
Proof.
  intros E pick h. induction h as [|h IH]; intros P Z; [lia|].
  exact (validation_step E (Some pick) _ h IH P ltac:(lia)).
Qed.
End Validation.

Lemma validation_height : forall P, native_prop_size P <= object_nodes (enc_prop P).
Proof.
  induction P; unfold enc_prop in *;
    cbn [enc_prop_node object_nodes box snd fold_right native_prop_size] in *; lia.
Qed.

Example empty_validation_frames : forall E pick args Q X s,
  ~ wp (validation_frames E pick 0 args) Q X s.
Proof.
  intros E pick args Q X s (o & (n & Run) & Post).
  specialize (Run n (le_n n)). discriminate.
Qed.
