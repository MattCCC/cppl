(* What `Context::define` does with a Definition that has a gap: the first three
   statements of NativeKernelOpenDefinition, proved.

   A call with a valueless variant in a parameter type, in the result type or
   anywhere in the body ends, with a CoreError or without storage for it or for
   the parameter. The Context is as it was, and so is every other object of the
   caller but one the Definition was moved from (`definition_refuses_gaps`,
   `definition_terminates_on_gaps`). The CoreError has the kind and, but for an
   identifier that is held already, the text RFC 0069 gives it
   (`definition_gap_refusal_is`). Runs show such refusals, one for each of the
   places of a gap, and one of a Definition that was moved from
   (`each_definition_gap_refused`, `definition_gap_refused_somewhere`). *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxFrames NativeCxxRepresentation NativeKernelProgram NativeKernelDepth NativeKernelEncoding NativeKernelRepresentation NativeKernelInterface NativeKernelLogic NativeKernelContext NativeKernelDefine
  NativeKernelDefinitionRefinement ContextAdmission NativeObligations NativeKernelSoundness NativeKernelOpenObjects NativeKernelOpenDefinition NativeKernelGuardDefineEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* What an extendable call gives.                                           *)

Definition open_define_arguments (x : open_extension) : list rv := [RLoc (open_context_place x); open_definition_argument x].
Lemma open_definition_index : forall x, open_extendable x -> fits_index (any_id (open_given x)).
Proof.
  intros x (_ & _ & _ & _ & _ & _ & H). pose proof (Forall_inv (native_representable _ _ _ _ H)) as R. cbv beta in R.
  destruct (open_given x) as [id name Ps T t]. destruct R as ((R & _) & _). exact (index_fits _ R).
Qed.
Lemma open_argument_passes : forall x, open_extendable x -> passes (memory (open_store x)) (open_definition_argument x) (enc_any_definition (open_given x)).
Proof. intros x (_ & _ & _ & A & _). exact (argument_passes _ _ _ A). Qed.
(* The cell of the Context once the parameter is made, and what its place reads. *)
Lemma open_context_cell_passed : forall x, open_extendable x -> exists g v1, path_get (open_context_path x) v1 = Some (open_context_before x) /\
  forall M, passed (memory (open_store x)) (open_definition_argument x) M -> lookup (open_context_cell x) M = Some (Cell g v1).
Proof.
  intros x (_ & F & _ & _ & Apart & _). unfold open_context_place, fetch in F. cbn [root version path current] in F.
  destruct (lookup (open_context_cell x) (memory (open_store x))) as [[g v0]|] eqn:La; [|discriminate F]. cbn [contents] in F.
  destruct (passed_apart _ _ _ g v0 _ _ La F Apart) as (v1 & Fv & L). exists g, v1. exact (conj Fv L).
Qed.
Lemma open_context_passed : forall x M, open_extendable x -> passed (memory (open_store x)) (open_definition_argument x) M ->
  fetch M (open_context_place x) = Some (open_context_before x).
Proof.
  intros x M Hx Pd. destruct (open_context_cell_passed x Hx) as (g & v1 & Fv & L). unfold open_context_place.
  rewrite (fetch_cell_path _ _ _ _ _ (L M Pd)). exact Fv.
Qed.
Lemma open_handed_over_passed : forall x M, passed (memory (open_store x)) (open_definition_argument x) M -> open_handed_over x M.
Proof. intros x M H. unfold open_handed_over. destruct (open_definition_argument x); exact H. Qed.

(* ------------------------------------------------------------------------ *)
(* The refusal.                                                             *)

(* The CoreError a call with a gap is answered with on a Context that holds ds:
   the identifier is tested first, then the types are walked, then the body. *)
Definition gap_answer (ds : list definition) (d : any_definition) (r : rv) : Prop :=
  match definition_of ds (any_id d) with
  | Some _ => exists text, r = core_refusal (error_of 0 text)
  | None => r = core_refusal (gap_error d)
  end.
Theorem definition_gap_refused : forall refuse p arg d ds r M n, below n M -> passes M arg (enc_any_definition d) -> fits_index (any_id d) ->
  (forall M', passed M arg M' -> fetch M' p = Some (enc_context ds r)) -> walk_definition d = false ->
  wp (kernel refuse define_point [RLoc p; arg])
    (fun t res => gap_answer ds d res /\ n <= next t /\ passed M arg (memory t))
    (fun t x => only_allocation x /\ n <= next t /\ passed M arg (memory t)) (State M n).
Proof.
  intros refuse p arg d ds r M n B G Fi Fp Gap. apply wp_enter. rewrite define_body_binds. apply wp_chain.
  (* The parameter is made, which leaves the store M' of the caller, or a copy of
     it gets no storage. *)
  change (into refuse kernel_layout (RClass C_Definition) arg) with (chain (obtain refuse arg) (initialize refuse kernel_layout (RClass C_Definition))).
  apply wp_chain. eapply wp_obtain_passed;
    [exact G | reflexivity | apply any_definition_copies | reflexivity | reflexivity | unfold enc_any_definition, VPair; intros x y X; discriminate X | |].
  2: { intros x X Pd. split; [exact X | split; [exact (Nat.le_succ_diag_r n) | exact Pd]]. }
  intros M' k Pd Lk. apply wp_initialize_same; [reflexivity|]. apply wp_cell.
  assert (Bk : below k M') by (eapply passed_below; [exact Pd | eapply below_later; [exact B | exact Lk]]).
  (* The body, with the parameter in the cell k. *)
  eapply (define_enters refuse p (at_cell k) ds r d);
    [below_tac | eapply fetch_extends; [exact (Fp M' Pd) | extends_tac] | fetch_tac | exact Fi | | | |].
  - intros m x Lm X. split; [reflexivity | split; [exact X | split; [cbn [next]; lia | exact Pd]]].
  - intros m text Lm Held. split; [reflexivity | split; [|split; [cbn [next]; lia | exact Pd]]]. unfold gap_answer.
    destruct (definition_of ds (any_id d)); [exists text; reflexivity | contradiction].
  - intros m Lm New _. split; [reflexivity | split; [|split; [cbn [next]; lia | exact Pd]]]. unfold gap_answer. rewrite New. reflexivity.
  - intros m _ _ Whole. rewrite Gap in Whole. discriminate Whole.
Qed.
Lemma answer_is_error : forall ds d r, gap_answer ds d r -> exists e, r = core_refusal e.
Proof. intros ds d r H. unfold gap_answer in H. destruct (definition_of ds (any_id d)); [destruct H as [text H]|]; eexists; exact H. Qed.

(* On every platform: of its own one an extendable call asks only where objects
   lie. *)
Lemma definition_gap_ends : forall refuse x, open_extendable x -> definition_has_gap x -> exists o,
  ends (kernel refuse define_point (open_define_arguments x)) (open_store x) o /\
  match o with
  | Returned t r => gap_answer (open_held x) (open_given x) r /\ next (open_store x) <= next t /\
      passed (memory (open_store x)) (open_definition_argument x) (memory t)
  | Raised t e => only_allocation e /\ next (open_store x) <= next t /\
      passed (memory (open_store x)) (open_definition_argument x) (memory t)
  | Undefined | Terminated => False
  end.
Proof.
  intros refuse x Hx Gap. unfold open_define_arguments.
  pose proof (open_argument_passes x Hx) as G. pose proof (open_definition_index x Hx) as Fi. pose proof (open_context_passed x) as Fc.
  pose proof (proj1 Hx) as B. destruct (open_store x) as [M n] eqn:St. cbn [memory next] in *.
  apply (definition_gap_refused refuse (open_context_place x) (open_definition_argument x) (open_given x) (open_held x) (open_held_revision x) M n B G Fi);
    [intros M' Pd; exact (Fc M' Hx Pd) | exact Gap].
Qed.
Lemma passed_refuses : forall x M, open_extendable x -> passed (memory (open_store x)) (open_definition_argument x) M ->
  open_handed_over x M /\ fetch M (open_context_place x) = Some (open_context_before x).
Proof. intros x M Hx Pd. exact (conj (open_handed_over_passed x _ Pd) (open_context_passed x _ Hx Pd)). Qed.

Lemma definition_gap_run : forall x o, open_extendable x -> definition_has_gap x -> open_run_define x = Some o ->
  match o with Returned _ r => gap_answer (open_held x) (open_given x) r | _ => True end /\ refuses_definition x (Some o).
Proof.
  intros x o' Hx Gap E. unfold open_run_define in E. fold (open_define_arguments x) in E.
  destruct (definition_gap_ends (open_host x) x Hx Gap) as [o [[N R] H]].
  pose proof (kernel_deeper _ _ _ _ _ (Nat.max (open_host_depth x) N) _ (Nat.le_max_l _ _) E) as E'.
  rewrite (R (Nat.max (open_host_depth x) N) (Nat.le_max_r _ _)) in E'. injection E' as ->.
  destruct o' as [t r|t e| |]; cbn [refuses_definition]; try contradiction; destruct H as (H & _ & Pd).
  - split; [exact H|]. exact (conj (answer_is_error _ _ _ H) (passed_refuses x _ Hx Pd)).
  - split; [exact I|]. split; [exact H|]. split; [|exact (passed_refuses x _ Hx Pd)].
    destruct (kernel_refused _ _ _ _ _ _ _ E H) as (op & i & ds & S). exact (serve_failure _ op ds i e S).
Qed.
Theorem definition_refuses_gaps : native_definition_refuses_gaps.
Proof.
  intros x Hx Gap. pose proof (definition_gap_run x) as H. destruct (open_run_define x) as [o|]; [|exact I]. exact (proj2 (H o Hx Gap eq_refl)).
Qed.
(* The CoreError is the one RFC 0069 names: of an identifier that is held
   already, else of a type with a gap, else of the body. *)
Theorem definition_gap_refusal_is : forall x after r, open_extendable x -> definition_has_gap x -> open_run_define x = Some (Returned after r) ->
  gap_answer (open_held x) (open_given x) r.
Proof. intros x after r Hx Gap E. exact (proj1 (definition_gap_run x _ Hx Gap E)). Qed.

Theorem definition_terminates_on_gaps : native_definition_terminates_on_gaps.
Proof.
  intros x Hx Gap. destruct (definition_gap_ends (open_host x) x Hx Gap) as [o [[N R] _]]. exists N. intros more. fold (open_define_arguments x).
  rewrite (R (N + more) ltac:(lia)). discriminate.
Qed.

(* ------------------------------------------------------------------------ *)
(* Calls that are refused.                                                  *)

(* An empty Context in cell 0 of the caller, and the Definition handed over as a
   temporary. *)
Definition plain_open_extension (d : any_definition) : open_extension :=
  OpenExtension plain_platform true (Z.to_nat 20000) (State [(0, Cell 0 (enc_context [] None))] 1) 0 [] [] None d (RVal (enc_any_definition d)).
(* The Definition in cell 1 of the caller, handed over by `std::move`. *)
Definition moved_open_extension (d : any_definition) : open_extension :=
  OpenExtension plain_platform true (Z.to_nat 20000) (State [(1, Cell 0 (enc_any_definition d)); (0, Cell 0 (enc_context [] None))] 2) 0 [] [] None d
    (RMove (at_cell 1)).
Lemma plain_open_extendable : forall d, laid_out plain_platform kernel_underlying [enc_any_definition d] = true ->
  open_extendable (plain_open_extension d) /\ open_extendable (moved_open_extension d).
Proof.
  intros d Hd.
  assert (Hc : native plain_platform true kernel_underlying [enc_context [] None]) by (apply laid_out_native; vm_compute; reflexivity).
  split; (split; [intros a c H; cbn in *; repeat (destruct a as [|a]; [lia|]); discriminate H|]; split; [reflexivity|]; split; [constructor|];
    split; [intros e; reflexivity|]; split; [intros p H|]; [|split; [exact Hc | apply laid_out_native, Hd]]).
  - discriminate H.
  - injection H as <-. intros H. discriminate H.
Qed.
Definition refused_definition (kind : Z) (x : open_extension) : Prop := open_extendable x /\ definition_has_gap x /\ exists after detail,
  open_run_define x = Some (Returned after (RVal (VExp RUnit (RClass C_CoreError) false
    (VObj C_CoreError [(F_kind, VEnum E_CoreErrorKind kind); (F_detail, VStr detail)])))).
Ltac refused_definition_now :=
  split; [apply plain_open_extendable; vm_compute; reflexivity | split; [reflexivity | eexists _, _; vm_compute; reflexivity]].
(* A gap in a parameter type and in the result type (CoreErrorKind::MalformedType),
   the body itself and an operand in it (CoreErrorKind::MalformedPrimitive), and
   the last again for a Definition that is moved from. *)
Definition byte_type : any_type := RawInt 8 0.
Theorem each_definition_gap_refused :
  refused_definition 7 (plain_open_extension (AnyDefinition 0 "f" [byte_type; RawInvalid] byte_type (AnyVar 0))) /\
  refused_definition 7 (plain_open_extension (AnyDefinition 0 "f" [byte_type] RawInvalid (AnyVar 0))) /\
  refused_definition 6 (plain_open_extension (AnyDefinition 0 "f" [byte_type] byte_type NoTerm)) /\
  refused_definition 6 (plain_open_extension (AnyDefinition 0 "f" [byte_type] byte_type (AnyPrim 0 8 0 [AnyVar 0; NoTerm]))) /\
  refused_definition 6 (moved_open_extension (AnyDefinition 0 "f" [byte_type] byte_type (AnyPrim 0 8 0 [AnyVar 0; NoTerm]))).
Proof. split; [refused_definition_now | split; [refused_definition_now | split; [refused_definition_now | split; refused_definition_now]]]. Qed.
Theorem definition_gap_refused_somewhere : definition_gap_refusal_reachable.
Proof.
  destruct each_definition_gap_refused as [(Hx & Gap & after & detail & R) _]. eexists _, after, _. exact (conj Hx (conj Gap R)).
Qed.

(* Calls that meet the premises of the statements, with a gap and without. *)
Theorem a_definition_with_a_gap : exists (x : open_extension) (_ : open_extendable x) (_ : definition_has_gap x), True.
Proof. destruct definition_gap_refused_somewhere as (x & _ & _ & Hx & Gap & _). exists x, Hx, Gap. exact I. Qed.
Theorem a_whole_definition : exists (x : open_extension) (_ : open_extendable x) (_ : walk_definition (open_given x) = true), True.
Proof.
  pose (d := AnyDefinition 0 "f" [byte_type] byte_type (AnyVar 0)).
  assert (Hx : open_extendable (plain_open_extension d)) by (apply plain_open_extendable; vm_compute; reflexivity).
  exists (plain_open_extension d), Hx, eq_refl. exact I.
Qed.
