(* What the guarded `Context::define` does with a Definition that has a gap: the
   first three statements of NativeKernelOpenDefinition, proved.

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
  NativeCxxFrames NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation NativeKernelInterface NativeKernelLogic NativeKernelContext NativeKernelDefine NativeKernelDefinitionRefinement
  ContextAdmission NativeObligations NativeKernelSoundness NativeKernelOpenObjects NativeKernelOpenDefinition NativeKernelGuardDefineText NativeKernelGuardDefineRun NativeKernelGuardDefineEntry.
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
Definition declined_as (e : value) : rv := RVal (VExp RUnit (RClass C_CoreError) false e).
Definition gap_answer (ds : list definition) (d : any_definition) (r : rv) : Prop :=
  match definition_of ds (any_id d) with
  | Some _ => exists text, r = declined_as (error_of 0 text)
  | None => r = declined_as (gap_error d)
  end.
Theorem definition_gap_refused : forall refuse p arg d ds r M n, below n M -> passes M arg (enc_any_definition d) -> fits_index (any_id d) ->
  (forall M', passed M arg M' -> fetch M' p = Some (enc_context ds r)) -> walk_definition d = false ->
  wp (candidate refuse define_point [RLoc p; arg])
    (fun t res => gap_answer ds d res /\ passed M arg (memory t))
    (fun t x => only_allocation x /\ passed M arg (memory t)) (State M n).
Proof.
  intros refuse p arg d ds r M n B G Fi Fp Gap. unfold gap_answer. eapply guarded_call; [exact B | exact G | exact Fi | exact Fp | | |]; cbn [memory].
  - intros M' m x Pd _ X. auto.
  - intros M' m text Pd _ Held. destruct (definition_of ds (any_id d)); [|contradiction]. split; [|exact Pd]. exists text. reflexivity.
  - intros M' k m Pd Lk Lm Bk New. rewrite New. eapply wp_mono; [apply (guard_refuses refuse p (at_cell k) d); [below_tac | fetch_tac | exact Gap] | |].
    + intros t c (m' & -> & _ & ->). unfold declined. apply wp_ret. split; [reflexivity|]. cbn [memory next]. split; [reflexivity | exact Pd].
    + intros t x (m' & -> & _ & X). split; [reflexivity|]. cbn [memory next]. auto.
Qed.
Lemma answer_is_error : forall ds d r, gap_answer ds d r -> exists e, r = declined_as e.
Proof. intros ds d r H. unfold gap_answer in H. destruct (definition_of ds (any_id d)); [destruct H as [text H]|]; eexists; exact H. Qed.

Lemma definition_gap_ends : forall x, open_extendable x -> definition_has_gap x -> exists o,
  ends (candidate (open_host x) candidate_define_point (open_define_arguments x)) (open_store x) o /\
  match o with
  | Returned t r => gap_answer (open_held x) (open_given x) r /\ passed (memory (open_store x)) (open_definition_argument x) (memory t)
  | Raised t e => only_allocation e /\ passed (memory (open_store x)) (open_definition_argument x) (memory t)
  | Undefined | Terminated => False
  end.
Proof.
  intros x Hx Gap. rewrite (proj1 candidate_define_is_there). unfold open_define_arguments.
  pose proof (open_argument_passes x Hx) as G. pose proof (open_definition_index x Hx) as Fi. pose proof (open_context_passed x) as Fc.
  pose proof (proj1 Hx) as B. destruct (open_store x) as [M n] eqn:St. cbn [memory next] in *.
  apply (definition_gap_refused (open_host x) (open_context_place x) (open_definition_argument x) (open_given x) (open_held x) (open_held_revision x) M n B G Fi);
    [intros M' Pd; exact (Fc M' Hx Pd) | exact Gap].
Qed.

Lemma definition_gap_run : forall x o, open_extendable x -> definition_has_gap x -> open_run_define x = Some o ->
  match o with Returned _ r => gap_answer (open_held x) (open_given x) r | _ => True end /\ refuses_definition x (Some o).
Proof.
  intros x o' Hx Gap E. unfold open_run_define in E. fold (open_define_arguments x) in E. destruct (definition_gap_ends x Hx Gap) as [o [[N R] H]].
  pose proof (candidate_deeper _ _ _ _ _ (Nat.max (open_host_depth x) N) _ (Nat.le_max_l _ _) E) as E'.
  rewrite (R (Nat.max (open_host_depth x) N) (Nat.le_max_r _ _)) in E'. injection E' as ->.
  destruct o' as [t r|t e| |]; cbn [refuses_definition]; try contradiction; destruct H as [H Pd].
  - split; [exact H|]. split; [exact (answer_is_error _ _ _ H)|]. exact (conj (open_handed_over_passed x _ Pd) (open_context_passed x _ Hx Pd)).
  - split; [exact I|]. split; [exact H|]. split; [|exact (conj (open_handed_over_passed x _ Pd) (open_context_passed x _ Hx Pd))].
    destruct (candidate_refused _ _ _ _ _ _ _ E H) as (op & i & ds & S). exact (serve_failure _ op ds i e S).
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
  intros x Hx Gap. destruct (definition_gap_ends x Hx Gap) as [o [[N R] _]]. exists N. intros more. fold (open_define_arguments x).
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
