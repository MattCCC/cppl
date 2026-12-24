(* Replay recursive type queries with a fresh operand choice at each indexed call. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelContext NativeKernelSizes
  NativeCxxPlatform NativeCxxOperands NativeKernelTypingFrame.
From CppL Require Import NativeKernelPrimitiveCases NativeKernelPrimitiveTypes NativeKernelFloatTypes
  NativeKernelWalkInputs NativeKernelMotiveInput NativeKernelIndexedSites NativeCxxOperandSelection.
Import ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* The recursive budget is determined by the term in the caller's
   store, before any recursive argument is evaluated. *)
Lemma encoded_term_nodes : forall t,
  native_term_size t <= object_nodes (enc_term t).
Proof.
  induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H]
    using native_term_ind';
    cbn [native_term_size enc_term enc_term_node object_nodes fold_right snd];
    try lia.
  all: assert (L : fold_right (fun a n => native_term_size a + n) 0 ts <=
    fold_right (fun a n => object_nodes a + n) 0 (map enc_term ts))
    by (induction H; cbn [map fold_right]; lia);
    unfold enc_term in L; lia.
Qed.

Definition typing_inputs E pick args : exec rv :=
  match args with
  | [_; _; t; _; _] =>
      with_input_height t (fun h => typing_frames E pick h args)
  | _ => undefined
  end.

Lemma input_typing : forall E pick t a b c d l z ds r G L M n,
  below n M -> gives M a (enc_context ds r) -> context_fits ds ->
  span_shows M b (map enc_ty (rev G)) -> fits_size (List.length G) -> every ty_fits G ->
  gives M c (enc_term t) -> fits_term t -> gives M d (enc_limits L) -> limits_fit L -> depth_kind l z ->
  pure (typing_inputs E pick [a; b; c; d; RVal (VInt l z)]) M n
    (expects (RClass C_Type) enc_ty (typed (signature_of ds) G t)) only_allocation.
Proof.
  intros E pick t a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk.
  assert (Size : native_term_size t < S (argument_nodes M c)).
  { rewrite (given_nodes _ _ _ Gc). pose proof (encoded_term_nodes t). lia. }
  unfold typing_inputs. apply enter_motive.
  exact (typing_below float_literal_type_refines_proof float_primitive_type_refines_proof
      E pick (S (argument_nodes M c)) t a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk Size).
Qed.

Definition typing_entry (E : platform) : (list rv -> exec rv) -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d =>
          kernel_body E (kernel E) (context_function "type_of" 0) [a;b;c;d]) in
        let comp := eval residual in src in
        let target := constr:(kernel E typing_id) in
        let lifted := eval pattern target in comp in
        lazymatch lifted with ?f _ => exact f end).

Lemma captured_type_entry : forall E a b c d,
  typing_entry E (kernel E typing_id) a b c d =
    kernel_body E (kernel E) (context_function "type_of" 0) [a;b;c;d].
Proof. reflexivity. Qed.

Definition ordered_typing E pick := typing_entry E (typing_inputs E pick).
#[local] Opaque typing_inputs.

Lemma selected_type_spec : forall pick refuse a b c d ds r G t L M n,
  below n M -> gives M a (enc_context ds r) -> context_fits ds -> span_shows M b (map enc_ty (rev G)) ->
  fits_size (List.length G) -> every ty_fits G -> gives M c (enc_term t) -> fits_term t ->
  gives M d (enc_limits L) -> limits_fit L ->
  pure (ordered_typing refuse pick a b c d) M n
    (expects (RClass C_Type) enc_ty (typed (signature_of ds) G t)) only_allocation.
Proof.
  intros pick refuse a b c d ds r G t L M n B Ga Hds Gb HGl HG Gc Ht Gd HL.
  pose proof HL as HL'. destruct HL' as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6). numerals.
  unfold ordered_typing, typing_entry. cbv beta.
  lazymatch goal with |- context [typing_inputs refuse pick] => idtac end.
  bind. apply (pure_span _ _ _ (map enc_ty (rev G))); [below_tac | eapply span_shows_extends; eauto |].
  intros sp f t0 before after MS M2 p2 n2 XS Fsp Lb B2 L2 X2 F2. repeat bind. shapes. known_members. numerals.
  crun.
  all: try lazymatch goal with
    | |- wp (typing_inputs _ _ _) _ _ _ =>
      eapply wp_pure;
      [eapply input_typing; solve [eauto with kernel_specs]
      | result_tac; shapes; crun | cbv beta; intros; crun]
  end.
  all: try (leave; errors). all: try (leave; left; eexists; split; [reflexivity | assumption]).
  (* The handler of std::bad_variant_access lets the failure of a request for storage pass. *)
  all: uncaught_storage; leave; first [assumption | reflexivity].
Qed.

Theorem selected_type_of : forall pick refuse a b c d ds G t L M n,
  below n M -> context_at M a ds -> locals_at M b G -> gives M c (enc_term t) -> fits_term t -> limits_at M d L ->
  pure (ordered_typing refuse pick a b c d) M n
    (expects (RClass C_Type) enc_ty (typed (signature_of ds) G t)) only_allocation.
Proof.
  intros pick refuse a b c d ds G t L M n B (Hds & r & Ga) (Gl & HG & Sb) Gc Ht (HL & Gd).
  exact (selected_type_spec pick refuse a b c d ds r G t L M n B Ga Hds Sb Gl HG Gc Ht Gd HL).
Qed.

Example typing_groups :
  map (map (fun e => (role_of e, List.length (moved_names e))))
    (indexed_arguments typing_id) =
  List.repeat [(Name,0);(Name,0);(Action,0);(Name,0);(Action,0)] 5.
Proof. vm_compute. reflexivity. Qed.
(* Each of the five captured lists activates the selection, independently
   of the frame's environment and of the computations for the operands. *)
Theorem indexed_type_dispatch : forall es, In es (indexed_arguments typing_id) ->
  forall pick E N global T sc env run k,
    let us := map (fun e => operand_of N global T sc env e (run e)) es in
    typing_group (Some pick) E false us k = selected pick us k.
Proof.
  intros es Site pick E N global T sc env run k us.
  let lists := eval vm_compute in (indexed_arguments typing_id) in
  change (In es lists) in Site. cbn [In] in Site.
  unfold us. repeat (destruct Site as [Site|Site]; [subst es; reflexivity|]).
  contradiction.
Qed.

Example moved_type_operand : forall pick E a b c d e p k,
  let us := [Operand Name a []; Operand Name b []; Operand Action c [p];
             Operand Name d []; Operand Action e []] in
  typing_group (Some pick) E false us k = among E false us k.
Proof. reflexivity. Qed.
