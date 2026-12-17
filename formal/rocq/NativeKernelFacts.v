(* The lemma tables of kernel/src/int_facts.cpp and kernel/src/float_facts.cpp,
   run from their source: every row the kernel builds is the model's row
   (IntFacts.int_row, FloatFacts.float_row), and every other request has none. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelIntFacts NativeKernelFloatFactTerms NativeKernelFloatFactRows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Abbreviation floats name nth := ltac:(function_number "kernel/src/float_facts.cpp" name nth) (only parsing).

(* The rows that name an integer type are 15, 16 and 50. *)
Lemma float_row_pair_other : forall k F w s, k <> 15 -> k <> 16 -> k <> 50 -> float_row k [TFloat F; TInt w s] = None.
Proof.
  intros k F w s H15 H16 H50. destruct (Nat.lt_ge_cases k 59) as [L|L]; [|apply float_row_beyond; exact L].
  enumerate k 59 ltac:(first [reflexivity | exfalso; lia]) ltac:(exfalso; lia).
Qed.
(* No row for a first type that is not a float type, for a float type and a
   second one that is not an integer type, or for more than two types. *)
Lemma float_row_not_float : forall k ts, match ts with TFloat _ :: _ => False | _ => True end -> float_row k ts = None.
Proof.
  intros k ts H. destruct (Nat.lt_ge_cases k 59) as [L|L]; [|apply float_row_beyond; exact L].
  destruct ts as [|[] rest]; try contradiction; enumerate k 59 reflexivity ltac:(exfalso; lia).
Qed.
Lemma float_row_pair : forall k F T, match T with TInt _ _ => False | _ => True end -> float_row k [TFloat F; T] = None.
Proof.
  intros k F T H. destruct (Nat.lt_ge_cases k 59) as [L|L]; [|apply float_row_beyond; exact L].
  destruct T; try contradiction; enumerate k 59 reflexivity ltac:(exfalso; lia).
Qed.
Lemma float_row_long : forall k F T U rest, float_row k (TFloat F :: T :: U :: rest) = None.
Proof.
  intros k F T U rest. destruct (Nat.lt_ge_cases k 59) as [L|L]; [|apply float_row_beyond; exact L].
  enumerate k 59 ltac:(destruct T; reflexivity) ltac:(exfalso; lia).
Qed.

Lemma prec_range : forall F, 24 <= prec_nat F <= 53.
Proof. intros []; cbn; lia. Qed.
Lemma float_row_from_spec : forall refuse a b c k F w s M n,
  below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> gives M (RLoc c) (V_int w s) -> fits_index k -> fits_width w ->
  pure (kernel refuse (floats "float_row_from" 0) [a; b; RLoc c]) M n
    (fitting_row (float_row k [TFloat F; TInt w s])) only_allocation.
Proof.
  intros refuse a b c k F w s M n B A1 A2 A3 K W. references. pose proof (prec_range F). numerals. enter. inline_terms. inline_props.
  inline (floats "is1" 0). inline (floats "implies" 0).
  named_consts. unfold pure. fact_run.
  all: try (known_row; row_close).
  all: leave; rewrite float_row_pair_other by (intros ->; contradicted); split; [reflexivity | exact Logic.I].
Qed.
#[export] Hint Resolve float_row_at_spec float_row_from_spec : kernel_specs.

(* A width of an integer type, as the bounds lemmas read it. *)
Ltac widths :=
  repeat match goal with H : ty_fits (TInt ?w _) |- _ =>
    lazymatch goal with _ : fits_width w |- _ => fail | _ => let Ww := fresh "Ww" in pose proof H as Ww; cbn [ty_fits] in Ww end
  end.
Lemma float_row_spec : forall refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (kernel refuse (floats "float_row" 0) [a; b]) M n (fitting_row (float_row k ts)) only_allocation.
Proof.
  intros refuse a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|[w s|i us|U x|F] [|[w' s'|i' us'|U' x'|F'] [|T'' ts]]]; cbn [every] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; widths;
    span_parameters; named_consts; unfold pure; fact_run.
  all: try solve [unfold fits_size in *; cbn [List.length] in *; lia].
  all: leave; first
    [ split; [reflexivity | assumption]
    | rewrite float_row_not_float by exact Logic.I; split; [reflexivity | exact Logic.I]
    | rewrite float_row_long; split; [reflexivity | exact Logic.I]
    | rewrite float_row_pair by exact Logic.I; split; [reflexivity | exact Logic.I]
    | rewrite float_row_pair_other by (intros ->; contradicted); split; [reflexivity | exact Logic.I]
    | known_row; split; [reflexivity | exact Logic.I]
    | exfalso; destruct F; cbn [fmt_number] in *; lia ].
Qed.
#[export] Hint Resolve float_row_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* The promises of NativeKernelInterface.                                    *)

Lemma fitting_row_refines : forall i row,
  (forall refuse a b k ts M n, below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) -> fits_index k ->
     fits_size (List.length ts) -> every ty_fits ts -> pure (kernel refuse i [a; b]) M n (fitting_row (row k ts)) only_allocation) ->
  row_refines i row.
Proof.
  intros i row H refuse a b k ts M n B A Sh K S W. eapply wp_mono; [apply H; eauto | | ]; [|auto].
  intros t r (E & N & R & F). split; [exact E | split; [exact N|]]. exists (row k ts). split; [exact R|].
  destruct (row k ts); [split; [exact F | reflexivity] | exact Logic.I].
Qed.
Theorem float_row_refines_proof : float_row_refines.
Proof. apply fitting_row_refines. exact float_row_spec. Qed.
Theorem int_row_refines_proof : int_row_refines.
Proof. apply fitting_row_refines. exact int_row_spec. Qed.
