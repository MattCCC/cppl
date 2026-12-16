(* type_of of context.cpp for every argument its parameters take: locals given
   as a span, as a vector the caller names, or as a temporary vector, which is
   an object of the call. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing NativeExecution NativeTypeAdmission NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface
  NativeKernelTypes NativeKernelDescriptions NativeKernelContext NativeKernelPrimitiveTypes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Section Typing.
Hypothesis float_literal_type_ok : float_literal_type_refines.
Hypothesis float_primitive_type_ok : float_primitive_type_refines.

#[local] Hint Resolve type_of_impl_rule : kernel_specs.
#[local] Hint Resolve float_literal_type_ok float_primitive_type_ok : core.

Theorem type_of_holds : type_of_refines.
Proof.
  intros refuse a b c d ds G t L M n B A Lc Gc Ht Lm.
  assert (Named : (forall v ws, b <> RVal (VVec v ws)) ->
    pure (kernel refuse (context_function "type_of" 0) [a; b; c; d]) M n
      (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
         exists u, term_of_native t = Some u /\ type_of (signature_of ds) G u = Some T)) only_allocation).
  { intros Nb. eapply type_of_spans_refines; eauto. }
  destruct b as [[]|p|p]; try (apply Named; discriminate). clear Named.
  destruct A as (Hds & r & Ga). destruct Lm as (HL & Gd). destruct Lc as (HGl & HG & Sb).
  destruct Sb as [(v & Ev)|(p & f & v & before & after & Ev & _)]; cbn [gives] in Ev; [injection Ev as -> -> | discriminate].
  pose proof HL as HL'. destruct HL' as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6). numerals.
  enter. bind. apply pure_cell; [below_tac|]. intros M1 q n1 B1 L1 X1 F1.
  apply (pure_span _ _ _ (map enc_ty (rev G))); [below_tac | split; [left; eexists; exact F1 | discriminate] |].
  intros sp f t0 before after M2 p2 n2 Fsp Lb B2 L2 X2 F2. repeat bind. shapes. known_members. numerals.
  crun. all: try (leave; errors). all: leave; left; eexists; split; [reflexivity | assumption].
Qed.
End Typing.
