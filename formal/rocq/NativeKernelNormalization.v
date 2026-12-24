(* The functions of kernel/src/context.cpp that rewrite terms: substitute,
   normalize_impl and normalize refine Typing.tsubst and Normalize.norm. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute NativeKernelNormalizationLeaves NativeKernelNormalizationNodes NativeKernelNormalizationCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
From CppL Require Export NativeKernelNormalizationSubstitute NativeKernelNormalizationLeaves NativeKernelNormalizationNodes NativeKernelNormalizationCalls.

#[local] Hint Extern 1 (fits_size (List.length (map _ _))) => rewrite length_map; assumption : kernel_specs.

Lemma norm_elem : forall refuse j D u x, norm_promise refuse j -> norm_below refuse (S j) (Elem D u x).
Proof.
  intros refuse j D u x IH. start_norm.
  assert (FD : fits_type (encode_native_type D)) by (apply ty_fits_iff; assumption).
  destruct (admit_native_type (encode_native_type D)) as [U|] eqn:A.
  all: nrun. all: try nfinish.
  all: try (norm_loop (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) q; [norm_body IH z | norm_end]).
  all: try (unfold fits_word in *; lia). all: try nfinish.
  all: remember (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) as nf eqn:Enf.
  all: destruct D as [w1 s1 | id1 Us1 | U1 k1 | Fm1].
  all: try match goal with H : ty_fits (TValue _ _) |- _ => let H' := fresh "FT" in pose proof H as H'; cbn [ty_fits] in H'; decompose [and] H' end.
  all: try (exfalso; congruence).
  all: nrun. all: try (unfold fits_word, fits_size in *; cbn [List.length] in *; lia).
  all: subst nf. all: try nfinish. all: try nbuild.
Qed.

Section Normalization.
Hypothesis normalize_primitive_ok : normalize_primitive_refines.
Hypothesis normalize_float_primitive_ok : normalize_float_primitive_refines.


Lemma normalize_impl_below : forall refuse j, norm_promise refuse j.
Proof.
  intros refuse j. induction j as [|j IH]; intros t.
  - intros pa pb pc q l z ds r L st M n. intros. lia.
  - destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | F bb | o T ts].
    + apply norm_var.
    + apply norm_lit.
    + apply norm_call, IH.
    + apply (norm_prim normalize_primitive_ok), IH.
    + apply norm_proj, IH.
    + apply norm_elem, IH.
    + apply norm_flit.
    + apply (norm_fprim normalize_float_primitive_ok), IH.
Qed.
Lemma normalize_impl_spec : forall refuse t, norm_case refuse t.
Proof.
  intros refuse t pa pb pc q l z ds r L st M n. intros.
  eapply (normalize_impl_below refuse (S (S (max_term_depth L) - Z.to_nat z))); eauto.
Qed.

(* Where an object is, it is below the next free address. *)
Ltac roots_below :=
  repeat match goal with
  | B : below ?k ?N, F : fetch ?N ?p = Some _ |- _ =>
      lazymatch goal with _ : root p < k |- _ => fail | _ => pose proof (fetch_root_below _ _ _ _ B F) end
  end.
Lemma normalize_ok : normalize_refines.
Proof.
  intros refuse a b c ds t L M n B [Hds [r Ga]] Gb Ht [HL Gc].
  pose proof HL as HL'. destruct HL' as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6). numerals.
  enter. repeat bind. shapes. known_members. numerals.
  crun. all: try (leave; errors).
  (* The handler of std::bad_variant_access lets the failure of a request for storage pass. *)
  all: try solve [uncaught_storage; leave; first [assumption | reflexivity]].
  all: lazymatch goal with |- wp (kernel _ _ [RLoc ?pa; RLoc ?pb; RLoc ?pc; RLoc (at_cell ?q); RVal (VInt ?l ?z)]) _ _ (State ?N ?k) =>
    roots_below;
    eapply wp_mono;
    [ eapply (normalize_impl_spec _ t pa pb pc q l z ds r L 0%Z N k);
      [ below_tac | fetch_tac | assumption | fetch_tac | assumption | fetch_tac | assumption
      | numerals; lia | eauto with kernel_specs | lookup_tac | unfold fits_word; lia
      | cbn [root at_cell] in *; lia | cbn [root at_cell] in *; lia | cbn [root at_cell] in *; lia ]
    | let s0 := fresh "s" in let r0 := fresh "r" in let st := fresh "st" in let Hs := fresh "Hs" in let Lt := fresh "Lt" in
      let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros s0 r0 [(st & Hs & Lt & Et) Y]; destruct s0 as [mt nt]; cbn [memory next] in Et, Lt; subst mt; rewrite update_head
    | let s0 := fresh "s" in let r0 := fresh "e" in let st := fresh "st" in let Hs := fresh "Hs" in let Lt := fresh "Lt" in
      let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros s0 r0 [(st & Hs & Lt & Et) Y]; destruct s0 as [mt nt]; cbn [memory next] in Et, Lt; subst mt; rewrite update_head ] end.
  all: crun. all: try (leave; first [assumption | reflexivity | errors]).
  all: try solve [uncaught_storage; leave; first [assumption | reflexivity]].
  all: try (leave; left; eexists; split; [reflexivity|];
            match goal with HT : term_fits ?T /\ ?T = _ |- _ => cbn [Z.to_nat] in HT; rewrite ?Nat.sub_0_r in HT; exact HT end).
Qed.
End Normalization.
