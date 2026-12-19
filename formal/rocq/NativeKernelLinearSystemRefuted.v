(* Builder::refuted of kernel/src/linear.cpp, and the interface statements of fact and refuted. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearConstraints
  NativeKernelLinearTranslation NativeKernelLinearMembers NativeKernelLinearSystem.
From CppL Require Import NativeKernelBuilderTargets NativeKernelFactTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

Section Entry.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : NativeCxxPlatform.platform).
Hypothesis normal_ok : normalize_refines.
Hypothesis value_ok : forall r, value_at_level ds L G refuse r.
Hypothesis truth_ok : truth_refines_at ds L G refuse.

Lemma refuted_from_calls : forall values test,
  (forall r, value_via ds L G values r) -> truth_via ds L G test ->
  forall N n c0 r St a P,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_prop P) -> apart c0 a -> prop_fits P ->
  wp (proposition_call (refuted_code refuse values test) [RLoc (at_cell c0);a])
    (ends_well ds L G N n c0 r RUnit (fun v St' =>
      v = VUnit /\ eventually (fun l => Linear.refuted (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St P) St'))
    (ends_badly N n c0 r) (State N n).
Proof using normal_ok.
  intros values test Values Test.
  intros N n c0 r St a P B C0 BA A Ap PF.
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & _).
  unfold proposition_call, refuted_code, ends_well, ends_badly, located. cbv beta iota.
  destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
  all: try pose proof (fetch_root_below _ _ _ _ B A).
  all: destruct P as [T x y|T Q|T Q|Q R|Q R|Q R|]; [destruct PF as (FT & Fx & Fy); destruct T as [w s| | |] | ..].
  all: go.
  all: try integer_here.
  all: go.
  all: try (repeat fold_ints; go).
  all: try unchanged.
  all: try failed.
  all: try match goal with D : ?b = true <-> _ = 1 /\ _ = 1 |- _ => destruct b;
         [destruct (proj1 D eq_refl) as [-> Hs]; destruct s; [discriminate Hs|]; clear D Hs
         | assert (Hb : (Nat.eqb w 1 && negb s)%bool = false)
             by (destruct (Nat.eqb_spec w 1), s; try reflexivity; subst; discriminate (proj2 D (conj eq_refl eq_refl))); clear D] end.
  all: go.
  all: try (match goal with R : root ?q = root (member ?pa _) |- _ =>
         assert (root q <> c0) by (unfold member in R; cbn [root] in R; congruence);
         assert (root q < n) by (unfold member in R; cbn [root] in R; lia) end).
  all: try normal_call normal_ok.
  all: try match goal with Y : expects _ _ _ _ |- _ => destruct Y as [(u0 & -> & (Fu & Eu)) | (u0 & -> & (k0 & s0 & Hk0 & ->))] end.
  all: go.
  all: try unchanged.
  all: try failed.
  all: try normal_call normal_ok.
  all: try match goal with Y : expects _ _ _ _ |- _ => destruct Y as [(u1 & -> & (Fv & Ev)) | (u1 & -> & (k1 & s1 & Hk1 & ->))] end.
  all: go.
  all: try unchanged.
  all: try failed.
  all: try literal_case u1.
  all: run.
  all: try (assert_succeeds (pose proof Mt); literal_case u0).
  all: run.
  all: try wide_literal.
  all: try (first [match goal with E : _ = VObj _ [(_, VAlt _ _)] |- _ => member_written Test u1 E end | member_spec Test]).
  all: run.
  all: try wide_literal.
  all: try (first [match goal with E : _ = VObj _ [(_, VAlt _ _)] |- _ => member_written Test u1 E end | member_spec Test]).
  all: run.
  all: try (member_spec Values).
  all: try open_value.
  all: run.
  all: try unchanged.
  all: try failed.
  all: try (member_spec Values).
  all: try open_value.
  all: run.
  all: try unchanged.
  all: try failed.
  all: try (lazymatch goal with |- wp (kernel _ _ (_ :: _ :: _ :: nil)) _ _ _ =>
         eapply wp_member; [eapply differ_at; first [expression_side | side] | | |]; after_call end).
  all: run.
  all: first [error_end | alloc_end | good_end | idtac].
  all: try eventual_truth.
  all: try eventual_general.
  all: cbn [memory next].
  all: try (match goal with BA : builder_at ?N _ _ _ _ _ ?St |- exists c, ?N = update _ c ?N /\ _ =>
         eexists; split; [symmetry; apply update_self; eassumption|]; split; [lia|]; left; exists VUnit, St;
         split; [reflexivity|]; split; [exact BA|]; split; [reflexivity|]; exists 0; intros; reflexivity end).
Qed.

Lemma refuted_at : forall N n c0 r St a P,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_prop P) -> apart c0 a -> prop_fits P ->
  member_call_at ds L G refuse (here "Builder::refuted" 0) [a] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.refuted (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St P) St').
Proof.
  intros N n c0 r St a P B C0 BA A Ap PF. unfold member_call_at. apply wp_enter.
  rewrite <- original_refuted.
  exact (refuted_from_calls (kernel refuse (here "Builder::value" 0))
    (kernel refuse (here "Builder::truth" 0)) value_ok truth_ok N n c0 r St a P B C0 BA A Ap PF).
Qed.
End Entry.

(* The interface statements, from the members they call. *)
Lemma fact_refines_holds : forall ds L G, normalize_refines -> (forall refuse r, value_at_level ds L G refuse r) ->
  truth_refines ds L G -> fact_refines ds L G.
Proof.
  intros ds L G Nk Vk Tk N n c0 r St a P B C0 BA A Ap PF refuse.
  exact (fact_at ds L G refuse Nk (Vk refuse) (Tk refuse) N n c0 r St a P B C0 BA A Ap PF).
Qed.
Lemma refuted_refines_holds : forall ds L G, normalize_refines -> (forall refuse r, value_at_level ds L G refuse r) ->
  truth_refines ds L G -> refuted_refines ds L G.
Proof.
  intros ds L G Nk Vk Tk N n c0 r St a P B C0 BA A Ap PF refuse.
  exact (refuted_at ds L G refuse Nk (Vk refuse) (Tk refuse) N n c0 r St a P B C0 BA A Ap PF).
Qed.
