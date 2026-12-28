(* The functions of kernel/src/context.cpp and context.hpp, run from their
   source: type checking, substitution, normalization and the admission of
   definitions refine Typing.type_of, Typing.tsubst and Normalize.norm. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSizes
  NativeCxxOperands NativeCxxOrderedReads NativeKernelTypingFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation header name nth := ltac:(function_number "kernel/include/cppl/kernel/context.hpp" name nth) (only parsing).


(* The error object the kernel builds, and its kinds. *)
Abbreviation error_of k s :=
  (VObj C_CoreError [(F_kind, VEnum E_CoreErrorKind k); (F_detail, VStr s)]) (only parsing).
Lemma error_of_core : forall k s, (0 <= k < 10)%Z -> core_error (error_of k s).
Proof. intros k s H. exists k, s. split; [exact H | reflexivity]. Qed.
Abbreviation failed t k s := (VExp t (RClass C_CoreError) false (error_of k s)) (only parsing).

(* A span over the objects vs, or the vector of them, named or temporary. *)
Definition span_shows (M : heap) (b : rv) (vs : list value) : Prop := shows M b vs.

(* Pointers into the caller's objects. *)
Definition points (M : heap) (o : option value) (r : rv) : Prop :=
  match o with
  | Some v => exists q, r = RVal (VPtr (Some q)) /\ fetch M q = Some v
  | None => r = RVal (VPtr None)
  end.

(* What a term or a type of the model is. *)
Definition typed (sig : nat -> option (list ty * ty)) (G : list ty) (t : native_term) (T : ty) : Prop :=
  ty_fits T /\ exists u, term_of_native t = Some u /\ type_of sig G u = Some T.

(* ------------------------------------------------------------------------ *)
(* Machine facts used here.                                                   *)

Lemma wp_initialize_expected : forall refuse c fs e (Q : state -> value -> Prop) E s,
  Q s (VExp (RClass c) e true (VObj c fs)) -> wp (initialize refuse kernel_layout (RExp (RClass c) e) (VObj c fs)) Q E s.
Proof. intros refuse c fs e Q E s H. unfold initialize. cbn. rewrite Pos.eqb_refl. eapply wp_of_option; [reflexivity | exact H]. Qed.
Lemma wp_initialize_expected_ty : forall refuse T e (Q : state -> value -> Prop) E s,
  Q s (VExp (RClass C_Type) e true (enc_ty T)) -> wp (initialize refuse kernel_layout (RExp (RClass C_Type) e) (enc_ty T)) Q E s.
Proof. intros. apply wp_initialize_expected. exact H. Qed.
Lemma wp_initialize_expected_term : forall refuse t e (Q : state -> value -> Prop) E s,
  Q s (VExp (RClass C_Term) e true (enc_of_term t)) ->
  wp (initialize refuse kernel_layout (RExp (RClass C_Term) e) (enc_of_term t)) Q E s.
Proof. intros. apply wp_initialize_expected. exact H. Qed.

(* Equality of non-null pointers checks that both targets are still live. *)
Lemma wp_pointers_equal : forall refuse a b (Q : state -> value -> Prop) E s,
  wp (same_pointer a b) (fun u c => Q u (VBool c)) E s ->
  wp (binary refuse BEq (VPtr a) (VPtr b)) Q E s.
Proof. intros. apply wp_chain. eapply wp_mono; [exact H | intros; apply wp_ret; assumption | auto]. Qed.
Lemma wp_pointers_differ : forall refuse a b (Q : state -> value -> Prop) E s,
  wp (same_pointer a b) (fun u c => Q u (VBool (negb c))) E s ->
  wp (binary refuse BNe (VPtr a) (VPtr b)) Q E s.
Proof. intros. apply wp_chain. eapply wp_mono; [exact H | intros; apply wp_ret; assumption | auto]. Qed.

(* The element of a vector the caller holds. *)
Lemma step_get_middle : forall t before vs after i v,
  nth_error vs i = Some v -> step_get (PIdx (List.length before + i)) (VVec t (before ++ vs ++ after)) = Some v.
Proof.
  intros t before vs after i v H. cbn [step_get]. rewrite nth_error_app2 by lia. rewrite Nat.add_comm, Nat.add_sub.
  rewrite nth_error_app1; [exact H | apply nth_error_Some; congruence].
Qed.

Lemma defid_compares : forall a b,
  decides (same_value (VObj C_DefId [(F_value, V_index a)]) (VObj C_DefId [(F_value, V_index b)])) (a = b).
Proof.
  intros. apply decides_object. eapply decides_iff; [apply decides_field; [apply decides_nat | apply decides_nil] | tauto].
Qed.
#[export] Hint Resolve defid_compares ty_compares_any any_type_compares : comparisons.

(* Steps for the objects of this file, tried before the general ones. *)
Lemma wp_copy_plain : forall refuse v (Q : state -> value -> Prop) E s,
  copying v = CopyOk -> owns_storage v = false -> Q s v -> wp (copy refuse v) Q E s.
Proof. intros refuse v Q E s C O H. unfold copy. rewrite C, O. apply wp_ret, H. Qed.
Lemma wp_obtain_plain : forall M refuse r v (Q : state -> value -> Prop) E s,
  gives M r v -> extends M (memory s) -> proper v = true -> copying v = CopyOk -> owns_storage v = false -> Q s v ->
  wp (obtain refuse r) Q E s.
Proof.
  intros M refuse [w|p|p] v Q E s G X P C O H; cbn in G; [subst; apply wp_ret, H | | contradiction].
  apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | exact P |]. apply wp_copy_plain; assumption.
Qed.

Lemma index_value_nonneg : forall b z, (0 <= z)%Z -> index_value (VInt (KU b) z) = Some (Z.to_nat z).
Proof. intros b z H. unfold index_value. rewrite (proj2 (Z.leb_le 0 z) H). reflexivity. Qed.

Ltac cstep :=
  lazymatch goal with
  | |- wp (if negb true then _ else _) _ _ _ => change (negb true) with false; cbv iota
  | |- wp (if negb false then _ else _) _ _ _ => change (negb false) with true; cbv iota
  | |- wp (if (if ?b then _ else _) then _ else _) _ _ _ =>
      match goal with R : b = true |- _ => rewrite R | R : b = false |- _ => rewrite R end; cbv iota
  | |- wp (if ?b then _ else _) _ _ _ =>
      match goal with R : b = true |- _ => rewrite R | R : b = false |- _ => rewrite R end; cbv iota
  | |- wp (_ (extend _ _ _)) _ _ _ => unfold extend; cbn [root version path at_cell is_dynamic List.app]
  | |- wp (kernel _ _ (RLoc (extend _ _ _) :: _)) _ _ _ => unfold extend; cbn [root version path at_cell is_dynamic List.app]
  | |- wp (match index_value (VInt (KU ?b) ?z) with _ => _ end) _ _ _ => rewrite (index_value_nonneg b z) by lia; cbv beta iota
  | |- wp (initialize _ _ (RExp (RClass _) _) (enc_ty _)) _ _ _ => apply wp_initialize_expected_ty; cbv beta iota
  | |- wp (initialize _ _ (RExp (RClass _) _) (enc_of_term _)) _ _ _ => apply wp_initialize_expected_term; cbv beta iota
  | |- wp (initialize _ _ (RExp (RClass _) _) (VObj _ _)) _ _ _ => apply wp_initialize_expected; cbv beta iota
  | |- wp (binary _ BEq (VPtr _) (VPtr _)) _ _ _ => apply wp_pointers_equal; unfold same_pointer; cbv beta iota
  | |- wp (binary _ BNe (VPtr _) (VPtr _)) _ _ _ => apply wp_pointers_differ; unfold same_pointer; cbv beta iota
  | |- wp (copy _ ?v) _ _ _ =>
      lazymatch eval lazy in (owns_storage v) with
      | false => apply wp_copy_plain; [copying_tac | reflexivity | cbv beta iota]
      | _ => copy_once
      end
  | |- wp (obtain _ ?r) _ _ _ =>
      is_var r; match goal with H : gives _ r ?v |- _ =>
        lazymatch eval lazy in (owns_storage v) with
        | false => eapply wp_obtain_plain; [exact H | cbn [memory]; extends_tac | reflexivity | copying_tac | reflexivity | cbv beta iota]
        end end
  end.

Ltac open_results :=
  repeat match goal with
  | Y : expects _ _ _ ?r |- _ =>
      is_var r; let T := fresh "T" in let HT := fresh "HT" in let e := fresh "e" in let k := fresh "k" in
      let s := fresh "s" in let Hk := fresh "Hk" in
      destruct Y as [(T & -> & HT) | (e & -> & (k & s & Hk & ->))]
  | Y : points _ (Some _) ?r |- _ => is_var r; let q := fresh "q" in let Fq := fresh "Fq" in destruct Y as [q [-> Fq]]
  | Y : points _ None ?r |- _ => is_var r; cbn [points] in Y; subst r
  | Y : points _ (option_map _ ?o) _, E : ?o = _ |- _ => rewrite E in Y; cbn [option_map] in Y
  | F : fetch _ _ = Some (enc_definition (Def _ _ _ _ _)) |- _ => unfold enc_definition in F; cbn [def_id def_name def_parameters def_result def_body] in F
  | Y : some_text ?r |- _ => is_var r; let s := fresh "s" in destruct Y as [s ->]
  | HT : typed _ _ _ ?T |- _ => lazymatch goal with _ : ty_fits T |- _ => fail | _ => pose proof (proj1 HT) end
  end.
(* The depth expression and indexed argument are evaluated once.
   Pass their results along without re-running a typing continuation. *)
Ltac type_group_step :=
  lazymatch goal with
  | |- wp (typing_group _ _ _ _ _) _ _ _ =>
      rewrite dispatch_typing; cbn [indexed_typing]; cbv beta iota
  | |- wp (typing_order _ _ _ _) _ _ _ =>
      apply typing_reads;
      (let j := fresh "stage" in let L := fresh "After" in intros j L);
      cbn [feed_reads act]; cbv beta iota
  | |- read_then _ _ _ => split; [reflexivity | cbv beta iota]
  | |- wp (?child (RLoc (extend _ _ _) :: _)) _ _ _ =>
      is_var child; unfold extend; cbn [root version path at_cell is_dynamic List.app]
  | |- wp (?child [_;_;_;_;_]) _ _ _ =>
      is_var child; eapply wp_pure;
      [solve [eauto with kernel_specs] | result_tac; shapes | cbv beta; intros]
  end.
Ltac cgo := repeat (first [type_group_step | cstep | step]).
(* A branch whose test on the length of a known list fails. *)
Ltac shape_contradiction :=
  match goal with
  | D : context [List.length (_ :: _)] |- _ => cbn [List.length] in D; lia
  | D : context [List.length []] |- _ => cbn [List.length] in D; lia
  | D : context [List.length (map _ (_ :: _))] |- _ => cbn [List.length map] in D; lia
  end.
Ltac crun := repeat (cgo; open_results; try (split_if; try (exfalso; congruence); try (exfalso; shape_contradiction))).
(* An error object as a result. *)
Ltac errors := first [right; eexists; split; [reflexivity | apply error_of_core; lia] | right; eexists; split; [reflexivity | eexists _, _; split; [eassumption | reflexivity]]].

Ltac creport :=
  lazymatch goal with
  | |- wp (repeat ?c ?b _) _ _ ?s => idtac "LOOP" c "AT" s; report_facts
  | |- returns _ _ _ ?s ?r => idtac "RETURNS" r "AT" s; report_facts
  | _ => report
  end.

(* ------------------------------------------------------------------------ *)
(* fail, validate_type and the text of an error kind.                         *)

Lemma fail_spec : forall refuse k s M n,
  below n M ->
  pure (kernel refuse (context_function "fail" 0) [RVal (VEnum E_CoreErrorKind k); RVal (VStr s)]) M n
    (yields (VUnexpected (error_of k s))) only_allocation.
Proof. intros refuse k s M n B. enter. unfold pure. cgo. all: leave; reflexivity. Qed.
#[export] Hint Resolve fail_spec : kernel_specs.

Lemma is_supported_ok : forall refuse a T U M n,
  below n M -> gives M a (enc_type T) -> fits_type T -> admit_native_type T = Some U ->
  pure (kernel refuse (type_function "is_supported" 1) [a]) M n (yields (VBool true)) only_allocation.
Proof.
  intros refuse a T U M n B G W A. eapply pure_weaken; [eapply is_supported_type_spec; eauto | | auto].
  intros r Y. unfold yields in *. rewrite A in Y. exact Y.
Qed.
Lemma is_supported_refused : forall refuse a T M n,
  below n M -> gives M a (enc_type T) -> fits_type T -> admit_native_type T = None ->
  pure (kernel refuse (type_function "is_supported" 1) [a]) M n (yields (VBool false)) only_allocation.
Proof.
  intros refuse a T M n B G W A. eapply pure_weaken; [eapply is_supported_type_spec; eauto | | auto].
  intros r Y. unfold yields in *. rewrite A in Y. exact Y.
Qed.
#[export] Hint Resolve is_supported_ok is_supported_refused : kernel_specs.

Abbreviation unsupported_type := (failed RUnit 7 "unsupported or malformed core type") (only parsing).
Lemma validate_type_ok : forall refuse a T U M n,
  below n M -> gives M a (enc_type T) -> fits_type T -> admit_native_type T = Some U ->
  pure (kernel refuse (context_function "validate_type" 0) [a]) M n
    (yields (VExp RUnit (RClass C_CoreError) true VUnit)) only_allocation.
Proof. intros refuse a T U M n B G W A. enter. repeat bind. crun. all: leave; reflexivity. Qed.
Lemma validate_type_refused : forall refuse a T M n,
  below n M -> gives M a (enc_type T) -> fits_type T -> admit_native_type T = None ->
  pure (kernel refuse (context_function "validate_type" 0) [a]) M n (yields unsupported_type) only_allocation.
Proof. intros refuse a T M n B G W A. enter. repeat bind. crun. all: leave; reflexivity. Qed.
#[export] Hint Resolve validate_type_ok validate_type_refused : kernel_specs.

(* The text of an error kind. *)
Lemma describe_kind_spec : forall refuse a k M n,
  below n M -> gives M a (VEnum E_CoreErrorKind k) ->
  pure (kernel refuse (context_function "describe" 0) [a]) M n some_text only_allocation.
Proof.
  intros refuse a k M n B G. enter. repeat bind. cgo. cbn [select existsb same_value]. rewrite ?Pos.eqb_refl.
  repeat match goal with |- context [(k =? ?j)%Z] => destruct (Z.eqb_spec k j) as [->|?] end.
  all: crun. all: try (cbn [select_default existsb orb map snd]; crun). all: leave; eexists; reflexivity.
Qed.
#[export] Hint Resolve describe_kind_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* Context::lookup: the first definition of the identity.                     *)

Lemma definition_of_nth : forall ds i x d, nth_error ds i = Some x -> def_id x = d ->
  (forall j y, j < i -> nth_error ds j = Some y -> def_id y <> d) -> definition_of ds d = Some x.
Proof.
  unfold definition_of. induction ds as [|y ds IH]; intros [|i] x d H E Hb; cbn [nth_error] in H; try discriminate.
  - injection H as ->. cbn. rewrite (proj2 (Nat.eqb_eq _ _) E). reflexivity.
  - cbn [find]. rewrite (proj2 (Nat.eqb_neq _ _) (Hb 0 y ltac:(lia) eq_refl)).
    apply (IH i x d H E). intros j z L Z. apply (Hb (S j) z); [lia | exact Z].
Qed.
Lemma definition_of_none : forall ds d,
  (forall j y, j < List.length ds -> nth_error ds j = Some y -> def_id y <> d) -> definition_of ds d = None.
Proof.
  unfold definition_of. induction ds as [|y ds IH]; intros d Hb; [reflexivity|].
  cbn [find]. rewrite (proj2 (Nat.eqb_neq _ _) (Hb 0 y ltac:(cbn; lia) eq_refl)).
  apply IH. intros j z L Z. apply (Hb (S j) z); [cbn; lia | exact Z].
Qed.

Lemma lookup_spec : forall refuse p b ds r d M0 M n,
  fetch M0 p = Some (enc_context ds r) -> extends M0 M -> below n M -> gives M b (VObj C_DefId [(F_value, V_index d)]) ->
  pure (kernel refuse (context_function "Context::lookup" 0) [RLoc p; b]) M n
    (points M0 (option_map enc_definition (definition_of ds d))) only_allocation.
Proof.
  intros refuse p b ds r d M0 M n F X B G. enter. unfold pure. apply wp_quiet. cgo.
  match goal with |- wp (ps <- elements (RLoc ?q); _) _ _ ?s0 =>
    eapply (wp_each_element (fun i s => s = s0 /\ forall j y, j < i -> nth_error ds j = Some y -> def_id y <> d) M0) end.
  - fetch_tac.
  - cbn [memory]. extends_tac.
  - split; [reflexivity | intros; lia].
  - intros i v q s Hi Fq Rq [-> Hb]. rewrite nth_error_map in Hi.
    destruct (nth_error ds i) as [x|] eqn:Ex; [|discriminate]. injection Hi as <-.
    pose proof Fq as Fx. destruct x as [xi xn xps xR xb]. unfold enc_definition in Fq. cbn [def_id def_name def_parameters def_result def_body] in *.
    crun.
    + leave. cbn [points option_map]. rewrite (definition_of_nth ds i _ d Ex (proj1 D D0) Hb). cbn [option_map].
      eexists. split; [reflexivity | exact Fx].
    + intros j y L Y. destruct (Nat.eq_dec j i) as [->|N]; [|apply (Hb j y); [lia | exact Y]].
      rewrite Ex in Y. injection Y as <-. cbn. intros E. apply D in E. congruence.
  - intros s [-> Hb]. crun. leave. rewrite length_map in Hb. rewrite (definition_of_none ds d Hb). reflexivity.
Qed.
#[export] Hint Resolve lookup_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* Spans.                                                                    *)

Lemma wp_into_span : forall M refuse b vs (Q : state -> value -> Prop) E s,
  span_shows M b vs -> (forall t ws, b <> RVal (VVec t ws)) -> extends M (memory s) ->
  (forall sp f t before after, fetch M sp = Some (VVec t (before ++ vs ++ after)) -> List.length before = f ->
     Q s (VSpan sp f (List.length vs))) ->
  wp (into refuse kernel_layout RSpan b) Q E s.
Proof.
  intros M refuse b vs Q E s [[t G] | (p & f & t & before & after & G & Lb & F)] N X K.
  - destruct b as [w|p|p]; cbn [gives] in G; [exfalso; subst; exact (N t vs eq_refl) | | contradiction].
    unfold into. apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity |]. cbv beta iota.
    unfold fetch in G. destruct (lookup (root p) M) as [c|] eqn:Lc; [|discriminate].
    destruct (current p c) eqn:Cc; [|discriminate].
    apply wp_chain. eapply wp_part_at; [exact (X _ _ Lc) | exact Cc |]. apply wp_ret.
    apply (K _ 0 t [] []); [|reflexivity]. rewrite app_nil_r. cbn [app].
    unfold fetch, extend. cbn [root version path is_dynamic]. rewrite Lc. unfold current in *.
    destruct (version p) as [g|]; cbn [version]; [rewrite Cc | rewrite Nat.eqb_refl]; exact G.
  - destruct b as [w|q|q]; cbn [gives] in G; [subst w | | contradiction].
    + unfold into. cbn [obtain]. apply wp_chain_ret. unfold initialize.
      apply (wp_of_option _ _ (VSpan p f (List.length vs))); [reflexivity | apply (K p f t before after F Lb)].
    + unfold into. apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity |]. cbv beta iota.
      apply wp_ret. apply (K p f t before after F Lb).
Qed.
Lemma span_shows_extends : forall M M' b vs, span_shows M b vs -> extends M M' -> span_shows M' b vs.
Proof.
  intros M M' b vs [[t G] | (p & f & t & before & after & G & Lb & F)] X.
  - left. exists t. eapply gives_extends; eauto.
  - right. exists p, f, t, before, after. repeat split; [eapply gives_extends; eauto | exact Lb | eapply fetch_extends; eauto].
Qed.
Lemma span_shows_cell : forall M p sp f t before after vs,
  fetch M p = Some (VSpan sp f (List.length vs)) -> fetch M sp = Some (VVec t (before ++ vs ++ after)) -> List.length before = f ->
  span_shows M (RLoc p) vs.
Proof. intros. right. exists sp, f, t, before, after. auto. Qed.
Lemma pure_span_named : forall A refuse b vs (k : place -> exec A) M n P X,
  below n M -> span_shows M b vs -> (forall t ws, b <> RVal (VVec t ws)) ->
  (forall sp f t before after M' p n', fetch M sp = Some (VVec t (before ++ vs ++ after)) -> List.length before = f ->
     below n' M' -> n <= n' -> extends M M' -> fetch M' p = Some (VSpan sp f (List.length vs)) -> pure (k p) M' n' P X) ->
  pure (v <- into refuse kernel_layout RSpan b; with_cell v k) M n P X.
Proof.
  intros A refuse b vs k M n P X B S N K. unfold pure. apply wp_chain. eapply wp_into_span; [exact S | exact N | apply extends_refl |].
  intros sp f t before after F L. cbv beta. apply pure_cell; [exact B|]. intros M' p n' B' L' X' F'. eapply K; eauto.
Qed.
(* A parameter of a span type: a temporary vector lives as long as the span. *)
Lemma pure_span : forall A refuse b vs (k : place -> exec A) M n P X,
  below n M -> span_shows M b vs ->
  (forall sp f t before after M0 M' p n', extends M M0 -> fetch M0 sp = Some (VVec t (before ++ vs ++ after)) -> List.length before = f ->
     below n' M' -> n <= n' -> extends M0 M' -> fetch M' p = Some (VSpan sp f (List.length vs)) -> pure (k p) M' n' P X) ->
  pure (spanned b (fun r => v <- into refuse kernel_layout RSpan r; with_cell v k)) M n P X.
Proof.
  intros A refuse b vs k M n P X B S K.
  assert (C : (exists t ws, b = RVal (VVec t ws)) \/ forall t ws, b <> RVal (VVec t ws)) by
    (destruct b as [[]| |]; first [left; repeat eexists; fail | right; discriminate]).
  destruct C as [(t & ws & ->) | N].
  - destruct S as [[t' G] | (p & f & t' & before & after & G & _)]; cbn [gives] in G; [injection G as <- <- | discriminate].
    apply pure_cell; [exact B|]. intros M1 q n1 B1 L1 X1 F1.
    eapply pure_span_named; [exact B1 | | discriminate |].
    + left. exists t. exact F1.
    + intros sp f t0 before after M' p n' F L B' L' X' F'. eapply (K sp f t0 before after M1); eauto. lia.
  - assert (R : pure (v <- into refuse kernel_layout RSpan b; with_cell v k) M n P X).
    { eapply pure_span_named; [exact B | exact S | exact N |]. intros. eapply (K sp f t before after M); eauto. apply extends_refl. }
    destruct b as [[]| |]; try exact R. exfalso. eapply N. reflexivity.
Qed.
Lemma wp_part_span : forall M sp t before vs after i v (Q : state -> place -> Prop) E s,
  fetch M sp = Some (VVec t (before ++ vs ++ after)) -> extends M (memory s) -> nth_error vs i = Some v ->
  (forall q, fetch M q = Some v -> root q = root sp -> Q s q) -> wp (part sp (PIdx (List.length before + i))) Q E s.
Proof. intros. eapply wp_part; eauto. apply step_get_middle; assumption. Qed.

Lemma wp_part_element : forall M p t vs i v (Q : state -> place -> Prop) E s,
  fetch M p = Some (VVec t vs) -> extends M (memory s) -> nth_error vs i = Some v ->
  (forall q, fetch M q = Some v -> root q = root p -> Q s q) -> wp (part p (PIdx i)) Q E s.
Proof. intros. eapply wp_part; eauto. Qed.

Lemma bool_compares : forall w s,
  decides (same_value (enc_int w s) (VObj C_IntType [(F_width, VInt (KU 16) 1); (F_signedness, VEnum E_Signedness 1)]))
    (w = 1 /\ s = 1).
Proof. intros. exact (int_compares w s 1 1). Qed.
#[export] Hint Resolve bool_compares : comparisons.


Lemma describe_wide_text : forall refuse a z M n, below n M -> gives M a (V_wide z) -> fits_wide z ->
  pure (kernel refuse (type_function "describe" 0) [a]) M n some_text only_allocation.
Proof. intros. eapply describe_any_wide_spec; eauto. Qed.
Lemma describe_int_text : forall refuse a w s M n, below n M -> gives M a (enc_int w s) -> fits_width w -> fits_byte s ->
  pure (kernel refuse (type_function "describe" 1) [a]) M n some_text only_allocation.
Proof. intros. eapply describe_any_int_spec; eauto. Qed.
Lemma describe_type_text : forall refuse a T M n, below n M -> gives M a (enc_type T) -> fits_type T ->
  pure (kernel refuse (type_function "describe" 3) [a]) M n some_text only_allocation.
Proof. intros. eapply describe_any_type_spec; eauto. Qed.
Lemma describe_ty_text : forall refuse a T M n, below n M -> gives M a (enc_ty T) -> ty_fits T ->
  pure (kernel refuse (type_function "describe" 3) [a]) M n some_text only_allocation.
Proof. intros. eapply describe_any_type_spec; eauto. apply ty_fits_iff. assumption. Qed.
Lemma describe_op_text : forall refuse a o M n, below n M -> gives M a (VEnum E_PrimOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse (term_function "describe" 0) [a]) M n some_text only_allocation.
Proof. intros. eapply describe_primitive_spec; eauto. Qed.
#[export] Hint Resolve describe_wide_text describe_int_text describe_ty_text describe_type_text describe_op_text : kernel_specs.

(* The checks of one type, on the object of an integer type. *)
Lemma validate_int_ok : forall refuse a w s U M n,
  below n M -> gives M a (VObj C_Type [(F_node, VAlt 0 (enc_int w s))]) -> fits_width w -> fits_byte s ->
  admit_native_type (RawInt w s) = Some U ->
  pure (kernel refuse (context_function "validate_type" 0) [a]) M n
    (yields (VExp RUnit (RClass C_CoreError) true VUnit)) only_allocation.
Proof. intros. eapply (validate_type_ok _ _ (RawInt w s)); eauto. cbn. auto. Qed.
Lemma validate_int_refused : forall refuse a w s M n,
  below n M -> gives M a (VObj C_Type [(F_node, VAlt 0 (enc_int w s))]) -> fits_width w -> fits_byte s ->
  admit_native_type (RawInt w s) = None ->
  pure (kernel refuse (context_function "validate_type" 0) [a]) M n (yields unsupported_type) only_allocation.
Proof. intros. eapply (validate_type_refused _ _ (RawInt w s)); eauto. cbn. auto. Qed.
Lemma validate_ty_ok : forall refuse a T U M n,
  below n M -> gives M a (enc_ty T) -> ty_fits T -> admit_native_type (encode_native_type T) = Some U ->
  pure (kernel refuse (context_function "validate_type" 0) [a]) M n
    (yields (VExp RUnit (RClass C_CoreError) true VUnit)) only_allocation.
Proof. intros. eapply validate_type_ok; eauto. apply ty_fits_iff. assumption. Qed.
Lemma validate_ty_refused : forall refuse a T M n,
  below n M -> gives M a (enc_ty T) -> ty_fits T -> admit_native_type (encode_native_type T) = None ->
  pure (kernel refuse (context_function "validate_type" 0) [a]) M n (yields unsupported_type) only_allocation.
Proof. intros. eapply validate_type_refused; eauto. apply ty_fits_iff. assumption. Qed.
#[export] Hint Resolve validate_int_ok validate_int_refused validate_ty_ok validate_ty_refused : kernel_specs.

(* Pure facts about the model. *)
Lemma admitted_encoded : forall T U, admit_native_type (encode_native_type T) = Some U -> U = T /\ ty_ok T = true.
Proof.
  intros T U A. pose proof (admitted_native_type_valid _ _ A) as V. apply admitted_native_type_inverse in A.
  apply native_ty_injective in A. subst. auto.
Qed.
Lemma admitted_type : forall T U, admit_native_type T = Some U -> T = encode_native_type U /\ ty_ok U = true.
Proof.
  intros T U A. pose proof (admitted_native_type_valid _ _ A) as V. apply admitted_native_type_inverse in A. auto.
Qed.
Lemma nth_error_rev_index : forall A (G : list A) i, i < List.length G ->
  nth_error (rev G) (List.length G - S i) = nth_error G i.
Proof.
  intros A G i H. destruct G as [|x G']; [cbn in H; lia|].
  rewrite (nth_error_nth' (rev (x :: G')) x) by (rewrite length_rev; lia).
  rewrite (nth_error_nth' (x :: G') x) by lia.
  rewrite rev_nth by lia. do 2 f_equal. lia.
Qed.
Lemma representable_range : forall w s b v, sign_of s = Some b -> representable w s v = true -> tin_rangeb w b v = true.
Proof.
  intros w s b v S R. unfold representable, lowest_value, highest_value, unbounded, machine in R.
  destruct w as [|w']; [reflexivity|]. cbn [tin_rangeb]. unfold in_rangeb, min_int, max_int.
  destruct s as [|[|s]]; cbn [sign_of] in S; try discriminate; injection S as <-; cbn [Nat.eqb andb Nat.ltb Nat.leb] in R;
    destruct (int_ok (S w')); cbn [andb] in R; try discriminate; exact R.
Qed.

(* The depth parameter: a std::uint32_t, which the first call passes as the
   int literal 0. *)
Definition depth_kind (l : ikind) (z : Z) : Prop := (l = KU 32 \/ l = KI 32 /\ (z < 2 ^ 31)%Z) /\ (0 <= z < 2 ^ 32)%Z.
Lemma pure_depth : forall A refuse l z (K : place -> exec A) M n P X,
  below n M -> depth_kind l z ->
  (forall M' p n', below n' M' -> n <= n' -> extends M M' -> fetch M' p = Some (VInt (KU 32) z) -> pure (K p) M' n' P X) ->
  pure (v <- into refuse kernel_layout (RInt (KU 32)) (RVal (VInt l z)); with_cell v K) M n P X.
Proof.
  intros A refuse l z K M n P X B [Hl Hz] HK. unfold pure. apply wp_chain.
  assert (C : convert (KU 32) z = z) by (apply convert_in_kind; solve [range]).
  destruct Hl as [-> | [-> Hl]]; repeat lazymatch goal with |- wp (with_cell _ _) _ _ _ => fail | |- _ => step end;
    rewrite ?C; apply pure_cell; assumption.
Qed.
#[export] Hint Extern 1 (depth_kind _ _) =>
  split; [first [left; reflexivity | right; split; [reflexivity | lia]] | first [apply Z.mod_pos_bound; lia | lia]] : kernel_specs.

(* type_of_impl for one form of term, given its recursive calls. *)
Definition typing_case (run : list rv -> exec rv) (t : native_term) : Prop :=
  forall a b c d l z ds r G L M n,
  below n M -> gives M a (enc_context ds r) -> context_fits ds ->
  span_shows M b (map enc_ty (rev G)) -> fits_size (List.length G) -> every ty_fits G ->
  gives M c (enc_term t) -> fits_term t -> gives M d (enc_limits L) -> limits_fit L -> depth_kind l z ->
  pure (run [a; b; c; d; RVal (VInt l z)]) M n
    (expects (RClass C_Type) enc_ty (typed (signature_of ds) G t)) only_allocation.
(* The recursive calls on the terms below a bound. *)
Definition typing_promise (run : list rv -> exec rv) (j : nat) : Prop :=
  forall t a b c d l z ds r G L M n,
  below n M -> gives M a (enc_context ds r) -> context_fits ds ->
  span_shows M b (map enc_ty (rev G)) -> fits_size (List.length G) -> every ty_fits G ->
  gives M c (enc_term t) -> fits_term t -> gives M d (enc_limits L) -> limits_fit L -> depth_kind l z ->
  native_term_size t < j ->
  pure (run [a; b; c; d; RVal (VInt l z)]) M n
    (expects (RClass C_Type) enc_ty (typed (signature_of ds) G t)) only_allocation.

Definition impl_case refuse := typing_case (kernel refuse typing_id).
Definition impl_promise refuse := typing_promise (kernel refuse typing_id).

Lemma original_typing_case : forall E t,
  typing_case (typing_frame E None (kernel E typing_id)) t -> impl_case E t.
Proof.
  intros E t Case a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk.
  apply pure_enter. rewrite <- captured_typing.
  exact (Case a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk).
Qed.

Ltac enter_typing :=
  lazymatch goal with
  | |- pure (typing_frame ?E ?order ?child ?args) ?M ?n ?P ?X =>
      let comp := eval lazy beta iota zeta delta [typing_frame typing_body]
        in (typing_frame E order child args) in
      lazymatch comp with context [child _] => idtac end;
      lazymatch comp with context [typing_group order _ false [_;_;_;_;_] _] =>
        change (pure comp M n P X)
      end
  end.

Ltac start_impl :=
  intros a b c d l z ds r G L M n B Ga Hds Gb HGl HG Gc Ht Gd HL Hdk; pose proof (proj2 Hdk) as Hz;
  pose proof HL as HL'; destruct HL' as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6);
  assert (Hlen : (Z.of_nat (List.length (map enc_ty (rev G))) < 2 ^ 63)%Z) by (rewrite length_map, length_rev; exact HGl);
  assert (Hlen2 : (Z.of_nat (List.length (rev G)) < 2 ^ 63)%Z) by (rewrite length_rev; exact HGl);
  enter_typing; bind; apply (pure_span _ _ _ (map enc_ty (rev G))); [below_tac | eapply span_shows_extends; eauto |];
  intros sp f t0 before after MS M2 p2 n2 XS Fsp Lb B2 L2 X2 F2; do 2 bind;
  apply pure_depth; [below_tac | exact Hdk |];
  let M' := fresh "M" in let p := fresh "p" in let n' := fresh "n" in
  let B := fresh "B" in let L := fresh "L" in let X := fresh "X" in let F := fresh "F" in intros M' p n' B L X F;
  shapes; known_members; numerals.
(* The depth check fails. *)
Ltac too_deep := leave; errors.
(* The outcome of a comparison taken as its fact. *)
(* The facts the comparisons taken have decided. *)
Ltac decided_facts :=
  repeat match goal with D : ?b = true <-> _, E : ?b = true |- _ => apply D in E; clear D end;
  repeat match goal with E : encode_native_type _ = encode_native_type _ |- _ => apply native_ty_injective in E end; subst.
(* An encoded model type the machine has unfolded, folded again. *)
Ltac fold_types :=
  match goal with |- context [VObj 77%positive [(170%positive, ?f (?g ?T))]] =>
    is_var T; match type of T with ty => idtac end; change (VObj 77%positive [(170%positive, f (g T))]) with (enc_ty T)
  end.
Ltac decided_eq := match goal with D : ?b = true <-> _ = _, E : ?b = true |- _ => pose proof (proj1 D E); subst end.

Lemma frame_type_of_var : forall refuse order child i, typing_case (typing_frame refuse order child) (NVar i).
Proof.
  intros refuse order child i. start_impl. crun. all: try too_deep.
  all: try (leave; errors).
  all: try (exfalso; rewrite ?length_map in *; lia).
  assert (Hi : i < List.length G) by (rewrite length_rev in D0; lia).
  destruct (nth_error G i) as [T|] eqn:Ei; [|apply nth_error_None in Ei; lia].
  pose proof (nth_error_rev_index _ G i Hi) as Er. rewrite Ei in Er.
  match goal with |- wp (part sp (PIdx ?k)) _ _ _ =>
    replace k with (List.length before + (List.length G - S i)) by (rewrite ?length_map, ?length_rev in *; lia) end.
  eapply (wp_part_span MS); [exact Fsp | cbn [memory]; extends_tac | rewrite nth_error_map, Er; reflexivity |].
  intros q1 Fq1 Rq1. cbv beta. pose proof (every_nth _ _ _ _ _ HG Ei) as HT.
  destruct (admit_native_type (encode_native_type T)) as [U|] eqn:A.
  - destruct (admitted_encoded _ _ A) as [-> Ok]. crun. all: leave; left; exists T; split; [reflexivity|]; split; [exact HT|].
    all: exists (Var i); split; [reflexivity|]; cbn [type_of]; rewrite Ei, Ok; reflexivity.
  - crun. all: leave; errors.
Qed.

Lemma type_of_var : forall refuse i, impl_case refuse (NVar i).
Proof.
  intros refuse i. apply original_typing_case.
  eapply frame_type_of_var; eauto.
Qed.

Lemma admitted_int : forall w s U, admit_native_type (RawInt w s) = Some U ->
  exists b, sign_of s = Some b /\ U = TInt w b /\ ty_ok (TInt w b) = true /\ enc_type (RawInt w s) = enc_ty (TInt w b).
Proof.
  intros w s U A. apply admitted_type in A as [E Ok]. destruct U as [w' b| | |]; cbn in E; try discriminate.
  injection E as -> ->. exists b. destruct b; repeat split; auto.
Qed.

Lemma frame_type_of_literal : forall refuse order child w s v, typing_case (typing_frame refuse order child) (NLit w s v).
Proof.
  intros refuse order child w s v. start_impl.
  destruct (admit_native_type (RawInt w s)) as [U|] eqn:A; [destruct (representable w s v) eqn:Rp|].
  all: crun. all: try too_deep. all: try (leave; errors).
  leave. destruct (admitted_int _ _ _ A) as (bs & Sg & -> & Ok & Ee). left. exists (TInt w bs). split; [rewrite <- Ee; reflexivity|].
  split; [first [assumption | cbn; lia]|]. exists (Lit w bs v). cbn [term_of_native]. rewrite Sg. split; [reflexivity|].
  cbn [type_of]. rewrite Ok, (representable_range _ _ _ _ Sg Rp). reflexivity.
Qed.

Lemma type_of_literal : forall refuse w s v, impl_case refuse (NLit w s v).
Proof.
  intros refuse w s v. apply original_typing_case.
  eapply frame_type_of_literal; eauto.
Qed.

Lemma definition_of_fits : forall ds d x, context_fits ds -> definition_of ds d = Some x -> definition_fits x.
Proof.
  intros ds d x [_ H] E. unfold definition_of in E. apply find_some in E as [I _].
  apply every_forall in H. rewrite Forall_forall in H. exact (H x I).
Qed.

Fixpoint args_ok (sig : nat -> option (list ty * ty)) (G : list ty) (ps : list ty) (us : list term) {struct us} : bool :=
  match ps, us with
  | [], [] => true
  | p :: ps', u :: us' => teq (type_of sig G u) p && args_ok sig G ps' us'
  | _, _ => false
  end.
Lemma type_of_call_eq : forall sig G d us, type_of sig G (Call d us) =
  match sig d with Some (ps, R) => if args_ok sig G ps us then Some R else None | None => None end.
Proof.
  intros sig G d us. cbn [type_of]. destruct (sig d) as [[ps R]|]; [|reflexivity].
  match goal with |- (if ?c then _ else _) = (if ?c' then _ else _) => replace c with c'; [reflexivity|] end.
  revert ps. induction us as [|u us IHu]; intros [|p ps]; cbn; try reflexivity. rewrite IHu. reflexivity.
Qed.
Lemma call_typed : forall sig G dd ts ps R,
  sig dd = Some (ps, R) -> ty_fits R -> List.length ts = List.length ps ->
  (forall j t p, nth_error ts j = Some t -> nth_error ps j = Some p -> typed sig G t p) ->
  typed sig G (NCall dd ts) R.
Proof.
  intros sig G dd ts ps R Sd HR Len H. split; [exact HR|].
  assert (E : exists us, CheckedSubstitution.collect (map term_of_native ts) = Some us /\ args_ok sig G ps us = true).
  { clear Sd HR. revert ps Len H. induction ts as [|t ts IHt]; intros [|p ps] Len H; cbn in Len; try discriminate.
    - exists []. split; reflexivity.
    - destruct (H 0 t p eq_refl eq_refl) as (_ & u & Tu & Ty).
      destruct (IHt ps (eq_add_S _ _ Len) (fun j => H (S j))) as (us & Cu & Au).
      exists (u :: us). cbn [map CheckedSubstitution.collect]. rewrite Tu, Cu. split; [reflexivity|]. cbn [args_ok]. rewrite Ty, teq_some. exact Au. }
  destruct E as (us & Cu & Au). exists (Call dd us). cbn [term_of_native]. rewrite Cu. split; [reflexivity|].
  rewrite type_of_call_eq, Sd, Au. reflexivity.
Qed.

(* The arguments of a nested call. *)
Lemma span_shows_value : forall M sp f t before after vs,
  fetch M sp = Some (VVec t (before ++ vs ++ after)) -> List.length before = f ->
  span_shows M (RVal (VSpan sp f (List.length vs))) vs.
Proof. intros. right. exists sp, f, t, before, after. repeat split; assumption. Qed.
#[export] Hint Extern 1 (span_shows _ (RVal (VSpan _ _ _)) _) =>
  eapply span_shows_value; [fetch_tac | eassumption] : kernel_specs.
#[export] Hint Extern 1 (span_shows _ (RLoc _) _) => eapply span_shows_cell; [fetch_tac | fetch_tac | eassumption] : kernel_specs.
#[export] Hint Extern 2 (0 <= _ < _)%Z => first [apply Z.mod_pos_bound; lia | lia] : kernel_specs.

Lemma frame_type_of_call : forall refuse order child jb dd ts, typing_promise child jb -> native_term_size (NCall dd ts) <= jb -> typing_case (typing_frame refuse order child) (NCall dd ts).
Proof.
  intros refuse order child jb dd ts IHt Hsize. unfold typing_promise in IHt. start_impl.
  destruct (definition_of ds dd) as [[di dn dps dR dbody]|] eqn:Df.
  1: pose proof (definition_of_fits _ _ _ Hds Df) as (Fi & Fn & Fp & Fps & FR & Fb); cbn [def_id def_name def_parameters def_result def_body] in *; numerals.
  all: crun. all: try too_deep. all: try (leave; errors).
  all: try lia.
  lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?x, Cell ?g (VInt (KU 64) _)) :: ?R) ?k) =>
    eapply (wp_repeat (fun v s => exists i k', v = List.length ts - i /\ i <= List.length ts /\
      (forall j t p, j < i -> nth_error ts j = Some t -> nth_error dps j = Some p -> typed (signature_of ds) G t p) /\ k <= k' /\
      s = State ((x, Cell g (VInt (KU 64) (Z.of_nat i))) :: R) k') _ _ _ _ _ (List.length ts))
  end.
  - exists 0. eexists. split; [lia|]. split; [lia|]. split; [intros; lia|]. split; [|reflexivity]. lia.
  - intros v s (i & k' & -> & Hi & Hprev & Hk & ->). crun. all: try (exfalso; rewrite ?length_map in *; lia).
    all: try solve [leave; left; exists dR; split; [reflexivity|];
      apply (call_typed _ _ _ _ dps dR); [unfold signature_of; rewrite Df; reflexivity | exact FR | lia |];
      intros j tj pj Ej Ep; apply (Hprev j tj pj); [|exact Ej | exact Ep];
      assert (j < List.length ts) by (apply nth_error_Some; congruence); lia].
    assert (Hi' : i < List.length ts) by lia.
    destruct (nth_error ts i) as [ti|] eqn:Ei; [|apply nth_error_None in Ei; lia].
    rewrite Nat2Z.id. eapply (wp_part_element M1); [fetch_tac | cbn [memory]; extends_tac | rewrite nth_error_map, Ei; reflexivity |].
    intros q1 Fq1 Rq1. cbv beta.
    match goal with H : every fits_term ts |- _ => pose proof (every_nth _ _ _ _ _ H Ei) as Fti end.
    crun. all: try (leave; errors). all: try (exfalso; rewrite ?length_map in *; lia).
    (* The trial and the ordinary evaluation read the same parameter
       from the definition. Only the ordinary return compares its type. *)
    all: destruct (nth_error dps i) as [pi|] eqn:Epi; [|apply nth_error_None in Epi; lia].
    all: pose proof (every_nth _ _ _ _ _ Fps Epi) as Fpi; pose proof (proj1 HT) as HTf.
    all: rewrite Nat2Z.id; eapply (wp_part_element M0);
      [fetch_tac | cbn [memory]; extends_tac | rewrite nth_error_map, Epi; reflexivity |
       intros q2 Fq2 Rq2; cbv beta; crun].
    all: try (leave; errors).
    all: try (exfalso; rewrite ?length_map in *; lia).
    1: match goal with |- exists _, _ /\ exists _ _, _ /\ _ /\ _ /\ _ /\ State _ ?n2 = _ => exists (List.length ts - S i); split; [lia|]; exists (S i), n2 end;
      split; [lia|]; split; [lia|]; split; [|split; [lia | repeat f_equal; lia]].
    1: intros j tj pj Lj Ej Ep; destruct (Nat.eq_dec j i) as [->|Nj]; [|apply (Hprev j); [lia | exact Ej | exact Ep]].
    1: rewrite Ei in Ej; injection Ej as <-; rewrite Epi in Ep; injection Ep as <-;
      match goal with D : ?b = true <-> T = pi, E : ?b = true |- _ => rewrite <- (proj1 D E); exact HT end.
    all: try (exfalso; rewrite ?length_map in *; lia).
    rewrite Nat2Z.id. eapply (wp_part_element M0); [fetch_tac | cbn [memory]; extends_tac | rewrite nth_error_map, Epi; reflexivity |].
    intros q3 Fq3 Rq3. cbv beta. crun.
    all: try solve [leave; errors].
    all: rewrite Nat2Z.id; eapply (wp_part_element M0);
      [fetch_tac | cbn [memory]; extends_tac | rewrite nth_error_map, Epi; reflexivity |
       intros q4 Fq4 Rq4; cbv beta; crun].
    all: leave; errors.
Qed.

Lemma type_of_call : forall refuse jb dd ts, impl_promise refuse jb -> native_term_size (NCall dd ts) <= jb -> impl_case refuse (NCall dd ts).
Proof.
  intros refuse jb dd ts IH Size. apply original_typing_case.
  eapply frame_type_of_call; eauto.
Qed.

Lemma enc_value_type : forall id Us, enc_type (RawValue id (map encode_native_type Us)) =
  VObj C_Type [(F_node, VAlt 1 (VObj C_ValueType [(F_identity, VStr id); (F_projections, VVec (RClass C_Type) (map enc_ty Us))]))].
Proof. intros. unfold enc_type. cbn [enc_type_node]. rewrite map_map. reflexivity. Qed.
Lemma value_type_compares : forall T id Us, ty_fits T -> ty_fits (TValue id Us) ->
  decides (same_value (enc_ty T)
    (VObj C_Type [(F_node, VAlt 1 (VObj C_ValueType [(F_identity, VStr id); (F_projections, VVec (RClass C_Type) (map enc_ty Us))]))]))
    (T = TValue id Us).
Proof.
  intros. rewrite <- enc_value_type. change (enc_type (RawValue id (map encode_native_type Us))) with (enc_ty (TValue id Us)).
  apply ty_compares; assumption.
Qed.
#[export] Hint Resolve value_type_compares : comparisons.
Lemma proj_typed : forall sig G id Us i t Ti, ty_ok (TValue id Us) = true -> nth_error Us i = Some Ti -> ty_fits Ti ->
  typed sig G t (TValue id Us) -> typed sig G (NProj (encode_native_type (TValue id Us)) i [t]) Ti.
Proof.
  intros sig G id Us i t Ti Ok E F (_ & u & Tu & Ty). split; [exact F|]. exists (Proj (TValue id Us) i u).
  cbn [term_of_native]. rewrite type_of_encoded, Tu. split; [reflexivity|].
  cbn [type_of]. rewrite Ok, Ty, teq_some. cbn [andb]. exact E.
Qed.

Lemma frame_type_of_projection : forall refuse order child jb D i ts, typing_promise child jb -> native_term_size (NProj D i ts) <= jb -> typing_case (typing_frame refuse order child) (NProj D i ts).
Proof.
  intros refuse order child jb D i ts IHt Hsize. unfold typing_promise in IHt. start_impl.
  destruct (admit_native_type D) as [U|] eqn:A.
  all: crun. all: try too_deep. all: try (leave; errors).
  destruct (admitted_type _ _ A) as [-> Ok]. assert (FU : ty_fits U) by (apply ty_fits_iff; assumption).
  destruct U as [w' s' | id Us | E k | Fm]; cbn [form encode_native_type] in *; try discriminate.
  pose proof FU as (Fid & FUs & FUe). unfold fits_size in Fid, FUs.
  rewrite enc_value_type in *.
  crun. all: try too_deep. all: try (leave; errors). all: try (exfalso; rewrite ?length_map in *; lia). all: try lia.
  destruct ts as [|u0 [|u1 ts]]; cbn [List.length] in *; try lia.
  assert (Fu0 : fits_term u0) by (cbn [every] in *; tauto).
  eapply (wp_part_element M1); [fetch_tac | cbn [memory]; extends_tac | reflexivity |].
  intros q1 Fq1 Rq1. cbv beta. crun. all: try (leave; errors).
  all: try (exfalso; rewrite ?length_map in *; lia).
  destruct (nth_error Us i) as [Ti|] eqn:Ei; [|apply nth_error_None in Ei; lia].
  rewrite Nat2Z.id. eapply (wp_part_element M1); [fetch_tac | cbn [memory]; extends_tac | rewrite nth_error_map, Ei; reflexivity |].
  intros q2 Fq2 Rq2. cbv beta. pose proof (every_nth _ _ _ _ _ FUe Ei) as FTi. crun. all: try (leave; errors).
  all: leave; left; exists Ti; split; [reflexivity|]; decided_eq; apply (proj_typed _ _ id Us); assumption.
Qed.

Lemma type_of_projection : forall refuse jb D i ts, impl_promise refuse jb -> native_term_size (NProj D i ts) <= jb -> impl_case refuse (NProj D i ts).
Proof.
  intros refuse jb D i ts IH Size. apply original_typing_case.
  eapply frame_type_of_projection; eauto.
Qed.

Lemma elem_typed : forall sig G D t x X U, ty_ok D = true -> typed sig G t D -> typed sig G x X ->
  element_result D X = Some U -> ty_fits U -> typed sig G (NElem (encode_native_type D) [t; x]) U.
Proof.
  intros sig G D t x X U Ok (_ & u & Tu & Ty) (_ & v & Tv & Tx) E F. split; [exact F|]. exists (Elem D u v).
  cbn [term_of_native]. rewrite type_of_encoded, Tu, Tv. split; [reflexivity|].
  cbn [type_of]. rewrite Ok, Ty, teq_some, Tx. cbn [andb]. exact E.
Qed.

Lemma frame_type_of_element : forall refuse order child jb D ts, typing_promise child jb -> native_term_size (NElem D ts) <= jb -> typing_case (typing_frame refuse order child) (NElem D ts).
Proof.
  intros refuse order child jb D ts IHt Hsize. unfold typing_promise in IHt. start_impl.
  destruct (admit_native_type D) as [U|] eqn:A; [|crun; try too_deep; leave; errors].
  destruct (admitted_type _ _ A) as [-> Ok]. assert (FU : ty_fits U) by (apply ty_fits_iff; assumption).
  crun. all: try too_deep.
  destruct U as [w' s' | id [|Kt [|Vt [|Wt Us]]] | Et kt | Fm].
  all: pose proof FU as FUc; cbn [ty_fits every] in FUc; decompose [and] FUc.
  all: crun. all: try too_deep. all: try (leave; errors). all: try (exfalso; rewrite ?length_map in *; lia).
  all: try (cbn [ty_fits] in FU; unfold fits_size in FU; cbn [List.length] in *; lia).
  all: destruct ts as [|u0 [|u1 [|u2 ts]]]; cbn [List.length] in *; try lia.
  all: assert (Fu0 : fits_term u0) by (cbn [every] in *; tauto); assert (Fu1 : fits_term u1) by (cbn [every] in *; tauto).
  all: eapply (wp_part_element M1); [fetch_tac | cbn [memory]; extends_tac | reflexivity |].
  all: intros q1 Fq1 Rq1; cbv beta; crun. all: try (leave; errors).
  all: try (exfalso; cbn [List.length map] in *; lia).
  all: repeat fold_types. all: crun. all: try (leave; errors). all: repeat fold_types.
  all: leave; left; eexists; split; [reflexivity|]; decided_facts.
  all: eapply elem_typed; [eassumption | eassumption | eassumption | | assumption].
  all: cbn [element_result]; first [rewrite ty_eqb_refl; reflexivity | match goal with |- (if is_int ?X then _ else _) = _ =>
         destruct X; try reflexivity; exfalso; match goal with H : _ = true |- _ => discriminate H end end].
Qed.

Lemma type_of_element : forall refuse jb D ts, impl_promise refuse jb -> native_term_size (NElem D ts) <= jb -> impl_case refuse (NElem D ts).
Proof.
  intros refuse jb D ts IH Size. apply original_typing_case.
  eapply frame_type_of_element; eauto.
Qed.

(* ------------------------------------------------------------------------ *)
(* Float terms, typed by float_terms.cpp, whose specifications are taken here. *)

Section FloatTypes.
Hypothesis float_literal_type_ok : float_literal_type_refines.
Hypothesis float_primitive_type_ok : float_primitive_type_refines.

Lemma float_literal_type_spec : forall refuse a F b M n,
  below n M -> gives M a (VObj C_FloatLiteral [(F_format, VEnum E_FloatFormat (Z.of_nat F)); (F_bits, VInt (KU 64) b)]) ->
  fits_byte F -> fits_word b ->
  pure (kernel refuse (float_term_function "float_literal_type" 0) [a]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists u, term_of_native (NFLit F b) = Some u /\ forall sig G, type_of sig G u = Some T)) only_allocation.
Proof. exact float_literal_type_ok. Qed.
#[local] Hint Resolve float_literal_type_spec : kernel_specs.

Lemma frame_type_of_float_literal : forall refuse order child Fm bb, typing_case (typing_frame refuse order child) (NFLit Fm bb).
Proof.
  intros refuse order child Fm bb. start_impl. crun. all: try too_deep. all: try (leave; errors).
  all: leave; left; eexists; split; [reflexivity|].
  all: match goal with HT : _ /\ exists u, _ |- _ => destruct HT as (Hf & u & Tu & Ty) end.
  all: split; [exact Hf|]; exists u; split; [exact Tu | apply Ty].
Qed.

Lemma type_of_float_literal : forall refuse Fm bb, impl_case refuse (NFLit Fm bb).
Proof.
  intros refuse Fm bb. apply original_typing_case.
  eapply frame_type_of_float_literal; eauto.
Qed.

Definition typed_result (sig : nat -> option (list ty * ty)) (G : list ty) (t : native_term) : option ty :=
  match term_of_native t with Some u => type_of sig G u | None => None end.
Lemma typed_result_some : forall sig G t T, typed sig G t T -> typed_result sig G t = Some T.
Proof. intros sig G t T (_ & u & Tu & Ty). unfold typed_result. rewrite Tu. exact Ty. Qed.
Lemma collect_results : forall sig G ts ys, CheckedSubstitution.collect (map (typed_result sig G) ts) = Some ys ->
  exists us, CheckedSubstitution.collect (map term_of_native ts) = Some us /\ map (type_of sig G) us = map Some ys.
Proof.
  intros sig G ts. induction ts as [|t ts IH]; intros ys C; cbn [map CheckedSubstitution.collect] in *.
  - injection C as <-. exists []. split; reflexivity.
  - unfold typed_result at 1 in C. destruct (term_of_native t) as [u|] eqn:Tu; [|discriminate].
    destruct (type_of sig G u) as [Y|] eqn:Ty; [|discriminate].
    destruct (CheckedSubstitution.collect (map (typed_result sig G) ts)) as [ys'|] eqn:C'; [|discriminate].
    cbn in C. injection C as <-. destruct (IH ys' eq_refl) as (us & Cu & Mu).
    exists (u :: us). rewrite Cu. split; [reflexivity|]. cbn [map]. rewrite Ty, Mu. reflexivity.
Qed.
Lemma fprim_typed : forall sig G o A ts ys T, CheckedSubstitution.collect (map (typed_result sig G) ts) = Some ys -> ty_fits T ->
  (exists o' A', fop_of o = Some o' /\ type_of_native A = Some A' /\
     forall sig G us, map (type_of sig G) us = map Some ys -> type_of sig G (FPrim o' A' us) = Some T) ->
  typed sig G (NFPrim o A ts) T.
Proof.
  intros sig G o A ts ys T C F (o' & A' & Fo & TA & H). destruct (collect_results _ _ _ _ C) as (us & Cu & Mu).
  split; [exact F|]. exists (FPrim o' A' us). cbn [term_of_native]. rewrite Fo, TA, Cu. split; [reflexivity | apply H, Mu].
Qed.
Lemma float_primitive_type_spec : forall refuse a b c o A Us M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> gives M b (enc_type A) -> shows M c (map enc_ty Us) ->
  fits_byte o -> fits_type A -> fits_size (List.length Us) -> every ty_fits Us ->
  pure (kernel refuse (float_term_function "float_primitive_type" 0) [a; b; c]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists o' A', fop_of o = Some o' /\ type_of_native A = Some A' /\
         forall sig G us, map (type_of sig G) us = map Some Us -> type_of sig G (FPrim o' A' us) = Some T)) only_allocation.
Proof. exact float_primitive_type_ok. Qed.
#[local] Hint Resolve float_primitive_type_spec : kernel_specs.
#[local] Hint Extern 1 (shows _ _ _) => left; eexists; gives_tac : kernel_specs.
#[local] Hint Extern 1 (shows _ (RVal (VSpan _ 0 _)) _) =>
  cbn [extend is_dynamic root at_cell generation version path List.app];
  eapply (span_shows_value _ _ _ _ [] []);
  [rewrite app_nil_r; cbn [List.app]; fetch_tac | reflexivity] : kernel_specs.

Lemma frame_type_of_float_prim : forall refuse order child jb o T ts, typing_promise child jb -> native_term_size (NFPrim o T ts) <= jb -> typing_case (typing_frame refuse order child) (NFPrim o T ts).
Proof.
  intros refuse order child jb o T ts IHt Hsize. unfold typing_promise in IHt. start_impl.
  crun. all: try too_deep. all: try (leave; errors).
  lazymatch goal with |- wp _ _ _ (State ((?a, Cell ?g (VVec ?v [])) :: ?rest) ?k) =>
    eapply (wp_each_element (fun i s => exists ys g' n',
      CheckedSubstitution.collect (map (typed_result (signature_of ds) G) (firstn i ts)) = Some ys /\
      every ty_fits ys /\ List.length ys = i /\ k <= n' /\ s = State ((a, Cell g' (VVec v (map enc_ty ys))) :: rest) n') M1);
    [fetch_tac | cbn [memory]; extends_tac |
     exists [], g, k; split; [reflexivity|]; split; [exact I|]; split; [reflexivity|]; split; [lia | reflexivity] | | ]
  end.
  - intros j w q1 s Hj Fq1 Rq1 (ys & g' & n' & C & RY & Ly & Ln & ->). rewrite nth_error_map in Hj.
    destruct (nth_error ts j) as [x|] eqn:Ex; [|discriminate]. injection Hj as <-.
    match goal with H : every fits_term ts |- _ => pose proof (every_nth _ _ _ _ _ H Ex) as Fx end.
    crun. all: try (leave; errors).
    match goal with |- exists _ _ _, _ /\ _ /\ _ /\ _ /\ State ((_, Cell ?g2 (VVec _ (_ ++ [enc_ty ?Y]))) :: _) ?n2 = _ =>
      exists (ys ++ [Y])%list, g2, n2 end.
    split; [eapply collect_extends; [exact Ex | exact C | apply typed_result_some; eassumption]|].
    split; [apply every_app; assumption|]. split; [rewrite length_app; cbn [List.length]; lia|].
    split; [lia | rewrite map_app; reflexivity].
  - intros s (ys & g' & n' & C & RY & Ly & Ln & ->). rewrite length_map, firstn_all in *.
    assert (Fys : fits_size (List.length ys)) by (unfold fits_size; rewrite Ly; lia).
    crun. all: try (leave; errors).
    all: leave; left; eexists; split; [reflexivity|].
    all: match goal with H : ty_fits _ /\ _ |- _ => destruct H as [Hf Hx]; exact (fprim_typed _ _ _ _ _ _ _ C Hf Hx) end.
Qed.

Lemma type_of_float_prim : forall refuse jb o T ts, impl_promise refuse jb -> native_term_size (NFPrim o T ts) <= jb -> impl_case refuse (NFPrim o T ts).
Proof.
  intros refuse jb o T ts IH Size. apply original_typing_case.
  eapply frame_type_of_float_prim; eauto.
Qed.

End FloatTypes.
