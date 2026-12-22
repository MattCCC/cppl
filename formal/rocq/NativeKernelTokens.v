(* The revision tokens of the production kernel: every function of the kernel,
   run on a store whose tokens are below its counter with arguments that hold
   only such tokens, ends in such a store. So the revision Context::define
   makes from the counter is held by no object of the store it was given. *)
From Stdlib Require Import String List ZArith Bool Arith Lia FMapPositive.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeKernelProgram NativeKernelEncoding.
From CppL Require Import NativeCxxTokens NativeCxxProgramTokens.
From CppL Require NativeKernelDefine NativeObligations NativeKernelDefinitionRefinement.
Import ListNotations.

(* ------------------------------------------------------------------------ *)
(* The constants of the kernel hold no token.                                *)

Lemma table_lookup_in : forall A c (l : list (sym * A)) x, table_lookup c l = Some x -> In (c, x) l.
Proof.
  intros A c l x. induction l as [|[d a] l IH]; cbn [table_lookup]; [discriminate|].
  destruct (Pos.eqb_spec c d) as [->|_]; [intros E; injection E as ->; left; reflexivity | intros E; right; exact (IH E)].
Qed.
Lemma look_in : forall A (m : dictionary A) x v, look m x = Some v -> In (key_of x, v) (PositiveMap.elements m).
Proof. intros A m x v E. unfold look in E. exact (PositiveMap.elements_correct m (key_of x) E). Qed.

(* Each of these is computed: no value of the tables holds a shared token. *)
Lemma constants_free : forall k, forallb (fun e => negb (mentions k (snd e))) (PositiveMap.elements kernel_constants) = true.
Proof. intros k. vm_compute. reflexivity. Qed.
Lemma enumerators_free : forall k,
  forallb (fun e => negb (mentions k (snd e))) (PositiveMap.elements (nm_enumerators kernel_names)) = true.
Proof. intros k. vm_compute. reflexivity. Qed.
Lemma layouts_free : forall k, forallb (fun e => forallb (fun f => match snd f with Some v => negb (mentions k v) | None => true end)
  (snd e)) kernel_layouts = true.
Proof. intros k. vm_compute. reflexivity. Qed.

Lemma listed_free : forall A (l : list (A * value)) a v, (forall k, forallb (fun e => negb (mentions k (snd e))) l = true) ->
  In (a, v) l -> value_under 0 v.
Proof.
  intros A l a v H I k M. specialize (H k). rewrite forallb_forall in H. specialize (H _ I). cbn [snd] in H.
  rewrite M in H. discriminate H.
Qed.
Lemma kernel_global_free : forall x v, kernel_global x = Some v -> value_under 0 v.
Proof. intros x v E. exact (listed_free _ _ _ _ constants_free (look_in _ _ _ _ E)). Qed.
Lemma kernel_enumerators_free : forall x v, look (nm_enumerators kernel_names) x = Some v -> value_under 0 v.
Proof. intros x v E. exact (listed_free _ _ _ _ enumerators_free (look_in _ _ _ _ E)). Qed.
Lemma kernel_layout_free : layout_free kernel_layout.
Proof.
  intros c fs E. unfold kernel_layout in E. apply table_lookup_in in E. apply Forall_forall. intros [g d] Ig.
  cbn [snd]. destruct d as [v|]; [|exact I]. intros k M.
  pose proof (layouts_free k) as H. rewrite forallb_forall in H. specialize (H _ E). cbn [snd] in H.
  rewrite forallb_forall in H. specialize (H _ Ig). cbn [snd] in H. rewrite M in H. discriminate H.
Qed.

(* ------------------------------------------------------------------------ *)
(* Every function of the kernel.                                             *)

Lemma kernel_at_keeps : forall refuse m i n args, rvs_under n args -> keeps_from n rv_under (kernel_at refuse m i args).
Proof.
  intros refuse m. induction m as [|m IH]; intros i n args A; cbn [kernel_at]; [apply keeps_diverge|].
  unfold kernel_body. destruct (kernel_function i) as [f|]; [|apply keeps_undefined].
  apply run_function_keeps; [exact IH | exact kernel_layout_free | exact kernel_global_free | exact kernel_enumerators_free | exact A].
Qed.

(* Every function of the kernel, on every platform, at every depth. *)
Theorem kernel_keeps_tokens : forall refuse i args d s o,
  state_under s -> Forall (rv_under (next s)) args -> kernel refuse i args d s = Some o ->
  match o with
  | Returned t r => state_under t /\ next s <= next t /\ rv_under (next t) r
  | Raised t _ => state_under t /\ next s <= next t
  | Undefined | Terminated => True
  end.
Proof.
  intros refuse i args d s o S A E. apply kept_ends. exact (kernel_at_keeps refuse d i (next s) args A d s o (le_n _) S E).
Qed.

(* ------------------------------------------------------------------------ *)
(* In the terms of NativeKernelDefine.                                       *)

Lemma mentions_same : forall k v, NativeKernelDefine.mentions k v = mentions k v.
Proof. intros k v. reflexivity. Qed.

(* Every token the store holds is below its counter. *)
Definition tokens_below (s : state) : Prop := forall k, NativeKernelDefine.holds_token (memory s) k -> k < next s.

Lemma state_under_iff : forall s, state_under s <-> tokens_below s.
Proof.
  intros s. unfold state_under, heap_under, tokens_below, NativeKernelDefine.holds_token, value_under. split.
  - intros H k (a & c & L & M). rewrite mentions_same in M. exact (H a c L k M).
  - intros H a c L k M. apply H. exists a, c. split; [exact L | rewrite mentions_same; exact M].
Qed.

(* The machine starts with no object. *)
Theorem start_tokens_below : tokens_below (State [] 0).
Proof. intros k (a & c & L & _). discriminate L. Qed.

Theorem kernel_tokens_below : forall refuse i args d s o, tokens_below s -> Forall (rv_under (next s)) args ->
  kernel refuse i args d s = Some o ->
  match o with Returned t r => tokens_below t /\ rv_under (next t) r | Raised t _ => tokens_below t | _ => True end.
Proof.
  intros refuse i args d s o S A E. apply state_under_iff in S.
  pose proof (kernel_keeps_tokens refuse i args d s o S A E) as K.
  destruct o as [t r|t e| |]; try exact I.
  - destruct K as (St & _ & R). split; [apply state_under_iff, St | exact R].
  - destruct K as (St & _). apply state_under_iff, St.
Qed.

(* The revision define makes is held by nothing in the store it was given. *)
Theorem new_revision_is_new : forall x, NativeObligations.extendable x -> tokens_below (NativeObligations.store_before x) ->
  forall after r d revision, NativeObligations.run_define x = Some (Returned after r) ->
  fetch (memory after) (NativeObligations.context_place x) =
    Some (enc_context (NativeObligations.context_definitions x ++ [d]) (Some revision)) ->
  ~ NativeKernelDefine.holds_token (memory (NativeObligations.store_before x)) revision.
Proof.
  intros x Hx B after r d revision Run F Held.
  pose proof (NativeKernelDefinitionRefinement.source_definition_refinement x Hx) as W. rewrite Run in W.
  cbn [NativeObligations.extends_well] in W.
  destruct W as [_ [M [_ [(d' & revision' & g & v & g' & v' & _ & _ & _ & _ & _ & _ & F' & L) | (e & _ & _ & F')]]]].
  - rewrite F in F'. assert (E : revision = revision') by (unfold enc_context in F'; congruence). subst revision'.
    specialize (B revision Held). lia.
  - rewrite F in F'.
    assert (E : map enc_definition (NativeObligations.context_definitions x ++ [d]) =
                map enc_definition (NativeObligations.context_definitions x))
      by (unfold NativeObligations.context_before, enc_context in F'; congruence).
    apply (f_equal (@length value)) in E. rewrite !length_map, length_app in E. cbn [length] in E. lia.
Qed.
