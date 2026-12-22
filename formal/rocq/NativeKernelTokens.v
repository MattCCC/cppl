(* The revision tokens of the production kernel: every function of the kernel,
   run on a store whose tokens are below its counter with arguments that hold
   only such tokens, ends in such a store. So the revision Context::define
   makes from the counter is held by no object of the store it was given. *)
From Stdlib Require Import String List ZArith Bool Arith Lia FMapPositive.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeKernelProgram NativeKernelEncoding.
From CppL Require Import NativeCxxTokens NativeCxxProgramTokens.
From CppL Require NativeObligations NativeKernelDefinitionRefinement NativeKernelDefinitionWitnesses.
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
(* The statements of NativeObligations.                                      *)

(* The specification reads the tokens of a value as this development does. *)
Lemma carries_same : forall k v, NativeObligations.carries k v = mentions k v.
Proof. intros k v. reflexivity. Qed.

Lemma tokens_below_under : forall s, NativeObligations.tokens_below s <-> state_under s.
Proof.
  intros s. unfold NativeObligations.tokens_below, state_under, heap_under, value_under. split.
  - intros H a c L k C. apply (H a c L k). rewrite carries_same. exact C.
  - intros H a c L k C. apply (H a c L k). rewrite <- carries_same. exact C.
Qed.
Lemma passes_below_under : forall n r, NativeObligations.passes_below n r <-> rv_under n r.
Proof.
  intros n [v|p|p]; cbn [NativeObligations.passes_below rv_under]; [|tauto|tauto]. unfold value_under. split.
  - intros H k C. apply (H k). rewrite carries_same. exact C.
  - intros H k C. apply (H k). rewrite <- carries_same. exact C.
Qed.

(* The machine starts with no object. *)
Theorem start_tokens_below : NativeObligations.tokens_start_below.
Proof. unfold NativeObligations.tokens_start_below, NativeObligations.tokens_below. intros a c L. discriminate L. Qed.

(* Every function of the kernel keeps the tokens below the counter. *)
Theorem kernel_tokens_below : NativeObligations.tokens_stay_below.
Proof.
  unfold NativeObligations.tokens_stay_below. intros E i args d s o Hs A Run. apply tokens_below_under in Hs.
  assert (A' : Forall (rv_under (next s)) args).
  { eapply Forall_impl; [|exact A]. intros r H. apply passes_below_under. exact H. }
  pose proof (kernel_keeps_tokens E i args d s o Hs A' Run) as K.
  destruct o as [t r|t e| |]; try exact I.
  - destruct K as (St & Ln & R). split; [apply tokens_below_under; exact St|]. split; [exact Ln|].
    apply passes_below_under. exact R.
  - destruct K as (St & Ln). split; [apply tokens_below_under; exact St | exact Ln].
Qed.

(* The revision define makes is carried by nothing in the store it was given:
   it is no earlier than the counter then, and every token there is below. *)
Theorem new_revision_is_new : NativeObligations.revision_is_new.
Proof.
  unfold NativeObligations.revision_is_new. intros x after r d revision Hx B Run F a c L.
  destruct (NativeObligations.carries revision (contents c)) eqn:C; [|reflexivity]. exfalso.
  pose proof (B a c L revision C) as Below.
  pose proof (NativeKernelDefinitionRefinement.source_definition_refinement x Hx) as W. rewrite Run in W.
  cbn [NativeObligations.extends_well] in W.
  destruct W as [_ [M [_ [(d' & revision' & g & v & g' & v' & _ & _ & _ & _ & _ & _ & F' & Lr) | (e & _ & _ & F')]]]].
  - rewrite F in F'. assert (E : revision = revision') by (unfold enc_context in F'; congruence). subst revision'. lia.
  - rewrite F in F'.
    assert (E : map enc_definition (NativeObligations.context_definitions x ++ [d]) =
                map enc_definition (NativeObligations.context_definitions x))
      by (unfold NativeObligations.context_before, enc_context in F'; congruence).
    apply (f_equal (@length value)) in E. rewrite !length_map, length_app in E. cbn [length] in E. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* The premises can be met: the run of define that appends five.            *)

(* The Context of that run lies alone in the store and holds no revision yet;
   the Definition is given as a value and carries no token. *)
Definition five_offer : NativeObligations.extension := NativeKernelDefinitionWitnesses.offer_five plain_platform.
Definition five_appended : rv := RVal (VExp RUnit (RClass C_CoreError) true VUnit).
Lemma offered_below : NativeObligations.tokens_below (NativeObligations.store_before five_offer).
Proof.
  unfold NativeObligations.tokens_below. intros a c L k C.
  destruct a as [|a]; vm_compute in L; [|discriminate L]. injection L as <-. vm_compute in C. discriminate C.
Qed.
Lemma offered_passes : Forall (NativeObligations.passes_below (next (NativeObligations.store_before five_offer)))
  [RLoc (NativeObligations.context_place five_offer); NativeObligations.definition_argument five_offer].
Proof.
  constructor; [exact I|]. constructor; [|constructor]. hnf. intros k C. vm_compute in C. discriminate C.
Qed.
(* The run, as a call of the kernel and as the call of define the
   specification names: each is computed, so neither is read through the other. *)
Lemma offered_call : kernel (NativeObligations.host five_offer) NativeObligations.define_point
    [RLoc (NativeObligations.context_place five_offer); NativeObligations.definition_argument five_offer]
    (NativeObligations.host_depth five_offer) (NativeObligations.store_before five_offer) =
  Some (Returned NativeKernelDefinitionWitnesses.appended five_appended).
Proof. vm_compute. reflexivity. Qed.
Lemma offered_define : NativeObligations.run_define five_offer =
  Some (Returned NativeKernelDefinitionWitnesses.appended five_appended).
Proof. vm_compute. reflexivity. Qed.
Theorem a_call_below : exists E i args d s o (_ : NativeObligations.tokens_below s)
  (_ : Forall (NativeObligations.passes_below (next s)) args) (_ : kernel E i args d s = Some o), True.
Proof.
  exists (NativeObligations.host five_offer), NativeObligations.define_point,
    [RLoc (NativeObligations.context_place five_offer); NativeObligations.definition_argument five_offer],
    (NativeObligations.host_depth five_offer), (NativeObligations.store_before five_offer),
    (Returned NativeKernelDefinitionWitnesses.appended five_appended),
    offered_below, offered_passes, offered_call.
  exact I.
Qed.

(* The revision that run issued, read from the Context it left. *)
Definition issued : nat :=
  match fetch (memory NativeKernelDefinitionWitnesses.appended) (NativeObligations.context_place five_offer) with
  | Some (VObj _ [_; (_, VShared (Some k))]) => k
  | _ => 0%nat
  end.
Lemma offered_extended :
  fetch (memory NativeKernelDefinitionWitnesses.appended) (NativeObligations.context_place five_offer) =
    Some (enc_context (NativeObligations.context_definitions five_offer ++ [NativeKernelDefinitionWitnesses.five]) (Some issued)).
Proof. vm_compute. reflexivity. Qed.
Lemma offered_holds : lookup 0%nat (memory (NativeObligations.store_before five_offer)) = Some (Cell 0 (enc_context [] None)).
Proof. reflexivity. Qed.
Theorem a_new_revision : exists x after r d revision
  (_ : NativeObligations.extendable x) (_ : NativeObligations.tokens_below (NativeObligations.store_before x))
  (_ : NativeObligations.run_define x = Some (Returned after r))
  (_ : fetch (memory after) (NativeObligations.context_place x) =
         Some (enc_context (NativeObligations.context_definitions x ++ [d]) (Some revision)))
  a c (_ : lookup a (memory (NativeObligations.store_before x)) = Some c), True.
Proof.
  exists five_offer, NativeKernelDefinitionWitnesses.appended, five_appended,
    NativeKernelDefinitionWitnesses.five, issued, (NativeKernelDefinitionWitnesses.five_offered false),
    offered_below, offered_define, offered_extended, 0%nat, (Cell 0 (enc_context [] None)), offered_holds.
  exact I.
Qed.

(* ------------------------------------------------------------------------ *)
(* The stores a caller reaches.                                              *)

(* From the start of the machine, by two steps: declaring an object that holds
   a value whose tokens are below the counter, as with_cell does, and calling
   a function of the kernel with arguments that carry only such tokens, on
   either way out. What a function returned is such a value, and so is one
   that carries no token. Other steps of a caller are not among these: what it
   assigns to its objects, the end of an object and its own functions. *)
Inductive reached : state -> Prop :=
| reached_start : reached (State [] 0)
| reached_keep : forall s v, reached s -> (forall k, NativeObligations.carries k v = true -> (k < next s)%nat) ->
    reached (State ((next s, Cell 0 v) :: memory s) (Datatypes.S (next s)))
| reached_call : forall E i args d s t r, reached s -> Forall (NativeObligations.passes_below (next s)) args ->
    kernel E i args d s = Some (Returned t r) -> reached t
| reached_raise : forall E i args d s t e, reached s -> Forall (NativeObligations.passes_below (next s)) args ->
    kernel E i args d s = Some (Raised t e) -> reached t.

Theorem reached_below : forall s, reached s -> NativeObligations.tokens_below s.
Proof.
  intros s R. induction R as [|u v Ru IH V|E i args d u t r Ru IH A Run|E i args d u t e Ru IH A Run].
  - exact start_tokens_below.
  - unfold NativeObligations.tokens_below. cbn [memory next]. intros a c L k C. cbn [lookup] in L.
    destruct (Nat.eqb a (next u)).
    + injection L as <-. cbn [contents] in C. specialize (V k C). lia.
    + specialize (IH a c L k C). lia.
  - pose proof (kernel_tokens_below E i args d u (Returned t r) IH A Run) as K. cbn beta iota in K.
    destruct K as [Below _]. exact Below.
  - pose proof (kernel_tokens_below E i args d u (Raised t e) IH A Run) as K. cbn beta iota in K.
    destruct K as [Below _]. exact Below.
Qed.

(* The revision define issues on a store a caller reached is carried by no
   object of that store. *)
Corollary reached_revision_is_new : forall x after r d revision,
  NativeObligations.extendable x -> reached (NativeObligations.store_before x) ->
  NativeObligations.run_define x = Some (Returned after r) ->
  fetch (memory after) (NativeObligations.context_place x) =
    Some (enc_context (NativeObligations.context_definitions x ++ [d]) (Some revision)) ->
  forall a c, lookup a (memory (NativeObligations.store_before x)) = Some c ->
  NativeObligations.carries revision (contents c) = false.
Proof.
  intros x after r d revision Hx R. exact (new_revision_is_new x after r d revision Hx (reached_below _ R)).
Qed.

(* The store the run above starts from is one of them. *)
Lemma offered_reached : reached (NativeObligations.store_before five_offer).
Proof.
  change (reached (State ((next (State [] 0), Cell 0 (enc_context [] None)) :: memory (State [] 0))
    (Datatypes.S (next (State [] 0))))).
  apply (reached_keep (State [] 0) (enc_context [] None)); [exact reached_start|].
  intros k C. vm_compute in C. discriminate C.
Qed.
