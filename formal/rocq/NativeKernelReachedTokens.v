(* The stores a caller reaches from the start of the machine by the steps
   followed here, and that the revision Context::define issues on one of them
   is carried by no object of it. The steps are: declaring an object, assigning
   to one, and calling a function of the kernel, on either way out. No
   registered statement rests on this module: it says which stores meet the
   premise of NativeObligations.revision_is_new without being told so. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeKernelProgram NativeKernelEncoding.
From CppL Require Import NativeCxxTokens.
From CppL Require NativeObligations NativeKernelTokens.
Import ListNotations.

(* From the start of the machine, by three steps. An object is declared to
   hold a value whose tokens are below the counter, as with_cell does. A value
   whose tokens are below the counter is assigned to a place. A function of
   the kernel is called with arguments that carry only such tokens, and
   returns or raises. What a function returned is such a value, and so is one
   that carries no token. Other steps of a caller are not among these: the end
   of an object and the functions of the caller itself. *)
Inductive reached : state -> Prop :=
| reached_start : reached (State [] 0)
| reached_keep : forall s v, reached s -> (forall k, NativeObligations.carries k v = true -> (k < next s)%nat) ->
    reached (State ((next s, Cell 0 v) :: memory s) (Datatypes.S (next s)))
| reached_assign : forall s b p w M', reached s -> (forall k, NativeObligations.carries k w = true -> (k < next s)%nat) ->
    assign b (memory s) p w = Some M' -> reached (State M' (next s))
| reached_call : forall E i args d s t r, reached s -> Forall (NativeObligations.passes_below (next s)) args ->
    kernel E i args d s = Some (Returned t r) -> reached t
| reached_raise : forall E i args d s t e, reached s -> Forall (NativeObligations.passes_below (next s)) args ->
    kernel E i args d s = Some (Raised t e) -> reached t.

Theorem reached_below : forall s, reached s -> NativeObligations.tokens_below s.
Proof.
  intros s R.
  induction R as [|u v Ru IH V|u b p w M' Ru IH V As|E i args d u t r Ru IH A Run|E i args d u t e Ru IH A Run].
  - exact NativeKernelTokens.start_tokens_below.
  - unfold NativeObligations.tokens_below. cbn [memory next]. intros a c L k C. cbn [lookup] in L.
    destruct (Nat.eqb a (next u)).
    + injection L as <-. cbn [contents] in C. specialize (V k C). lia.
    + specialize (IH a c L k C). lia.
  - apply (proj2 (NativeKernelTokens.tokens_below_under (State M' (next u)))).
    change (heap_under (next u) M').
    apply (heap_assign (next u) b (memory u) p w M' As).
    + exact (proj1 (NativeKernelTokens.tokens_below_under u) IH).
    + exact (proj1 (NativeKernelTokens.passes_below_under (next u) (RVal w)) V).
  - pose proof (NativeKernelTokens.kernel_tokens_below E i args d u (Returned t r) IH A Run) as K. cbn beta iota in K.
    destruct K as [Below _]. exact Below.
  - pose proof (NativeKernelTokens.kernel_tokens_below E i args d u (Raised t e) IH A Run) as K. cbn beta iota in K.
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
  intros x after r d revision Hx R.
  exact (NativeKernelTokens.new_revision_is_new x after r d revision Hx (reached_below _ R)).
Qed.

(* The store the witnessed run of define starts from is one of them. *)
Lemma offered_reached : reached (NativeObligations.store_before NativeKernelTokens.five_offer).
Proof.
  change (reached (State ((next (State [] 0), Cell 0 (enc_context [] None)) :: memory (State [] 0))
    (Datatypes.S (next (State [] 0))))).
  apply (reached_keep (State [] 0) (enc_context [] None)); [exact reached_start|].
  intros k C. vm_compute in C. discriminate C.
Qed.
