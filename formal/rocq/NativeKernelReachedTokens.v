(* The stores a caller reaches from the start of the machine by the steps
   followed here. On each of them the revision Context::define issues is
   carried by no object, and the cells are below the counter: so a call of
   define there is extendable when the Context holds definitions that define
   built, and nothing is assumed of the store. The steps are: declaring an
   object, assigning to one, and calling a function of the kernel, on either
   way out. No registered statement rests on this module: it says which stores
   meet the store premises of NativeObligations.revision_is_new and of
   NativeObligations.extendable without being told so. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeKernelProgram NativeKernelEncoding.
From CppL Require Import NativeCxxTokens.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeObligations NativeKernelTokens NativeKernelAdmittedContexts.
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

(* A cell of a memory is one of its objects, and each object has a cell. *)
Lemma lookup_root : forall a (M : list (nat * cell)) c, lookup a M = Some c -> In a (map fst M).
Proof.
  intros a M. induction M as [|[b e] M IH]; intros c H.
  - discriminate H.
  - cbn [lookup] in H. cbn [map fst]. destruct (Nat.eqb_spec a b) as [->|N].
    + left. reflexivity.
    + right. exact (IH c H).
Qed.
Lemma root_lookup : forall a (M : list (nat * cell)), In a (map fst M) -> exists c, lookup a M = Some c.
Proof.
  intros a M. induction M as [|[b e] M IH]; intros I.
  - destruct I.
  - cbn [lookup]. destruct (Nat.eqb_spec a b) as [->|N].
    + exists e. reflexivity.
    + cbn [map fst] in I. destruct I as [I|I]; [congruence|]. exact (IH I).
Qed.
(* A memory with the objects of one whose cells are below a counter. *)
Lemma below_objects : forall n n' (M M' : list (nat * cell)),
  NativeCxxLogic.below n M -> map fst M' = map fst M -> (n <= n')%nat -> NativeCxxLogic.below n' M'.
Proof.
  intros n n' M M' B E L a c H.
  pose proof (lookup_root a M' c H) as I. rewrite E in I.
  destruct (root_lookup a M I) as [c' H'].
  specialize (B a c' H'). lia.
Qed.
Lemma assign_below : forall n b (M : list (nat * cell)) p w M',
  NativeCxxLogic.below n M -> assign b M p w = Some M' -> NativeCxxLogic.below n M'.
Proof.
  intros n b M p w M' B E. unfold assign in E. destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (path_set (path p) w (contents c)) as [v|]; [|discriminate].
  injection E as <-. apply NativeCxxHeapLogic.below_update. exact B.
Qed.

(* The cells of a reached store are below its counter: a function of the
   kernel ends with the objects it was called with and a counter no lower. *)
Theorem reached_cells_below : forall s, reached s -> NativeCxxLogic.below (next s) (memory s).
Proof.
  intros s R.
  induction R as [|u v Ru IH V|u b p w M' Ru IH V As|E i args d u t r Ru IH A Run|E i args d u t e Ru IH A Run].
  - exact (NativeCxxLogic.below_nil 0).
  - cbn [memory next]. apply NativeCxxLogic.below_cons; [|lia].
    apply (NativeCxxLogic.below_later (next u)); [exact IH | lia].
  - cbn [memory next]. exact (assign_below (next u) b (memory u) p w M' IH As).
  - pose proof (NativeKernelTokens.kernel_tokens_below E i args d u (Returned t r) (reached_below u Ru) A Run) as K.
    cbn beta iota in K. destruct K as (_ & Ln & _).
    pose proof (NativeKernelTokens.kernel_leaves_objects E i args d u (Returned t r) (reached_below u Ru) A Run) as O.
    cbn beta iota in O.
    exact (below_objects (next u) (next t) (memory u) (memory t) IH O Ln).
  - pose proof (NativeKernelTokens.kernel_tokens_below E i args d u (Raised t e) (reached_below u Ru) A Run) as K.
    cbn beta iota in K. destruct K as (_ & Ln).
    pose proof (NativeKernelTokens.kernel_leaves_objects E i args d u (Raised t e) (reached_below u Ru) A Run) as O.
    cbn beta iota in O.
    exact (below_objects (next u) (next t) (memory u) (memory t) IH O Ln).
Qed.

(* On a reached store a call of define is extendable when the Context is
   where the caller says and holds definitions that define built, and the
   Definition given and the representation on the host are as extendable
   asks. Nothing is assumed of the store, and nothing of the definitions but
   that define built them. So the call ends as the refinement of define says,
   at some depth, and the revision it issues is new. *)
Theorem reached_extendable : forall x,
  reached (NativeObligations.store_before x) ->
  NativeObligations.define_builds (NativeObligations.context_definitions x) ->
  fetch (memory (NativeObligations.store_before x)) (NativeObligations.context_place x) =
    Some (NativeObligations.context_before x) ->
  NativeObligations.argument_is (NativeObligations.store_before x) (NativeObligations.given_definition x)
    (NativeObligations.definition_argument x) ->
  (forall p, NativeObligations.definition_argument x = RMove p ->
    NativeObligations.apart p (NativeObligations.context_place x)) ->
  NativeObligations.hosted x (NativeObligations.context_before x) ->
  NativeObligations.hosted x (NativeObligations.given_definition x) ->
  NativeObligations.extendable x.
Proof.
  intros x R B F A P Hc Hd. unfold NativeObligations.extendable.
  split; [exact (reached_cells_below _ R)|]. split; [exact F|].
  split; [exact (NativeKernelAdmittedContexts.built_admitted _ B)|].
  split; [exact A|]. split; [exact P|]. split; [exact Hc | exact Hd].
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
