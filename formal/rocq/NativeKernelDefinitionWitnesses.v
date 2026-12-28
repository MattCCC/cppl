(* Concrete runs of Context::define and of check under a Context it built,
   computed from the sources: define appends, also a Definition moved from
   beside the Context in one cell, refuses and runs out of storage, and check
   publishes under a Context that holds an admitted definition. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay ContextAdmission
  NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation NativeCxxLogic
  KernelEntry NativeObligations.
From CppL Require ContextModels.
Import ListNotations.
Local Open Scope string_scope.

(* five : u8 := 5. *)
Definition byte : ty := TInt 8 false.
Definition five : definition := Def 0 "five" [] byte (Lit 8 false 5).

(* A Context in cell 0 of the caller holds nothing; define is given a
   Definition object as a temporary. *)
Definition start : state := State [(0%nat, Cell 0 (enc_context [] None))] 1.
Definition offer (E : platform) (id : nat) (name : string) (Ps : list raw_type) (R : raw_type) (t : native_term)
    : extension :=
  Extension E true (Z.to_nat 20000) start 0 [] [] None id name Ps R t
    (RVal (definition_object id name Ps R t)).
Definition offer_five (E : platform) : extension :=
  offer E 0 "five" [] (encode_native_type byte) (native_of_term (Lit 8 false 5)).

Lemma start_below : below (next start) (memory start).
Proof. intros a c H. cbn in *. destruct a as [|a]; [lia | discriminate H]. Qed.
(* Build the bytes and storage blocks of the Context and of the Definition
   object; no bound on their members is supplied by the witness. *)
Ltac offered :=
  split; [apply start_below|]; split; [reflexivity|]; split; [constructor|];
  split; [intro d; reflexivity|]; split; [intros p H; discriminate H|];
  unfold hosted; split; apply laid_out_native; vm_compute; reflexivity.
Lemma five_offered : forall refuse, extendable (offer_five (example_platform refuse)).
Proof. intros [|]; offered. Qed.

Theorem an_extension : exists (x : extension) (_ : extendable x), True.
Proof. exists (offer_five plain_platform), (five_offered false). exact I. Qed.

(* Parameter initialization can advance the execution counter. Use the
   revision actually installed by define both here and in the next call. *)
Definition appended : state :=
  match run_define (offer_five plain_platform) with Some (Returned s _) => s | _ => start end.
Definition five_revision : nat :=
  match fetch (memory appended) (context_place (offer_five plain_platform)) with
  | Some (VObj _ [_; (_, VShared (Some k))]) => k
  | _ => 0%nat
  end.
Theorem definition_admitted_somewhere : definition_reachable.
Proof.
  exists (offer_five plain_platform), appended, five, five_revision. split; [apply five_offered|].
  split; vm_compute; reflexivity.
Qed.

(* A pair in cell 0 of the caller holds an empty Context and, beside it, the
   Definition object of five, which define is given as an xvalue: the call
   `both.first.define(std::move(both.second))`. *)
Definition five_object : value :=
  definition_object 0 "five" [] (encode_native_type byte) (native_of_term (Lit 8 false 5)).
Definition beside_start : state := State [(0%nat, Cell 0 (VPair (enc_context [] None) five_object))] 1.
Definition beside_place : place := Place 0 None [PField s_second].
Definition offer_beside : extension :=
  Extension plain_platform true (Z.to_nat 20000) beside_start 0 [PField s_first] [] None
    0 "five" [] (encode_native_type byte) (native_of_term (Lit 8 false 5)) (RMove beside_place).
Lemma beside_below : below (next beside_start) (memory beside_start).
Proof. intros a c H. cbn in *. destruct a as [|a]; [lia | discriminate H]. Qed.
(* The two members are apart: neither path begins with the other. *)
Lemma beside_offered : extendable offer_beside.
Proof.
  split; [apply beside_below|]. split; [reflexivity|]. split; [constructor|].
  split; [intro d; reflexivity|].
  split; [intros p H; injection H as <-; intros _; split; intros rest E; discriminate E|].
  unfold hosted; split; apply laid_out_native; vm_compute; reflexivity.
Qed.
(* define appends five to the Context in the pair and leaves the Definition
   beside it moved from. The revision is the counter then, read from the run. *)
Definition moved_beside : state :=
  match run_define offer_beside with Some (Returned s _) => s | _ => beside_start end.
Definition beside_revision : nat :=
  match fetch (memory moved_beside) (context_place offer_beside) with
  | Some (VObj _ [_; (_, VShared (Some k))]) => k
  | _ => 0%nat
  end.
Theorem definition_moved_from_beside_somewhere : definition_moved_from_beside_reachable.
Proof.
  exists offer_beside, moved_beside, beside_place, five, beside_revision.
  split; [exact beside_offered|]. split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.

(* A body of type u8 declared to return u16 is refused. *)
Definition misdeclared : extension :=
  offer plain_platform 0 "five" [] (encode_native_type (TInt 16 false)) (native_of_term (Lit 8 false 5)).
Theorem definition_refused_somewhere : definition_refusal_reachable.
Proof. exists misdeclared. do 2 eexists. split; [unfold misdeclared, offer; offered | vm_compute; reflexivity]. Qed.

(* A platform that refuses every request: storing the definition fails. *)
Theorem definition_exhausts_somewhere : definition_exhaustion_reachable.
Proof.
  exists (offer_five (example_platform true)). eexists.
  split; [apply five_offered | vm_compute; reflexivity].
Qed.

(* The model's context of the Context define built. *)
Lemma five_admitted : admitted (rows_of [five]).
Proof.
  apply (admitted_more [] (ReplayDefinition 0 [] byte (Lit 8 false 5)) admitted_none).
  split; [reflexivity|]. split; [constructor|]. split; [reflexivity | vm_compute; reflexivity].
Qed.
Definition five_context : context := ContextModels.admitted_context (rows_of [five]) five_admitted.
Lemma five_context_is : context_of [five] five_context.
Proof. split; intro d; reflexivity. Qed.
Theorem an_admitted_context : exists (ds : list definition) (C : context) (_ : admitted (rows_of ds)) (_ : context_of ds C), True.
Proof. exists [five], five_context, five_admitted, five_context_is. exact I. Qed.

(* check on five() = 5 by reflexivity, under the Context define left. *)
Definition uses_five : prop := PEq byte (Syntax.Call 0 []) (Lit 8 false 5).
Definition defined_call (C : context) (P : prop) (e : evid certificate) : call :=
  Call plain_platform true (Z.to_nat 20000) (State [] 0) [five] (Some five_revision) C (native_of_prop P) (native_of_evid e)
    declared_limits (RVal (enc_context [five] (Some five_revision))) (RVal (enc_of_prop P))
    (RVal (enc_evid (native_of_evid e))) (RVal (enc_limits declared_limits)).
Lemma defined_callable : callable (defined_call five_context uses_five ERefl).
Proof.
  split; [intros a c H; discriminate H|]. split; [exact five_context_is|].
  do 4 (split; [intro d; reflexivity|]).
  do 3 (split; [apply laid_out_native; vm_compute; reflexivity|]).
  apply laid_out_native; vm_compute; reflexivity.
Qed.
(* The run does not read the model's context. *)
Lemma defined_says : forall C, source_says (defined_call C uses_five ERefl) = Publishes (enc_of_prop uses_five).
Proof. intros C. vm_compute. reflexivity. Qed.
Theorem defined_context_publishes : defined_context_reachable.
Proof.
  exists (defined_call five_context uses_five ERefl), (enc_of_prop uses_five).
  split; [exact defined_callable|]. split; [discriminate|]. split; [exact five_admitted | apply defined_says].
Qed.

Definition the_run : option (outcome state rv) := Eval vm_compute in run (defined_call empty_context uses_five ERefl).
Lemma the_run_is : forall C, run (defined_call C uses_five ERefl) = the_run.
Proof. intros C. vm_cast_no_check (eq_refl the_run). Qed.
Lemma the_run_publishes : exists (after : state) (r : rv),
  run (defined_call five_context uses_five ERefl) = Some (Returned after r) /\
  verdict_of r = Publishes (enc_of_prop uses_five).
Proof.
  destruct the_run as [[after r| | |]|] eqn:E; try (vm_compute in E; discriminate E).
  exists after, r. split; [exact (eq_trans (the_run_is five_context) E)|].
  pose proof (defined_says five_context) as S. unfold source_says in S. now rewrite the_run_is, E in S.
Qed.
Theorem a_published_admitted_call : exists (c : call) (after : state) (r : rv) (published : value) (_ : callable c)
  (_ : admitted (rows_of (definitions c))) (_ : run c = Some (Returned after r)) (_ : verdict_of r = Publishes published), True.
Proof.
  destruct the_run_publishes as (after & r & Run & V).
  exists (defined_call five_context uses_five ERefl), after, r, (enc_of_prop uses_five), defined_callable, five_admitted,
    Run, V.
  exact I.
Qed.

(* The Context of that call is one define built: [five] is what the run of
   define above left in the Context it was given, which held nothing. *)
(* What that run of define returned, read from the run. *)
Definition five_answer : rv :=
  match run_define (offer_five plain_platform) with
  | Some (Returned _ r) => r
  | _ => definition_argument (offer_five plain_platform)
  end.
Lemma five_built : define_builds [five].
Proof.
  apply (builds_more (offer_five plain_platform) appended five_answer [five] (Some five_revision)).
  - exact builds_nothing.
  - intros _. exact (five_offered false).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
Theorem a_published_built_call : exists (c : call) (after : state) (r : rv) (published : value) (_ : callable c)
  (_ : define_builds (definitions c)) (_ : run c = Some (Returned after r)) (_ : verdict_of r = Publishes published), True.
Proof.
  destruct the_run_publishes as (after & r & Run & V).
  exists (defined_call five_context uses_five ERefl), after, r, (enc_of_prop uses_five), defined_callable, five_built,
    Run, V.
  exact I.
Qed.
