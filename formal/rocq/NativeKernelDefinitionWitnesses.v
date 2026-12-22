(* Concrete runs of Context::define and of check under a Context it built,
   computed from the sources: define appends, refuses and runs out of storage,
   and check publishes under a Context that holds an admitted definition. *)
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

(* define appends five under revision 20, the counter then. *)
Definition appended : state :=
  match run_define (offer_five plain_platform) with Some (Returned s _) => s | _ => start end.
Theorem definition_admitted_somewhere : definition_reachable.
Proof.
  exists (offer_five plain_platform), appended, five, 20%nat. split; [apply five_offered|].
  split; vm_compute; reflexivity.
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
  Call plain_platform true (Z.to_nat 20000) (State [] 0) [five] (Some 20%nat) C (native_of_prop P) (native_of_evid e)
    declared_limits (RVal (enc_context [five] (Some 20%nat))) (RVal (enc_of_prop P))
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
Theorem a_published_admitted_call : exists (c : call) (after : state) (r : rv) (published : value) (_ : callable c)
  (_ : admitted (rows_of (definitions c))) (_ : run c = Some (Returned after r)) (_ : verdict_of r = Publishes published), True.
Proof.
  destruct the_run as [[after r| | |]|] eqn:E; try (vm_compute in E; discriminate E).
  exists (defined_call five_context uses_five ERefl), after, r, (enc_of_prop uses_five), defined_callable, five_admitted.
  exists (eq_trans (the_run_is five_context) E).
  assert (V : verdict_of r = Publishes (enc_of_prop uses_five)).
  { pose proof (defined_says five_context) as S. unfold source_says in S. now rewrite the_run_is, E in S. }
  now exists V.
Qed.
