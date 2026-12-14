(* Independent sequential operational trace for reached source instructions.
   Each event records the program counter and the complete operational outcome.
   Rejection, exception, UB, termination and model exhaustion stop execution;
   none is silently turned into a successful return. *)
From Stdlib Require Import List Arith Bool Lia.
From CppL Require Import NativeExecution.
Import ListNotations.
Local Open Scope nat_scope.
Section Trace.
Variable S : Type.
Definition instruction_result := option (outcome S bool).
Definition instruction_action := S -> instruction_result.
Definition instruction_event := (nat * instruction_result)%type.
Definition trace_then (f g : instruction_action) : instruction_action := fun s =>
  match f s with Some (Returned t true) => g t | r => r end.
Fixpoint trace_instructions pc (xs : list instruction_action) (s : S)
    : list instruction_event * instruction_result :=
  match xs with
  | [] => ([],Some (Returned s true))
  | a::rest => let r := a s in
    match r with
    | Some (Returned t true) => let '(events,last) := trace_instructions (Datatypes.S pc) rest t in
        ((pc,r)::events,last)
    | _ => ([(pc,r)],r) end end.

Lemma fold_trace : forall xs (acc : instruction_action) pc s,
  fold_left trace_then xs acc s =
  match acc s with Some (Returned t true) => snd (trace_instructions pc xs t) | r => r end.
Proof.
  induction xs as [|a xs IH]; intros acc pc s.
  - cbn [fold_left trace_instructions]. destruct (acc s) as [[t [|]|t ex| |]|]; reflexivity.
  - cbn [fold_left]. rewrite (IH (trace_then acc a) (Datatypes.S pc) s).
    unfold trace_then. destruct (acc s) as [[t [|]|t ex| |]|]; try reflexivity.
    cbn [trace_instructions]. destruct (a t) as [[u [|]|u ex| |]|]; try reflexivity.
    destruct (trace_instructions (Datatypes.S pc) xs u); reflexivity.
Qed.
Theorem instruction_trace_refines_fold : forall a xs pc s,
  snd (trace_instructions pc (a::xs) s) = fold_left trace_then xs a s.
Proof.
  intros a xs pc s. rewrite (fold_trace xs a (Datatypes.S pc) s).
  cbn [trace_instructions]. destruct (a s) as [[t [|]|t ex| |]|]; try reflexivity.
  destruct (trace_instructions (Datatypes.S pc) xs t); reflexivity.
Qed.
Theorem instruction_trace_prefix : forall xs pc s,
  exists n, n <= length xs /\ map fst (fst (trace_instructions pc xs s)) = seq pc n.
Proof.
  induction xs as [|a xs IH]; intros pc s; cbn [trace_instructions].
  - exists 0; simpl; auto.
  - destruct (a s) as [[t [|]|t ex| |]|]; try solve [exists 1; simpl; split; [lia|reflexivity]].
    destruct (trace_instructions (Datatypes.S pc) xs t) as [events result] eqn:E.
    specialize (IH (Datatypes.S pc) t). rewrite E in IH. destruct IH as [n [Bound Prefix]].
    exists (Datatypes.S n). cbn [length fst map seq] in *. split; [lia|now rewrite Prefix].
Qed.
Theorem instruction_trace_success_complete : forall xs pc s t,
  snd (trace_instructions pc xs s) = Some (Returned t true) ->
  map fst (fst (trace_instructions pc xs s)) = seq pc (length xs).
Proof.
  induction xs as [|a xs IH]; intros pc s t E; cbn [trace_instructions] in *; [reflexivity|].
  destruct (a s) as [[u [|]|u ex| |]|]; try discriminate.
  destruct (trace_instructions (Datatypes.S pc) xs u) as [events result] eqn:R.
  specialize (IH (Datatypes.S pc) u t). rewrite R in IH.
  cbn [fst snd map length seq] in *. now rewrite (IH E).
Qed.
Theorem instruction_trace_stops : forall pc a xs s r,
  a s = r -> (forall t, r <> Some (Returned t true)) ->
  trace_instructions pc (a::xs) s = ([(pc,r)],r).
Proof.
  intros pc a xs s r E N. cbn [trace_instructions]. rewrite E.
  destruct r as [[t [|]|t ex| |]|]; try reflexivity. exfalso. apply (N t). reflexivity.
Qed.
End Trace.
