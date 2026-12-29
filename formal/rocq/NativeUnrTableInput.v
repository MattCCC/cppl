From Stdlib Require Import List String ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrBufferDefinitions
  NativeUnrBufferCountOrigin NativeUnrBufferAccessPayload NativeUnrTableMachine NativeUnrTableAgreement NativeUnrTablePicks
  NativeUnrMarks NativeUnrRun NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferSource
  NativeUnrCalls NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Lemma read_table_payload : forall z q l x,
  expression_load q z = Some (l,x) -> payload z -> False.
Proof.
  fix IH 1. intros z q l x Load MapFree.
  destruct z;try discriminate.
  - destruct fields as [|[key val] rest];[discriminate|].
    specialize (MapFree [PField key] val).
    destruct val;try discriminate.
    apply Bool.diff_false_true. apply MapFree.
    cbn [path_get step_get field_get]. now rewrite Pos.eqb_refl.
  - destruct o as [body|];[|discriminate]. apply (IH body _ _ _ Load).
    eapply (payload_part [PSome]);[|exact MapFree]. reflexivity.
  - destruct good;[|discriminate]. apply (IH z _ _ _ Load).
    eapply (payload_part [PSome]);[|exact MapFree]. reflexivity.
Qed.

Local Abbreviation reached i pi sigma d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).

Lemma admitted_entry : forall i init pi tau j args k K s,
  reached i pi init (tau,Running (Invoke j args k) K s) ->
  reached i pi init (tau,Running (kernel_enter j args) (Caller k :: K) s).
Proof.
  intros * Past. eapply (Further _ _ _ _ _ _ _ _ (Action Control));[exact Past|].
  unfold on,stepping. rewrite NativeUnrCalls.same_entered. reflexivity.
Qed.

Lemma no_stuck : forall i init pi tau K s op,
  ready i -> reached i pi init (tau,Running (Stuck op) K s) -> False.
Proof.
  intros * Ready Past. apply (proj2 (call_paces i init Ready pi) (tau,Stopped Undefined)).
  - eapply (Further _ _ _ _ _ _ _ _ (Fault op));[exact Past|reflexivity].
  - left. reflexivity.
Qed.

Lemma enters_safely : forall i init pi tau j args k K s,
  ready i -> reached i pi init (tau,Running (Invoke j args k) K s) ->
  forall op, kernel_enter j args <> Stuck op.
Proof.
  intros * Ready Past op Bad.
  pose proof (admitted_entry _ _ _ _ _ _ _ _ _ Past) as At.
  rewrite Bad in At. exact (no_stuck _ _ _ _ _ _ _ Ready At).
Qed.

Lemma marked_numbers : forall id, table_member id = true ->
  In id [123;124;125;132;133;134;135;136;137;138;139;140;141]%positive.
Proof.
  intros id Mark.
  assert (Where : In id (map fst (tb_members (mk_tables kernel_marks)))).
  { unfold table_member,table_at in Mark.
    destruct (table_lookup _ _) as [m|] eqn:Entry;[|discriminate].
    apply in_map_iff. exists (id,m). split;[reflexivity|].
    exact (NativeUnrMarks.lookup_in _ _ _ _ Entry). }
  pose proof (proj2 (filter_In table_member _ _) (conj Where Mark)) as Live.
  change (In id [123;124;125;132;133;134;135;136;137;138;139;140;141]%positive) in Live.
  exact Live.
Qed.

(* Entry checks apply before any order choice or access to the caller. *)
Definition operands (j : positive) (args : list rv) : Prop :=
  match j,args with
  | 123%positive,[RVal (VIter _ _)] | 125%positive,[RVal (VIter _ _)]
  | 124%positive,[_] | 132%positive,[_] | 133%positive,[_] | 134%positive,[_]
  | 135%positive,[_;_] | 138%positive,[_;_] | 139%positive,[_;_]
  | 136%positive,_ :: _ :: _ | 137%positive,[_;_;_] => True
  | _,_ => False end.

Lemma member_operands : forall i init pi tau j args k K s,
  ready i -> reached i pi init (tau,Running (Invoke j args k) K s) ->
  table_member j = true -> operands j args.
Proof.
  intros * Ready Past Mark.
  pose proof (enters_safely _ _ _ _ _ _ _ _ _ Ready Past) as Ok.
  pose proof (marked_numbers _ Mark) as Id.
  destruct Id as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]];
    let num := match goal with Ok : forall _, kernel_enter ?id _ <> _ |- _ => id end in
    let u := eval vm_compute in (table_at kernel_marks num) in
    lazymatch u with Some ?m => rewrite (kernel_tabled num m args eq_refl) in Ok end.
  all: destruct args as [|obj rest];[exact (Ok Control eq_refl)|].
  - destruct obj as [v|p|p];try exact (Ok Control eq_refl).
    destruct v;try exact (Ok Control eq_refl).
    destruct rest;[exact I|exact (Ok Control eq_refl)].
  - destruct rest;[exact I|exact (Ok Control eq_refl)].
  - destruct obj as [v|p|p];try exact (Ok Control eq_refl).
    destruct v;try exact (Ok Control eq_refl).
    destruct rest;[exact I|exact (Ok Control eq_refl)].
  - destruct rest;[exact I|exact (Ok Control eq_refl)].
  - destruct rest;[exact I|exact (Ok Control eq_refl)].
  - destruct rest;[exact I|exact (Ok Control eq_refl)].
  - destruct rest as [|a [|b rest]];[|exact I|];exact (Ok Control eq_refl).
  - destruct rest;[exact (Ok Control eq_refl)|exact I].
  - destruct rest as [|a [|b [|c rest]]];[| |exact I|];exact (Ok Control eq_refl).
  - destruct rest as [|a [|b rest]];[|exact I|];exact (Ok Control eq_refl).
  - destruct rest as [|a [|b rest]];[|exact I|];exact (Ok Control eq_refl).
  - destruct rest;[exact (Ok Library eq_refl)|exact (Ok Control eq_refl)].
  - destruct rest;[exact (Ok Library eq_refl)|exact (Ok Control eq_refl)].
Qed.

Lemma reached_read : forall i init pi tau p f K s,
  ready i -> reached i pi init (tau,Running (Load p f) K s) ->
  exists v, fetch (memory s) p = Some v /\ reached i pi init (tau,Running (f v) K s).
Proof.
  intros * Ready Past.
  assert (Safe : on drawing reply event count (stepping i) pi
      (tau,Running (Load p f) K s) <> Some (Fault Access,(tau,Stopped Undefined))).
  { intro Bad. apply (proj2 (call_paces i init Ready pi) (tau,Stopped Undefined)).
    - eapply (Further _ _ _ _ _ _ _ _ (Fault Access));[exact Past|exact Bad].
    - left. reflexivity. }
  destruct (fetch (memory s) p) as [v|] eqn:Read.
  - exists v. split;[reflexivity|].
    eapply (Further _ _ _ _ _ _ _ _ (Action Access));[exact Past|].
    unfold on,stepping in *. cbn [pace NativeUnrMachine.step NativeUnrMachine.perform rest_of snd fst] in Safe |- *.
    rewrite Read in Safe |- *. destruct v;try reflexivity;exfalso;apply Safe;reflexivity.
  - exfalso. apply Safe. unfold on,stepping. cbn [pace NativeUnrMachine.step NativeUnrMachine.perform rest_of snd fst]. now rewrite Read.
Qed.

Definition map_search (j : positive) : Prop :=
  j = 135%positive \/ j = 136%positive \/ j = 137%positive \/ j = 139%positive.

Lemma search_load : forall j p a rest,
  map_search j -> operands j (RLoc p :: a :: rest) ->
  exists f, kernel_enter j (RLoc p :: a :: rest) = Load p f /\
    forall v, f v = Stuck Library \/ exists o k w rows, v = VMap o k w rows.
Proof.
  intros j p a rest [->|[->|[->| ->]]] Shape.
  all: destruct rest as [|b more];cbn [operands] in Shape;try contradiction.
  all: try match goal with Shape : match ?xs with _ => _ end |- _ =>
         destruct xs;[|contradiction] end.
  all: let num := match goal with |- context[kernel_enter ?id _] => id end in
    let u := eval vm_compute in (table_at kernel_marks num) in
    lazymatch u with Some ?m => rewrite (kernel_tabled num m _ eq_refl) end;
    eexists;split;[reflexivity|];intros v;destruct v;try (left;reflexivity);
    right;do 4 eexists;reflexivity.
Qed.

Lemma searched_map : forall i init pi tau j p a rest k K s,
  ready i -> reached i pi init (tau,Running (Invoke j (RLoc p :: a :: rest) k) K s) ->
  map_search j -> operands j (RLoc p :: a :: rest) ->
  exists o t w rows, fetch (memory s) p = Some (VMap o t w rows).
Proof.
  intros * Ready Past Index Shape.
  pose proof (admitted_entry _ _ _ _ _ _ _ _ _ Past) as Entry.
  destruct (search_load j p a rest Index Shape) as (f & Eq & Read).
  rewrite Eq in Entry.
  destruct (reached_read _ _ _ _ _ _ _ _ Ready Entry) as (v & Got & After).
  destruct (Read v) as [Bad|(o & t & w & rows & ->)].
  - rewrite Bad in After. exfalso. exact (no_stuck _ _ _ _ _ _ _ Ready After).
  - now exists o,t,w,rows.
Qed.

Lemma no_input_map : forall i tau cmd K own h p o t w rows,
  checking i -> B.observes i (at_host i tau own h cmd K) (tau,Running cmd K (src own h)) ->
  fetch (memory (src own h)) p = Some (VMap o t w rows) -> ~ argument_slot i p.
Proof.
  intros * Check (_ & Ow & _ & _ & G & Run & _) Got Slot.
  pose proof (argument_payload _ _ _ _ _ _ _ _ Check Ow Run Slot Got) as Data.
  exact (Bool.diff_false_true (Data [] _ eq_refl)).
Qed.

Lemma no_input_copy : forall i tau q f K own h z l x,
  checking i ->
  B.observes i (at_host i tau own h (Load q f) K) (tau,Running (Load q f) K (src own h)) ->
  fetch (memory (src own h)) q = Some z -> expression_load q z = Some (l,x) ->
  ~ argument_slot i q.
Proof.
  intros * Check (_ & Ow & _ & _ & G & Run & _) Got Expr Slot.
  exact (read_table_payload _ _ _ _ Expr (argument_payload _ _ _ _ _ _ _ _ Check Ow Run Slot Got)).
Qed.

Lemma fetched_rows : forall s p o k w rows,
  fetch (memory s) p = Some (VMap o k w rows) ->
  exists g, map_at (Instance k w o) rows g s p.
Proof.
  intros * Read. unfold fetch in Read.
  destruct (lookup _ _) as [[g v]|] eqn:Here;[|discriminate].
  unfold current in Read. cbn [contents generation] in Read.
  exists g,v. split;[exact Here|].
  destruct (version p) as [n|];[|exact (conj (or_introl eq_refl) Read)].
  destruct (Nat.eqb n g) eqn:Eq;[|discriminate].
  apply Nat.eqb_eq in Eq. subst n. exact (conj (or_intror eq_refl) Read).
Qed.

Definition search_receiver i s j args :=
  forall p a rest, args = RLoc p :: a :: rest -> map_search j ->
  ~ argument_slot i p /\ exists T rows g, map_at T rows g s p.

Theorem receiver_input : forall i init pi tau j args k K own h,
  let c := Invoke j args k in
  let d := (tau,Running c K (src own h)) in
  ready i -> reached i pi init d -> B.observes i (at_host i tau own h c K) d ->
  table_member j = true -> checking i ->
  operands j args /\ search_receiver i (src own h) j args.
Proof.
  intros * Ready Past View Mark Check.
  pose proof (member_operands _ _ _ _ _ _ _ _ _ Ready Past Mark) as Shape.
  split;[exact Shape|]. intros p a rest Eq Search. subst args.
  destruct (searched_map _ _ _ _ _ _ _ _ _ _ _ Ready Past Search Shape)
    as (o & t & w & rows & Read).
  split;[exact (no_input_map _ _ _ _ _ _ _ _ _ _ _ Check View Read)|].
  destruct (fetched_rows _ _ _ _ _ _ Read) as (g & At). do 3 eexists. exact At.
Qed.
