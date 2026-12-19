(* Compose entry, the relocated call, the direct arithmetic trace and
   the machine return. The error branch is observed at its first PC. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty NativeWideMemory
  NativeX86Empty NativeX86Result NativeX86Image NativeWideInputs NativeX86Epilogue
  NativeX86Stack NativeWideFinish NativeX86Clone NativeWideFrame.
Import ListNotations.
Local Open Scope Z_scope.

Definition restored (r final : bank) :=
  final 0 = 1024 /\ final 4 = 400 /\
  final 3 = r 3 /\ final 12 = r 12 /\ final 14 = r 14 /\ final 15 = r 15.

Lemma return_to_caller : forall tls m r out saved,
  data_words m -> data_words r -> word (tls 40) ->
  returned tls (view (cloned m r (tls 40))) out 256 1024 saved ->
  exists final, run_epilogue 407 tls out saved = Some (Back (m 392) final) /\ restored r final.
Proof.
  intros tls m r out saved M R G H. unfold returned, resumed in H.
  pose proof (clone_words m r _ M R G) as W.
  repeat rewrite pack_view in H by (first [exact W | apply Z.mod_divide; [lia | reflexivity]]).
  change (cloned m r (tls 40) (offset 256 96)) with (tls 40) in H.
  rewrite Z.eqb_refl in H. exact H.
Qed.

Definition invocation tls m r z (ok : bool) :=
  exists t copied,
    call_trace tls m r t copied /\
    let s := Cpu t (pack (view copied)) false false in
    if ok then
      exists u v out saved final,
        empty_trace 44 s u v /\ ofl v = false /\
        after_copy s = Some (ResultStored 407 out) /\
        returned_bytes out 1024 0 z /\
        registers_after_store 388 v = Some saved /\
        run_epilogue 407 tls out saved = Some (Back (m 392) final) /\
        restored r final
    else
      exists v, after_copy s = Some (OverflowEdge 246 v) /\
        NativeCxxRepresentation.spells true (KI 128) (octets 16 (view (mem v)) 272) z.

Theorem empty_invocation : forall tls m r refuse,
  data_words m -> data_words r -> word (tls 40) -> m 512 = 0 -> m 768 = 0 ->
  let d := read_wide m 512 - read_wide m 768 in
  let z := convert (KI 128) d in let ok := in_kind (KI 128) d in
  invocation tls m r z ok /\
  pure (local_call refuse (read_wide m 512) (read_wide m 768)) [] 0
    (empty_result [] z ok) only_allocation.
Proof.
  intros tls m r refuse M R G L H d z ok.
  destruct (empty_clone tls m r L) as (t & X & T).
  destruct (ready_exit m r (tls 40) t false false refuse M R G H T) as [E K].
  split; [|exact K]. exists t, (cloned m r (tls 40)). split; [exact X|].
  destruct T as (B & S & _). fold d z ok in E. destruct ok.
  - destruct E as (u & v & out & saved & U & O & P & F & A & J).
    rewrite S, B in J. destruct (return_to_caller tls m r out saved M R G (J tls)) as (final & Y & Z).
    rewrite B in F. exists u, v, out, saved, final. exact (conj U (conj O (conj P (conj F (conj A (conj Y Z)))))).
  - destruct E as (v & P & F). cbn [regs] in F. rewrite S in F. exists v. exact (conj P F).
Qed.

(* No restriction to a sample of constants or to one caller return PC. *)
Theorem every_constant_invocation : forall x y pc tls r refuse,
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  word pc -> data_words r -> word (tls 40) ->
  let z := convert (KI 128) (x - y) in let ok := in_kind (KI 128) (x - y) in
  exists m, data_words m /\ m 392 = pc /\ m 512 = 0 /\ m 768 = 0 /\
    read_wide m 512 = x /\ read_wide m 768 = y /\
    invocation tls m r z ok /\
    pure (local_call refuse x y) [] 0 (empty_result [] z ok) only_allocation.
Proof.
  intros x y pc tls r refuse X Y P R G z ok.
  destruct (wide_words x X) as (xl & xh & L & H & V).
  destruct (wide_words y Y) as (yl & yh & A & B & T).
  set (m := put (inputs xl xh yl yh) 392 pc).
  assert (W : data_words m) by (apply put_words; [apply input_words; assumption | exact P]).
  assert (F : read_wide m 512 = x) by exact V.
  assert (J : read_wide m 768 = y) by exact T.
  exists m. split; [exact W|]. do 3 (split; [reflexivity|]).
  split; [exact F|]. split; [exact J|].
  pose proof (empty_invocation tls m r refuse W R G eq_refl eq_refl) as K. rewrite F, J in K. exact K.
Qed.
