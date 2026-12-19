(* One aligned SysV AMD64 layout. The incoming rsp is 392 (8 mod 16).
   Both stack frames lie below the caller's return word. Argument and
   result slots are disjoint from each other and the two frames. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeX86Image NativeX86Epilogue NativeX86Entry.
Local Open Scope Z_scope.

Definition incoming r := put (put (put (put r 4 392) 7 1024) 6 512) 2 768.

Definition caller_saved (m r : bank) guard :=
  put (put (put (put (put (put m 384 (r 15)) 376 (r 14)) 368 (r 12)) 360 (r 3))
    352 guard) 248 44.

Definition clone_saved (m r : bank) guard :=
  put (put (put (put (put (put (caller_saved m r guard) 240 512) 232 768)
    224 (r 13)) 216 (r 12)) 208 1024) 200 guard.

Definition cloned m r guard := put (clone_saved m r guard) 256 0.

Definition call_regs (r : bank) guard :=
  let p := put (put (put (put (put (incoming r) 4 384) 4 376) 4 368) 4 360) 4 256 in
  let q := put (put (put (put p 14 768) 15 512) 3 1024) 0 guard in
  put (put (put q 7 256) 2 0) 4 248.

Definition in_clone (m r : bank) guard :=
  let p := call_regs r guard in
  let q := put (put (put (put (put (put p 4 240) 4 232) 4 224) 4 216) 4 208) 4 192 in
  Frame (put (put (put q 3 256) 0 guard) 12 (m 512)) (clone_saved m r guard).

Lemma entry_call : forall tls r m,
  enter_builder tls (Frame (incoming r) m) =
    Some (Frame (call_regs r (tls 40)) (caller_saved m r (tls 40))).
Proof.
  intros. destruct builder_prologue as [C D].
  unfold enter_builder. rewrite C, D. reflexivity.
Qed.

Lemma clone_test : forall tls r m,
  enter_clone tls (Frame (call_regs r (tls 40)) (caller_saved m r (tls 40))) =
    Some (in_clone m r (tls 40), if m 512 =? 0 then 352 else 46).
Proof.
  intros. destruct clone_prologue as [C D]. unfold enter_clone. rewrite C, D.
  change (Some (in_clone m r (tls 40), offset 46 (if m 512 =? 0 then 306 else 0)) =
    Some (in_clone m r (tls 40), if m 512 =? 0 then 352 else 46)).
  destruct (m 512 =? 0); reflexivity.
Qed.

Definition ready_regs (r t : bank) :=
  t 3 = 1024 /\ t 4 = 256 /\ t 14 = 768 /\ t 15 = 512 /\
  t 12 = r 12 /\ t 13 = r 13 /\ t 5 = r 5.

Lemma clone_back : forall tls m r,
  exists t, clone_return 352 tls (in_clone m r (tls 40)) =
    Some (Back 44 t, cloned m r (tls 40)) /\ ready_regs r t.
Proof.
  intros tls m r. destruct clone_body as [C D].
  unfold clone_return. rewrite C.
  cbn [clone_empty]. cbn [clone_empty skipn] in D. rewrite D.
  cbn [finish file storage].
  rewrite Z.eqb_refl. eexists. split; [reflexivity|]. repeat split; reflexivity.
Qed.

Definition call_trace tls m r t out :=
  exists b c, enter_builder tls (Frame (incoming r) m) = Some b /\
    enter_clone tls b = Some (c, 352) /\ clone_return 352 tls c = Some (Back 44 t, out).

Theorem empty_clone : forall tls m r, m 512 = 0 ->
  exists t, call_trace tls m r t (cloned m r (tls 40)) /\ ready_regs r t.
Proof.
  intros tls m r H. destruct (clone_back tls m r) as (t & X & R).
  exists t. split; [|exact R]. do 2 eexists. split; [apply entry_call|].
  rewrite clone_test, H. split; [reflexivity | exact X].
Qed.
