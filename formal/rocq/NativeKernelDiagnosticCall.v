(* The object transport checks both PLT32 targets against operator new.
   As for clone, the pushed PC is relative to Builder::subtract. *)
From Stdlib Require Import List String Bool ZArith Lia.
From CppL Require Import NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeExecution NativeCxxPlatform
  NativeWideSubtract NativeX86Wide NativeX86Image NativeX86Entry NativeWideMemory
  NativeX86Diagnostics NativeKernelSysvFrames NativeKernelSubtractDiagnostic.
Import ListNotations.
Local Open Scope Z_scope.

Definition handler_pc site := match site with Constant => 246 | Coefficient => 442 end.
Definition slot site := match site with Constant => 32 | Coefficient => 64 end.
Definition allocation_bytes site := Z.of_nat (S (String.length (detail site))).

(* LEA disp8(%rsp),%r14, MOV %r14,disp8(%rsp), MOV imm32,%edi,
   CALL rel32. Both displacements must be nonnegative and the CALL
   placeholder must occupy the final four bytes. *)
Definition decode_request (code : list Z) :=
  match code with
  | [0x4c;0x8d;0x74;0x24;buf; 0x4c;0x89;0x74;0x24;obj;
     0xbf;a;b;c;d; 0xe8;0;0;0;0] =>
    if (buf <? 128) && (obj <? 128) &&
       forallb (fun x => (0 <=? x) && (x <? 256)) [buf;obj;a;b;c;d]
    then Some (buf,obj,a+256*b+65536*c+16777216*d)
    else None
  | _ => None
  end.

Definition request_at pc (u : cpu) :=
  match fetch_code pc diagnostic_ranges with
  | None => None
  | Some code =>
    match decode_request code with
    | None => None
    | Some (buf,obj,size) =>
      let r := regs u in
      let temp := put r 14 (offset (r 4) buf) in
      let saved := put (mem u) (offset (temp 4) obj) (temp 14) in
      Some (push (put temp 7 size) saved (offset pc (Z.of_nat (List.length code))))
    end
  end.

Lemma diagnostic_decode : forall site,
  exists code, fetch_code (handler_pc site) diagnostic_ranges = Some code /\
    List.length code = 20%nat /\
    decode_request code = Some (slot site + 16, slot site, allocation_bytes site).
Proof.
  destruct site;[exists coefficient_diagnostic|exists constant_diagnostic];
    vm_compute;repeat split.
Qed.

Definition matching_text E n site :=
  let len := Z.of_nat (String.length (detail site)) in
  inline_text E < len /\ len <= text_limit E /\ capacity_for E n (text_limit E) len = len.

Definition requested_text site := Request (allocation_bytes site) 1.

(* A library can store the diagnostic inline, overallocate, or reject
   the length. Characterize exactly when this object call is its demand. *)
Theorem text_demand_exact : forall E n site,
  demand_of E n (Text (String.length (detail site))) = Ask (requested_text site) <->
  matching_text E n site.
Proof.
  intros E n site. unfold matching_text,requested_text,allocation_bytes.
  rewrite Nat2Z.inj_succ. cbn [demand_of]. unfold characters.
  destruct (Z.ltb_spec (text_limit E) (Z.of_nat (String.length (detail site))));
    [split;[discriminate|intros (_ & Bad & _);lia]|].
  destruct (Z.leb_spec (Z.of_nat (String.length (detail site))) (inline_text E));
    [split;[discriminate|intros (Bad & _);lia]|].
  split.
  - intro Eq. injection Eq as Count. repeat split;lia.
  - intros (_ & _ & ->). now rewrite Z.add_1_r.
Qed.

Definition diagnostic_decision E n site :=
  if refuses E n 0 (requested_text site) then Some AllocationFailure else None.

Theorem diagnostic_service : forall E n site, matching_text E n site ->
  text_request E n site = diagnostic_decision E n site.
Proof.
  intros * Match. unfold text_request. cbn [serve].
  rewrite (proj2 (text_demand_exact _ _ _) Match).
  assert (Fits : (difference_max <? bytes (requested_text site)) = false)
    by (destruct site;reflexivity).
  rewrite Fits. unfold diagnostic_decision. now destruct (refuses _ _ _ _).
Qed.

Definition allocation_frame site (u : cpu) s :=
  let buf := frame_location s (slot site + 16) in
  let addr := frame_location s (slot site) in
  let sp := frame_location s (-8) in
  Frame (put (put (put (regs u) 14 buf) 7 (allocation_bytes site)) 4 sp)
        (put (put (mem u) addr buf) sp (handler_pc site + 20)).

Lemma request_frame : forall site u s, room_for_frames s -> regs u 4 = s ->
  request_at (handler_pc site) u = Some (allocation_frame site u s).
Proof.
  intros * Room Stack. destruct (diagnostic_decode site) as (code & Fetch & Size & Decode).
  unfold request_at. rewrite Fetch,Decode,Size.
  assert (At : forall i, -64 <= i <= 144 -> offset s i = frame_location s i).
  { intros i Bound. unfold offset,frame_location. apply Z.mod_small.
    exact (frame_index_word _ _ Room Bound). }
  assert (Ret : offset (handler_pc site) (Z.of_nat 20) = handler_pc site + 20)
    by (destruct site;reflexivity).
  rewrite Ret. unfold push,put. cbn [Z.eqb Pos.eqb]. rewrite Stack.
  rewrite !At by (destruct site;cbn [slot];lia). reflexivity.
Qed.

Definition valid_request site (u : cpu) s f :=
  file f 7 = allocation_bytes site /\
  file f 4 = s-8 /\ (16 | file f 4 + 8) /\
  file f 14 = s + slot site + 16 /\
  storage f (s + slot site) = file f 14 /\
  storage f (file f 4) = handler_pc site + 20 /\
  word (file f 4) /\ word (file f 14) /\
  (8 | s + slot site) /\
  (forall i, i <> 4 -> i <> 7 -> i <> 14 -> file f i = regs u i) /\
  forall a, (a < s-8 \/ s <= a) ->
    (a < s + slot site \/ s + slot site + 8 <= a) ->
    view (storage f) a = view (mem u) a.

Theorem diagnostic_request : forall site u s, room_for_frames s -> regs u 4 = s ->
  exists f, request_at (handler_pc site) u = Some f /\ valid_request site u s f.
Proof.
  intros * Room Stack. exists (allocation_frame site u s).
  split;[exact (request_frame _ _ _ Room Stack)|].
  pose proof Room as (Lo & Hi & [q Eq]).
  assert (Range : slot site = 32 \/ slot site = 64) by (destruct site;cbn [slot];auto).
  unfold valid_request,allocation_frame. cbn [file storage]. unfold frame_location,put.
  cbn [Z.eqb Pos.eqb].
  rewrite (proj2 (Z.eqb_neq (s+slot site) (s+ -8)) ltac:(lia)),!Z.eqb_refl.
  repeat split;try lia.
  - exists q. lia.
  - destruct Range as [-> | ->];[exists (2*q+4)|exists (2*q+8)];lia.
  - intros i A B C. rewrite (proj2 (Z.eqb_neq _ _) A),(proj2 (Z.eqb_neq _ _) B),
      (proj2 (Z.eqb_neq _ _) C). reflexivity.
  - intros a Sp Obj. pose proof (Z.mod_pos_bound a 8 ltac:(lia)).
    unfold view. rewrite (proj2 (Z.eqb_neq (a-a mod 8) (s+ -8)) ltac:(lia)),
      (proj2 (Z.eqb_neq (a-a mod 8) (s+slot site)) ltac:(lia)). reflexivity.
Qed.
