From Stdlib Require Import List String Ascii ZArith.
From CppL Require Import NativeX86ErrorBytes NativeX86Image NativeKernelDiagnosticCall
  NativeKernelSubtractDiagnostic.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Fixpoint message_bytes (s : string) : list Z :=
  match s with
  | EmptyString => [0]
  | String c rest => Z.of_nat (nat_of_ascii c) :: message_bytes rest
  end.

(* The three PC32 loads read offsets 32, 16 and 0, as checked by
   native_wide.awk. The final immediate overwrites byte 47 in one case. *)
Definition copied_message (literal code : list Z) :=
  let chunk := fun i => firstn 16 (skipn i literal) in
  let prefix := chunk 0%nat ++ chunk 16%nat ++ chunk 32%nat in
  match skipn 41 code with
  | 0xc7::0x40::0x30::a::b::c::d::0xc6::0x40::0x34::z::_ =>
      prefix ++ [a;b;c;d;z]
  | 0x48::0xb9::a::b::c::d::e::f::g::h::0x48::0x89::0x48::0x2f::0xc6::0x40::0x37::z::_ =>
      firstn 47 prefix ++ [a;b;c;d;e;f;g;h;z]
  | _ => []
  end.

Definition text_image site bytes :=
  let literal := match site with Constant => constant_literal | Coefficient => coefficient_literal end in
  let code := match site with Constant => constant_text_code | Coefficient => coefficient_text_code end in
  let size := bytes - 1 in
  fetch_code (handler_pc site + 20) error_ranges = Some code /\
  firstn 41 code =
    [0x48;0xc7;0x44;0x24;slot site+16;0;0;0;0;
     0x0f;0x10;5;0;0;0;0;0x0f;0x11;0x40;32;
     0x0f;0x10;5;0;0;0;0;0x0f;0x11;0x40;16;
     0x0f;0x10;5;0;0;0;0;0x0f;0x11;0] /\
  skipn (match site with Constant => 52%nat | Coefficient => 59%nat end) code =
    [0x4c;0x89;0x74;0x24;slot site;0x48;0xc7;0x44;0x24;slot site+8;0;0;0;0;
     0xb9;size;0;0;0] ++
      (match site with Constant => [] | Coefficient => [0xe9;0x30;0xff;0xff;0xff] end) /\
  handler_pc site + 20 + Z.of_nat (List.length code) +
    (match site with Constant => 0 | Coefficient => -208 end) = 337 /\
  fetch_code 337 error_ranges = Some
    [0xc6;3;6;0x48;0x89;0x43;8;0x48;0x89;0x4b;24;0x48;0x89;0x4b;16;0xc6;0x43;48;0] /\
  copied_message literal code = literal /\ literal = message_bytes (detail site) /\
  Z.of_nat (List.length literal) = bytes.

Lemma text_image_exact : forall site, text_image site (allocation_bytes site).
Proof. destruct site;vm_compute;repeat split;reflexivity. Qed.
