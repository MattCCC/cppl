(* Only refuse. Every returned value is the unmodified model operation. *)
exception Coefficient_out_of_range

let check_magnitude width_or_modulus x =
  if Z.equal width_or_modulus Z.zero && Z.numbits x > 127 then
    raise Coefficient_out_of_range

let modulo x modulus =
  check_magnitude modulus x;
  Replay_arithmetic.Z.modulo x modulus

(* A literal need not participate in a polynomial fold. *)
let in_range width signed x =
  check_magnitude width x;
  Replay_arithmetic.tin_rangeb width signed x
