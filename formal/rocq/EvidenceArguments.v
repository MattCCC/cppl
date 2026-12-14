(* Opt in when the surrounding judgment fixes the certificate type.
   The generic calculus and its clients can still pass cert explicitly. *)
From CppL Require Export Checker.
Arguments ERefl {cert}.
Arguments EAllI {cert}.
Arguments EAllE {cert}.
Arguments EHyp {cert}.
Arguments EImpI {cert}.
Arguments EImpE {cert}.
Arguments EEqE {cert}.
Arguments ECond {cert}.
Arguments ELin {cert}.
Arguments EAndI {cert}.
Arguments EAndE {cert}.
Arguments EOrI {cert}.
Arguments EOrE {cert}.
Arguments EFalseE {cert}.
Arguments EInd {cert}.
Arguments EExI {cert}.
Arguments EExE {cert}.
Arguments EFloat {cert}.
Arguments EInt {cert}.
