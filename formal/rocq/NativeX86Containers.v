(* Clang 22 record layouts from check.cpp and linear.cpp. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
Local Open Scope Z_scope.

(* sizeof, alignment, data, size, capacity *)
Definition binder_fields : list Z := [32; 8; 8; 16; 24].
Definition assumption_fields : list Z := [32; 8; 8; 16; 24].
Definition proposition_fields : list Z := [32; 8; 8; 16; 24].

(* sizeof, alignment, row, key, coefficient, left, right, parent, height *)
Definition linear_node_fields : list Z := [64; 16; 0; 0; 16; 32; 40; 48; 56].
