(* Two LP64 layouts for the kernel's allocation requests. The host regression
   checks the public types in these tables. The universal checker theorem
   quantifies over platform, independently of these examples. *)
From Stdlib Require Import List String ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelPolynomials.
Import ListNotations.
Local Open Scope Z_scope.

Inductive library := Libstdcxx16 | Libcxx23.

(* A size in bytes and the binary exponent of its alignment. *)
Record footprint := Footprint {
  width : Z;
  exponent : Z;
  small : 0 < width <= 1024;
  aligned_width : 0 <= exponent /\ (2 ^ exponent | width)
}.

Local Notation "'abi' n a" :=
  (Footprint n a ltac:(lia) ltac:(split; [lia | exists (n / 2 ^ a); reflexivity]))
  (at level 10, n at level 0, a at level 0, only parsing).

Definition class_footprint (lib : library) (c : sym) : option footprint :=
  if Pos.eqb c C_Type then Some (match lib with Libstdcxx16 => abi 80 4 | Libcxx23 => abi 64 4 end)
  else if Pos.eqb c C_Term then Some (abi 144 4)
  else if Pos.eqb c C_Proposition then Some (abi 384 4)
  else if Pos.eqb c C_ProofTerm then Some (abi 560 4)
  else if Pos.eqb c C_ArithmeticCertificate then Some (abi 56 3)
  else if Pos.eqb c C_ArithmeticFact then Some (abi 400 4)
  else if Pos.eqb c C_Definition then Some (match lib with Libstdcxx16 => abi 288 4 | Libcxx23 => abi 272 4 end)
  else if Pos.eqb c C_IntType then Some (abi 4 1)
  else if Pos.eqb c C_CoreLimits then Some (abi 32 3)
  else if Pos.eqb c C_LinearConstraint then Some (abi 48 4)
  else if Pos.eqb c C_ArithmeticVariable then Some (abi 192 4)
  else if Pos.eqb c C_Monomial then Some (abi 48 4)
  else if Pos.eqb c C_Polynomial then Some (abi 48 4)
  else if Pos.eqb c C_TypedTerm then Some (abi 160 4)
  else if Pos.eqb c C_Expression then Some (abi 32 4)
  else if Pos.eqb c C_Context then Some (abi 40 3)
  else if Pos.eqb c C_Acceptance then Some (abi 416 4)
  else if Pos.eqb c C_Rejection then Some (match lib with Libstdcxx16 => abi 40 3 | Libcxx23 => abi 32 3 end)
  else None.

(* Size of an element, at a site that requests storage. A vector of
   constraints used as an element denotes the fixed pair in disjunctions.
   Unlisted internal types have a separate layout parameter. *)
Definition element (lib : library) (other : rty -> footprint) (t : rty) : footprint :=
  match t with
  | RInt (KI 128) | RInt (KU 128) => abi 16 4
  | RInt (KI 64) | RInt (KU 64) | RPtr | RUniq _ => abi 8 3
  | RInt (KI 32) | RInt (KU 32) => abi 4 2
  | RInt (KI 16) | RInt (KU 16) => abi 2 1
  | RInt KBool | RInt KChar | RInt (KI 8) | RInt (KU 8) | REnum _ => abi 1 0
  | RStr => match lib with Libstdcxx16 => abi 32 3 | Libcxx23 => abi 24 3 end
  | RClass c => match class_footprint lib c with Some f => f | None => other t end
  | RVec (RClass c) => if Pos.eqb c C_LinearConstraint then abi 96 4 else abi 24 3
  | RVec _ => abi 24 3
  | RPair (RInt (KU 32)) (RInt (KI 64)) | RSpan | RShared => abi 16 3
  | RPair (RInt (KU 32)) (RInt (KI 128)) | RPair (RInt (KI 128)) (RInt (KI 128)) => abi 32 4
  | RPair (RVec _) (RInt (KI 128)) => abi 48 4
  | _ => other t
  end.

Definition byte_limit (lib : library) :=
  match lib with Libstdcxx16 => difference_max | Libcxx23 => size_max end.
Definition maximum (lib : library) (f : footprint) :=
  Z.min difference_max (byte_limit lib / width f).

Lemma maximum_range : forall lib f, 0 <= maximum lib f <= difference_max /\
  difference_max / width f <= maximum lib f /\ maximum lib f * width f <= size_max.
Proof.
  intros lib f. pose proof (small f) as W.
  assert (Limits : 0 <= difference_max /\ difference_max <= byte_limit lib <= size_max)
    by (destruct lib; unfold byte_limit, difference_max, size_max, size_bits; lia).
  pose proof (Z.div_le_mono difference_max (byte_limit lib) (width f) ltac:(lia) ltac:(lia)).
  pose proof (Z.div_pos difference_max (width f) ltac:(lia) ltac:(lia)).
  assert (difference_max / width f <= difference_max) by (apply Z.div_le_upper_bound; nia).
  pose proof (Z.mul_div_le (byte_limit lib) (width f) ltac:(lia)).
  unfold maximum. split; [lia|]. split; [lia|]. nia.
Qed.

(* Each allocated row in arithmetic.cpp, linear.cpp and certificate.cpp
   has at least one 16-byte aligned member and 32 bytes for links and
   balancing data, including padding. *)
Definition rounded (f : footprint) := 16 * ((width f + 15) / 16).
Lemma rounded_range : forall f, width f <= rounded f <= 1024.
Proof.
  intros f. pose proof (small f). unfold rounded.
  pose proof (Z.div_mod (width f + 15) 16 ltac:(lia)).
  pose proof (Z.mod_pos_bound (width f + 15) 16 ltac:(lia)). lia.
Qed.

Lemma allocated_row_size : forall lib other k v,
  32 < rounded (element lib other k) + rounded (element lib other v) + 32.
Proof.
  intros. pose proof (small (element lib other k)). pose proof (small (element lib other v)).
  pose proof (rounded_range (element lib other k)). pose proof (rounded_range (element lib other v)). lia.
Qed.

(* The layout does not determine the spare capacity of an existing
   container, the allocator's answers, or the compiler's operand order. *)
Record choices := Choices {
  extra : nat -> nat;
  capacity : nat -> Z -> Z;
  is_buffer : nat -> bool;
  denied : nat -> nat -> request -> bool;
  first_operand : nat -> nat
}.

Definition x86_64 (lib : library) (other : rty -> footprint) (c : choices) : platform.
Proof.
  set (size := element lib other).
  refine {| object_size := fun t => width (size t);
     object_alignment := fun t => 2 ^ exponent (size t);
     row_size := fun k v => rounded (size k) + rounded (size v) + 32;
     row_alignment := fun _ _ => 16;
     shared_size := match lib with Libstdcxx16 => 24 | Libcxx23 => 32 end;
     shared_alignment := 8;
     max_size := fun t => maximum lib (size t);
     text_limit := match lib with Libstdcxx16 => difference_max - 1 | Libcxx23 => size_max - 17 end;
     inline_text := match lib with Libstdcxx16 => 15 | Libcxx23 => 22 end;
     spare := fun op => Z.of_nat (extra c op); grown := capacity c; buffer := is_buffer c;
     refuses := denied c; turn := first_operand c |}.
  - intros t. exact (proj1 (small (size t))).
  - intros t. exists (exponent (size t)). split; [apply aligned_width | reflexivity].
  - intros t. apply aligned_width.
  - intros k v. pose proof (small (size k)). pose proof (small (size v)).
    pose proof (rounded_range (size k)). pose proof (rounded_range (size v)). unfold difference_max, size_bits. lia.
  - intros. exists 4. split; [lia | reflexivity].
  - intros k v. pose proof (rounded_range (size k)). pose proof (rounded_range (size v)). lia.
  - destruct lib; unfold difference_max, size_bits; lia.
  - exists 3. split; [lia | reflexivity].
  - intros t. pose proof (small (size t)). unfold difference_max, size_bits. lia.
  - intros t. pose proof (maximum_range lib (size t)). lia.
  - intros t. apply (proj1 (maximum_range lib (size t))).
  - intros t. apply (proj1 (proj2 (maximum_range lib (size t)))).
  - destruct lib; unfold difference_max, size_max, size_bits; lia.
  - destruct lib; unfold difference_max, size_bits; lia.
  - intros. lia.
Defined.

Definition reference_choices :=
  Choices (fun _ => 0%nat) (fun _ wanted => wanted) (fun _ => false)
          (fun _ _ _ => false) (fun _ => 0%nat).
Definition gnu_example := x86_64 Libstdcxx16 (fun _ => abi 8 3) reference_choices.
Definition llvm_example := x86_64 Libcxx23 (fun _ => abi 8 3) reference_choices.

Lemma type_vector_layout :
  object_size gnu_example (RClass C_Type) = 80 /\
  object_size llvm_example (RClass C_Type) = 64 /\
  max_size gnu_example (RClass C_Type) = 115292150460684697 /\
  max_size llvm_example (RClass C_Type) = 288230376151711743.
Proof. repeat split; reflexivity. Qed.

Lemma string_allocation_boundary :
  demand_of gnu_example 0 (Text 16) = Ask (Request 17 1) /\
  demand_of llvm_example 0 (Text 16) = Enough /\
  demand_of llvm_example 0 (Text 23) = Ask (Request 24 1).
Proof. repeat split; reflexivity. Qed.
