(* The kernel's entry point as both native gates call it: `check` of
   kernel/src/check.cpp, run from its source, and the model's evidence as the
   native object check.cpp reads. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import Syntax Certificate Checker NativeExecution NativeTypeAdmission NativeKernelObjects
  NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding.
Import ListNotations.
Local Open Scope string_scope.

Fixpoint native_of_evid (e : evid certificate) : native_evid :=
  match e with
  | ERefl _ => NERefl
  | EAllI _ T e => NEAllI (encode_native_type T) (native_of_evid e)
  | EAllE _ P e t => NEAllE (native_of_prop P) (native_of_evid e) (native_of_term t)
  | EHyp _ k => NEHyp k
  | EImpI _ P e => NEImpI (native_of_prop P) (native_of_evid e)
  | EImpE _ P a b => NEImpE (native_of_prop P) (native_of_evid a) (native_of_evid b)
  | EEqE _ T a b C d e =>
      NEEqE (encode_native_type T) (native_of_term a) (native_of_term b) (native_of_prop C) (native_of_evid d) (native_of_evid e)
  | Checker.ECond _ T c t f M a b =>
      NECond (encode_native_type T) (native_of_term c) (native_of_term t) (native_of_term f) (native_of_prop M)
        (native_of_evid a) (native_of_evid b)
  | ELin _ fs k => NELin (map (fun f => (native_of_prop (fst f), native_of_evid (snd f))) fs) k
  | EAndI _ a b => NEAndI (native_of_evid a) (native_of_evid b)
  | EAndE _ P e side => NEAndE (native_of_prop P) (native_of_evid e) side
  | EOrI _ e side => NEOrI (native_of_evid e) side
  | EOrE _ P e a b => NEOrE (native_of_prop P) (native_of_evid e) (native_of_evid a) (native_of_evid b)
  | EFalseE _ e => NEFalseE (native_of_evid e)
  | EInd _ T a b => NEInd (encode_native_type T) (native_of_evid a) (native_of_evid b)
  | EExI _ T t P e => NEExI (encode_native_type T) (native_of_term t) (native_of_prop P) (native_of_evid e)
  | EExE _ P a b => NEExE (native_of_prop P) (native_of_evid a) (native_of_evid b)
  | EFloat _ k ts => NEFloat k (map encode_native_type ts)
  | Checker.EInt _ k ts => NEInt k (map encode_native_type ts)
  end.

Definition entry_point : positive := Eval vm_compute in kernel_named "kernel/src/check.cpp" "check" 0.
Theorem entry_point_is_check : exists f, kernel_function entry_point = Some f /\
  fn_name f = "check" /\ fn_file f = "kernel/src/check.cpp" /\ length (fn_params f) = 4%nat /\ fn_body f <> None.
Proof. vm_compute. eexists. repeat split. discriminate. Qed.

(* The limits context.hpp declares. *)
Definition declared_limits : core_limits := Limits (2 ^ 20) 512 256 64 256 (Z.to_nat (2 ^ 14)).

Definition acceptance_member : sym := Eval vm_compute in kernel_sym "proposition_".
Inductive verdict : Type :=
| Publishes (proposition : value)
| Refuses
| NoVerdict.
(* What a returned std::expected<Acceptance, Rejection> says. *)
Definition verdict_of (r : rv) : verdict :=
  match r with
  | RVal (VExp _ _ true (VObj _ fields)) =>
      match find (fun f => Pos.eqb (fst f) acceptance_member) fields with
      | Some (_, v) => Publishes v
      | None => NoVerdict
      end
  | RVal (VExp _ _ false _) => Refuses
  | _ => NoVerdict
  end.
