(* Every Definition object a caller can hand to `Context::define`, the
   incomplete ones included, and what the guarded text of `define` has to do
   with it.

   A Definition is an identifier, a name, the types of the parameters, a result
   type and a body (context.hpp). It holds no Box, so its only gap is a variant
   without a value, in one of the types or anywhere in the body:
   `any_definition` is its tree and `enc_any_definition` its object, made of
   the trees and objects of NativeKernelOpenObjects. `walk_definition` is the
   guard of the candidate (NativeKernelGuardDefineText): the walk over every
   parameter type, over the result type and over the body.

   `define` takes the Definition by value. Its parameter is made by a copy or
   by a move before the first statement runs, and it is destroyed when the call
   ends. A valueless variant is copied, moved and destroyed without an
   exception and stays valueless ([variant.ctor], [variant.dtor]), which is
   what the machine does with `VValueless`. The refusal of an identifier that
   is held already comes before the walks and reads the identifier alone.

   `walked_definition`, `fits_walk_definition`: a Definition that passes is the
   object of a registered one, and every registered one that lies in memory
   passes. The statements are the counterparts of those of
   NativeKernelOpenCoverage, about the program with both files of the candidate
   changed:
   - `native_definition_refuses_gaps`: given a gap, `define` returns a
     CoreError or fails to get storage, for its parameter or for the error, and
     the Context is as it was;
   - `native_definition_terminates_on_gaps`: such a call ends;
   - `definition_gap_refusal_reachable`: some call with a gap is refused;
   - `native_definition_keeps_whole`: a Definition that passes the walks ends
     as `extends_well` has the pinned text end.
   NativeKernelOpenDefinitionRefusal proves the first three and
   NativeKernelOpenDefinitionWhole the last. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import Syntax NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelValues NativeKernelRepresentation
  ContextAdmission NativeObligations NativeKernelOpenObjects NativeKernelOpenCoverage NativeKernelGuardDefineText.
Import ListNotations.

(* ------------------------------------------------------------------------ *)
(* The tree and its object.                                                  *)

Record any_definition := AnyDefinition {
  any_id : nat; any_name : string; any_parameters : list any_type; any_result : any_type; any_body : any_term }.
Definition enc_any_definition (d : any_definition) : value :=
  VObj C_Definition
    [(F_id, VObj C_DefId [(F_value, V_index (any_id d))]); (F_name, VStr (any_name d));
     (F_parameters, VVec (RClass C_Type) (map enc_any_type (any_parameters d))); (F_result, enc_any_type (any_result d));
     (F_body, enc_any_term (any_body d))].
Definition any_of_definition (id : nat) (name : string) (parameters : list raw_type) (result : raw_type) (body : native_term) : any_definition :=
  AnyDefinition id name parameters result (any_of_term body).

(* The guard of the candidate. *)
Definition walk_definition (d : any_definition) : bool :=
  forallb walk_type (any_parameters d) && walk_type (any_result d) && walk_term (any_body d).
(* The registered object of a definition whose body has its gaps closed. *)
Definition filled_definition (d : any_definition) : value :=
  definition_object (any_id d) (any_name d) (any_parameters d) (any_result d) (filled_term (any_body d)).

Theorem walked_definition : forall d, walk_definition d = true -> enc_any_definition d = filled_definition d.
Proof.
  intros [id name Ps R t] W. unfold walk_definition, filled_definition, enc_any_definition, definition_object in *.
  cbn [any_id any_name any_parameters any_result any_body] in *. apply andb_prop in W as [W Wt]. apply andb_prop in W as [Wp WR].
  rewrite (walked_types Ps Wp), (walked_type_object R WR), (walked_term_object t Wt). reflexivity.
Qed.
Theorem fits_walk_definition : forall id name Ps R t, every fits_type Ps -> fits_type R -> fits_term t ->
  walk_definition (any_of_definition id name Ps R t) = true /\
  filled_definition (any_of_definition id name Ps R t) = definition_object id name Ps R t.
Proof.
  intros id name Ps R t Fp FR Ft. unfold walk_definition, filled_definition, any_of_definition.
  cbn [any_id any_name any_parameters any_result any_body].
  rewrite (fits_walk_types Ps Fp), (fits_walk_type R FR), (fits_walk_term t Ft), filled_any_of_term. split; reflexivity.
Qed.

(* A gap does not hinder a copy. *)
Lemma any_type_copies : forall T, copying (enc_any_type T) = CopyOk.
Proof.
  induction T as [w s | i ts H | k ts H | F |] using raw_type_ind'; try reflexivity; unfold enc_any_type; cbn [enc_any_type_node];
    copy_with fail; change (copying (VVec (RClass C_Type) (map enc_any_type ts)) = CopyOk); rewrite copying_vector;
    exact (copying_all_ok _ enc_any_type ts H).
Qed.
Lemma any_types_copy : forall Ts, copying (VVec (RClass C_Type) (map enc_any_type Ts)) = CopyOk.
Proof. intros Ts. rewrite copying_vector. apply copying_all_ok, Forall_forall. intros T _. exact (any_type_copies T). Qed.
Lemma any_term_copies : forall t, copying (enc_any_term t) = CopyOk.
Proof.
  induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H |] using any_term_ind'; try reflexivity;
    unfold enc_any_term; cbn [enc_any_term_node]; copy_with ltac:(apply any_type_copies);
    change (copying (VVec (RClass C_Term) (map enc_any_term ts)) = CopyOk); rewrite copying_vector;
    exact (copying_all_ok _ enc_any_term ts H).
Qed.
Theorem any_definition_copies : forall d, copying (enc_any_definition d) = CopyOk.
Proof.
  intros [id name Ps R t]. unfold enc_any_definition. cbn [any_id any_name any_parameters any_result any_body].
  copy_with ltac:(first [apply any_types_copy | apply any_type_copies | apply any_term_copies]).
Qed.

(* ------------------------------------------------------------------------ *)
(* One call of the guarded `define` on any object of the class.              *)

(* NativeObligations.extension, with the Definition any of its class. *)
Record open_extension := OpenExtension {
  open_host : platform; open_host_low_byte_first : bool; open_host_depth : nat; open_store : state;
  open_context_cell : nat; open_context_path : list step;
  open_held : list definition; open_held_revision : option nat;
  open_given : any_definition;
  open_definition_argument : rv }.
Definition open_context_place (x : open_extension) : place := Place (open_context_cell x) None (open_context_path x).
Definition open_context_before (x : open_extension) : value := enc_context (open_held x) (open_held_revision x).
Definition open_hosted (x : open_extension) (v : value) : Prop :=
  native (open_host x) (open_host_low_byte_first x) kernel_underlying [v].
(* NativeObligations.extendable. *)
Definition open_extendable (x : open_extension) : Prop :=
  below (next (open_store x)) (memory (open_store x)) /\
  fetch (memory (open_store x)) (open_context_place x) = Some (open_context_before x) /\
  admitted (rows_of (open_held x)) /\
  argument_is (open_store x) (enc_any_definition (open_given x)) (open_definition_argument x) /\
  (forall p, open_definition_argument x = RMove p -> apart p (open_context_place x)) /\
  open_hosted x (open_context_before x) /\ open_hosted x (enc_any_definition (open_given x)).
Definition open_run_define (x : open_extension) : option (outcome state rv) :=
  candidate (open_host x) candidate_define_point [RLoc (open_context_place x); open_definition_argument x] (open_host_depth x) (open_store x).
Definition definition_has_gap (x : open_extension) : Prop := walk_definition (open_given x) = false.

(* The registered extension of the same call, with the gaps of the body closed. *)
Definition whole_extension (x : open_extension) : extension :=
  Extension (open_host x) (open_host_low_byte_first x) (open_host_depth x) (open_store x) (open_context_cell x) (open_context_path x)
    (open_held x) (open_held_revision x) (any_id (open_given x)) (any_name (open_given x)) (any_parameters (open_given x))
    (any_result (open_given x)) (filled_term (any_body (open_given x))) (open_definition_argument x).
(* The open extension of a registered one. *)
Definition open_of_extension (x : extension) : open_extension :=
  OpenExtension (host x) (host_low_byte_first x) (host_depth x) (store_before x) (context_cell x) (context_path x)
    (context_definitions x) (context_revision x)
    (any_of_definition (given_id x) (given_name x) (given_parameters x) (given_result x) (given_body x)) (definition_argument x).
Lemma whole_of_open_extension : forall x, whole_extension (open_of_extension x) = x.
Proof.
  intros [E low dep s a q ds rev id name Ps R t arg]. unfold whole_extension, open_of_extension, any_of_definition.
  cbn [open_host open_host_low_byte_first open_host_depth open_store open_context_cell open_context_path open_held open_held_revision open_given
    open_definition_argument host host_low_byte_first host_depth store_before context_cell context_path context_definitions context_revision
    given_id given_name given_parameters given_result given_body definition_argument any_id any_name any_parameters any_result any_body].
  rewrite filled_any_of_term. reflexivity.
Qed.
(* A definition that passes makes an extension the registered statements speak of. *)
Theorem whole_extension_extendable : forall x, open_extendable x -> walk_definition (open_given x) = true -> extendable (whole_extension x).
Proof. intros x H W. unfold open_extendable, open_hosted in H. rewrite (walked_definition (open_given x) W) in H. exact H. Qed.
(* Every registered extension whose Definition fits its members is an open one that passes. *)
Theorem registered_extension_is_open : forall x, extendable x ->
  every fits_type (given_parameters x) -> fits_type (given_result x) -> fits_term (given_body x) ->
  open_extendable (open_of_extension x) /\ walk_definition (open_given (open_of_extension x)) = true.
Proof.
  intros x H Fp FR Ft. destruct (fits_walk_definition (given_id x) (given_name x) _ _ _ Fp FR Ft) as [W E].
  split; [|exact W]. rewrite <- (walked_definition _ W) in E. unfold open_extendable, open_hosted.
  cbn [open_given open_of_extension]. rewrite E. exact H.
Qed.

(* ------------------------------------------------------------------------ *)
(* The statements about the run.                                             *)

(* The store once the parameter is made: as it was, except that an object moved
   from is left moved from (NativeObligations.handed_over). *)
Definition open_handed_over (x : open_extension) (M : heap) : Prop :=
  match open_definition_argument x with
  | RVal _ | RLoc _ => M = memory (open_store x)
  | RMove p => assign false (memory (open_store x)) p VMoved = Some M
  end.
(* The ending of a call that was given a gap: a CoreError, or no storage for the
   parameter or for the error. The Context is as it was, and so is every other
   object of the caller but one the Definition was moved from. *)
Definition refuses_definition (x : open_extension) (o : option (outcome state rv)) : Prop :=
  match o with
  | None => True
  | Some (Returned after r) =>
      (exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e)) /\
      open_handed_over x (memory after) /\ fetch (memory after) (open_context_place x) = Some (open_context_before x)
  | Some (Raised after e) =>
      storage_failure e = true /\ failure_of (open_host x) e /\
      open_handed_over x (memory after) /\ fetch (memory after) (open_context_place x) = Some (open_context_before x)
  | Some Undefined => False
  | Some Terminated => False
  end.
Definition native_definition_refuses_gaps : Prop := forall x,
  open_extendable x -> definition_has_gap x -> refuses_definition x (open_run_define x).
Definition native_definition_terminates_on_gaps : Prop := forall x, open_extendable x -> definition_has_gap x ->
  exists d, forall more,
    candidate (open_host x) candidate_define_point [RLoc (open_context_place x); open_definition_argument x] (d + more)%nat (open_store x) <> None.
Definition definition_gap_refusal_reachable : Prop := exists x after e,
  open_extendable x /\ definition_has_gap x /\
  open_run_define x = Some (Returned after (RVal (VExp RUnit (RClass C_CoreError) false e))).
(* On a whole Definition the guarded text keeps the guarantee of the pinned one. *)
Definition native_definition_keeps_whole : Prop := forall x, open_extendable x -> walk_definition (open_given x) = true ->
  extends_well (whole_extension x) (open_run_define x).
