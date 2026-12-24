(* Every Definition object a caller can hand to `Context::define`, the
   incomplete ones included, and what `define` has to do with it (RFC 0069).

   A Definition is an identifier, a name, the types of the parameters, a result
   type and a body (context.hpp). It holds no Box, so its only gap is a variant
   without a value, in one of the types or anywhere in the body:
   `any_definition` is its tree and `enc_any_definition` its object, made of
   the trees and objects of NativeKernelOpenObjects. `walk_definition` is what
   the guard of `define` decides: the walk over every parameter type, over the
   result type and over the body. The three stand with the statements in
   tools/formal/audit/NativeObligations.v.

   `define` takes the Definition by value. Its parameter is made by a copy or
   by a move before the first statement runs, and it is destroyed when the call
   ends. A valueless variant is copied, moved and destroyed without an
   exception and stays valueless ([variant.ctor], [variant.dtor]), which is
   what the machine does with `VValueless`. The refusal of an identifier that
   is held already comes before the walks and reads the identifier alone.

   `walked_definition`, `fits_walk_definition`: a Definition that passes is the
   object of a registered one, and every registered one that lies in memory
   passes. The registered statements are the counterparts of those about
   `check`:
   - `native_definition_refuses_gaps`: given a gap, `define` returns a
     CoreError or fails to get storage, for its parameter or for the error, and
     the Context is as it was;
   - `native_definition_terminates_on_gaps`: such a call ends;
   - `definition_gap_refusal_reachable`: some call with a gap is refused;
   - `native_definition_keeps_whole`: on a Definition that passes the walks
     `define` ends as `extends_well` has the registered extension end.
   NativeKernelOpenDefinitionRefusal proves the first three and
   NativeKernelOpenDefinitionWhole the last. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import Syntax NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelValues NativeKernelRepresentation
  ContextAdmission NativeObligations NativeKernelOpenObjects NativeKernelOpenCoverage.
Import ListNotations.

(* ------------------------------------------------------------------------ *)
(* The tree and its object.                                                  *)

Definition any_of_definition (id : nat) (name : string) (parameters : list raw_type) (result : raw_type) (body : native_term) : any_definition :=
  AnyDefinition id name parameters result (any_of_term body).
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
(* One call of `define` on any object of the class.                          *)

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
