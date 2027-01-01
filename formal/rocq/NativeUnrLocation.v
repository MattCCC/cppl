(* The two ways of passing a receiver agree on what the next call
   reads. A direct call can change the generation of its own cell.
   Separate that change from the value write: it neither allocates
   a cell nor brings a revision into the caller's history. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import Syntax Linear EvidenceReplay ContextAdmission NativeExecution
  NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelReachedTokens NativeKernelCallPoints NativeKernelLent NativeKernelLentDefine
  NativeKernelLentPlaces NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrLentMachine
  NativeUnrContextPlace.
From CppL Require NativeCxxFrames.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition ready_memory x g f M :=
  fetch M (reached_by x g) = Some (under f (context_before x)) /\
  (reached (store_before x) -> reached (State M (next (store_before x)))).

Lemma handed_memory : forall x g f M, lendable x g f -> handed_over x M -> ready_memory x g f M.
Proof.
  intros x g f M (_ & F & _ & _ & Apart & _) Passed.
  unfold handed_over in Passed. destruct (definition_argument x) as [v|q|q];
    try (subst M; split; [exact F|now destruct (store_before x)]).
  split.
  - rewrite (apart_reads_as_before _ _ _ _ _ Passed); [exact F|].
    intros Same. destruct (Apart _ eq_refl (eq_sym Same)) as [X Y]. exact (conj Y X).
  - intro R. exact (reached_assign _ false q VMoved M R ltac:(discriminate) Passed).
Qed.

Lemma generation_only : forall s a j v k, reached s ->
  lookup a (memory s) = Some (Cell j v) ->
  reached (State (update a (Cell k v) (memory s)) (next s)).
Proof.
  intros s a j v k R L. apply reached_iff. split.
  - intros b obj. cbn [memory next]. rewrite (NativeCxxFrames.lookup_update _ _ _ _ _ L).
    destruct (Nat.eqb b a); [intros E; injection E as <-; exact (reached_below _ R _ _ L)|].
    exact (reached_below _ R b obj).
  - unfold store_objects. cbn [memory next]. rewrite update_objects. exact (reached_aged _ R).
Qed.

Definition installed_with x g (prior : heap -> Prop) t :=
  exists d token h M,
    let extended := under h (enc_context (context_definitions x ++ [d]) (Some token)) in
    denoted x d /\
    admits (rows_of (context_definitions x))
      (ReplayDefinition (def_id d) (def_parameters d) (def_result d) (def_body d)) /\
    prior M /\
    assign false M (reached_by x g) extended = Some (memory t) /\
    fetch (memory t) (reached_by x g) = Some extended /\
    next (store_before x) <= token.

Definition installed x g f t := installed_with x g (ready_memory x g f) t.

(* The parameter move and the generation update are the only changes
   before installation. Transport the caller's invariant through both. *)
Lemma direct_write : forall x t (prior : heap -> Prop),
  extends_well x (Some (Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)))) ->
  (forall M j v k, handed_over x M -> lookup (context_cell x) M = Some (Cell j v) ->
    prior (update (context_cell x) (Cell k v) M)) ->
  installed_with x None prior t.
Proof.
  intros x t prior (_ & M & Passed & [(d & token & j & v & k & w & _ & D & A & L & Put & End & F & Lo)
    |(e & Bad & _)]) Holds; [|discriminate].
  exists d, token, F_definitions, (update (context_cell x) (Cell k v) M).
  split; [exact D|]. split; [exact A|]. split; [exact (Holds M j v k Passed L)|].
  split; [|exact (conj F Lo)].
  unfold assign. cbn [reached_by root]. rewrite (NativeCxxFrames.update_same _ _ _ _ L).
  cbn [current version generation contents NativeCxxValue.path reached_by].
  change (under F_definitions (enc_context (context_definitions x ++ [d]) (Some token)))
    with (enc_context (context_definitions x ++ [d]) (Some token)).
  rewrite Put, NativeCxxFrames.update_update, End. reflexivity.
Qed.

Lemma direct_install : forall x t,
  extendable x ->
  extends_well x (Some (Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)))) ->
  installed x None F_definitions t.
Proof.
  intros x t H W. refine (direct_write _ _ _ W _). intros M j v k Passed L.
  destruct (handed_memory x None F_definitions M H Passed) as [Read R]. split.
  - unfold fetch in *. cbn [reached_by root] in Read |- *.
    rewrite L in Read. rewrite (NativeCxxFrames.update_same _ _ _ _ L). exact Read.
  - intro Reach. exact (generation_only _ _ _ _ k (R Reach) L).
Qed.

Lemma cell_write : forall beyond x g f t (prior : heap -> Prop),
  extends_in_place beyond x g f (Some (Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)))) ->
  (forall M, handed_over x M -> prior M) -> installed_with x g prior t.
Proof.
  intros beyond x g f t prior (_ & M & Passed & [(d & token & _ & D & A & As & F & Lo)|(e & Bad & _)]) Holds;
    [|discriminate].
  exists d, token, (renewed beyond f), M.
  exact (conj D (conj A (conj (Holds M Passed) (conj As (conj F Lo))))).
Qed.

Lemma reply_effect : forall beyond x g f o t,
  lendable x g f -> f <> F_revision -> define_result beyond x g f o -> ends_on o t ->
  ((o = Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)) /\ installed x g f t) \/
   (o <> Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)) /\
    fetch (memory t) (reached_by x g) = Some (under f (context_before x)))).
Proof.
  intros beyond x g f out t H Name W End.
  destruct (lent_or_plain beyond x g f Name) as [L|(P & -> & Plain)].
  - unfold define_result in W. unfold is_loan in L. rewrite L in W.
    destruct out as [u r|u e| |]; try contradiction; cbn [ends_on] in End; subst u.
    + destruct W as (_ & M & Passed & [(d & token & -> & D & A & As & F & Lo)|(e & -> & _ & F)]).
      * left. split; [reflexivity|]. exists d, token, (renewed beyond f), M.
        exact (conj D (conj A (conj (handed_memory _ _ _ _ H Passed) (conj As (conj F Lo))))).
      * right. split; [discriminate|exact F].
    + right. split; [discriminate|exact (proj2 (proj2 (proj2 (proj2 W))))].
  - assert (g = None) by (unfold reached_by, context_place in P; congruence). subst g.
    change (extends_well x (Some out)) in W.
    destruct out as [u r|u e| |]; try contradiction; cbn [ends_on] in End; subst u.
    + pose proof W as Well.
      destruct W as (_ & M & _ & [(d & token & j & v & k & w & -> & _)|(e & -> & _ & F)]).
      * left. split; [reflexivity|exact (direct_install x t H Well)].
      * right. split; [discriminate|exact F].
    + right. split; [discriminate|exact (proj2 (proj2 (proj2 (proj2 W))))].
Qed.

Lemma installed_reply : forall beyond x g f t,
  lendable x g f -> f <> F_revision ->
  define_result beyond x g f (Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit))) ->
  installed x g f t.
Proof.
  intros beyond x g f t H Name W.
  destruct (reply_effect _ _ _ _ _ t H Name W eq_refl) as [[_ Write]|[Bad _]];
    [exact Write|now destruct (Bad eq_refl)].
Qed.

(* On a refusal or exception the original name and receiver still
   work. Keep the exact result for both routes, including the moved
   argument and the allocation request that caused an exception. *)
Theorem define_exit : forall beyond x g f es o t, past_names kernel_names beyond ->
  lendable x g f -> f <> F_revision ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped o) -> ends_on o t ->
  define_result beyond x g f o /\
  (match o with Raised _ e => caused (host x) es e | _ => True end) /\
  ((o = Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)) /\ installed x g f t) \/
   (o <> Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)) /\
    fetch (memory t) (reached_by x g) = Some (under f (context_before x)))).
Proof.
  intros beyond x g f es o t Past H Name Steps End.
  destruct (define_every_place beyond x g f Past H Name) as (out & W & _ & Run).
  destruct (leads_ends _ _ _ _ _ _ Run _ _ Steps) as [-> Paid].
  split; [exact W|]. split; [exact Paid|].
  exact (reply_effect _ _ _ _ _ _ H Name W End).
Qed.
