(* Callers whose calls of the kernel go through `lent` (NativeKernelLent).

   NativeKernelCallPoints shows that a function of a caller calls another one on
   reached stores only, for every meaning of the functions outside the caller
   that gives out no revision the counter has not passed. `lent` of the kernel
   is one (`lent_kernel_keeps`), so all of it applies here as it stands: at a
   call of define in the middle of a run, for a Context at any place, the store
   is reached, with the object lent on it too (`lent_middle_reached`), the
   premises of the statements about the call hold (`lent_middle_lendable`), and
   the revision it issues is in no object of that store
   (`lent_middle_revision_is_new`), whether the Context is lent or not. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax EvidenceReplay ContextAdmission NativeExecution NativeTypeAdmission NativeCxxSyntax
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxLogic KernelEntry
  NativeKernelProgram NativeKernelEncoding NativeObligations NativeCxxTokens NativeCxxCallPoints NativeKernelReachedTokens
  NativeKernelCallPoints NativeKernelLent NativeKernelLentPlaces NativeKernelLentCalls NativeKernelLentDefine.
From CppL Require NativeKernelAdmittedContexts NativeKernelDefinitionRefinement NativeKernelTokens.
Import ListNotations.

(* What a caller's functions call outside it. *)
Definition lent_kernel (beyond : sym) (E : platform) (m : nat) : positive -> list rv -> exec rv := lent beyond (kernel_at E m).
Section ImportedTokens.
Context {basis : token_basis}.
Lemma lent_kernel_keeps : forall beyond E m, keep_tokens (lent_kernel beyond E m).
Proof. intros beyond E m. apply lent_keeps. exact (kernel_keeps E m). Qed.

End ImportedTokens.

(* A run of a function of the caller ends on a reached store again. *)
Theorem lent_caller_reached : forall beyond E N global layout T functions f m i args d s o t, reached s ->
  token_free N global layout -> Forall (passes_below (next s)) args -> functions i = Some f ->
  caller_at E N global layout T functions (lent_kernel beyond E) m i args d s = Some o -> ends_on o t -> reached t.
Proof.
  intros beyond E N global layout T functions f m i args d s o t R Free A Fi Run End. destruct m as [|m]; cbn [caller_at] in Run.
  - unfold diverge in Run. discriminate Run.
  - rewrite Fi in Run. exact (reached_function E N global layout T (caller_at E N global layout T functions (lent_kernel beyond E) m)
      f args d s o t R Free (caller_keeps E N global layout T functions _ Free (lent_kernel_keeps beyond E) m) A Run End).
Qed.

(* A function of a caller, i, run with args on s, calls define with the
   arguments of x, on the store of x, for a Context at the place with the
   version g. As calls_define, with the kernel called through `lent`. *)
Definition calls_lent_define (beyond : sym) (x : extension) (g : option nat) (N : names) (global : string -> option value)
    (layout : sym -> option (list (sym * rty * option value))) (T : tables) (functions : positive -> option func)
    (above : nat) (i : positive) (args : list rv) (d : nat) (s : state) (k e : nat) : Prop :=
  makes_call (fun call => caller_above (host x) N global layout T functions (lent_kernel beyond (host x)) (S k) call above i args d s)
    (caller_at (host x) N global layout T functions (lent_kernel beyond (host x)) (S k)) define_point
    [RLoc (reached_by x g); definition_argument x] e (store_before x).

Theorem lent_middle_reached : forall beyond x g N global layout T functions above i args d s k e,
  tables_at (next s) N global layout -> reached s -> Forall (passes_below (next s)) args ->
  calls_lent_define beyond x g N global layout T functions above i args d s k e ->
  reached (store_before x) /\
  forall f, fetch (memory (store_before x)) (reached_by x g) = Some (under f (context_before x)) ->
    reached (store_before (loan x g f)).
Proof.
  intros beyond x g N global layout T functions above i args d s k e Free R A M.
  destruct (@reserved_call _ N global layout T functions _ (Reserved (next s)) Free
    (@lent_kernel_keeps (Reserved (next s)) _ _) (S k) above i args d s _ _ e _ (le_n _) R A M)
    as [[[Rx _] _] _].
  split; [exact Rx|]. intros f F. refine (reached_keep _ (under F_definitions (under f (context_before x))) Rx _).
  intros n C. pose proof (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ Rx)) as S.
  pose proof (NativeCxxTokens.fetch_under _ _ _ _ F S) as U.
  apply (proj2 (NativeKernelTokens.passes_below_under (next (store_before x)) (RVal (under F_definitions (under f (context_before x)))))
    (under_named _ F_definitions _ U)). exact C.
Qed.
Theorem lent_middle_lendable : forall beyond x g f N global layout T functions above i args d s k e,
  tables_at (next s) N global layout -> reached s -> Forall (passes_below (next s)) args ->
  calls_lent_define beyond x g N global layout T functions above i args d s k e ->
  define_builds (context_definitions x) ->
  fetch (memory (store_before x)) (reached_by x g) = Some (under f (context_before x)) ->
  argument_is (store_before x) (given_definition x) (definition_argument x) ->
  (forall p, definition_argument x = RMove p -> apart p (context_place x)) ->
  hosted x (context_before x) -> hosted x (given_definition x) ->
  lendable x g f.
Proof.
  intros beyond x g f N global layout T functions above i args d s k e Free R A M B F Arg Ap Hc Hd.
  destruct (lent_middle_reached beyond x g N global layout T functions above i args d s k e Free R A M) as [Rx _].
  split; [exact (reached_cells_below _ Rx)|]. split; [exact F|]. split; [exact (NativeKernelAdmittedContexts.built_admitted _ B)|].
  split; [exact Arg|]. split; [exact Ap|]. split; [exact Hc | exact Hd].
Qed.

Lemma same_revision : forall f g ds ds' r r', under f (enc_context ds r) = under g (enc_context ds' r') ->
  r = r' /\ List.length ds = List.length ds'.
Proof.
  intros f g ds ds' r r' E. unfold enc_context, under in E. injection E as _ D R. split; [exact R|].
  apply (f_equal (@List.length _)) in D. rewrite !length_map in D. exact D.
Qed.
Lemma one_more : forall (ds : list definition) d, List.length ds = List.length (ds ++ [d]) -> False.
Proof. intros ds d E. rewrite length_app in E. cbn in E. lia. Qed.
(* A plain call at any level ends as the registered statement says. *)
Lemma plain_ends : forall x k o, extendable x ->
  kernel_at (host x) k define_point [RLoc (context_place x); definition_argument x] (host_depth x) (store_before x) = Some o ->
  extends_well x (Some o).
Proof.
  intros x k o Hx Run.
  pose proof (kernel_at_level _ _ _ _ _ _ _ (Nat.max k (host_depth x)) Run (Nat.le_max_l _ _) (Nat.le_max_r _ _)) as Run'.
  destruct x as [E low deep t a path ds rev id name Ps Rt body arg].
  pose proof (NativeKernelDefinitionRefinement.source_definition_refinement
    (Extension E low (Nat.max k deep) t a path ds rev id name Ps Rt body arg) Hx) as W.
  rewrite <- Run'. exact W.
Qed.
(* The bound is independent of the caller and of where the call occurs. *)
Lemma lent_revision_bound : forall beyond x g f h k after r given revision,
  lendable x g f -> f <> F_revision ->
  lent_define beyond x g k = Some (Returned after r) ->
  fetch (memory after) (reached_by x g) = Some (under h (enc_context (context_definitions x ++ [given]) (Some revision))) ->
  (next (store_before x) <= revision)%nat.
Proof.
  intros beyond x g f h k after r given revision Hx Nf Run F.
  destruct (lent_or_plain beyond x g f Nf) as [L|(P & -> & Plain)].
  - pose proof (lent_define_refines beyond x g f k Hx L) as W. rewrite Run in W.
    destruct W as (_ & M' & _ & [(d' & revision' & _ & _ & _ & _ & F' & Le)|(e' & _ & _ & F')]); rewrite F in F'; apply some_same in F'.
    + apply same_revision in F' as (Same & _). injection Same as ->. lia.
    + unfold context_before in F'. apply same_revision in F' as (_ & Len). destruct (one_more _ _ (eq_sym Len)).
  - destruct (Plain Hx) as [Hz Is]. rewrite Is in Run. pose proof (plain_ends x k _ Hz Run) as W. rewrite P in F.
    destruct W as (_ & M' & _ & [(d' & revision' & g0 & v & g' & v' & _ & _ & _ & _ & _ & _ & F' & Le)|(e' & _ & _ & F')]); rewrite F in F'; apply some_same in F'.
    + change (enc_context (context_definitions x ++ [d']) (Some revision')) with
        (under F_definitions (enc_context (context_definitions x ++ [d']) (Some revision'))) in F'.
      apply same_revision in F' as (Same & _). injection Same as ->. lia.
    + change (context_before x) with (under F_definitions (enc_context (context_definitions x) (context_revision x))) in F'.
      apply same_revision in F' as (_ & Len). destruct (one_more _ _ (eq_sym Len)).
Qed.

Theorem lent_middle_revision_is_new : forall beyond x g f h N global layout T functions above i args d s k e after r given revision,
  tables_at (next s) N global layout -> reached s -> Forall (passes_below (next s)) args ->
  calls_lent_define beyond x g N global layout T functions above i args d s k e ->
  lendable x g f -> f <> F_revision ->
  lent_kernel beyond (host x) k define_point [RLoc (reached_by x g); definition_argument x] e (store_before x) = Some (Returned after r) ->
  fetch (memory after) (reached_by x g) = Some (under h (enc_context (context_definitions x ++ [given]) (Some revision))) ->
  forall a c, lookup a (memory (store_before x)) = Some c -> carries revision (contents c) = false.
Proof.
  intros beyond x g f h N global layout T functions above i args d s k e after r given revision Free R A M Hx Nf Run F a c La.
  destruct (lent_middle_reached beyond x g N global layout T functions above i args d s k e Free R A M) as [Rx _].
  destruct (carries revision (contents c)) eqn:C; [|reflexivity]. pose proof (reached_below _ Rx a c La revision C) as Old.
  destruct x as [E low deep t b path ds rev id name Ps Rt body arg].
  exfalso. apply (Nat.lt_irrefl revision). eapply Nat.lt_le_trans; [exact Old|].
  exact (lent_revision_bound beyond (Extension E low e t b path ds rev id name Ps Rt body arg)
    g f h k after r given revision Hx Nf Run F).
Qed.
