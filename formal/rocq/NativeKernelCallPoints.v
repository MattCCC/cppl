(* The stores in the middle of the run of a caller.

   NativeKernelReachedTokens names the stores a caller reaches between the
   functions it calls. Here is the store a function is on when it calls another
   one: it is one of those as well. So a caller that is itself a program may
   call Context::define anywhere, and what reached_extendable and
   reached_revision_is_new say of a reached store they say of that one, with
   no premise about the store or about where in the caller the call stands. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeKernelProgram NativeKernelEncoding.
From CppL Require Import NativeCxxTokens NativeCxxCallPoints NativeKernelReachedTokens.
From CppL Require NativeCxxProgramTokens NativeCxxProgramCallPoints NativeObligations NativeKernelDepth NativeKernelTokens.
Import ListNotations.

(* ------------------------------------------------------------------------ *)
(* Which stores are reached.                                                 *)

(* The objects of a store, the newest first: each is newer than the next one,
   and all are below the counter. *)
Fixpoint aged (n : nat) (objects : list nat) : Prop :=
  match objects with [] => True | a :: objects => (a < n)%nat /\ aged a objects end.
Lemma aged_later : forall objects n n', aged n objects -> (n <= n')%nat -> aged n' objects.
Proof. intros [|a objects] n n' A L; [exact I|]. destruct A as [B A]. split; [lia | exact A]. Qed.
Lemma aged_after : forall front a objects n b, aged n (front ++ a :: objects) -> In b front -> (a < b)%nat.
Proof.
  intros front. induction front as [|c front IH]; intros a objects n b A I; [destruct I|].
  cbn [app aged] in A. destruct A as [_ A]. destruct I as [->|I]; [|exact (IH a objects c b A I)].
  assert (In_below : forall l m, aged m (l ++ a :: objects) -> (a < m)%nat).
  { intros l. induction l as [|x l IHl]; intros m B; cbn [app aged] in B; [exact (proj1 B)|].
    destruct B as [B1 B2]. specialize (IHl x B2). lia. }
  exact (In_below front b A).
Qed.
Lemma aged_distinct : forall objects n, aged n objects -> NoDup objects.
Proof.
  intros objects n A.
  assert (G : forall front, aged n (front ++ objects) -> NoDup objects).
  { clear A. induction objects as [|a objects IH]; intros front A; [constructor|]. constructor.
    - intros I. apply in_split in I as [l [r ->]].
      change (front ++ a :: l ++ a :: r) with (front ++ (a :: l) ++ a :: r) in A. rewrite app_assoc in A.
      assert (I : In a (front ++ a :: l)) by (apply in_or_app; right; left; reflexivity).
      pose proof (aged_after _ _ _ _ _ A I). lia.
    - apply (IH (front ++ [a])). rewrite <- app_assoc. exact A. }
  exact (G [] A).
Qed.

Lemma reached_aged : forall s, reached s -> aged (next s) (NativeObligations.store_objects s).
Proof.
  intros s R.
  induction R as [|u v Ru IH V|u b p w M' Ru IH V As|E i args d u t r Ru IH A Run|E i args d u t e Ru IH A Run
                 |a u t Ru IH Rel|refuse N global layout T call f args d u o t Ru IH Free Calls A Run End].
  - exact I.
  - unfold NativeObligations.store_objects in *. cbn [memory next map fst aged]. split; [lia | exact IH].
  - unfold NativeObligations.store_objects in *. cbn [memory next]. rewrite (assign_objects b (memory u) p w M' As). exact IH.
  - pose proof (NativeKernelTokens.kernel_tokens_below E i args d u _ (reached_below u Ru) A Run) as (_ & L & _).
    pose proof (NativeKernelTokens.kernel_leaves_objects E i args d u _ (reached_below u Ru) A Run) as O. cbn beta iota in O.
    rewrite O. exact (aged_later _ _ _ IH L).
  - pose proof (NativeKernelTokens.kernel_tokens_below E i args d u _ (reached_below u Ru) A Run) as (_ & L).
    pose proof (NativeKernelTokens.kernel_leaves_objects E i args d u _ (reached_below u Ru) A Run) as O. cbn beta iota in O.
    rewrite O. exact (aged_later _ _ _ IH L).
  - unfold NativeObligations.store_objects in *. unfold release in Rel.
    destruct (memory u) as [|[b c] M]; [discriminate Rel|]. destruct (Nat.eqb a b); [|discriminate Rel].
    injection Rel as <-. cbn [memory next map fst aged] in *. destruct IH as [B IH]. exact (aged_later _ _ _ IH (Nat.lt_le_incl _ _ B)).
  - pose proof (function_tokens_below refuse N global layout T call f args d u o Free Calls (reached_below u Ru) A Run) as K.
    pose proof (function_leaves_objects refuse N global layout T call f args d u o Free Calls (reached_below u Ru) A Run) as O.
    destruct o as [t' r|t' e| |]; cbn [ends_on] in End; try contradiction; subst t'; cbn beta iota in K, O; rewrite O;
      refine (aged_later _ _ _ IH _); apply K.
Qed.

(* The counter moves on when an object is declared and ends. *)
Lemma reached_later_counter : forall s n, reached s -> (next s <= n)%nat -> reached (State (memory s) n).
Proof.
  intros [M m] n R L. cbn [memory next] in *. induction L as [|n L IH]; [exact R|].
  apply (reached_end n (State ((n, Cell 0 VUnit) :: M) (S n))).
  - exact (reached_keep (State M n) VUnit IH (fun k C => match Bool.diff_false_true C with end)).
  - unfold release. cbn [memory next]. rewrite Nat.eqb_refl. reflexivity.
Qed.
Lemma reached_blank : forall objects n, aged n objects -> reached (State (map (fun a => (a, Cell 0 VUnit)) objects) n).
Proof.
  intros objects. induction objects as [|a objects IH]; intros n A.
  - exact (reached_later_counter (State [] 0) n reached_start (Nat.le_0_l n)).
  - destruct A as [L A].
    refine (reached_later_counter (State _ (S a)) n _ L).
    exact (reached_keep _ VUnit (IH a A) (fun k C => match Bool.diff_false_true C with end)).
Qed.

(* An object somewhere in the store, assigned to as a whole. *)
Lemma assign_object : forall b front a c back w, ~ In a (map fst front) ->
  assign b (front ++ (a, c) :: back) (at_cell a) w =
    Some (front ++ (a, Cell (if b then S (generation c) else generation c) w) :: back).
Proof.
  intros b front a c back w N.
  assert (L : lookup a (front ++ (a, c) :: back) = Some c).
  { induction front as [|[x y] front IH]; cbn [app lookup]; [rewrite Nat.eqb_refl; reflexivity|].
    destruct (Nat.eqb_spec a x) as [->|_]; [destruct (N (or_introl eq_refl)) | exact (IH (fun I => N (or_intror I)))]. }
  assert (U : forall c', update a c' (front ++ (a, c) :: back) = front ++ (a, c') :: back).
  { intros c'. clear L. induction front as [|[x y] front IH]; cbn [app update]; [rewrite Nat.eqb_refl; reflexivity|].
    destruct (Nat.eqb_spec a x) as [->|_]; [destruct (N (or_introl eq_refl))|].
    rewrite (IH (fun I => N (or_intror I))). reflexivity. }
  unfold assign. cbn [at_cell root path version]. rewrite L. cbn [current version path_set]. rewrite U. reflexivity.
Qed.
Lemma reached_object : forall g front a back n v w, ~ In a (map fst front) ->
  (forall k, NativeObligations.carries k v = true -> (k < n)%nat) ->
  reached (State (front ++ (a, Cell 0 w) :: back) n) -> reached (State (front ++ (a, Cell g v) :: back) n).
Proof.
  intros g front a back n v w N V R. induction g as [|g IH].
  - exact (reached_assign _ false (at_cell a) v _ R V (assign_object false front a (Cell 0 w) back v N)).
  - exact (reached_assign _ true (at_cell a) v _ IH V (assign_object true front a (Cell g v) back v N)).
Qed.
Lemma reached_objects : forall back front n, aged n (map fst (front ++ back)) ->
  (forall a c, In (a, c) back -> forall k, NativeObligations.carries k (contents c) = true -> (k < n)%nat) ->
  reached (State (front ++ map (fun a => (a, Cell 0 VUnit)) (map fst back)) n) -> reached (State (front ++ back) n).
Proof.
  intros back. induction back as [|[a [g v]] back IH]; intros front n A V R; [exact R|].
  cbn [map fst] in R. change (front ++ (a, Cell g v) :: back) with (front ++ [(a, Cell g v)] ++ back). rewrite app_assoc.
  apply IH.
  - rewrite <- app_assoc. exact A.
  - intros b c I. exact (V b c (or_intror I)).
  - rewrite <- app_assoc. cbn [app]. apply (reached_object g front a _ n v VUnit); [|exact (V a _ (or_introl eq_refl)) | exact R].
    intros I. rewrite map_app in A. cbn [map fst] in A. pose proof (aged_after _ _ _ _ _ A I). lia.
Qed.
Lemma lookup_object : forall M a c, NoDup (map fst M) -> In (a, c) M -> lookup a M = Some c.
Proof.
  intros M a c. induction M as [|[b e] M IH]; intros N I; [destruct I|]. cbn [map fst] in N. apply NoDup_cons_iff in N as [Nb N].
  cbn [lookup]. destruct (Nat.eqb_spec a b) as [->|D].
  - destruct I as [E|I]; [injection E as <-; reflexivity|]. destruct (Nb (in_map fst M (b, c) I)).
  - destruct I as [E|I]; [injection E as -> _; destruct (D eq_refl) | exact (IH N I)].
Qed.

(* The reached stores are those whose tokens are below the counter and whose
   objects lie in the order of their age. *)
Theorem reached_iff : forall s,
  reached s <-> NativeObligations.tokens_below s /\ aged (next s) (NativeObligations.store_objects s).
Proof.
  intros s. split; [intros R; exact (conj (reached_below s R) (reached_aged s R))|].
  intros [B A]. destruct s as [M n]. unfold NativeObligations.store_objects in A. cbn [memory next] in A.
  apply (reached_objects M [] n A).
  - intros a c I. exact (B a c (lookup_object M a c (aged_distinct _ _ A) I)).
  - exact (reached_blank _ n A).
Qed.

(* No run leaves them. *)
Lemma reached_stores : forall n, kept_stores (fun s => reached s /\ (n <= next s)%nat).
Proof.
  intros n. constructor.
  - intros s [R _]. exact (proj1 (NativeKernelTokens.tokens_below_under s) (reached_below s R)).
  - intros s t [R Ln] (St & L & F). split; [|lia]. apply reached_iff. split; [exact (proj2 (NativeKernelTokens.tokens_below_under t) St)|].
    rewrite (NativeKernelTokens.frame_objects s t F). exact (aged_later _ _ _ (reached_aged s R) L).
  - intros s v [R Ln] V. split; [|cbn [next]; lia].
    exact (reached_keep s v R (proj2 (NativeKernelTokens.passes_below_under (next s) (RVal v)) V)).
Qed.

Section ImportedTokens.
Context {basis : token_basis}.
Local Open Scope nat_scope.
Lemma state_at_clock : forall s, initial_tokens basis <= next s ->
  (state_under s <-> @state_under no_imports s).
Proof.
  intros s L. unfold state_under, heap_under, value_under. rewrite (Nat.max_r _ _ L). reflexivity.
Qed.

Lemma arguments_at_clock : forall n args, initial_tokens basis <= n ->
  (rvs_under n args <-> @rvs_under no_imports n args).
Proof.
  intros n args L. unfold rvs_under. rewrite !Forall_forall. split; intro H;
    intros [v|p|p] Present; specialize (H _ Present); try exact I;
    cbn [rv_under] in *; unfold value_under in *; rewrite (Nat.max_r _ _ L) in *; exact H.
Qed.

Lemma stores_at_clock : forall n, initial_tokens basis <= n ->
  kept_stores (fun s => reached s /\ n <= next s).
Proof.
  intros n Bound. pose proof (reached_stores n) as Stores. constructor.
  - intros s [R L]. apply (proj2 (state_at_clock s ltac:(lia))).
    exact (kept_under _ Stores _ (conj R L)).
  - intros s t [R L] [St [Clock Same]]. apply (kept_on _ Stores _ _ (conj R L)).
    exact (conj (proj1 (state_at_clock t ltac:(lia)) St) (conj Clock Same)).
  - intros s v [R L] V. apply (kept_cell _ Stores _ _ (conj R L)).
    unfold value_under in V. now rewrite (Nat.max_r _ _ (Nat.le_trans _ _ _ Bound L)) in V.
Qed.
End ImportedTokens.

(* ------------------------------------------------------------------------ *)
(* The calls in a run.                                                       *)

Lemma passed_under : forall n args, Forall (NativeObligations.passes_below n) args <-> rvs_under n args.
Proof. intros n args. split; intros H; (eapply Forall_impl; [|exact H]); intros r; apply NativeKernelTokens.passes_below_under. Qed.

(* A function of a program, run from a reached store on arguments that carry
   only tokens below the counter: each call it makes, wherever in its run, is
   on a reached store, with such arguments, and the counter has not gone back.
   The program is any one whose tables carry no token, and what it calls are
   functions that keep the tokens, as reached_function asks. *)
Theorem function_calls_reached : forall refuse N global layout T call f args d s i bs e t,
  token_free N global layout -> keep_tokens call -> reached s -> Forall (NativeObligations.passes_below (next s)) args ->
  makes_call (fun call => run_function N global layout refuse T call f args d s) call i bs e t ->
  reached t /\ (next s <= next t)%nat /\ Forall (NativeObligations.passes_below (next t)) bs.
Proof.
  intros refuse N global layout T call f args d s i bs e t (Fl & Fg & Fe) Kc R A M.
  destruct (NativeCxxProgramCallPoints.run_function_makes_call refuse N global layout T call Kc Fl Fg Fe _ (reached_stores (next s))
    f args d s (conj R (le_n _)) (proj1 (passed_under _ _) A) i bs e t M) as [[[Rt L] B] _].
  split; [exact Rt|]. split; [exact L | exact (proj2 (passed_under _ _) B)].
Qed.

(* A caller whose functions call one another and functions outside it, as
   caller_at runs them: each call one level less deep than the function that
   makes it. *)
Section Caller.
Variable refuse : platform.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable functions : positive -> option func.
Variable outside : nat -> positive -> list rv -> exec rv.
Hypothesis free : token_free N global layout.
Hypothesis kept_outside : forall m, keep_tokens (outside m).
Local Abbreviation caller := (caller_at refuse N global layout T functions outside).

(* The caller above the level k, with `call` in the place of all that is called
   at this level: a function of the caller or one outside it. *)
Fixpoint caller_above (k : nat) (call : positive -> list rv -> exec rv) (above : nat) : positive -> list rv -> exec rv :=
  match above with
  | O => call
  | S above => fun i args =>
      match functions i with
      | Some f => run_function N global layout refuse T (caller_above k call above) f args
      | None => outside (above + k) i args
      end
  end.
(* With what is called there it is the caller itself. *)
Lemma caller_above_level : forall k above, caller_above k (caller k) above = caller (above + k).
Proof.
  intros k above. induction above as [|above IH]; [reflexivity|]. cbn [caller_above Nat.add]. rewrite IH. reflexivity.
Qed.
Section ImportedTokens.
Context {basis : token_basis}.
Hypothesis Tables : tables_covered N global layout.
Hypothesis Outside : forall m, keep_tokens (outside m).
Lemma caller_only_calls : forall G k, kept_stores G -> forall above i args n, rvs_under n args ->
  only_calls G n (fun call => caller_above k call above i args).
Proof.
  intros G k Gk above i args n A here h c c' Kc Ac. destruct Tables as (Fl & Fg & Fe).
  assert (Ka : forall a, keep_tokens (caller_above k c a)).
  { intros a. induction a as [|a IH]; [exact Kc|]. intros j m bs B. cbn [caller_above].
    destruct (functions j) as [f|]; [|exact (Outside (a + k) j m bs B)].
    apply NativeCxxProgramTokens.run_function_keeps; [exact IH | exact Fl | exact Fg | exact Fe | exact B]. }
  revert i args n A. induction above as [|above IH]; intros i args n A; [exact (Ac i n args A)|]. cbn [caller_above].
  destruct (functions i) as [f|]; [|apply runs_refl].
  apply NativeCxxProgramCallPoints.run_function_runs; [exact Gk | exact (Ka above) | | exact Fl | exact Fg | exact Fe | exact A].
  intros j m bs B. exact (IH j bs m B).
Qed.
Lemma reserved_call : forall k above i args d s j bs e t,
  (initial_tokens basis <= next s)%nat -> reached s -> Forall (NativeObligations.passes_below (next s)) args ->
  makes_call (fun call => caller_above k call above i args d s) (caller k) j bs e t ->
  ((reached t /\ (next s <= next t)%nat) /\ rvs_under (next t) bs) /\
  forall h, caller_above k (answering (caller k) j bs e t (halted h)) above i args d s = halted h.
Proof.
  intros k above i args d s j bs e t Bound R A M.
  pose proof (proj2 (arguments_at_clock _ _ Bound) (proj1 (passed_under _ _) A)) as Args.
  exact (made_call _ rv (next s) _ (caller_only_calls _ k (stores_at_clock _ Bound) above i args _ Args)
    (caller k) (caller_keeps refuse N global layout T functions outside Tables Outside k) j bs e t d s (le_n _) (conj R (le_n _)) M).
Qed.
End ImportedTokens.

Lemma caller_made_call : forall k above i args d s j bs e t,
  reached s -> Forall (NativeObligations.passes_below (next s)) args ->
  makes_call (fun call => caller_above k call above i args d s) (caller k) j bs e t ->
  ((reached t /\ (next s <= next t)%nat) /\ rvs_under (next t) bs) /\
  forall h, caller_above k (answering (caller k) j bs e t (halted h)) above i args d s = halted h.
Proof.
  intros k above i args d s j bs e t. exact (@reserved_call no_imports free kept_outside
    k above i args d s j bs e t (Nat.le_0_l _)).
Qed.

(* Each call in the run of the caller, at any level, is on a reached store: one
   of its functions calls another one there, or a function outside, wherever
   it stands and however the run goes on or ends. *)
Theorem caller_calls_reached : forall k above i args d s j bs e t,
  reached s -> Forall (NativeObligations.passes_below (next s)) args ->
  makes_call (fun call => caller_above k call above i args d s) (caller k) j bs e t ->
  reached t /\ (next s <= next t)%nat /\ Forall (NativeObligations.passes_below (next t)) bs.
Proof.
  intros k above i args d s j bs e t R A M. destruct (caller_made_call k above i args d s j bs e t R A M) as [[[Rt L] B] _].
  split; [exact Rt|]. split; [exact L | exact (proj2 (passed_under _ _) B)].
Qed.
(* And the caller halts where that call halts. So one run refutes a call that
   is not made: the one in which it halts and the caller goes on. *)
Theorem caller_call_halts : forall k above i args d s j bs e t,
  reached s -> Forall (NativeObligations.passes_below (next s)) args ->
  makes_call (fun call => caller_above k call above i args d s) (caller k) j bs e t ->
  forall h, caller_above k (answering (caller k) j bs e t (halted h)) above i args d s = halted h.
Proof. intros k above i args d s j bs e t R A M. exact (proj2 (caller_made_call k above i args d s j bs e t R A M)). Qed.
End Caller.

(* ------------------------------------------------------------------------ *)
(* The calls of define.                                                      *)

(* The kernel's own tables and functions are as these theorems ask, so a
   caller may be written with them. *)
Lemma kernel_token_free : token_free kernel_names kernel_global kernel_layout.
Proof.
  exact (conj NativeKernelTokens.kernel_layout_free
    (conj NativeKernelTokens.kernel_global_free NativeKernelTokens.kernel_enumerators_free)).
Qed.
(* What a function of the kernel answers at a level is its answer wherever the
   evaluator follows it at least as deep. *)
Lemma kernel_at_level : forall E k i args e s o d, kernel_at E k i args e s = Some o -> (k <= d)%nat -> (e <= d)%nat ->
  kernel E i args d s = Some o.
Proof.
  intros E k i args e s o d Run Lk Le.
  pose proof (NativeKernelDepth.kernel_at_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) e d Le k d i args Lk s) as F.
  rewrite Run in F. unfold kernel. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.

(* The call of define that x describes, on its store, for its Context and with
   its argument, is one in the run of a caller of the kernel: the caller runs
   its function i from s, `above` levels above that call, and define runs at
   the level k and the depth e. The platform is the one of x. The depth of x
   is not read. *)
Definition calls_define (x : NativeObligations.extension) (N : names) (global : string -> option value)
    (layout : sym -> option (list (sym * rty * option value))) (T : tables) (functions : positive -> option func)
    (above : nat) (i : positive) (args : list rv) (d : nat) (s : state) (k e : nat) : Prop :=
  let E := NativeObligations.host x in
  makes_call (fun call => caller_above E N global layout T functions (kernel_at E) (S k) call above i args d s)
    (caller_at E N global layout T functions (kernel_at E) (S k)) NativeObligations.define_point
    [RLoc (NativeObligations.context_place x); NativeObligations.definition_argument x] e (NativeObligations.store_before x).

(* So define is called on a reached store in the middle of the run too. *)
Theorem middle_reached : forall x N global layout T functions above i args d s k e,
  tables_at (next s) N global layout -> reached s -> Forall (NativeObligations.passes_below (next s)) args ->
  calls_define x N global layout T functions above i args d s k e -> reached (NativeObligations.store_before x).
Proof.
  intros x N global layout T functions above i args d s k e Free R A M.
  destruct (@reserved_call _ N global layout T functions _ (Reserved (next s)) Free
    (@kernel_keeps (Reserved (next s)) _) (S k) above i args d s _ _ e _ (le_n _) R A M)
    as [[[Rx _] _] _]. exact Rx.
Qed.
(* Hence a call of define is extendable there as it is between two runs... *)
Corollary middle_extendable : forall x N global layout T functions above i args d s k e,
  tables_at (next s) N global layout -> reached s -> Forall (NativeObligations.passes_below (next s)) args ->
  calls_define x N global layout T functions above i args d s k e ->
  NativeObligations.define_builds (NativeObligations.context_definitions x) ->
  fetch (memory (NativeObligations.store_before x)) (NativeObligations.context_place x) =
    Some (NativeObligations.context_before x) ->
  NativeObligations.argument_is (NativeObligations.store_before x) (NativeObligations.given_definition x)
    (NativeObligations.definition_argument x) ->
  (forall p, NativeObligations.definition_argument x = RMove p ->
    NativeObligations.apart p (NativeObligations.context_place x)) ->
  NativeObligations.hosted x (NativeObligations.context_before x) ->
  NativeObligations.hosted x (NativeObligations.given_definition x) ->
  NativeObligations.extendable x.
Proof.
  intros x N global layout T functions above i args d s k e Free R A M.
  exact (reached_extendable x (middle_reached x N global layout T functions above i args d s k e Free R A M)).
Qed.
(* ... and the revision it issues is carried by no object of the store it was
   called on, also by none that the caller made or wrote in the same run. *)
Corollary middle_revision_is_new : forall x N global layout T functions above i args d s k e after r given revision,
  tables_at (next s) N global layout -> reached s -> Forall (NativeObligations.passes_below (next s)) args ->
  calls_define x N global layout T functions above i args d s k e -> NativeObligations.extendable x ->
  kernel_at (NativeObligations.host x) k NativeObligations.define_point
    [RLoc (NativeObligations.context_place x); NativeObligations.definition_argument x] e (NativeObligations.store_before x) =
    Some (Returned after r) ->
  fetch (memory after) (NativeObligations.context_place x) =
    Some (enc_context (NativeObligations.context_definitions x ++ [given]) (Some revision)) ->
  forall a c, lookup a (memory (NativeObligations.store_before x)) = Some c ->
  NativeObligations.carries revision (contents c) = false.
Proof.
  intros x N global layout T functions above i args d s k e after r given revision Free R A M Hx Run.
  pose proof (middle_reached x N global layout T functions above i args d s k e Free R A M) as Rx.
  destruct x as [E low deep t a path ds rev id name Ps Rt body arg].
  exact (reached_revision_is_new (NativeObligations.Extension E low (Nat.max k e) t a path ds rev id name Ps Rt body arg)
    after r given revision Hx Rx (kernel_at_level E k _ _ e t _ (Nat.max k e) Run (Nat.le_max_l k e) (Nat.le_max_r k e))).
Qed.
