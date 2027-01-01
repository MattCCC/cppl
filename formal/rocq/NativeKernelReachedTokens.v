(* The stores a caller reaches from the start of the machine by the steps
   followed here. On each of them the revision Context::define issues is
   carried by no object, and the cells are below the counter: so a call of
   define there is extendable when the Context holds definitions that define
   built, and nothing is assumed of the store. The steps are: declaring an
   object, assigning to one, the end of the newest one, calling a function of
   the kernel, and running a function of a program, on either way out.
   No registered statement rests on this module: it
   says which stores meet the store premises of
   NativeObligations.revision_is_new and of NativeObligations.extendable
   without being told so. *)
From Stdlib Require Import String List ZArith Bool Arith Lia FMapPositive.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeKernelProgram NativeKernelEncoding.
From CppL Require Import NativeCxxTokens.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeCxxProgramTokens NativeObligations NativeKernelTokens
  NativeKernelAdmittedContexts NativeKernelDefinitionWitnesses.
Import ListNotations.

(* A caller can read tokens from field initializers, globals and
   enumerators. Its reservation covers every such token. At zero this
   is the original token-free case. *)
Definition tables_covered {basis : token_basis} (N : names) (global : string -> option value)
    (layout : sym -> option (list (sym * rty * option value))) : Prop :=
  layout_free layout /\ (forall x v, global x = Some v -> value_under 0 v) /\
  (forall x v, look (nm_enumerators N) x = Some v -> value_under 0 v).
Definition tables_at n := @tables_covered (Reserved n).
Definition token_free := tables_at 0.

Lemma tables_later : forall n m N global layout, (n <= m)%nat ->
  tables_at n N global layout -> tables_at m N global layout.
Proof.
  intros n m N global layout Up (L & G & E).
  assert (lift_value : forall v, @value_under (Reserved n) 0 v -> @value_under (Reserved m) 0 v).
  { intros v V k K. specialize (V k K). cbn [initial_tokens] in *. lia. }
  split; [|split; intros x v Get; apply lift_value; eauto].
  intros c fs Get. eapply Forall_impl; [|exact (L c fs Get)].
  intros [[f t] [v|]]; [exact (lift_value v)|auto].
Qed.

(* A program can reserve its finite tables at entry. Include defaults
   from every field, including rows hidden by an earlier lookup. *)
Definition table_values (N : names) (gs : dictionary value)
    (layouts : list (sym * list (sym * rty * option value))) : list value :=
  (map snd (PositiveMap.elements gs) ++ map snd (PositiveMap.elements (nm_enumerators N)) ++
   flat_map (fun row => flat_map (fun field => match snd field with
     | Some v => [v] | None => [] end) (snd row)) layouts)%list.

Lemma listed_tables : forall n N gs layouts,
  values_under n (table_values N gs layouts) ->
  tables_at n N (look gs) (fun c => table_lookup c layouts).
Proof.
  intros n N gs layouts Values.
  assert (held : forall v, In v (table_values N gs layouts) -> @value_under (Reserved n) 0 v).
  { intros v Member k K. cbn [initial_tokens]. rewrite Nat.max_0_r.
    exact (proj1 (Forall_forall _ _) Values v Member k K). }
  split; [|split].
  - intros c fs Get. apply Forall_forall. intros [[f t] [v|]] Member; [|exact I].
    apply held. unfold table_values. apply in_or_app; right. apply in_or_app; right.
    apply in_flat_map. exists (c, fs). split; [exact (NativeKernelTokens.table_lookup_in _ _ _ _ Get)|].
    apply in_flat_map. exists (f, t, Some v). split; [exact Member|now left].
  - intros x v Get. apply held. unfold table_values. apply in_or_app; left.
    exact (in_map snd _ _ (NativeKernelTokens.look_in _ _ _ _ Get)).
  - intros x v Get. apply held. unfold table_values. apply in_or_app; right. apply in_or_app; left.
    exact (in_map snd _ _ (NativeKernelTokens.look_in _ _ _ _ Get)).
Qed.

Definition keep_tokens {basis : token_basis} (call : positive -> list rv -> exec rv) : Prop :=
  forall i n args, rvs_under n args -> keeps_from n rv_under (call i args).
(* The store a run ends on, when it returns and when it raises. *)
Definition ends_on {A} (o : outcome state A) (t : state) : Prop :=
  match o with Returned u _ | Raised u _ => u = t | Undefined | Terminated => False end.

(* From the start of the machine, by five steps. An object is declared to
   hold a value whose tokens are below the counter, as with_cell does. A value
   whose tokens are below the counter is assigned to a place. A function of
   the kernel is called with arguments that carry only such tokens, and
   returns or raises. The newest object ends, as it does where with_cell
   leaves it. A function of a program is run to its end on arguments that
   carry only such tokens, and returns or raises: of any program whose tables
   carry no token, the functions it calls being ones that keep the tokens, as
   its own and the kernel's are (caller_keeps). What a function returned is
   such a value, and so is one that carries no token. The store on which a
   function calls another one in the middle of its run is among these as well
   and needs no step of its own: NativeKernelCallPoints. *)
Inductive reached : state -> Prop :=
| reached_start : reached (State [] 0)
| reached_keep : forall s v, reached s -> (forall k, NativeObligations.carries k v = true -> (k < next s)%nat) ->
    reached (State ((next s, Cell 0 v) :: memory s) (Datatypes.S (next s)))
| reached_assign : forall s b p w M', reached s -> (forall k, NativeObligations.carries k w = true -> (k < next s)%nat) ->
    assign b (memory s) p w = Some M' -> reached (State M' (next s))
| reached_call : forall E i args d s t r, reached s -> Forall (NativeObligations.passes_below (next s)) args ->
    kernel E i args d s = Some (Returned t r) -> reached t
| reached_raise : forall E i args d s t e, reached s -> Forall (NativeObligations.passes_below (next s)) args ->
    kernel E i args d s = Some (Raised t e) -> reached t
| reached_end : forall a s t, reached s -> release a s = Some t -> reached t
| reached_function : forall refuse N global layout T call f args d s o t, reached s ->
    token_free N global layout -> keep_tokens call ->
    Forall (NativeObligations.passes_below (next s)) args ->
    run_function N global layout refuse T call f args d s = Some o -> ends_on o t -> reached t.

(* A cell of a memory is one of its objects, and each object has a cell. *)
Lemma lookup_root : forall a (M : list (nat * cell)) c, lookup a M = Some c -> In a (map fst M).
Proof.
  intros a M. induction M as [|[b e] M IH]; intros c H.
  - discriminate H.
  - cbn [lookup] in H. cbn [map fst]. destruct (Nat.eqb_spec a b) as [->|N].
    + left. reflexivity.
    + right. exact (IH c H).
Qed.
Lemma root_lookup : forall a (M : list (nat * cell)), In a (map fst M) -> exists c, lookup a M = Some c.
Proof.
  intros a M. induction M as [|[b e] M IH]; intros I.
  - destruct I.
  - cbn [lookup]. destruct (Nat.eqb_spec a b) as [->|N].
    + exists e. reflexivity.
    + cbn [map fst] in I. destruct I as [I|I]; [congruence|]. exact (IH I).
Qed.
(* A memory with the objects of one whose cells are below a counter. *)
Lemma below_objects : forall n n' (M M' : list (nat * cell)),
  NativeCxxLogic.below n M -> map fst M' = map fst M -> (n <= n')%nat -> NativeCxxLogic.below n' M'.
Proof.
  intros n n' M M' B E L a c H.
  pose proof (lookup_root a M' c H) as I. rewrite E in I.
  destruct (root_lookup a M I) as [c' H'].
  specialize (B a c' H'). lia.
Qed.
Lemma assign_below : forall n b (M : list (nat * cell)) p w M',
  NativeCxxLogic.below n M -> assign b M p w = Some M' -> NativeCxxLogic.below n M'.
Proof.
  intros n b M p w M' B E. unfold assign in E. destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (path_set (path p) w (contents c)) as [v|]; [|discriminate].
  injection E as <-. apply NativeCxxHeapLogic.below_update. exact B.
Qed.
(* An assignment leaves the objects of a memory, each where it was. *)
Lemma update_objects : forall a c (M : list (nat * cell)), map fst (update a c M) = map fst M.
Proof.
  intros a c M. induction M as [|[b e] M IH]; [reflexivity|].
  cbn [update]. destruct (Nat.eqb a b); cbn [map fst]; [reflexivity | rewrite IH; reflexivity].
Qed.
Lemma assign_objects : forall b (M : list (nat * cell)) p w M', assign b M p w = Some M' -> map fst M' = map fst M.
Proof.
  intros b M p w M' E. unfold assign in E. destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (path_set (path p) w (contents c)) as [v|]; [|discriminate].
  injection E as <-. apply update_objects.
Qed.

(* A function of a program whose tables carry no token, calling functions
   that keep the tokens, keeps them as a function of the kernel does and
   leaves the objects it was called with: what
   NativeObligations.tokens_stay_below and calls_leave_objects say of the
   kernel, of every such program. *)
Lemma function_kept : forall refuse N global layout T call f args d s o,
  token_free N global layout -> keep_tokens call ->
  NativeObligations.tokens_below s -> Forall (NativeObligations.passes_below (next s)) args ->
  run_function N global layout refuse T call f args d s = Some o -> kept rv_under s o.
Proof.
  intros refuse N global layout T call f args d s o (Fl & Fg & Fe) Kc Hs A Run.
  apply NativeKernelTokens.tokens_below_under in Hs.
  assert (A' : rvs_under (next s) args).
  { unfold rvs_under. eapply Forall_impl; [|exact A]. intros r H. apply NativeKernelTokens.passes_below_under. exact H. }
  assert (K : keeps_from (next s) rv_under (run_function N global layout refuse T call f args)).
  { apply NativeCxxProgramTokens.run_function_keeps; [exact Kc | exact Fl | exact Fg | exact Fe | exact A']. }
  exact (K d s o (le_n _) Hs Run).
Qed.
Theorem function_tokens_below : forall refuse N global layout T call f args d s o,
  token_free N global layout -> keep_tokens call ->
  NativeObligations.tokens_below s -> Forall (NativeObligations.passes_below (next s)) args ->
  run_function N global layout refuse T call f args d s = Some o ->
  match o with
  | Returned t r => NativeObligations.tokens_below t /\ (next s <= next t)%nat /\ NativeObligations.passes_below (next t) r
  | Raised t _ => NativeObligations.tokens_below t /\ (next s <= next t)%nat
  | Undefined | Terminated => True
  end.
Proof.
  intros refuse N global layout T call f args d s o Free Calls Hs A Run.
  pose proof (function_kept refuse N global layout T call f args d s o Free Calls Hs A Run) as K.
  destruct o as [t r|t e| |]; cbn [kept] in K; try exact I.
  - destruct K as [(St & Ln & _) R]. split; [apply NativeKernelTokens.tokens_below_under; exact St|].
    split; [exact Ln|]. apply NativeKernelTokens.passes_below_under. exact R.
  - destruct K as (St & Ln & _). split; [apply NativeKernelTokens.tokens_below_under; exact St | exact Ln].
Qed.
Theorem function_leaves_objects : forall refuse N global layout T call f args d s o,
  token_free N global layout -> keep_tokens call ->
  NativeObligations.tokens_below s -> Forall (NativeObligations.passes_below (next s)) args ->
  run_function N global layout refuse T call f args d s = Some o ->
  match o with
  | Returned t _ => NativeObligations.store_objects t = NativeObligations.store_objects s
  | Raised t _ => NativeObligations.store_objects t = NativeObligations.store_objects s
  | Undefined | Terminated => True
  end.
Proof.
  intros refuse N global layout T call f args d s o Free Calls Hs A Run.
  pose proof (function_kept refuse N global layout T call f args d s o Free Calls Hs A Run) as K.
  destruct o as [t r|t e| |]; cbn [kept] in K; try exact I.
  - destruct K as [(_ & _ & F) _]. exact (NativeKernelTokens.frame_objects s t F).
  - destruct K as (_ & _ & F). exact (NativeKernelTokens.frame_objects s t F).
Qed.

(* What every step keeps, together: the tokens of the objects are below the
   counter, the objects are below it, and no two of them are one. The last is
   what the end of an object needs: a memory may hold a cell that a newer one
   of its address hides, and no such cell is in a reached store, so the end
   of the newest object shows none. *)
Lemma reached_kept : forall s, reached s ->
  NativeObligations.tokens_below s /\ NativeCxxLogic.below (next s) (memory s) /\ NoDup (map fst (memory s)).
Proof.
  intros s R.
  induction R as [|u v Ru IH V|u b p w M' Ru IH V As|E i args d u t r Ru IH A Run|E i args d u t e Ru IH A Run
                 |a u t Ru IH Rel|refuse N global layout T call f args d u o t Ru IH Free Calls A Run End];
    try destruct IH as (Tk & Bl & Nd).
  - split; [exact NativeKernelTokens.start_tokens_below|]. split; [exact (NativeCxxLogic.below_nil 0) | constructor].
  - split; [|split].
    + unfold NativeObligations.tokens_below. cbn [memory next]. intros a c L k C. cbn [lookup] in L.
      destruct (Nat.eqb a (next u)).
      * injection L as <-. cbn [contents] in C. specialize (V k C). lia.
      * specialize (Tk a c L k C). lia.
    + cbn [memory next]. apply NativeCxxLogic.below_cons; [|lia].
      apply (NativeCxxLogic.below_later (next u)); [exact Bl | lia].
    + cbn [memory map fst]. constructor; [|exact Nd]. intros I. destruct (root_lookup _ _ I) as [c L].
      specialize (Bl _ _ L). lia.
  - split; [|split].
    + apply (proj2 (NativeKernelTokens.tokens_below_under (State M' (next u)))).
      change (heap_under (next u) M').
      apply (heap_assign (next u) b (memory u) p w M' As).
      * exact (proj1 (NativeKernelTokens.tokens_below_under u) Tk).
      * exact (proj1 (NativeKernelTokens.passes_below_under (next u) (RVal w)) V).
    + cbn [memory next]. exact (assign_below (next u) b (memory u) p w M' Bl As).
    + cbn [memory]. rewrite (assign_objects b (memory u) p w M' As). exact Nd.
  - pose proof (NativeKernelTokens.kernel_tokens_below E i args d u (Returned t r) Tk A Run) as K. cbn beta iota in K.
    pose proof (NativeKernelTokens.kernel_leaves_objects E i args d u (Returned t r) Tk A Run) as O. cbn beta iota in O.
    destruct K as (Below & Ln & _). split; [exact Below|].
    split; [exact (below_objects (next u) (next t) (memory u) (memory t) Bl O Ln)|].
    unfold NativeObligations.store_objects in O. rewrite O. exact Nd.
  - pose proof (NativeKernelTokens.kernel_tokens_below E i args d u (Raised t e) Tk A Run) as K. cbn beta iota in K.
    pose proof (NativeKernelTokens.kernel_leaves_objects E i args d u (Raised t e) Tk A Run) as O. cbn beta iota in O.
    destruct K as (Below & Ln). split; [exact Below|].
    split; [exact (below_objects (next u) (next t) (memory u) (memory t) Bl O Ln)|].
    unfold NativeObligations.store_objects in O. rewrite O. exact Nd.
  - unfold NativeObligations.tokens_below in Tk. unfold release in Rel.
    destruct (memory u) as [|[b c] M] eqn:Mu; [discriminate Rel|].
    destruct (Nat.eqb a b); [|discriminate Rel]. injection Rel as <-.
    cbn [map fst] in Nd. apply NoDup_cons_iff in Nd as [Nb Nd].
    assert (Up : forall x e, lookup x M = Some e -> lookup x ((b, c) :: M) = Some e).
    { intros x e L. cbn [lookup]. destruct (Nat.eqb_spec x b) as [->|_]; [|exact L].
      exfalso. exact (Nb (lookup_root _ _ _ L)). }
    split; [|split].
    + unfold NativeObligations.tokens_below. cbn [memory next]. intros x e L k C. exact (Tk x e (Up x e L) k C).
    + cbn [memory next]. intros x e L. exact (Bl x e (Up x e L)).
    + exact Nd.
  - pose proof (function_tokens_below refuse N global layout T call f args d u o Free Calls Tk A Run) as K.
    pose proof (function_leaves_objects refuse N global layout T call f args d u o Free Calls Tk A Run) as O.
    destruct o as [t' r|t' e| |]; cbn [ends_on] in End; try contradiction; subst t'; cbn beta iota in K, O.
    + destruct K as (Below & Ln & _). split; [exact Below|].
      split; [exact (below_objects (next u) (next t) (memory u) (memory t) Bl O Ln)|].
      unfold NativeObligations.store_objects in O. rewrite O. exact Nd.
    + destruct K as (Below & Ln). split; [exact Below|].
      split; [exact (below_objects (next u) (next t) (memory u) (memory t) Bl O Ln)|].
      unfold NativeObligations.store_objects in O. rewrite O. exact Nd.
Qed.

Theorem reached_below : forall s, reached s -> NativeObligations.tokens_below s.
Proof. intros s R. exact (proj1 (reached_kept s R)). Qed.

(* The cells of a reached store are below its counter: a function of the
   kernel ends with the objects it was called with and a counter no lower. *)
Theorem reached_cells_below : forall s, reached s -> NativeCxxLogic.below (next s) (memory s).
Proof. intros s R. exact (proj1 (proj2 (reached_kept s R))). Qed.

(* No two objects of a reached store are one. *)
Theorem reached_distinct : forall s, reached s -> NoDup (map fst (memory s)).
Proof. intros s R. exact (proj2 (proj2 (reached_kept s R))). Qed.

(* The functions of a caller: each by its number, the calls within it one
   level less deep, as the kernel's are run, and a number it does not define
   called outside it. They keep the tokens at every depth when what they call
   outside does, and the functions of the kernel do. So what reached_function
   asks of the calls is met by a caller whose functions call one another and
   the kernel, and a run of one of them is a step. *)
Fixpoint caller_at (refuse : platform) (N : names) (global : string -> option value)
    (layout : sym -> option (list (sym * rty * option value))) (T : tables) (functions : positive -> option func)
    (outside : nat -> positive -> list rv -> exec rv) (depth : nat) (i : positive) (args : list rv) : exec rv :=
  match depth with
  | O => diverge
  | S depth =>
      match functions i with
      | Some f => run_function N global layout refuse T (caller_at refuse N global layout T functions outside depth) f args
      | None => outside depth i args
      end
  end.
Section ImportedTokens.
Context {basis : token_basis}.
Lemma caller_keeps : forall refuse N global layout T functions outside,
  tables_covered N global layout -> (forall m, keep_tokens (outside m)) ->
  forall m, keep_tokens (caller_at refuse N global layout T functions outside m).
Proof.
  intros refuse N global layout T functions outside (Fl & Fg & Fe) Out m.
  induction m as [|m IH]; intros i n args A; cbn [caller_at]; [apply keeps_diverge|].
  destruct (functions i) as [f|]; [|exact (Out m i n args A)].
  apply NativeCxxProgramTokens.run_function_keeps; [exact IH | exact Fl | exact Fg | exact Fe | exact A].
Qed.
Lemma kernel_keeps : forall refuse m, keep_tokens (kernel_at refuse m).
Proof. intros refuse m i n args A. exact (NativeKernelTokens.kernel_at_keeps refuse m i n args A). Qed.
End ImportedTokens.

(* A function of the kernel at a depth is a function of the kernel's program. *)
Lemma reached_kernel_at : forall E m i args d s o t, reached s ->
  Forall (NativeObligations.passes_below (next s)) args ->
  kernel_at E m i args d s = Some o -> ends_on o t -> reached t.
Proof.
  intros E m i args d s o t R A Run End. destruct m as [|m]; cbn [kernel_at] in Run.
  - unfold diverge in Run. discriminate Run.
  - unfold kernel_body in Run. destruct (kernel_function i) as [f|].
    + exact (reached_function E kernel_names kernel_global kernel_layout kernel_tables (kernel_at E m) f args d s o t R
               (conj NativeKernelTokens.kernel_layout_free
                  (conj NativeKernelTokens.kernel_global_free NativeKernelTokens.kernel_enumerators_free))
               (kernel_keeps E m) A Run End).
    + unfold undefined in Run. injection Run as <-. destruct End.
Qed.
Theorem reached_caller : forall E N global layout T functions m i args d s o t, reached s ->
  token_free N global layout -> Forall (NativeObligations.passes_below (next s)) args ->
  caller_at E N global layout T functions (kernel_at E) m i args d s = Some o -> ends_on o t -> reached t.
Proof.
  intros E N global layout T functions m i args d s o t R Free A Run End. destruct m as [|m]; cbn [caller_at] in Run.
  - unfold diverge in Run. discriminate Run.
  - destruct (functions i) as [f|].
    + exact (reached_function E N global layout T (caller_at E N global layout T functions (kernel_at E) m) f args d s o t R
               Free (caller_keeps E N global layout T functions (kernel_at E) Free (kernel_keeps E) m) A Run End).
    + exact (reached_kernel_at E m i args d s o t R A Run End).
Qed.

(* On a reached store a call of define is extendable when the Context is
   where the caller says and holds definitions that define built, and the
   Definition given and the representation on the host are as extendable
   asks. Nothing is assumed of the store, and nothing of the definitions but
   that define built them. So the call ends as the refinement of define says,
   at some depth, and the revision it issues is new. *)
Theorem reached_extendable : forall x,
  reached (NativeObligations.store_before x) ->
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
  intros x R B F A P Hc Hd. unfold NativeObligations.extendable.
  split; [exact (reached_cells_below _ R)|]. split; [exact F|].
  split; [exact (NativeKernelAdmittedContexts.built_admitted _ B)|].
  split; [exact A|]. split; [exact P|]. split; [exact Hc | exact Hd].
Qed.

(* The revision define issues on a store a caller reached is carried by no
   object of that store. *)
Corollary reached_revision_is_new : forall x after r d revision,
  NativeObligations.extendable x -> reached (NativeObligations.store_before x) ->
  NativeObligations.run_define x = Some (Returned after r) ->
  fetch (memory after) (NativeObligations.context_place x) =
    Some (enc_context (NativeObligations.context_definitions x ++ [d]) (Some revision)) ->
  forall a c, lookup a (memory (NativeObligations.store_before x)) = Some c ->
  NativeObligations.carries revision (contents c) = false.
Proof.
  intros x after r d revision Hx R.
  exact (NativeKernelTokens.new_revision_is_new x after r d revision Hx (reached_below _ R)).
Qed.

(* The store the witnessed run of define starts from is one of them. *)
Lemma offered_reached : reached (NativeObligations.store_before NativeKernelTokens.five_offer).
Proof.
  change (reached (State ((next (State [] 0), Cell 0 (enc_context [] None)) :: memory (State [] 0))
    (Datatypes.S (next (State [] 0))))).
  apply (reached_keep (State [] 0) (enc_context [] None)); [exact reached_start|].
  intros k C. vm_compute in C. discriminate C.
Qed.
(* So is the store that run ends on, reached by the run of a function of a
   program: define is a function of the kernel's program, and the calls within
   it are the kernel's. *)
Lemma appended_reached : reached NativeKernelDefinitionWitnesses.appended.
Proof.
  pose proof NativeKernelTokens.offered_call as Run. unfold kernel in Run.
  exact (reached_kernel_at _ _ _ _ _ _ _ _ offered_reached NativeKernelTokens.offered_passes Run eq_refl).
Qed.
(* And the store the end of that Context leaves: a caller that declares a
   Context, extends it and lets it end has reached a store without an object. *)
Lemma appended_ended : reached (State [] (next NativeKernelDefinitionWitnesses.appended)).
Proof. apply (reached_end 0%nat _ _ appended_reached). vm_compute. reflexivity. Qed.
