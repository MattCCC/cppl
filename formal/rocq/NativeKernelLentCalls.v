(* A call of any function through `lent` (NativeKernelLent).

   - `lent_nothing`: where no Context is lent the call is the call it was.
   - `lent_one`: a call that lends one Context is the call of the function on
     the store with the object lent, and `settled` after it.
   - `lent_unchanged`: a function that leaves the object as it was lent gives the
     same result, a place in that object being the place in the Context, and
     nothing is put back.
   - `lent_returns_changed`, `lent_raises_changed`: whatever else the function
     leaves in the object lies in the place of the Context afterwards, under the
     next name, after a return and after an exception alike.
   - `lent_keeps`: `lent` gives out no revision the counter has not passed, so
     what NativeKernelCallPoints proves of callers applies to those that call
     the kernel through it.
   - `writers_take`: what the functions of the kernel that can write a Context
     take beside it, computed from their declarations. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxOperands
  NativeCxxLogic NativeKernelProgram NativeKernelEncoding NativeObligations NativeCxxTokens NativeKernelReachedTokens
  NativeKernelCallPoints NativeKernelLent NativeKernelLentPlaces.
Import ListNotations.
Local Open Scope exec_scope.

(* A Context given by value has the first name: the kernel makes none with
   another one. *)
Definition named_first (r : rv) : Prop :=
  match r with RVal v => forall f, kept_under v = Some f -> f = F_definitions | _ => True end.
Theorem lent_nothing : forall beyond call i args d s,
  loans (memory s) args = [] -> Forall named_first args -> lent beyond call i args d s = call i args d s.
Proof.
  intros beyond call i args d s L A. unfold lent. rewrite L. cbn [lend_all].
  replace (map first_named args) with args; [reflexivity|]. symmetry. clear L.
  induction A as [|r args H A IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. destruct r as [v|p|p]; try reflexivity.
  cbn [first_named]. destruct (kept_under v) as [f|] eqn:K; [|reflexivity]. pose proof (H f K) as ->.
  rewrite (under_own _ _ K). reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* One Context v is lent, from p, on the store s.                           *)

(* What follows the function: the object is put back, if the function wrote to
   it, and ends. *)
Definition ended (n : nat) (o : option (outcome state rv)) : option (outcome state rv) :=
  match o with
  | Some (Returned t r) => match release n t with Some u => Some (Returned u r) | None => Some Undefined end
  | Some (Raised t e) => match release n t with Some u => Some (Raised u e) | None => Some Undefined end
  | o => o
  end.
Definition settled (beyond : sym) (s : state) (p : place) (f : sym) (v : value) (d : nat) (o : option (outcome state rv))
    : option (outcome state rv) :=
  let c := at_cell (next s) in
  match o with
  | Some (Returned t r) =>
      ended (next s) ((g <- give_back beyond p f v c ;
        fun _ s' => Some (Returned s' (through (carried (memory s') c F_definitions p g) r))) d t)
  | Some (Raised t e) => ended (next s) ((_ <- give_back beyond p f v c ; raise e) d t)
  | o => o
  end.
Theorem lent_one : forall beyond call i args d s p f v, loans (memory s) args = [(p, v)] -> kept_under v = Some f ->
  lent beyond call i args d s = settled beyond s p f v d (call i (map (for_loan s p f v) args) d (with_loan s v)).
Proof.
  intros beyond call i args d s p f v L K. unfold lent. rewrite L. cbn [lend_all]. unfold lend. rewrite K. unfold with_cell.
  cbv zeta beta. fold (with_loan s v). rewrite map_map. change (fun r => through _ (first_named r)) with (for_loan s p f v).
  unfold settled, ended. destruct (call i _ d (with_loan s v)) as [[t r|t e| |]|]; try reflexivity;
    match goal with |- match ?m with _ => _ end = _ => destruct m as [[| | |]|]; reflexivity end.
Qed.

(* The function has left the object as it was lent; the store below it, N, may
   be another one, as when an argument was moved from. *)
Lemma settled_unchanged : forall beyond s p f v d t N, memory t = (next s, Cell 0 (under F_definitions v)) :: N ->
  (forall r, settled beyond s p f v d (Some (Returned t r)) =
     Some (Returned (State N (next t)) (through (carried (memory t) (at_cell (next s)) F_definitions p f) r))) /\
  (forall e, settled beyond s p f v d (Some (Raised t e)) = Some (Raised (State N (next t)) e)).
Proof.
  intros beyond s p f v d t N E.
  assert (Back : give_back beyond p f v (at_cell (next s)) d t = Some (Returned t f)).
  { unfold give_back. cbn [at_cell root]. rewrite E. cbn [lookup]. rewrite Nat.eqb_refl. cbn [generation contents Nat.eqb andb].
    rewrite (proj2 (value_same_iff _ _) eq_refl). reflexivity. }
  split; intros x; unfold settled, chain; rewrite Back; unfold raise, ended, release; rewrite E, Nat.eqb_refl; reflexivity.
Qed.
(* The object is another one now, or another one lay there meanwhile. *)
Lemma object_back : forall beyond s p f v d t g w N M, root p <> next s -> memory t = (next s, Cell g w) :: N ->
  g <> 0%nat \/ w <> under F_definitions v -> assign false N p (under (renewed beyond f) w) = Some M ->
  give_back beyond p f v (at_cell (next s)) d t = Some (Returned (State ((next s, Cell g w) :: M) (next t)) (renewed beyond f)).
Proof.
  intros beyond s p f v d t g w N M R E Other As. unfold give_back. cbn [at_cell root]. rewrite E. cbn [lookup].
  rewrite Nat.eqb_refl. cbn [generation contents].
  assert (Diff : Nat.eqb g 0 && value_same w (under F_definitions v) = false).
  { destruct (Nat.eqb_spec g 0) as [->|]; [|reflexivity]. cbn [andb]. destruct (value_same w _) eqn:S; [|reflexivity].
    apply value_same_iff in S. destruct Other as [H|H]; [destruct (H eq_refl) | destruct (H S)]. }
  rewrite Diff. unfold chain, store. rewrite E. unfold assign in As |- *. cbn [lookup].
  destruct (Nat.eqb_spec (root p) (next s)) as [H|_]; [destruct (R H)|].
  destruct (lookup (root p) N) as [k|]; [|discriminate As]. destruct (current p k); [|discriminate As].
  destruct (path_set (path p) _ (contents k)); [|discriminate As]. injection As as <-. cbn [update].
  rewrite (proj2 (Nat.eqb_neq _ _) R). reflexivity.
Qed.
Lemma settled_changed : forall beyond s p f v d t g w N M, root p <> next s -> memory t = (next s, Cell g w) :: N ->
  g <> 0%nat \/ w <> under F_definitions v -> assign false N p (under (renewed beyond f) w) = Some M ->
  (forall r, settled beyond s p f v d (Some (Returned t r)) = Some (Returned (State M (next t))
     (through (carried ((next s, Cell g w) :: M) (at_cell (next s)) F_definitions p (renewed beyond f)) r))) /\
  (forall e, settled beyond s p f v d (Some (Raised t e)) = Some (Raised (State M (next t)) e)).
Proof.
  intros beyond s p f v d t g w N M R E Other As. pose proof (object_back beyond s p f v d t g w N M R E Other As) as Back.
  split; intros x; unfold settled, chain; rewrite Back; unfold raise, ended, release; cbn [memory next]; rewrite Nat.eqb_refl; reflexivity.
Qed.

Theorem lent_unchanged : forall beyond call i args d s p f v, loans (memory s) args = [(p, v)] -> kept_under v = Some f ->
  match call i (map (for_loan s p f v) args) d (with_loan s v) with
  | Some (Returned t r) => forall N, memory t = (next s, Cell 0 (under F_definitions v)) :: N ->
      lent beyond call i args d s =
        Some (Returned (State N (next t)) (through (carried (memory t) (at_cell (next s)) F_definitions p f) r))
  | Some (Raised t e) => forall N, memory t = (next s, Cell 0 (under F_definitions v)) :: N ->
      lent beyond call i args d s = Some (Raised (State N (next t)) e)
  | o => lent beyond call i args d s = o
  end.
Proof.
  intros beyond call i args d s p f v L K. rewrite (lent_one beyond call i args d s p f v L K).
  destruct (call i _ d (with_loan s v)) as [[t r|t e| |]|]; try reflexivity; intros N E.
  - exact (proj1 (settled_unchanged beyond s p f v d t N E) r).
  - exact (proj2 (settled_unchanged beyond s p f v d t N E) e).
Qed.
Theorem lent_returns_changed : forall beyond call i args d s p f v t r g w N M,
  loans (memory s) args = [(p, v)] -> kept_under v = Some f -> root p <> next s ->
  call i (map (for_loan s p f v) args) d (with_loan s v) = Some (Returned t r) ->
  memory t = (next s, Cell g w) :: N -> g <> 0%nat \/ w <> under F_definitions v ->
  assign false N p (under (renewed beyond f) w) = Some M ->
  lent beyond call i args d s = Some (Returned (State M (next t))
    (through (carried ((next s, Cell g w) :: M) (at_cell (next s)) F_definitions p (renewed beyond f)) r)).
Proof.
  intros beyond call i args d s p f v t r g w N M L K R Run E Other As. rewrite (lent_one beyond call i args d s p f v L K), Run.
  exact (proj1 (settled_changed beyond s p f v d t g w N M R E Other As) r).
Qed.
Theorem lent_raises_changed : forall beyond call i args d s p f v t e g w N M,
  loans (memory s) args = [(p, v)] -> kept_under v = Some f -> root p <> next s ->
  call i (map (for_loan s p f v) args) d (with_loan s v) = Some (Raised t e) ->
  memory t = (next s, Cell g w) :: N -> g <> 0%nat \/ w <> under F_definitions v ->
  assign false N p (under (renewed beyond f) w) = Some M ->
  lent beyond call i args d s = Some (Raised (State M (next t)) e).
Proof.
  intros beyond call i args d s p f v t e g w N M L K R Run E Other As. rewrite (lent_one beyond call i args d s p f v L K), Run.
  exact (proj2 (settled_changed beyond s p f v d t g w N M R E Other As) e).
Qed.

(* ------------------------------------------------------------------------ *)
(* Revisions.                                                                *)

Section ImportedTokens.
Context {basis : token_basis}.
Lemma under_named : forall n f v, value_under n v -> value_under n (under f v).
Proof.
  intros n f v H k M. apply (H k). destruct v; try exact M. destruct fields as [|[g ds] fs]; exact M.
Qed.
Lemma keeps_give_back : forall n beyond p f v c, keeps_from n anything (give_back beyond p f v c).
Proof.
  intros n beyond p f v c d s o L S E. unfold give_back in E. destruct (lookup (root c) (memory s)) as [k|] eqn:Lk; [|injection E as <-; exact I].
  destruct (Nat.eqb (generation k) 0 && value_same (contents k) (under F_definitions v)).
  - injection E as <-. split; [exact (later_refl s S) | exact I].
  - refine (keeps_chain _ _ (next s) anything anything _ _ (keeps_store _ _ _ _ (under_named _ _ _ (S _ _ Lk))) _ d s o (le_n _) S E).
    intros m a _ _. apply keeps_ret; [apply mono_anything | exact I].
Qed.
Lemma through_under : forall n t r, rv_under n r -> rv_under n (through t r).
Proof.
  intros n t r H. destruct r as [v|q|q]; try exact I. destruct v; try exact H.
  match goal with o : option place |- _ => destruct o; [|exact H] end. intros k M. discriminate M.
Qed.
Lemma keeps_lend : forall n beyond p v k, value_under n v -> (forall f c, keeps_from n rv_under (k f c)) ->
  keeps_from n rv_under (lend beyond p v k).
Proof.
  intros n beyond p v k V K. unfold lend. destruct (kept_under v) as [f|]; [|apply keeps_undefined].
  apply keeps_cell; [exact (under_named _ _ _ V)|]. intros c d s o L S E. specialize (K f c d s).
  destruct (k f c d s) as [[t r|t e| |]|]; try discriminate; try (injection E as <-; exact I).
  - destruct (K _ L S eq_refl) as [Lt Pr]. apply (kept_later _ _ s t _ Lt). destruct Lt as (St & _ & _).
    refine (keeps_chain _ _ (next t) anything rv_under _ _ (keeps_give_back _ _ _ _ _ _) _ d t o (le_n _) St E).
    intros m g Lm _ d0 s0 o0 L0 S0 E0. injection E0 as <-. split; [exact (later_refl s0 S0)|].
    apply through_under. exact (rv_mono _ _ _ (Nat.le_trans _ _ _ Lm L0) Pr).
  - pose proof (K _ L S eq_refl) as Lt. cbn [kept] in Lt. apply (kept_later _ _ s t _ Lt). destruct Lt as (St & _ & _).
    refine (keeps_chain _ _ (next t) anything rv_under _ _ (keeps_give_back _ _ _ _ _ _) _ d t o (le_n _) St E).
    intros m g _ _. apply keeps_raise.
Qed.
Lemma keeps_lend_all : forall n beyond k ls args, Forall (fun l => value_under n (snd l)) ls -> rvs_under n args ->
  (forall args, rvs_under n args -> keeps_from n rv_under (k args)) -> keeps_from n rv_under (lend_all beyond ls args k).
Proof.
  intros n beyond k ls. induction ls as [|[p v] ls IH]; intros args F A K; [exact (K args A)|]. apply Forall_cons_iff in F as [V F].
  cbn [lend_all]. apply keeps_lend; [exact V|]. intros f c d s. refine (IH _ F _ K d s).
  unfold rvs_under in *. apply Forall_map. eapply Forall_impl; [|exact A]. intros r. apply through_under.
Qed.
Lemma loans_under : forall n M args, heap_under n M -> Forall (fun l => value_under n (snd l)) (loans M args).
Proof.
  intros n M args H. induction args as [|a args IH]; [constructor|].
  assert (G : forall p, Forall (fun l => value_under n (snd l))
    (match fetch M p with
     | Some v => if is_lent p v && negb (existsb (fun l => place_same p (fst l)) (loans M args)) then (p, v) :: loans M args else loans M args
     | None => loans M args end)).
  { intros p. destruct (fetch M p) as [v|] eqn:F; [|exact IH]. destruct (_ && _); [|exact IH].
    constructor; [exact (fetch_under _ _ _ _ F H) | exact IH]. }
  destruct a; [exact IH | exact (G p) | exact (G p)].
Qed.
Lemma first_named_under : forall n args, rvs_under n args -> rvs_under n (map first_named args).
Proof.
  intros n args H. unfold rvs_under in *. apply Forall_map. eapply Forall_impl; [|exact H].
  intros [v|p|p] V; try exact I. cbn [first_named rv_under] in *. destruct (kept_under v); [apply under_named|]; exact V.
Qed.
Theorem lent_keeps : forall beyond call, keep_tokens call -> keep_tokens (lent beyond call).
Proof.
  intros beyond call K i n args A d s o L S E. unfold lent in E.
  refine (keeps_lend_all (next s) _ _ _ _ (loans_under _ _ _ S) (first_named_under _ _ (rvs_mono _ _ _ L A)) _ d s o (le_n _) S E).
  intros args'. exact (K i (next s) args').
Qed.

(* ------------------------------------------------------------------------ *)
End ImportedTokens.

(* The kernel's interface.                                                   *)

(* What can write a Context takes beside it a Definition or another Context
   only: no span, no pointer and no object that holds a Context. So a view into
   a lent Context that is given by value, which `lent` leaves a view into the
   caller's cell, is read by functions only that write no Context. *)
Definition writes_context (f : func) : bool :=
  String.eqb (fn_class f) "Context" && negb (fn_const f) ||
  existsb (fun p => match par_type p with TyRef (TyName n _) | TyRRef (TyName n _) => String.eqb n "Context" | _ => false end) (fn_params f).
Definition beside_a_context (t : cty) : bool :=
  match t with
  | TyName n [] | TyRRef (TyName n []) => String.eqb n "Definition" || String.eqb n "Context"
  | TyRef (TyConst (TyName n [])) | TyConst (TyRef (TyName n [])) | TyRef (TyName n []) => String.eqb n "Context"
  | _ => false
  end.
Definition interface_checked : bool :=
  forallb (fun f => negb (writes_context (snd f)) || forallb (fun p => beside_a_context (par_type p)) (fn_params (snd f))) kernel_functions.
Theorem writers_take : forall i f p, In (i, f) kernel_functions -> writes_context f = true -> In p (fn_params f) ->
  beside_a_context (par_type p) = true.
Proof.
  assert (C : interface_checked = true) by (vm_compute; reflexivity).
  intros i f p In_f W In_p. unfold interface_checked in C. rewrite forallb_forall in C. specialize (C _ In_f). cbn [snd] in C.
  rewrite W in C. cbn [negb orb] in C. rewrite forallb_forall in C. exact (C _ In_p).
Qed.
(* It speaks of the functions one expects, both assignments and define among
   them. *)
Theorem context_writers : map (fun f => fn_name (snd f)) (filter (fun f => writes_context (snd f)) kernel_functions) =
  ["Context::defaulted constructor"; "Context::defaulted constructor"; "Context::operator="; "Context::constructor";
   "Context::operator="; "Context::define"; "Context::append_definition"; "Context::define"]%string.
Proof. vm_compute. reflexivity. Qed.
