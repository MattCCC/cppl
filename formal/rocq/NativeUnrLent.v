(* A lent call of define (NativeKernelLent) and the refinement of the compiled
   kernel (NativeUnrAdequacy). A program there acts on its store and calls the
   two functions; a lent call is three such steps.

   - `loan_reached`: lending is a step of the program. The object lent holds a
     Context that calls have made.
   - `loan_begins`: the call inside is a start of the host, so what the
     refinement says of the runs of the compiled text it says of this one. An
     argument inside the Context is owed no premise of its own.
     `check_loan_begins` says it of check.
   - `loan_leaves_had`: the Context the call leaves in the object lent was made
     by calls, and that is what is put back; so the next call for the same
     element is a start as well.
   - `put_back_reached`: putting it back is a step of the program too. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation NativeCxxLogic
  NativeCxxOperands NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation NativeKernelArgumentImage
  NativeKernelArgumentOwners NativeKernelObservedInputs NativeKernelPublicStack NativeKernelCallerLifetime KernelEntry NativeSourceOctets NativeObligations
  NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine NativeKernelLentCheck NativeUnrTarget NativeUnrCompose
  NativeUnrHistory NativeUnrHost NativeUnrCalls NativeUnrContexts NativeUnrClosed NativeUnrAdequacy.
Import ListNotations.

(* The argument is a part of the Context, as when an element is given the
   definition that its own lookup found: it lies where the Context lies. *)
Definition of_the_context (x : extension) (r : rv) : Prop :=
  match r with
  | RVal _ => False
  | RLoc q | RMove q => root q = context_cell x /\ exists rest, NativeCxxValue.path q = (context_path x ++ rest)%list
  end.

(* ------------------------------------------------------------------------ *)
(* Lending.                                                                  *)

Lemma enc_context_odd : forall ds token, odd true (enc_context ds token) = true.
Proof. reflexivity. Qed.
Lemma context_within : forall p ds token ds' token', path_get p (enc_context ds token) = Some (enc_context ds' token') -> p = [].
Proof.
  intros p ds token ds' token' G. destruct p as [|st p]; [reflexivity|]. exfalso.
  pose proof (inside_context ds token (st :: p) _ ltac:(discriminate) G) as O. rewrite enc_context_odd in O. discriminate O.
Qed.
Theorem loan_reached : forall x g f, NativeUnrAdequacy.reached (store_before x) -> had (context_before x) ->
  NativeUnrAdequacy.reached (store_before (loan x g f)).
Proof.
  intros x g f R H. apply (Acts (store_before x)); [exact R|]. intros ds token (p & F). unfold fetch in F.
  change (memory (store_before (loan x g f))) with ((next (store_before x), Cell 0 (context_before x)) :: memory (store_before x)) in F.
  cbn [lookup] in F. destruct (Nat.eqb_spec (root p) (next (store_before x))) as [E|N].
  - destruct (current p (Cell 0 (context_before x))); [|discriminate F]. cbn [contents] in F. unfold context_before in F.
    pose proof (context_within _ _ _ _ _ F) as P. rewrite P in F. cbn [path_get] in F. injection F as Ds Tk.
    unfold context_before in H. unfold enc_context in *. rewrite Ds, Tk in H. exact H.
  - apply (Once_held (store_before x)); [exact R|]. exists p. exact F.
Qed.

Lemma borrow_below : forall n c M owners p w, below n M -> borrow M owners p w -> borrow ((n, c) :: M) owners p w.
Proof.
  intros n c M owners p w B (k & prefix & suffix & v & Read & Rest). exists k, prefix, suffix, v. split; [|exact Rest].
  cbn [lookup]. destruct (Nat.eqb_spec (root p) n) as [E|_]; [|exact Read]. specialize (B _ _ Read). cbn beta in B. lia.
Qed.
Lemma borrow_more : forall M v owners p w, borrow M owners p w -> borrow M (v :: owners) p w.
Proof.
  intros M v owners p w (k & prefix & suffix & u & Read & Now & Path & Get & Owner & Rest). exists k, prefix, suffix, u.
  repeat (split; [assumption|]). split; [right; exact Owner | exact Rest].
Qed.
(* The argument as the function is given it: beside the Context it is where it
   was, inside it is the same part of the object lent, an object the host
   knows. *)
Lemma place_exposed : forall x g f owners q, below (next (store_before x)) (memory (store_before x)) ->
  fetch (memory (store_before x)) (reached_by x g) = Some (under f (context_before x)) -> is_loan x g f ->
  fetch (memory (store_before x)) q = Some (given_definition x) ->
  of_the_context x (RLoc q) \/ borrow (memory (store_before x)) owners q (given_definition x) ->
  let M := memory (store_before (loan x g f)) in
  borrow M (context_before x :: owners) (carried M (reached_by x g) f (at_cell (next (store_before x))) F_definitions q) (given_definition x).
Proof.
  intros x g f owners q B F L R Lies M. pose proof (context_named x f (lent_named x g f L)) as K.
  pose proof (loan_below (store_before x) (under f (context_before x)) _ _ B F) as Fm.
  pose proof (loan_below (store_before x) (under f (context_before x)) _ _ B R) as Rm.
  pose proof (loan_there (store_before x) (under f (context_before x))) as Lk. fold M in Fm, Rm, Lk.
  destruct (part_of_it (reached_by x g) q) as [(r & E & P)|A].
  - rewrite (carried_inside M (reached_by x g) f (at_cell (next (store_before x))) F_definitions q r _ _ Rm E P Lk). cbn [generation].
    destruct (extended_by 0 (renamed f F_definitions r) (at_cell (next (store_before x)))) as (Ro & Pa & _).
    exists (Cell 0 (context_before x)), [], (renamed f F_definitions r), (context_before x). split; [rewrite Ro; exact Lk|].
    split; [apply (extended_current _ (Cell 0 (context_before x))); reflexivity|]. split; [exact Pa|]. split; [reflexivity|].
    split; [left; reflexivity|]. pose proof (path_read _ _ _ _ _ _ Fm Rm E P) as G. destruct r as [|st r]; [discriminate G|].
    exact (renamed_reads _ f F_definitions st r _ K eq_refl G).
  - rewrite (carried_apart _ _ _ _ _ _ A). destruct Lies as [(E & rest & P)|Other]; [destruct (A E rest P)|].
    apply borrow_more. exact (borrow_below _ _ _ _ _ _ B Other).
Qed.
Lemma loan_owed : forall x g f owners,
  lendable x g f -> is_loan x g f ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  of_the_context x (definition_argument x) \/ exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  owed (Define (loan x g f)).
Proof.
  intros x g f owners Hx L N Given. pose proof Hx as (B & F & A & Arg & Ap & Hc & Hd).
  split; [exact (proj1 (loan_extendable x g f Hx L))|]. split.
  - intros q E Same rest Q. pose proof (moved_as_it_is x g f q Ap E) as D. rewrite D in Arg.
    pose proof (fetch_root _ _ _ _ (argument_reads _ _ _ (or_intror Arg)) B). cbn [loan context_cell] in Same. lia.
  - apply NativeKernelImageStorage.image_exact in N as [im Image]. exists (context_before x :: owners), im.
    split; [exact Image|]. split.
    + exists (Cell 0 (context_before x)), [], [], (context_before x).
      split; [exact (loan_there (store_before x) (under f (context_before x)))|]. repeat split. left. reflexivity.
    + cbn [loan definition_argument]. unfold for_loan. destruct (definition_argument x) as [w|q|q] eqn:D.
      * destruct Given as [Bad|[-> Owner]]; [destruct Bad|]. split; [reflexivity | right; exact Owner].
      * exact (place_exposed x g f owners q B F L (argument_reads _ _ _ (or_introl Arg)) Given).
      * exact (place_exposed x g f owners q B F L (argument_reads _ _ _ (or_intror Arg)) Given).
Qed.
Theorem loan_begins : forall x g f owners,
  lendable x g f -> is_loan x g f ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  of_the_context x (definition_argument x) \/ exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  had (context_before x) ->
  forall sigma, start source_host source_octets define_point (before_call (Define (loan x g f)) sigma).
Proof.
  intros x g f owners Hx L N Given H sigma.
  exact (reached_calls_begin (Define (loan x g f)) sigma (loan_owed x g f owners Hx L N Given) H).
Qed.

(* The call of check inside a lent one is a start too. The caller owes what it
   owes for a call of its own (every_check_begins); the object lent is one more
   object in the memory of the machine. *)
Lemma loan_temporaries : forall s p f v w r, argument_is s w r -> kept_under w = None -> (forall q, w <> VPtr (Some q)) ->
  temporaries (for_loan s p f v r) = temporaries r.
Proof.
  intros s p f v w r A N P. destruct r as [u|q|q]; [|reflexivity|reflexivity]. pose proof (A 0%nat) as E. cbn [read] in E.
  unfold ret in E. injection E as ->. unfold for_loan. cbn [first_named]. rewrite N. destruct w; try reflexivity.
  match goal with o : option place |- _ => destruct o as [q|]; [destruct (P q eq_refl) | reflexivity] end.
Qed.
Theorem check_loan_begins : forall c p f, lent_callable c p f -> live (before c) ->
  native (machine c) (low_byte_first c) kernel_underlying (context_held c :: stack_objects c (before c)) -> had (context_held c) ->
  exists C im, context_of (definitions c) C /\
    forall sigma, start source_host source_octets entry_point (before_call (Check (read_under C (check_loan c p f)) im) sigma).
Proof.
  intros c p f Hc L N H. pose proof (check_loan_callable c p f Hc) as (_ & _ & A1 & A2 & A3 & A4 & _).
  destruct (no_context c) as (N2 & N3 & N4). destruct Hc as (_ & _ & Is & _ & _ & B2 & B3 & B4 & _).
  assert (Own : stack_objects (check_loan c p f) (before (check_loan c p f)) = context_held c :: stack_objects c (before c)).
  { unfold stack_objects, owners_of, public_arguments. rewrite Is. cbn [flat_map].
    change (goal_argument (check_loan c p f)) with (for_loan (before c) p f (under f (context_held c)) (goal_argument c)).
    change (evidence_argument (check_loan c p f)) with (for_loan (before c) p f (under f (context_held c)) (evidence_argument c)).
    change (limits_argument (check_loan c p f)) with (for_loan (before c) p f (under f (context_held c)) (limits_argument c)).
    rewrite (loan_temporaries _ _ _ _ _ _ B2 N2), (loan_temporaries _ _ _ _ _ _ B3 N3), (loan_temporaries _ _ _ _ _ _ B4 N4);
      try (intros q E; discriminate E). reflexivity. }
  apply (every_check_begins (check_loan c p f)); [split; [apply Nat.lt_succ_diag_r | exact L] | | exact H].
  set (l := check_loan c p f) in *. split; [rewrite Own; exact N|].
  destruct (proj1 (slots_exact l (before l)) (proj2 (slots_are_reads l (before l)) (conj A1 (conj A2 (conj A3 A4))))) as (S1 & S2 & S3 & S4).
  apply inspect_exact in S1, S2, S3, S4. exact (conj S1 (conj S2 (conj S3 S4))).
Qed.

(* ------------------------------------------------------------------------ *)
(* What is put back.                                                         *)

Theorem loan_leaves_had : forall x g f es o t ds token,
  NativeUnrAdequacy.reached (store_before x) -> owed (Define (loan x g f)) -> had (context_before x) ->
  ending (Define (loan x g f)) es o -> final_store o = Some t ->
  fetch (memory t) (at_cell (next (store_before x))) = Some (enc_context ds token) -> had (enc_context ds token).
Proof.
  intros x g f es o t ds token R O H E T F.
  exact (Once_held t _ (Calls (Define (loan x g f)) es o t (loan_reached x g f R H) O H E T) (ex_intro _ _ F)).
Qed.

(* A Context under a later name is no enc_context, nor is any part of it. *)
Lemma later_is_other : forall n p ds token ds' token', n <> F_definitions -> n <> F_revision ->
  path_get p (under n (enc_context ds token)) <> Some (enc_context ds' token').
Proof.
  intros n p ds token ds' token' N1 N2 G. destruct p as [|st p].
  - cbn [path_get] in G. unfold enc_context, under in G. injection G as E _. exact (N1 E).
  - pose proof (renamed_reads (under n (enc_context ds token)) n F_definitions st p _
      (kept_renamed (enc_context ds token) F_definitions n eq_refl N2) eq_refl G) as I.
    change (under F_definitions (under n (enc_context ds token))) with (enc_context ds token) in I.
    pose proof (context_within _ _ _ _ _ I) as P. destruct st; discriminate P.
Qed.
(* t is the store the call has left, N what lies in it beside the object lent,
   and M is N with the Context put back at p. *)
Theorem put_back_reached : forall beyond t n c N p f u ds token M,
  past_names kernel_names beyond -> NativeUnrAdequacy.reached t -> memory t = (n, c) :: N -> below n N ->
  fetch N p = Some u -> (forall x y, u <> VPair x y) ->
  assign false N p (under (renewed beyond f) (enc_context ds token)) = Some M ->
  NativeUnrAdequacy.reached (State M (next t)).
Proof.
  intros beyond t n c N p f u ds token M Past R E B F Pair As. destruct (renewed_not_first beyond f Past) as [N1 N2].
  apply (Acts t); [exact R|]. intros ds' token' (q & G). cbn [memory] in G. pose proof (written_place _ _ _ _ _ F Pair As) as W.
  destruct (part_of_it p q) as [(rest & Rq & Pq)|A].
  - exfalso. exact (later_is_other _ rest ds token ds' token' N1 N2 (path_read _ _ _ _ _ _ W G Rq Pq)).
  - destruct (part_of_it q p) as [(rest & Rp & Pp)|A'].
    + exfalso. pose proof (path_read _ _ _ _ _ _ G W Rp Pp) as I. destruct rest as [|st rest].
      * rewrite app_nil_r in Pp. apply (A (eq_sym Rp) []). rewrite app_nil_r. symmetry. exact Pp.
      * pose proof (inside_context ds' token' (st :: rest) _ ltac:(discriminate) I) as O. discriminate O.
    + apply (Once_held t); [exact R|]. exists q. rewrite E.
      assert (Same : fetch N q = Some (enc_context ds' token')).
      { rewrite <- G. symmetry. apply (apart_reads_as_before N M p q _ As). intros Rq. split; intros rest P;
          [exact (A Rq rest P) | exact (A' (eq_sym Rq) rest P)]. }
      pose proof (fetch_root _ _ _ _ Same B). rewrite fetch_there by lia. exact Same.
Qed.

(* The store here is the caller's store. The only possible exception
   comes from the host trace, even when the argument lies inside the
   Context that was lent. *)
Lemma definition_return : forall H x g f s,
  lendable x g f -> completes H (Define (loan x g f)) s ->
  forall es t o, NativeUnrTarget.path H s es t -> observe_exit H t = Some o ->
  exists out,
    NativeKernelLentCalls.settled kernel_beyond (store_before x) (reached_by x g) f (under f (context_before x)) (host_depth x) (Some o) = Some out /\
    extends_in_place kernel_beyond x g f (Some out) /\
    match out with Raised _ e => caused (host x) es e | _ => True end.
Proof.
  intros H x g f s Hx [_ All] es t o Path Exit.
  destruct (All es t Path) as [_ End]. rewrite Exit in End.
  destruct End as [_ [Cause Well]].
  destruct (return_to_place kernel_beyond x g f o Hx Well) as (out & Put & Same & Result).
  exists out. split; [exact Put|]. split; [exact Result|].
  destruct out as [|u e| |]; try exact I. destruct o as [|t' e'| |]; try contradiction Same.
  subst e. exact Cause.
Qed.

Theorem define_in_place : forall x g f owners,
  lendable x g f -> is_loan x g f ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  of_the_context x (definition_argument x) \/ exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  had (context_before x) -> forall sigma,
  let i := Define (loan x g f) in let s := before_call i sigma in
  start source_host source_octets define_point s /\ completes source_host i s /\
  forall es t o, NativeUnrTarget.path source_host s es t -> observe_exit source_host t = Some o ->
  exists out,
    NativeKernelLentCalls.settled kernel_beyond (store_before x) (reached_by x g) f (under f (context_before x)) (host_depth x) (Some o) = Some out /\
    extends_in_place kernel_beyond x g f (Some out) /\
    match out with Raised _ e => caused (host x) es e | _ => True end.
Proof.
  intros x g f owners Hx L N Given H sigma i s.
  pose proof (loan_begins x g f owners Hx L N Given H sigma) as Begin.
  destruct (proj2 (proj1 kernel_refined define_point (or_intror eq_refl)) s Begin)
    as (j & Args & _ & _ & Done).
  change (Some i = Some j) in Args. injection Args as <-.
  split; [exact Begin|]. split; [exact Done|]. exact (definition_return _ _ _ _ _ Hx Done).
Qed.
