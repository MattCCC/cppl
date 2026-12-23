(* What the guarded text of `check` has to do on every object it can be
   given, and how the objects of the registered statements lie among them.

   Proved here, of the model alone (NativeKernelOpenObjects):
   - `filled_any_of_*`: closing the gaps of the tree of a native object gives
     the native object back, so `any_of_*` loses nothing;
   - `fits_walk_*`: a walk passes the tree of every native object that fits
     its members, so the guard refuses none of the objects the registered
     statements speak of (NativeKernelRepresentation.prop_fits' and
     evidence_fits give `fits_prop` and `fits_evid` of a representable
     object);
   - `prop_is_open`, `evid_is_open`, `registered_call_is_open`: such an object
     is the object of its tree, and a registered call is an open call whose
     arguments pass both walks;
   - `whole_call_callable`, `whole_of_open`: an open call whose arguments pass
     both walks is a registered call, the one of the filled trees.

   Stated here: the four statements about a run of the guarded program
   (NativeKernelGuardText). They are definitions of propositions, as the
   statements of tools/formal/audit/NativeObligations.v are, and none is
   registered.
   - `native_kernel_refuses_gaps`: given a gap, `check` returns a Rejection or
     fails to get storage for it, and memory is as it was;
   - `native_kernel_terminates_on_gaps`: such a call ends;
   - `gap_refusal_reachable`: some call with a gap is refused, so the first
     statement is not empty;
   - `native_kernel_keeps_whole`: on arguments that pass both walks the
     guarded text ends as `ends_exactly` has the pinned text end on the
     registered call of the filled trees.
   NativeKernelOpenRefusal proves the first three and NativeKernelOpenWhole
   the last, from the run of the five lambdas of the guarded source
   (NativeKernelGuardWalks). A Rejection is one of the endings the last
   statement allows for any arguments; that the guard refuses no whole ones is
   NativeKernelGuardPasses.guard_moves_the_counter.

   Context::define has counterparts of the four: NativeKernelOpenDefinition
   states them, of the program with both files of the candidate changed. *)
From Stdlib Require Import String List ZArith Bool Permutation.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay ContextAdmission
  NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxPermutations
  NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation NativeCxxLogic KernelEntry
  NativeObligations NativeKernelEvidence NativeKernelOpenObjects NativeKernelGuardText.
Import ListNotations.

(* ------------------------------------------------------------------------ *)
(* The tree of a native object, filled, is the native object.                *)

Lemma map_back : forall (A B : Type) (f : A -> B) (g : B -> A) l,
  Forall (fun a => g (f a) = a) l -> map g (map f l) = l.
Proof.
  intros A B f g l H. induction H as [|a l Ha Hl IH]; cbn [map]; [reflexivity|].
  cbv beta in Ha. rewrite Ha, IH. reflexivity.
Qed.

Lemma filled_any_of_term : forall t, filled_term (any_of_term t) = t.
Proof.
  induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H] using native_term_ind';
    cbn [any_of_term filled_term]; try reflexivity; rewrite (map_back _ _ any_of_term filled_term ts H); reflexivity.
Qed.
Lemma filled_any_of_prop : forall P, filled_prop (any_of_prop P) = P.
Proof.
  induction P as [T a b | T Q IH | A IHA B IHB | A IHA B IHB | A IHA B IHB | | T Q IH];
    cbn [any_of_prop filled_prop].
  - rewrite !filled_any_of_term. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IHA, IHB. reflexivity.
  - rewrite IHA, IHB. reflexivity.
  - rewrite IHA, IHB. reflexivity.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.
Lemma filled_any_of_certificate : forall k, filled_certificate (any_of_certificate k) = k.
Proof.
  induction k as [ms | ts c a IHa b IHb | i a IHa b IHb]; cbn [any_of_certificate filled_certificate].
  - reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.
Lemma facts_back : forall fs,
  Forall (fun f => filled_evid (any_of_evid (snd f)) = snd f) fs ->
  map (fun f => (filled_prop (fst f), match snd f with Some held => filled_evid held | None => NERefl end))
    (map (fun f => (any_of_prop (fst f), Some (any_of_evid (snd f)))) fs) = fs.
Proof.
  intros fs H. induction H as [|[P a] fs Ha Hfs IH]; cbn [map fst snd]; [reflexivity|].
  cbn [snd] in Ha. rewrite filled_any_of_prop, Ha, IH. reflexivity.
Qed.
Lemma filled_any_of_evid : forall e, filled_evid (any_of_evid e) = e.
Proof.
  induction e as [ | T a IH | P a t IH | k | P a IH | P a b IHa IHb | T x y C a b IHa IHb
                 | T c t f M a b IHa IHb | fs k IH | a b IHa IHb | P a r IH | a r IH | P a b c IHa IHb IHc
                 | a IH | T a b IHa IHb | T t P a IH | P a b IHa IHb | k ts | k ts] using native_evid_ind';
    cbn [any_of_evid filled_evid];
    rewrite ?filled_any_of_term, ?filled_any_of_prop, ?filled_any_of_certificate.
  - reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite (facts_back fs IH). reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IHa, IHb, IHc. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* A walk passes every native object that fits its members.                  *)

Lemma all_fit_walk : forall (A : Type) (fits : A -> Prop) (walk : A -> bool) l,
  Forall (fun a => fits a -> walk a = true) l -> every fits l -> forallb walk l = true.
Proof.
  intros A fits walk l H. induction H as [|a l Ha Hl IH]; cbn [every forallb]; intros F; [reflexivity|].
  destruct F as [Fa Fl]. rewrite (Ha Fa), (IH Fl). reflexivity.
Qed.
Lemma all_fit_walk_map : forall (A B : Type) (fits : A -> Prop) (f : A -> B) (walk : B -> bool) l,
  Forall (fun a => fits a -> walk (f a) = true) l -> every fits l -> forallb walk (map f l) = true.
Proof.
  intros A B fits f walk l H. induction H as [|a l Ha Hl IH]; cbn [every forallb map]; intros F; [reflexivity|].
  destruct F as [Fa Fl]. rewrite (Ha Fa), (IH Fl). reflexivity.
Qed.

Theorem fits_walk_type : forall T, fits_type T -> walk_type T = true.
Proof.
  induction T as [w s | i ts H | k ts H | F |] using raw_type_ind'; cbn [fits_type walk_type]; intros FT.
  - reflexivity.
  - destruct FT as (_ & _ & FT). exact (all_fit_walk _ fits_type walk_type ts H FT).
  - destruct FT as (_ & _ & FT). exact (all_fit_walk _ fits_type walk_type ts H FT).
  - reflexivity.
  - destruct FT.
Qed.
Lemma fits_walk_types : forall ts, every fits_type ts -> forallb walk_type ts = true.
Proof.
  intros ts F. apply (all_fit_walk _ fits_type walk_type ts); [|exact F].
  apply Forall_forall. intros T _. exact (fits_walk_type T).
Qed.
Theorem fits_walk_term : forall t, fits_term t -> walk_term (any_of_term t) = true.
Proof.
  induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H] using native_term_ind';
    cbn [fits_term any_of_term walk_term]; intros FT.
  - reflexivity.
  - reflexivity.
  - destruct FT as (_ & _ & FT). exact (all_fit_walk_map _ _ fits_term any_of_term walk_term ts H FT).
  - destruct FT as (_ & _ & _ & _ & FT). exact (all_fit_walk_map _ _ fits_term any_of_term walk_term ts H FT).
  - destruct FT as (FD & _ & _ & FT).
    rewrite (fits_walk_type D FD), (all_fit_walk_map _ _ fits_term any_of_term walk_term ts H FT). reflexivity.
  - destruct FT as (FD & _ & FT).
    rewrite (fits_walk_type D FD), (all_fit_walk_map _ _ fits_term any_of_term walk_term ts H FT). reflexivity.
  - reflexivity.
  - destruct FT as (_ & FD & _ & FT).
    rewrite (fits_walk_type T FD), (all_fit_walk_map _ _ fits_term any_of_term walk_term ts H FT). reflexivity.
Qed.
Theorem fits_walk_prop : forall P, fits_prop P -> walk_prop (any_of_prop P) = true.
Proof.
  induction P as [T a b | T Q IH | A IHA B IHB | A IHA B IHB | A IHA B IHB | | T Q IH];
    cbn [fits_prop any_of_prop walk_prop]; intros FP.
  - destruct FP as (FT & Fa & Fb).
    rewrite (fits_walk_type T FT), (fits_walk_term a Fa), (fits_walk_term b Fb). reflexivity.
  - destruct FP as (FT & FQ). rewrite (fits_walk_type T FT), (IH FQ). reflexivity.
  - destruct FP as (FA & FB). rewrite (IHA FA), (IHB FB). reflexivity.
  - destruct FP as (FA & FB). rewrite (IHA FA), (IHB FB). reflexivity.
  - destruct FP as (FA & FB). rewrite (IHA FA), (IHB FB). reflexivity.
  - reflexivity.
  - destruct FP as (FT & FQ). rewrite (fits_walk_type T FT), (IH FQ). reflexivity.
Qed.
Theorem fits_walk_certificate : forall k, fits_certificate k -> walk_certificate (any_of_certificate k) = true.
Proof.
  induction k as [ms | ts c a IHa b IHb | i a IHa b IHb];
    cbn [fits_certificate any_of_certificate walk_certificate]; intros Fk.
  - reflexivity.
  - destruct Fk as (_ & _ & _ & Fa & Fb). rewrite (IHa Fa), (IHb Fb). reflexivity.
  - destruct Fk as (_ & Fa & Fb). rewrite (IHa Fa), (IHb Fb). reflexivity.
Qed.
Lemma facts_fit_walk : forall fs,
  Forall (fun f => fits_evid (snd f) -> walk_evid (any_of_evid (snd f)) = true) fs ->
  every (fun f => fits_prop (fst f) /\ fits_evid (snd f)) fs ->
  forallb (fun f => walk_prop (fst f) && match snd f with Some held => walk_evid held | None => false end)
    (map (fun f => (any_of_prop (fst f), Some (any_of_evid (snd f)))) fs) = true.
Proof.
  intros fs H. induction H as [|[P a] fs Ha Hfs IH]; cbn [every forallb map fst snd]; intros F; [reflexivity|].
  destruct F as [[FP Fa] Ffs]. cbn [snd] in Ha. rewrite (fits_walk_prop P FP), (Ha Fa), (IH Ffs). reflexivity.
Qed.
Theorem fits_walk_evid : forall e, fits_evid e -> walk_evid (any_of_evid e) = true.
Proof.
  induction e as [ | T a IH | P a t IH | k | P a IH | P a b IHa IHb | T x y C a b IHa IHb
                 | T c t f M a b IHa IHb | fs k IH | a b IHa IHb | P a r IH | a r IH | P a b c IHa IHb IHc
                 | a IH | T a b IHa IHb | T t P a IH | P a b IHa IHb | k ts | k ts] using native_evid_ind';
    cbn [fits_evid any_of_evid walk_evid]; intros Fe.
  - reflexivity.
  - destruct Fe as (FT & Fa). rewrite (fits_walk_type T FT), (IH Fa). reflexivity.
  - destruct Fe as (FP & Fa & Ft). rewrite (fits_walk_prop P FP), (IH Fa), (fits_walk_term t Ft). reflexivity.
  - reflexivity.
  - destruct Fe as (FP & Fa). rewrite (fits_walk_prop P FP), (IH Fa). reflexivity.
  - destruct Fe as (FP & Fa & Fb). rewrite (fits_walk_prop P FP), (IHa Fa), (IHb Fb). reflexivity.
  - destruct Fe as (FT & Fx & Fy & FC & Fa & Fb).
    rewrite (fits_walk_type T FT), (fits_walk_term x Fx), (fits_walk_term y Fy), (fits_walk_prop C FC), (IHa Fa),
      (IHb Fb). reflexivity.
  - destruct Fe as (FT & Fc & Ft & Ff & FM & Fa & Fb).
    rewrite (fits_walk_type T FT), (fits_walk_term c Fc), (fits_walk_term t Ft), (fits_walk_term f Ff),
      (fits_walk_prop M FM), (IHa Fa), (IHb Fb). reflexivity.
  - destruct Fe as (_ & Ffs & Fk). rewrite (facts_fit_walk fs IH Ffs), (fits_walk_certificate k Fk). reflexivity.
  - destruct Fe as (Fa & Fb). rewrite (IHa Fa), (IHb Fb). reflexivity.
  - destruct Fe as (FP & Fa). rewrite (fits_walk_prop P FP), (IH Fa). reflexivity.
  - exact (IH Fe).
  - destruct Fe as (FP & Fa & Fb & Fc). rewrite (fits_walk_prop P FP), (IHa Fa), (IHb Fb), (IHc Fc). reflexivity.
  - exact (IH Fe).
  - destruct Fe as (FT & Fa & Fb). rewrite (fits_walk_type T FT), (IHa Fa), (IHb Fb). reflexivity.
  - destruct Fe as (FT & Ft & FP & Fa).
    rewrite (fits_walk_type T FT), (fits_walk_term t Ft), (fits_walk_prop P FP), (IH Fa). reflexivity.
  - destruct Fe as (FP & Fa & Fb). rewrite (fits_walk_prop P FP), (IHa Fa), (IHb Fb). reflexivity.
  - destruct Fe as (_ & _ & Fts). exact (fits_walk_types ts Fts).
  - destruct Fe as (_ & _ & Fts). exact (fits_walk_types ts Fts).
Qed.

(* Such an object is the object of its tree. *)
Theorem prop_is_open : forall P, fits_prop P ->
  walk_prop (any_of_prop P) = true /\ enc_any_prop (any_of_prop P) = enc_prop P.
Proof.
  intros P F. pose proof (fits_walk_prop P F) as W. split; [exact W|].
  rewrite <- (walked_prop_object (any_of_prop P) W), filled_any_of_prop. reflexivity.
Qed.
Theorem evid_is_open : forall e, fits_evid e ->
  walk_evid (any_of_evid e) = true /\ enc_any_evid (any_of_evid e) = enc_evid e.
Proof.
  intros e F. pose proof (fits_walk_evid e F) as W. split; [exact W|].
  rewrite <- (walked_evid_object (any_of_evid e) W), filled_any_of_evid. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* One call of the guarded `check` on any objects of the two classes.        *)

Record open_call := OpenCall {
  open_machine : platform; open_low_byte_first : bool; open_depth : nat; open_before : state;
  open_definitions : list definition; open_revision : option nat; open_model : context;
  open_goal : any_prop; open_evidence : any_evid; open_limits : core_limits;
  open_context_argument : rv; open_goal_argument : rv; open_evidence_argument : rv; open_limits_argument : rv }.
Definition open_lies (c : open_call) (v : value) : Prop :=
  native (open_machine c) (open_low_byte_first c) kernel_underlying [v].
(* NativeObligations.callable, with the two objects any of their class. *)
Definition open_callable (c : open_call) : Prop :=
  below (next (open_before c)) (memory (open_before c)) /\
  context_of (open_definitions c) (open_model c) /\
  argument_is (open_before c) (enc_context (open_definitions c) (open_revision c)) (open_context_argument c) /\
  argument_is (open_before c) (enc_any_prop (open_goal c)) (open_goal_argument c) /\
  argument_is (open_before c) (enc_any_evid (open_evidence c)) (open_evidence_argument c) /\
  argument_is (open_before c) (enc_limits (open_limits c)) (open_limits_argument c) /\
  open_lies c (enc_context (open_definitions c) (open_revision c)) /\ open_lies c (enc_any_prop (open_goal c)) /\
  open_lies c (enc_any_evid (open_evidence c)) /\ open_lies c (enc_limits (open_limits c)).
Definition open_run (c : open_call) : option (outcome state rv) :=
  guarded (open_machine c) guarded_check_point
    [open_context_argument c; open_goal_argument c; open_evidence_argument c; open_limits_argument c]
    (open_depth c) (open_before c).
Definition has_gap (c : open_call) : Prop :=
  walk_prop (open_goal c) = false \/ walk_evid (open_evidence c) = false.

(* The registered call of an open one: the trees with their gaps closed. *)
Definition whole_call (c : open_call) : call :=
  Call (open_machine c) (open_low_byte_first c) (open_depth c) (open_before c) (open_definitions c)
    (open_revision c) (open_model c) (filled_prop (open_goal c)) (filled_evid (open_evidence c)) (open_limits c)
    (open_context_argument c) (open_goal_argument c) (open_evidence_argument c) (open_limits_argument c).
(* The open call of a registered one. *)
Definition open_of (c : call) : open_call :=
  OpenCall (machine c) (low_byte_first c) (depth c) (before c) (definitions c) (revision c) (model_context c)
    (any_of_prop (goal c)) (any_of_evid (evidence c)) (limits c)
    (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c).

Local Ltac project :=
  cbn [machine low_byte_first depth before definitions revision model_context goal evidence limits
       context_argument goal_argument evidence_argument limits_argument
       open_machine open_low_byte_first open_depth open_before open_definitions open_revision open_model
       open_goal open_evidence open_limits open_context_argument open_goal_argument open_evidence_argument
       open_limits_argument].

(* Arguments that pass both walks make a call the registered statements speak of. *)
Theorem whole_call_callable : forall c,
  open_callable c -> walk_prop (open_goal c) = true -> walk_evid (open_evidence c) = true -> callable (whole_call c).
Proof.
  intros c H WP We. unfold callable, lies, whole_call. project.
  rewrite (walked_prop_object (open_goal c) WP), (walked_evid_object (open_evidence c) We). exact H.
Qed.
Lemma whole_of_open : forall c, whole_call (open_of c) = c.
Proof.
  intros []. unfold whole_call, open_of. project. rewrite filled_any_of_prop, filled_any_of_evid. reflexivity.
Qed.
(* Every registered call is an open call that the guard lets through. *)
Theorem registered_call_is_open : forall c, callable c -> fits_prop (goal c) -> fits_evid (evidence c) ->
  open_callable (open_of c) /\ walk_prop (open_goal (open_of c)) = true
  /\ walk_evid (open_evidence (open_of c)) = true.
Proof.
  intros c H FP Fe. destruct (prop_is_open (goal c) FP) as [WP EP].
  destruct (evid_is_open (evidence c) Fe) as [We Ee].
  split; [|split; [exact WP|exact We]].
  unfold open_callable, open_lies, open_of. project. rewrite EP, Ee. exact H.
Qed.

(* ------------------------------------------------------------------------ *)
(* The statements about the run.                                             *)

(* The ending of a call that was given a gap: a Rejection, or no storage for
   one; memory as it was. *)
Definition refuses_gap (c : open_call) (o : option (outcome state rv)) : Prop :=
  match o with
  | None => True
  | Some (Returned after r) =>
      (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v)) /\
      memory after = memory (open_before c)
  | Some (Raised after e) =>
      memory after = memory (open_before c) /\ storage_failure e = true /\ failure_of (open_machine c) e
  | Some Undefined => False
  | Some Terminated => False
  end.
Definition native_kernel_refuses_gaps : Prop := forall c,
  open_callable c -> has_gap c -> refuses_gap c (open_run c).
Definition native_kernel_terminates_on_gaps : Prop := forall c, open_callable c -> has_gap c ->
  exists d, forall more,
    guarded (open_machine c) guarded_check_point
      [open_context_argument c; open_goal_argument c; open_evidence_argument c; open_limits_argument c]
      (d + more)%nat (open_before c) <> None.
Definition gap_refusal_reachable : Prop := exists c after v,
  open_callable c /\ has_gap c /\
  open_run c = Some (Returned after (RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v))).
(* On whole arguments the guarded text keeps the guarantee of the pinned one. *)
Definition native_kernel_keeps_whole : Prop := forall c, open_callable c ->
  walk_prop (open_goal c) = true -> walk_evid (open_evidence c) = true ->
  ends_exactly (whole_call c) (open_run c).

(* What the last statement gives of the calls the registered statements speak
   of: the guarded text ends on them as the pinned text is registered to. *)
Theorem guarded_ends_exactly : native_kernel_keeps_whole ->
  forall c, callable c -> fits_prop (goal c) -> fits_evid (evidence c) -> ends_exactly c (open_run (open_of c)).
Proof.
  intros Keeps c H FP Fe. destruct (registered_call_is_open c H FP Fe) as (Open & WP & We).
  pose proof (Keeps (open_of c) Open WP We) as Ends. rewrite (whole_of_open c) in Ends. exact Ends.
Qed.
