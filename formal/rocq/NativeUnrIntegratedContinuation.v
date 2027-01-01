(* The next call can use the actual Context on either exit, including
   after a thrown allocation failure. Neither its input clock nor its
   platform or choice sequence is fixed by the previous call. *)
From Stdlib Require Import List ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelEncoding NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrHost NativeUnrEveryPlatform NativeUnrAnswering
  NativeUnrBufferEndpoint NativeUnrKernelMembers NativeUnrFreshHost
  NativeUnrIntegrated NativeUnrIntegratedOrder.
From CppL Require NativeUnrHistory NativeUnrImportedHistory.
Local Abbreviation real := (made_plainly point stepP exitP initial fit).

Definition retained i t :=
  match i with
  | Define x => fetch (memory t) (context_place x)
  | DefineGap x => fetch (memory t) (open_context_place x)
  | _ => Some (context_given i)
  end.

Lemma stored_context : forall i es o, post i es o ->
  exists t ds rev, NativeUnrHistory.final_store o = Some t /\ retained i t = Some (enc_context ds rev).
Proof.
  intros [c im|x|c im|x] es o [_ Result].
  - destruct Result as [_ R]. destruct o; try contradiction; do 3 eexists; split; reflexivity.
  - destruct o; cbn [extends_well] in Result; try contradiction.
    + destruct Result as [_ (M & _ & [(d & rev & g & v & g' & v' & _ & _ & _ & _ & _ & _ & F & _)|
        (e & _ & _ & F)])]; (do 3 eexists; split; [reflexivity|exact F]).
    + destruct Result as (_ & _ & _ & _ & F). do 3 eexists. split; [reflexivity|exact F].
  - destruct Result as [_ R]. destruct o; try contradiction; do 3 eexists; split; reflexivity.
  - destruct Result as [R _]. destruct o; cbn [refuses_definition] in R; try contradiction.
    + destruct R as (_ & _ & F). do 3 eexists. split; [reflexivity|exact F].
    + destruct R as (_ & _ & _ & F). do 3 eexists. split; [reflexivity|exact F].
Qed.

Theorem continue_after : forall prior f s i es u o,
  let G := integrated prior in
  start G source_octets f s -> observe_arguments G s = Some i ->
  NativeUnrTarget.path G s es u -> observe_exit G u = Some o ->
  post i es o /\
  exists t v, NativeUnrHistory.final_store o = Some t /\ retained i t = Some v /\ real v /\
    forall next_prior j sigma, context_given j = v -> owed j -> fit (environment j) ->
      exists pi, let H := integrated next_prior in let a := Calling point j sigma pi in
        start H source_octets (symbol j) a /\ completes H (answered j pi) a.
Proof.
  intros prior f [i sigma pi|z] a trace [l tau rho|y] o G Start Args Path End;
    try discriminate End; [|exact (False_rect _ (proj2 Start))].
  subst G. change (Some (answered i pi) = Some a) in Args. injection Args as <-.
  destruct (inside prior _ _ _ _ _ _ Start Path) as (es & _ & <- & O & Fit & Made & _ & W).
  assert (Pub : symbol (prepare prior i) = entry_point \/ symbol (prepare prior i) = define_point)
    by (destruct i; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 (integrated_refined prior) _ Pub) _ Start) as (a & Read & _ & _ & _ & Done).
  change (Some (answered i pi) = Some a) in Read. injection Read as <-.
  destruct (Done _ _ Path) as [_ Result]. rewrite End in Result. destruct Result as [_ Post].
  split; [exact Post|].
  destruct (stored_context _ _ _ Post) as (t & ds & rev & Store & Get).
  remember (enc_context ds rev) as v in Get.
  exists t,v. split; [exact Store|]. split; [exact Get|].
  assert (Real : real v).
  { pose proof (unlabel _ Made) as Before.
    destruct i as [c im|x|c im|x].
    - injection Get as <-. exact Before.
    - exact (Longer point stepP exitP initial fit (NativeUnrImportedHistory.imported x prior)
        sigma es y o t v Before O Fit W End Store Get).
    - injection Get as <-. exact Before.
    - exact (As_long point stepP exitP initial fit x sigma es y o t v Before O Fit W End Store Get). }
  split; [exact Real|]. intros next_prior j picks Same Ready Fits.
  apply ready_call; [exact Ready|exact Fits|now rewrite Same].
Qed.
