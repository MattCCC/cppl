(* On a single execution prefix a successful read of a local must
   follow the exact Begin that bound it. The opposite order would read
   at or above the allocation counter. *)
From Stdlib Require Import List String Bool ZArith Arith Relations.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxLogic NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine
  NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferLexical NativeUnrBufferOperandOrigin
  NativeUnrBufferCountOrigin NativeUnrBufferLinks NativeUnrBufferDefinitions.
From CppL Require NativeUnrBufferOrigins NativeUnrBufferSelector NativeUnrBufferPremise NativeUnrBufferPremiseText
  NativeUnrBufferEvidence NativeUnrBufferFields NativeUnrBufferSelected NativeUnrBufferDirect
  NativeUnrBufferGrants NativeUnrSource NativeUnrLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module Direct := NativeUnrBufferDirect.
Module History := NativeUnrBufferOrigins.
Module Selection := NativeUnrBufferSelector.AtSelection.
Module Premise := NativeUnrBufferPremise.
Module Text := NativeUnrSource.
Module L := NativeUnrLibrary.

Lemma born_before_read : forall i target path G sigma a k K s after v h,
  checking i -> owed i -> linear i target path ->
  path (Selection.positioned G sigma (Load (at_cell a) k) K s) after ->
  (exists J b, on_path path (Running (Begin v h) J b) /\ next b = a) ->
  Direct.allocation i (Selection.positioned G sigma (Load (at_cell a) k) K s) a v h.
Proof.
  intros * Check Ow [Along Order] Read (J & b & (H & tau & y & Open) & <-).
  destruct (Along _ _ Read) as (Run & Edge & _).
  destruct (Along _ _ Open) as (Start & Next & _).
  destruct (Order _ _ _ _ Open Read) as [Eq|[Forward|Reverse]].
  - discriminate Eq.
  - exists H,tau,J,b. split; [exact Start|]. split; [reflexivity|].
    destruct y as [I d]. destruct Next as [Eq (a & e & Step)].
    cbn [fst snd] in Eq,Step. injection Step as _ <-. now subst I.
  - pose proof (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Edge) Reverse) as Path.
    pose proof (proj1 (proj2 (proj2 (Direct.suffix_later _ _ _ Check Ow Path Run)))) as Clock.
    change (next s <= next b) in Clock.
    destruct (Direct.read_next i G sigma (at_cell (next b)) k K s Check Ow Run) as [w [Get _]].
    destruct (frames_along _ _ _ Ow Run) as (_ & (_ & _ & Below & _) & _).
    rewrite (NativeUnrBufferGrants.future_absent (at_cell (next b)) s Below Clock) in Get.
    discriminate Get.
Qed.

Definition anchored i point seen env e :=
  exists p, proof_parameter seen p /\ assoc "proof" env = Some (LRef (RClass C_ProofTerm) p) /\
    match e with
    | EUn UDeref (EArrow (EId x []) _) =>
        exists a q k, source_binding env x (at_cell a) /\ from_node seen p a q /\
          Direct.allocation i point a (VPtr q) k /\ guarded_pointer k
    | EUn UDeref (EMember _ _) => pointer_local seen p env "arithmetic" /\ watched seen p env "fact"
    | _ => False end.

Lemma anchored_at : forall i target path G sigma sc env e ret K s after,
  checking i -> owed i -> linear i target path ->
  let point := Selection.positioned G sigma (evaluated sc env e ret) K s in
  path point after -> argument_form e = true -> lexical (on_path path) env e ->
  anchored i point (on_path path) env e.
Proof.
  intros * Check Ow Whole point Path Form (p & Bound & Name & Local).
  exists p. split; [exact Bound|]. split; [exact Name|].
  unfold argument_form in Form.
  repeat lazymatch type of Form with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Form
  end.
  - exact Local.
  - apply andb_prop in Form as [Form Tag]. apply andb_prop in Form as [Arg Ref].
    destruct (NativeUnrBufferPremiseText.no_indirect _ sc Arg) as [Token [Iter _]].
    apply negb_true_iff in Ref. destruct (intern _ _) as [g|] eqn:Field; [|discriminate Tag].
    destruct Local as (a & q & At & Origin).
    pose proof Origin as (n & t & j & w & J & h & b & k & _ & _ & _ & _ & c & _ & Started & Eq & Guard).
    exists a,q,k. split; [exists RPtr; now left|]. split; [exact Origin|]. split; [|exact Guard].
    unfold point, evaluated in Path |- *. cbn [Text.eval] in Path |- *.
    rewrite Token,Iter,Field,Ref in Path |- *. unfold Text.variable_named in Path |- *.
    rewrite At in Path |- *. unfold Text.arrow, L.sequel, L.done, L.read, L.load in Path |- *.
    refine (born_before_read _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Whole Path _).
    exists J,c. exact (conj Started Eq).
Qed.

Theorem reserve_lexical : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists proof q v h sc env e J t ret H tau after path,
    let target := Selection.positioned G sigma (Load (NativeCxxValue.member q F_facts) h) K s in
    let x := Selection.positioned H tau (evaluated sc env e ret) J t in
    led i G (snd target) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    NativeUnrBufferEvidence.selected (memory s) proof q /\
    NativeUnrBufferSelected.lost i (memory s) proof /\
    source_named env e /\ Premise.fifth_form 321 sc e = true /\
    led i H (snd x) /\ History.advances i x after /\ History.follows i after target /\
    linear i target path /\ path x after /\ anchored i x (on_path path) env e /\
    forall a w, Premise.supplied_by (memory t) env e a w ->
      projects a proof /\ fetch (memory t) proof = Some w /\ ~ argument_slot i a.
Proof.
  intros * Check Ow Bad.
  destruct (reserve_witnessed _ _ _ _ _ _ _ _ Check Ow Bad)
    as (proof & q & v & h & sc & env & e & J & t & ret & Ld & Read & Count & Call &
      Pick & Lost & Name & Form & (H & tau & y & path & Whole & There & Arg & Local) & Result).
  destruct (proj1 Whole _ _ There) as [Run [Edge Tail]].
  exists proof,q,v,h,sc,env,e,J,t,ret,H,tau,y,path.
  pose proof (anchored_at _ _ _ H tau sc env e ret J t y Check Ow Whole There Arg Local) as Start.
  exact (conj Ld (conj Read (conj Count (conj Call (conj Pick (conj Lost
    (conj Name (conj Form (conj Run (conj Edge (conj Tail
      (conj Whole (conj There (conj Start Result)))))))))))))).
Qed.
