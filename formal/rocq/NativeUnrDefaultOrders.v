(* The position of an omitted default competes with the explicit
   parameters. Insert its complete argument unit into an arbitrary
   arranged execution, preserving exceptions and the current clock. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics
  NativeCxxPermutations NativeCxxOrderBridge NativeKernelProgram NativeKernelCallSites
  NativeKernelBindingContinuations NativeUnrRun NativeUnrParameterOrder NativeUnrParameterDefaults.
From CppL Require NativeCxxUnits NativeKernelImmediateCall NativeUnrSource NativeUnrLibrary.
From CppL Require NativeUnrTarget NativeUnrMachine NativeUnrRealize
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations NativeUnrScope
  NativeUnrHost NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrIntegrated NativeUnrIntegratedOrder.
From CppL Require NativeUnrProgram NativeUnrIntegratedParameters NativeUnrDeferredOrders
  NativeUnrEveryPlatform NativeUnrBufferSource NativeKernelImmediateExpression.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Opaque conversion_depth.

Local Lemma last_result : forall r rs, put_result (List.length rs) r rs = rs ++ [r].
Proof. intros. unfold put_result. now rewrite firstn_all, skipn_all. Qed.

Local Lemma after_result : forall j x rs r, j <= List.length rs ->
  put_result j x (rs ++ [r]) = put_result j x rs ++ [r].
Proof.
  induction j as [|j IH]; intros x [|y ys] r Le; [reflexivity|reflexivity|inversion Le|].
  change (y :: put_result j x (ys ++ [r]) = y :: (put_result j x ys ++ [r])).
  f_equal. apply IH. exact (le_S_n _ _ Le).
Qed.

Lemma insert : forall u v, (forall d s, act u d s = Some (Returned s v)) ->
  forall us order run, arranged rv us order run ->
  forall front back, order = front ++ back ->
  exists full, arranged rv (us ++ [u]) (front ++ u :: back) full /\
    forall k d s, full k d s = run (fun rs => k (rs ++ [v])) d s.
Proof.
  intros u v Ready us order run Plan. induction Plan as [|left a right rest run P IH];
    intros front back Order.
  - destruct front as [|x xs]; [|discriminate Order]. cbn [app] in Order. subst back.
    eexists. split; [apply (choose_argument rv [] u []); constructor|].
    intros k d s. unfold chain. now rewrite Ready.
  - destruct front as [|x xs].
    + cbn [app] in Order. subst back.
      pose proof (choose_argument rv left a right rest run P) as All.
      set (qs := left ++ a :: right) in *.
      pose proof (choose_argument rv qs u [] (a :: rest) _ ltac:(rewrite app_nil_r; exact All)) as New.
      eexists. split; [exact New|].
      intros k d s. unfold chain at 1. rewrite Ready.
      apply (arranged_lengths _ _ _ _ All (fun rs => k (put_result (List.length qs) v rs))
        (fun rs => k (rs ++ [v])) d). intros rs t Len. now rewrite <- Len,last_result.
    + injection Order as <- Rest.
      destruct (IH xs back Rest) as (full & More & Same).
      rewrite <- app_assoc in More. rewrite <- app_assoc. cbn [app].
      eexists. split; [apply (choose_argument rv left a (right ++ [u])); exact More|].
      intros k d s. apply chain_pointwise. intros r depth y.
      rewrite Same. apply (arranged_lengths _ _ _ _ P). intros rs t Len.
      rewrite after_result; [reflexivity|rewrite Len, length_app; lia].
Qed.

(* The entries with competing defaults are free or static. There is
   no implicit receiver conversion or defaulted constructor to skip. *)
Definition can_omit f :=
  existsb (fun o => match o with Some _ => true | _ => false end) (fn_defaults f).
Definition direct_default f :=
  (String.eqb (fn_class f) "" || fn_static f) && negb (defaulted_constructor f).
Local Lemma direct : forall i f, kernel_function i = Some f ->
  2 <= List.length (fn_params f) -> forall n e,
  skipn n (fn_defaults f) = [Some e] -> direct_default f = true.
Proof.
  intros * Found Enough n e Missing.
  assert (All : forallb (fun row => let g := snd row in
    implb ((2 <=? List.length (fn_params g)) && can_omit g) (direct_default g))
    kernel_functions = true) by (vm_compute; reflexivity).
  assert (Look : table_lookup i kernel_functions = Some f).
  { unfold kernel_function in Found. revert Found. generalize (table_lookup i kernel_functions).
    intros [g|] H; [|discriminate H]. destruct (at_heap_level g); [discriminate H|exact H]. }
  pose proof (proj1 (forallb_forall _ _) All _ (lookup_member _ _ _ Look)) as Kinds.
  assert (Yes : can_omit f = true).
  { apply existsb_exists. exists (Some e). split; [|reflexivity].
    rewrite <- (firstn_skipn n (fn_defaults f)), Missing. apply in_or_app. right. now left. }
  cbn [snd] in Kinds. rewrite Yes,(proj2 (Nat.leb_le _ _) Enough) in Kinds. exact Kinds.
Qed.

Local Lemma bind_last : forall f p v w,
  (forall E env (k : environment -> exec rv) d s,
    declare kernel_names kernel_layout E (scope_of f) (par_type p) (par_name p) v env k d s =
    declare kernel_names kernel_layout E (scope_of f) (par_type p) (par_name p) w env k d s) ->
  forall E rs ps, nth_error ps (List.length rs) = Some p ->
  forall env (k : environment -> exec rv) d s,
    bind_params kernel_names kernel_layout E (scope_of f) ps (rs ++ [v]) env k d s =
    bind_params kernel_names kernel_layout E (scope_of f) ps (rs ++ [w]) env k d s.
Proof.
  intros f p v w Same E rs. induction rs as [|r rs IH]; intros [|q ps] At env k d s;
    try discriminate At; cbn [bind_params app].
  - injection At as ->. apply Same.
  - apply declare_pointwise. intros. apply IH. exact At.
Qed.

Local Lemma enter_with_default : forall i f rs e v w,
  kernel_function i = Some f -> 2 <= List.length (fn_params f) ->
  skipn (List.length rs) (fn_defaults f) = [Some e] ->
  (forall E call (h : list rv -> exec rv),
    complete kernel_names kernel_global kernel_layout E kernel_tables call
      (scope_of f) f rs h = h (rs ++ [w])) ->
  (forall E env (k : environment -> exec rv) d s,
    bind_params kernel_names kernel_layout E (scope_of f) (fn_params f) (rs ++ [v]) env k d s =
    bind_params kernel_names kernel_layout E (scope_of f) (fn_params f) (rs ++ [w]) env k d s) ->
  forall E d s, kernel E i (rs ++ [v]) d s = kernel E i rs d s.
Proof.
  intros * Found Enough Missing Done Same E [|d] s; [reflexivity|].
  pose proof (direct _ _ Found Enough _ _ Missing) as No.
  apply andb_true_iff in No as [Ordinary Constructor]. apply negb_true_iff in Constructor.
  assert (Full : List.length (fn_defaults f) = List.length (rs ++ [v])).
  { pose proof (length_skipn (List.length rs) (fn_defaults f)) as Len.
    rewrite Missing in Len. rewrite length_app. cbn [List.length] in Len |- *. lia. }
  unfold kernel. cbn [kernel_at]. unfold kernel_body. rewrite Found.
  unfold run_function. cbv zeta.
  destruct (fn_body f) as [body|]; [|now rewrite Constructor].
  destruct (kind_of kernel_names (scope_of f) (fn_return f)); [|reflexivity].
  rewrite Ordinary, NativeKernelImmediateCall.saturated by exact Full. rewrite Done.
  destruct (fn_noexcept f); [unfold quiet; now rewrite Same|apply Same].
Qed.

Definition last_unit E f e t :=
  value_unit E kernel_layout
    (operand_of kernel_names kernel_global kernel_tables (scope_of f) [] e
       (eval kernel_names kernel_global kernel_layout E kernel_tables
         (kernel E) (scope_of f) [] e)) (NativeCxxUnits.ByValue t).

(* The explicit units can move, allocate, throw, or fail before the
   default is reached. The comparison uses the numbered callee itself. *)
Theorem omitted : forall i f args e tail,
  kernel_function i = Some f -> 2 <= List.length (fn_params f) ->
  modes_for (param_kinds kernel_tables) i args = None ->
  skipn (List.length args) (fn_defaults f) = Some e :: tail ->
  tail = [] /\ exists p t v, nth_error (fn_params f) (List.length args) = Some p /\
    resolved kernel_names (scope_of f) (par_type p) = Some t /\
    (forall code still, L.act (T.machine_unit kernel_layout code
       (T.operand_of e still (T.eval kernel_names kernel_global kernel_layout kernel_tables
         kernel_marks (scope_of f) [] e)) (NativeCxxUnits.ByValue t)) = L.done (RVal v)) /\
    forall E us order run, List.length us = List.length args ->
      arranged rv us order run -> forall front back, order = front ++ back ->
      let u := last_unit E f e t in
      exists full, arranged rv (us ++ [u]) (front ++ u :: back) full /\
        forall d s, full (kernel E i) d s = run (kernel E i) d s.
Proof.
  intros * Found Enough Mode Missing.
  destruct (default_at _ _ _ _ _ Found Enough Mode Missing)
    as (-> & p & t & w & v & Param & Ty & Read & Span & Conv).
  destruct (silent_initialization _ _ _ _ Read Span Conv) as (Machine & Eval & Init & Pure).
  split; [reflexivity|]. exists p,t,v. split; [exact Param|]. split; [exact Ty|].
  split; [intros; apply Machine|].
  intros E us order run Len Plan front back Eq u.
  destruct (insert u (RVal v) (Eval E (kernel E) (scope_of f) []) _ _ _ Plan _ _ Eq)
    as (full & More & Same).
  exists full. split; [exact More|]. intros d s. rewrite Same.
  apply (arranged_lengths _ _ _ _ Plan). intros rs y Size. rewrite Len in Size.
  assert (Last : skipn (List.length rs) (fn_defaults f) = [Some e]) by now rewrite Size.
  apply (enter_with_default i f rs e (RVal v) (RVal w) Found Enough Last).
  - intros B call h. exact (proj2 (completes_last f rs e w Last Read B call rv
      (fun xs => NativeUnrLibrary.done (RVal VUnit)) h)).
  - intros B env k depth z. eapply (bind_last f p); [|now rewrite Size].
    intros C ls h fuel x. symmetry.
    exact (proj2 (default_installed f p t w v Ty Span Init Pure C rv None [] ls
      (fun _ => NativeUnrLibrary.done (RVal VUnit)) h fuel x)).
Qed.

(* When an identifier is lambda self the argument list shrinks. The
   only omitted defaults at a scanned site still leave two explicit
   operands, even if every identifier that could drop is dropped. *)
Definition enough_explicit (row : site) :=
  match table_lookup (fst row) kernel_functions with
  | None => false
  | Some f => forallb (fun args =>
      match skipn (List.length args) (fn_defaults f) with
      | Some _ :: _ => 2 <=? List.length args | _ => true end)
      (retained (snd row))
  end.
Local Lemma competing : forall method i es ls f e ds,
  In (i,es) (sites method) -> table_lookup i kernel_functions = Some f ->
  skipn (List.length (source_args ls es)) (fn_defaults f) = Some e :: ds ->
  2 <= List.length (source_args ls es).
Proof.
  intros * Site Found Missing.
  assert (All : forallb enough_explicit (sites method) = true)
    by (destruct method; vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) All _ Site) as Here.
  unfold enough_explicit in Here. cbn [fst snd] in Here. rewrite Found in Here.
  pose proof (proj1 (forallb_forall _ _) Here _ (NativeUnrParameterOrder.possible_args ls es)) as Good.
  cbv beta in Good. rewrite Missing in Good. now apply Nat.leb_le.
Qed.

Import NativeUnrTarget NativeUnrMachine NativeUnrRealize NativeKernelSourceDispatch
  NativeSourceOctets KernelEntry NativeObligations NativeUnrScope NativeUnrHost NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferEndpoint NativeUnrIntegrated NativeUnrIntegratedOrder.

Module A := NativeUnrIntegratedParameters.
Module O := NativeUnrDeferredOrders.
Module I := NativeKernelImmediateExpression.
Local Abbreviation launch a sigma pi := (Calling point a sigma pi).

(* Keep the original continuation and allocator for each explicit order.
   Before, between or after its units the initialized default can be
   inserted without changing which event or refusal is observed. *)
Theorem reached_omission : forall method sc ls i es f p e tail,
  In (i,es) (sites method) ->
  table_lookup i kernel_functions = Some f ->
  let args := source_args ls es in
  modes_for (param_kinds kernel_tables) i args = None ->
  skipn (List.length args) (fn_defaults f) = Some e :: tail ->
  nth_error (fn_params f) (List.length args) = Some p ->
  is_reference (par_type p) = false ->
  method = false /\ tail = [] /\ exists ty,
    resolved kernel_names (scope_of f) (par_type p) = Some ty /\
    let vs := A.roles sc ls es in let asks := L.interfere vs in
    forall prior a sigma pi events E rho K own h c this ret,
    let k := A.dispatch method sc ls i es c this in
    let cmd := A.entry method sc ls i es c this None ret in
    start (integrated prior) source_octets (symbol a) (launch a sigma pi) ->
    NativeUnrTarget.path (integrated prior) (launch a sigma pi) events
      (Within point (E,(rho,PRunning cmd K own h))) ->
    forall code,
    let t := fun n => if asks && Nat.eqb n (next (client h)) then code else turn (environment a) n in
    let j := ordered_call a t in
    exists init label, let s := launch j init label in
      let invocation := NativeUnrEveryPlatform.answered j label in
      let F := environment invocation in
      start (integrated prior) source_octets (symbol a) s /\
      completes (integrated prior) invocation s /\
      NativeUnrTarget.path (integrated prior) s (if asks then events ++ [Tick] else events)
        (Within point (turning E t,(rho,PRunning
          (if asks then L.in_any_order code vs k ret else L.in_turn vs k ret)
          K own (if asks then ticked h else h)))) /\
      (asks = true -> turn F (next (client h)) = code) /\
      forall env d,
        NativeUnrProgram.linked F kernel_enter kernel_names kernel_global kernel_layout
          kernel_tables kernel_marks d env ls ->
        let B := choosing_as F in let call := kernel B i in
        let us := I.actual_operands B sc env es in
        let ws := prepared (value_unit B kernel_layout) (O.plan f args) us in
        let y := NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h in
        let z := if asks then State (memory y) (S (next y)) else y in
        let u := last_unit B f e ty in
        exists order run, arranged rv ws order run /\
          argument_units B kernel_layout None us call d y = run call d z /\
          reaches F kernel_enter kernel_open (run call d z) (A.entry method sc ls i es c this None) y /\
          forall front back, order = front ++ back ->
            exists full, arranged rv (ws ++ [u]) (front ++ u :: back) full /\
              full call d z = run call d z.
Proof.
  intros method sc ls i es f p e tail Site Look args Mode Missing Param Value.
  pose proof (competing _ _ _ _ _ _ _ Site Look Missing) as Many.
  pose proof (A.parameter_orders method sc ls i es) as All.
  cbv zeta in All. fold args in All. rewrite Mode in All.
  destruct (All Site Many) as (g & At & Form & Case).
  rewrite Look in At. injection At as <-.
  destruct Case as [Refs|[Found Schedule]].
  { rewrite (Refs _ (nth_error_In _ _ Param)) in Value. discriminate. }
  assert (Enough : 2 <= List.length (fn_params f)).
  { apply (Nat.le_trans _ (List.length args)); [exact Many|].
    apply Nat.lt_le_incl, nth_error_Some. rewrite Param. discriminate. }
  destruct (omitted _ _ _ _ _ Found Enough Mode Missing) as (-> & q & ty & v & At & Ty & _ & Insert).
  rewrite Param in At. injection At as <-.
  assert (Direct : method = false).
  { rewrite Form. unfold NativeUnrParameterOrder.member.
    pose proof (direct _ _ Found Enough _ _ Missing) as Kind.
    apply negb_false_iff, orb_true_iff. left. exact (proj1 (proj1 (andb_true_iff _ _) Kind)). }
  clear Form. subst method. split; [reflexivity|]. split; [reflexivity|]. exists ty. split; [exact Ty|].
  intros vs asks prior a sigma pi events E rho K own h c this ret k cmd Begin Path code t j.
  destruct (Schedule prior a sigma pi events E rho K own h c this ret Begin Path code)
    as (init & label & Start & Done & Walk & Turn & Replay).
  exists init,label. intros s invocation F.
  split; [exact Start|]. split; [exact Done|]. split; [exact Walk|]. split; [exact Turn|].
  intros env d Link B call us ws y z u.
  destruct (Replay env d Link) as [Eval Machine].
  destruct (chosen_arranged rv code ws) as (order & run & Plan & Run).
  exists order,run. split; [exact Plan|]. rewrite <- (Run call d z).
  split; [exact Eval|]. split; [exact Machine|].
  assert (Len : List.length ws = List.length args).
  { unfold ws,us,args. rewrite prepared_length, I.retained_roles, length_map.
    rewrite (A.names _ _ _ _ Link). reflexivity. }
  intros front back Eq. destruct (Insert B ws order run Len Plan front back Eq) as (full & More & Same).
  exists full. split; [exact More|]. rewrite Run. exact (Same d z).
Qed.
