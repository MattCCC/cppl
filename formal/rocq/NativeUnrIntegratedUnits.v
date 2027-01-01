(* Finish the requested order of complete argument units on the same
   store, continuation and allocation history as the captured call. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxOrder NativeCxxSimpleCalls NativeCxxSemantics NativeCxxOrderBridge NativeKernelProgram
  NativeCxxTyping NativeKernelCallSites NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrRun NativeUnrRealize NativeUnrProgram NativeUnrHost
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrIntegrated NativeUnrIntegratedOrder NativeUnrIntegratedParameters NativeUnrIntegratedExecution.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrBufferSource
  NativeUnrParameterOrder NativeUnrDefaultOrders NativeUnrCallCoverage NativeUnrDeferredOrders
  NativeKernelImmediateExpression NativeUnrEveryPlatform NativeUnrTableMachine NativeUnrTableSource
  NativeUnrTableCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module C := NativeUnrCallCoverage.
Module D := NativeUnrDefaultOrders.
Module O := NativeUnrParameterOrder.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Local Abbreviation eval_at := (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks).
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation linked E d env ls :=
  (NativeUnrProgram.linked E kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks d env ls).
Local Abbreviation actual E sc env es := (NativeKernelImmediateExpression.actual_operands (choosing_as E) sc env es).
Local Abbreviation view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).

Local Lemma picked : forall ls es ms E sc env d n (last : option operand),
  linked E d env ls ->
  let us := prepared (value_unit (choosing_as E) kernel_layout) ms (actual E sc env es) in
  let ws := match last with Some u => us ++ [u] | None => us end in
  let size := List.length (O.source_args ls es) in
  let arity := match last with Some _ => S size | None => size end in
  map fst (ordered (List.length ws) n (indexed 0 ws)) = ordered arity n (seq 0 arity).
Proof.
  intros * Link us ws size arity.
  assert (Len : List.length us = size).
  { unfold us,size. rewrite prepared_length, NativeKernelImmediateExpression.retained_roles, length_map.
    rewrite (NativeUnrIntegratedParameters.names _ _ _ _ Link). reflexivity. }
  assert (Size : List.length ws = arity).
  { unfold ws,arity. destruct last; [rewrite length_app, Len; cbn [List.length]; lia|exact Len]. }
  rewrite <- Size, <- (indexed_first _ ws 0).
  set (xs := indexed 0 ws).
  assert (Map : Forall2 (fun (p : nat * operand) j => fst p = j) xs (map fst xs)).
  { clearbody xs. induction xs; constructor; auto. }
  pose proof (NativeUnrProgram.same_ordered _ _ _ (List.length ws) n _ _ Map) as Same.
  induction Same; cbn; congruence.
Qed.

(* A code numbers an order of the entire group. If one argument is
   implicit, remove just its position from the machine's choice. *)
Definition run_units method sc ls i es modes ms (extra : option (func * expr * rty)) :=
  let vs := group method sc ls i es modes in let asks := L.interfere vs in
  forall prior a sigma pi events E rho K own h c this ret,
    let k := dispatch method sc ls i es c this in
    let cmd := entry method sc ls i es c this modes ret in
    let H := integrated prior in
    start H source_octets (symbol a) (launch a sigma pi) ->
    NativeUnrTarget.path H (launch a sigma pi) events (Within point (E,(rho,PRunning cmd K own h))) ->
    let size := List.length (O.source_args ls es) in
    let arity := match extra with Some _ => S size | None => size end in
    forall order, Permutation order (seq 0 arity) ->
    exists n, ordered arity n (seq 0 arity) = order /\
    let code := match extra with
                | Some _ => D.explicit_code (List.length (O.source_args ls es)) n
                | None => n end in
    let t := fun j => if asks && Nat.eqb j (next (client h)) then code else turn (environment a) j in
    let j := ordered_call a t in
    exists init label, let s := launch j init label in
      let F := environment (NativeUnrEveryPlatform.answered j label) in
      let trace := if asks then events ++ [Tick] else events in
      let z := Within point (turning E t,(rho,PRunning
        (if asks then L.in_any_order code vs k ret else L.in_turn vs k ret)
        K own (if asks then ticked h else h))) in
      start H source_octets (symbol a) s /\ NativeUnrTarget.path H s trace z /\
      finished prior (symbol a) j init label trace z /\
      (asks = true -> turn F (next (client h)) = code) /\
      forall env d, linked F d env ls ->
        let B := choosing_as F in
        let call := if method then call_member (kernel B) c i this else kernel B i in
        let us := actual F sc env es in
        let ws := prepared (value_unit B kernel_layout) ms us in
        let units := match extra with
                     | Some (f,e,ty) => ws ++ [D.last_unit B f e ty]
                     | None => ws end in
        let y := view own h in
        let out := in_any_order n units call d (if asks then State (memory y) (S (next y)) else y) in
        map fst (ordered (List.length units) n (indexed 0 units)) = order /\
        argument_units B kernel_layout modes us call d y = out /\
        reaches F kernel_enter kernel_open out (entry method sc ls i es c this modes) y.

Local Ltac finish_order Schedule :=
  cbv beta delta [run_units];
  intros vs asks prior a sigma pi events E rho K own h c this ret k cmd H Begin Path size arity requested Perm;
  destruct (each_order_chosen _ _ _ Perm) as [n Chosen]; rewrite length_seq in Chosen;
  exists n; split; [exact Chosen|]; intros code t chosen;
  destruct (Schedule prior _ _ _ _ _ _ _ _ _ _ _ _ Begin Path code)
    as (init & label & Start & _ & Run & Turn & Replay);
  exists init,label;
  intros s F trace z;
  split; [exact Start|]; split; [exact Run|];
  split; [exact (proj2 (execute prior) _ _ _ _ _ _ Start Run)|];
  split; [exact Turn|].

Module M := NativeUnrTableMachine.
Module S := NativeUnrTableSource.
Module H := NativeUnrBufferMachine.

Local Definition forward_pair :=
  [ECall (EId "std::forward" [TyName "K" []]) [EId "key" []];
   ECall (EId "std::forward" [TyName "V" []]) [EId "value" []]].

(* OrderedTable::emplace binds both forwarding references before
   try_emplace. Resolve each named argument at the chosen position.
   Only the argument list is restored to parameter order. *)
Definition heap_units args :=
  forall batch T l key v order, Permutation order (indexed 0 args) ->
    let o := S.kernel_ops batch T in
    S.kernel_table batch T 137 [H.HLoc l;key;v] =
      match table_lookup 137%positive kernel_functions with
      | Some f =>
        let sc := scope_of f in
        S.bind_params kernel_names T o sc f (fn_params f) [key;v]
          [("this",S.BLvalue RAny l)] (fun env k =>
            S.eval_args kernel_names batch T o sc env (map snd order) (fun rs =>
              let values := if Nat.eqb (hd 0 (map fst order)) 0 then rs else rev rs in
              S.call_member batch T 24 136 (H.HLoc l) values (fun r =>
                S.o_into o (RPair (RClass 26%positive) (RInt KBool)) r (fun x => k (H.HVal x)))))
          M.TReturn
      | None => M.TStuck Control end.

Theorem heap_forwarded : heap_units forward_pair.
Proof.
  intros batch T l key v order Perm o. rewrite NativeUnrTableCode.enters_137.
  destruct (Permutation_length_2_inv (Permutation_sym Perm)) as [->| ->];
    destruct key,v; reflexivity.
Qed.

Local Definition missing (j : positive) e :=
  match e with
  | ECall head ((_::_::_) as es) =>
      match C.number head with
      | Some (_,i) =>
          match table_lookup i kernel_functions with
          | Some f =>
            if forallb (fun p => is_reference (par_type p)) (fn_params f) then
              flat_map (fun args =>
                match args,modes_for (param_kinds kernel_tables) i args with
                | _::_::_,None =>
                  if forallb keeps args && forallb reference_mode (NativeUnrDeferredOrders.plan f args)
                  then [] else [(j,e,args)]
                | _,_ => [] end) (retained es)
            else []
          | None => [] end
      | None => [] end
  | _ => [] end.

Local Lemma heap_site :
  flat_map (fun row => flat_map (missing (fst row)) (C.text (snd row))) kernel_functions =
    [(137%positive, ECall (EMethod EThis true 24 136) forward_pair, forward_pair)].
Proof. vm_compute. reflexivity. Qed.

Definition forwarded j head es args :=
  j = 137%positive /\ kernel_function j = None /\ head = EMethod EThis true 24 136 /\
  es = forward_pair /\ args = es /\ heap_units args.

Local Lemma reference_orders : forall j body head es method i sc ls f,
  In (j,body) kernel_functions -> In (ECall head es) (C.text body) ->
  C.number head = Some (method,i) -> table_lookup i kernel_functions = Some f ->
  let args := O.source_args ls es in
  2 <= List.length args -> modes_for (param_kinds kernel_tables) i args = None ->
  (forall p, In p (fn_params f) -> is_reference (par_type p) = true) ->
  forwarded j head es args \/ scheduled method sc ls i es None (NativeUnrDeferredOrders.plan f args).
Proof.
  intros * Fn Site Head Look args Many Modes Refs.
  assert (Len : 2 <= List.length es) by
    (pose proof (filter_length (fun e => negb (T.drops_self ls e)) es) as Size;
     rewrite <- Size; exact (Nat.le_trans _ _ _ Many (Nat.le_add_r _ _))).
  destruct (forallb keeps args && forallb reference_mode (NativeUnrDeferredOrders.plan f args)) eqn:Test.
  - right. apply andb_true_iff in Test as [Kept Plan].
    assert (Here : In (ECall head es) (C.syntax body)).
    { unfold C.syntax, C.body, C.outside. unfold C.text, function_expressions in Site.
      repeat rewrite in_app_iff in Site. repeat rewrite in_app_iff. tauto. }
    exact (reference_schedule method sc ls i es f (proj1 (C.scanned _ _ _ _ _ _ Fn Here Head Len))
      Look Many Modes Kept Plan).
  - left.
    assert (At : In (j,ECall head es,args)
      (flat_map (fun row => flat_map (missing (fst row)) (C.text (snd row))) kernel_functions)).
    { apply in_flat_map. exists (j,body). split; [exact Fn|].
      apply in_flat_map. exists (ECall head es). split; [exact Site|].
      assert (All : forallb (fun p => is_reference (par_type p)) (fn_params f) = true)
        by exact (proj2 (forallb_forall _ _) Refs).
      destruct es as [|x [|y es]]; cbn [List.length] in Len; try lia.
      cbn [missing fst]. rewrite Head, Look, All. apply in_flat_map.
      exists args. split; [apply O.possible_args|]. cbv beta.
      destruct args as [|a [|b rest]]; cbn [List.length] in Many; try lia.
      cbv iota. rewrite Modes,Test. now left. }
    rewrite heap_site in At. destruct At as [Eq|[]]. injection Eq as <- <- <- <-.
    split; [reflexivity|]. split; [vm_compute; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact heap_forwarded].
Qed.

Theorem initialization : forall j body head es method i sc ls,
  In (j,body) kernel_functions ->
  In (ECall head es) (C.text body) ->
  C.number head = Some (method,i) ->
  let args := O.source_args ls es in
  let modes := modes_for (param_kinds kernel_tables) i args in
  (match head with
   | EFunction _ => forall c this, eval_at sc ls (ECall head es) = entry method sc ls i es c this modes
   | EMethod obj through c _ => eval_at sc ls (ECall head es) =
       L.sequel (eval_at sc ls obj) (fun r =>
         if through then L.sequel (T.arrow (arrows kernel_tables) r)
           (fun q => entry method sc ls i es c q modes)
         else entry method sc ls i es c r modes)
   | _ => False end) /\
  exists f, table_lookup i kernel_functions = Some f /\
    if List.length args <? 2 then List.length (fn_params f) < 2 \/ C.unavailable f args
    else let ms := match modes with Some plan => plan | None => NativeUnrDeferredOrders.plan f args end in
      ((modes = None /\ (forall p, In p (fn_params f) -> is_reference (par_type p) = true) /\
        forwarded j head es args) \/
        run_units method sc ls i es modes ms None) /\
      forall p e tail,
        skipn (List.length args) (fn_defaults f) = Some e :: tail ->
        nth_error (fn_params f) (List.length args) = Some p ->
        is_reference (par_type p) = false ->
        (forall rs, List.length rs = List.length args -> C.rejected_span f (List.length es) rs e tail) \/
        (tail = [] /\ exists ty, resolved kernel_names (scope_of f) (par_type p) = Some ty /\
          run_units method sc ls i es modes ms (Some (f,e,ty))).
Proof.
  intros * Fn Site Head args modes.
  split.
  { destruct head; cbn [C.number] in Head; try discriminate;
      injection Head as <- <-; reflexivity. }
  destruct (C.captured_orders _ _ _ _ _ _ sc ls Fn Site Head) as (f & Look & Orders).
  exists f. split; [exact Look|]. fold args modes in Orders.
  destruct (List.length args <? 2) eqn:Many; [exact Orders|].
  intros ms. split.
  - destruct Orders as [_ Orders].
    assert (Ready :
      (modes = None /\ (forall p, In p (fn_params f) -> is_reference (par_type p) = true) /\
        forwarded j head es args) \/ scheduled method sc ls i es modes ms).
    { unfold ms. destruct modes eqn:Mode; [now right|].
      destruct Orders as [_ [Refs|[_ Plan]]]; [|now right].
      apply Nat.ltb_ge in Many.
      destruct (reference_orders _ _ _ _ _ _ sc ls _ Fn Site Head Look Many Mode Refs)
        as [Table|Schedule]; [left; exact (conj eq_refl (conj Refs Table))|now right]. }
    destruct Ready as [Table|Schedule]; [now left|right].
    finish_order Schedule. intros env d Link B call us ws units y out.
    split; [rewrite <- Chosen; exact (picked _ _ ms _ sc _ _ n None Link)|exact (Replay env d Link)].
  - intros p e tail Missing Param Value.
    pose proof (D.captured_omission _ _ _ _ _ _ sc ls _ _ _ _ Fn Site Head Look Missing Param Value) as Default.
    fold args modes ms in Default. rewrite Many in Default.
    destruct Default as [Bad|[Plain [Last [ty [TypeOf Schedule]]]]]; [now left|right].
    split; [exact Last|]. exists ty. split; [exact TypeOf|].
    subst method. finish_order Schedule. intros env d Link.
    destruct (Replay env d Link) as (order & run & _ & Eval & Machine & Any & _).
    intros B call us ws units y out.
    split; [rewrite <- Chosen; exact (picked _ _ ms _ sc _ _ n (Some (D.last_unit B f e ty)) Link)|].
    assert (Same : out = run call d (if asks then State (memory y) (S (next y)) else y)) by exact (Any n eq_refl).
    now rewrite Same.
Qed.
