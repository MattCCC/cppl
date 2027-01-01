(* Forwarded arguments bind to the argument itself. Do this at the
   operand's own turn and keep the original dispatch, including the
   distinction between an lvalue and an xvalue. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder
  NativeCxxOrderBridge NativeCxxTyping NativeCxxParser NativeKernelProgram NativeKernelSourceDispatch
  NativeKernelCallSites NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrRun NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferHost NativeUnrBufferEndpoint NativeUnrIntegrated NativeUnrCallCoverage
  NativeUnrIntegratedOrder.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrOrder NativeCxxUnits NativeUnrEveryPlatform
  NativeUnrArgumentPositions NativeUnrParameterOrder NativeUnrPrimitiveReads NativeUnrPrimitiveOperands
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableSearch NativeUnrTableDispatch
  NativeUnrSpecialCode NativeUnrMarks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module O := NativeUnrOrder.
Module D := NativeUnrParameterOrder.
Module R := NativeUnrPrimitiveReads.
Module P := NativeUnrPrimitiveOperands.
Module F := NativeUnrTableRegistrationFlow.
Module Entry := NativeUnrTableRegistrationInput.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation run E rho c K own h := (Within point ((E,(rho,PRunning c K own h)) : point)).
Local Abbreviation control := (NativeUnrTarget.Action Control).

Definition forward (x : nat * L.operand) :=
  (fst x,T.machine_unit kernel_layout None (snd x) NativeCxxUnits.ByReference).
Definition arranged (ws : list L.operand) order (k : list rv -> L.prog rv) :=
  O.arrangement ws (map forward order) k.

Local Lemma binding : forall ws order k, arranged ws order k = O.arrangement ws order k.
Proof.
  intros ws order k. unfold arranged,O.arrangement.
  assert (Same : @L.each rv (map forward order) = @L.each rv order).
  { induction order as [|[i x] tail IH]; [reflexivity|]. cbn [map L.each forward fst snd].
    rewrite IH. reflexivity. }
  now rewrite Same.
Qed.

Definition delivered prior i trace E rho K own h ws k ret :=
  let asks := L.interfere ws in let pick := existsb L.spends ws in
  forall order, Permutation order (indexed 0 ws) ->
  exists t init label, let j := ordered_call i t in let s := launch j init label in
    let H := integrated prior in
    (forall n, asks = false \/ pick = true \/ n <> next (client h) -> t n = turn (environment i) n) /\
    start H source_octets (symbol i) s /\ completes H (NativeUnrEveryPlatform.answered j label) s /\
    NativeUnrTarget.path H s (if asks then trace ++ [if pick then control else Tick] else trace)
      (run (turning E t) (if asks && pick then fun n => rho (S n) else rho)
        (arranged ws order k ret) K own (if asks && negb pick then ticked h else h)).

Local Lemma deliver : forall prior i sigma pi trace E rho K own h ws k ret,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s trace (run E rho (L.operands false ws k ret) K own h) ->
  (existsb L.spends ws = true -> L.working ws <= 1) ->
  (L.interfere ws = false -> (forall op, L.in_turn ws k ret <> Stuck op) ->
    forall order, Permutation order (indexed 0 ws) -> O.arrangement ws order k ret = L.in_turn ws k ret) ->
  delivered prior i trace E rho K own h ws k ret.
Proof.
  intros prior i sigma pi trace E rho K own h ws k ret H s Start Here Free Quiet.
  intros order Perm. rewrite binding. unfold L.operands in Here.
  destruct (L.interfere ws) eqn:Asks.
  - set (pick := existsb L.spends ws).
    assert (Shape : NativeUnrTarget.path H s trace
      (run E rho ((if pick then Arrange else Choose) (fun n => L.in_any_order n ws k ret)) K own h)).
    { unfold pick. destruct (existsb L.spends ws); [rewrite (proj2 (Nat.leb_le _ _) (Free eq_refl)) in Here|];
        exact Here. }
    destruct (every_order prior _ _ _ _ _ _ _ _ _ rv ws k ret pick Start Shape order Perm)
      as (t & init & label & Keep & Begin & Done & Walk).
    exists t,init,label. cbv zeta.
    split; [intros n [Bad|Other]; [discriminate|apply Keep; exact Other]|].
    split; [exact Begin|]. split; [exact Done|]. destruct pick; exact Walk.
  - rewrite (Quiet eq_refl (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Here) order Perm).
    destruct (reschedule prior _ _ _ _ _ _ _ _ _ _ Start Here (turn (environment i)) rho
      ltac:(intros; reflexivity)) as (init & label & Begin & Done & Walk & _).
    exists (turn (environment i)),init,label.
    exact (conj (fun _ _ => eq_refl) (conj Begin (conj Done Walk))).
Qed.

(* Check the actual retained arguments, including a possible omitted
   recursive self. In a quiet group either all names are inert or
   a single argument appears beside a boolean literal. *)
Local Abbreviation evaluate := (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks).
Local Definition unit_at sc ls e := T.operand_of e
  (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls e) (evaluate sc ls e).
Local Definition plain e := match e with EId x [] => P.bare_name x | _ => false end.
Local Definition steady args :=
  match args with
  | [] | [_] | [_;EBool _] => true
  | _ => forallb plain args end.
Local Definition plan args :=
  let us := map (unit_at (Scope [] "" "" []) []) args in
  negb (existsb L.spends us) && (L.interfere us || steady args).

Local Lemma roles : forall sc ls es sc' ls',
  let a := map (unit_at sc ls) es in let b := map (unit_at sc' ls') es in
  existsb L.spends a = existsb L.spends b /\ L.interfere a = L.interfere b.
Proof.
  intros sc ls es sc' ls' a b.
  assert (Same : existsb L.spends a = existsb L.spends b /\
      existsb L.acts a = existsb L.acts b /\ L.concerned a = L.concerned b).
  { unfold a,b. induction es as [|e es [Sp [Acts Size]]]; [repeat split|].
    cbn [map existsb L.concerned]. rewrite Sp,Acts,Size. repeat split. }
  unfold L.interfere. destruct Same as (Sp & Acts & Size). now rewrite Sp,Acts,Size.
Qed.

Local Lemma quiet : forall sc ls args, steady args = true ->
  let ws := map (unit_at sc ls) args in
  forall (k : list rv -> L.prog rv) ret, (forall op, L.in_turn ws k ret <> Stuck op) ->
    forall order, Permutation order (indexed 0 ws) -> O.arrangement ws order k ret = L.in_turn ws k ret.
Proof.
  intros sc ls [|x [|y tail]] Idle ws k ret Safe order Perm.
  - symmetry in Perm. apply Permutation_nil in Perm. now subst.
  - rewrite (Permutation_length_1_inv (Permutation_sym Perm)). reflexivity.
  - assert (Bool : (exists b, y = EBool b /\ tail = []) \/ forallb plain (x::y::tail) = true).
    { destruct tail,y; first [right; exact Idle|left; eexists; now split]. }
    destruct Bool as [(b & -> & ->)|Names].
    + destruct (Permutation_length_2_inv (Permutation_sym Perm)) as [->| ->]; reflexivity.
    + assert (All : Forall P.simple ws).
      { unfold ws. apply Forall_forall. intros u InU. apply in_map_iff in InU as (e & <- & At).
        pose proof (proj1 (forallb_forall _ _) Names _ At) as One.
        destruct e; try discriminate. destruct l; try discriminate. exact (proj1 (P.named _ sc ls One)). }
      destruct (P.ready _ All k ret Safe) as (rs & Ready).
      rewrite (P.raw _ _ Ready _ Perm k ret), (O.in_turn_given _ _ _ (P.given _ _ Ready)). reflexivity.
Qed.

Definition candidate head :=
  match head with
  | EMember _ _ | EArrow _ _ => true
  | EId name [] => String.eqb name "std::swap" || String.eqb name "std::min"
  | _ => false end.
Definition referred head :=
  match head with
  | EMember _ name | EArrow _ name => member_of name ["emplace";"try_emplace";"emplace_back"]
  | _ => candidate head end.
(* Reader forwards a key beside a braced integer. Its type is resolved
   in the declaring function. The literal reads no local binding. *)
Definition moved_literal sc es :=
  match es with
  | [ECall (EId name []) [EId _ []]; (EBraced _ [EInt _ _] as lit)] =>
      String.eqb name "std::move" &&
      T.rests kernel_names kernel_global kernel_layout kernel_tables sc [] lit
  | _ => false end.

Local Lemma literal_order : forall sc es, moved_literal sc es = true ->
  forall ls, let ws := P.units sc ls es in L.interfere ws = true /\ L.working ws <= 1.
Proof.
  intros sc es Pair ls. unfold moved_literal in Pair.
  repeat match type of Pair with
  | (match ?a with _ => _ end) = true => destruct a; try discriminate Pair
  end.
  apply andb_true_iff in Pair as [Name Rest]. apply String.eqb_eq in Name. subst.
  split; [reflexivity|].
  assert (Idle : forall N g l tbl ty z suf,
    T.rests N g l tbl sc ls (EBraced ty [EInt z suf]) =
    T.rests N g l tbl sc [] (EBraced ty [EInt z suf])).
  { intros. cbv beta iota zeta fix delta [T.rests T.resting T.drops_self]. reflexivity. }
  cbn [P.units T.roles_in T.drops_self L.working T.operand_of L.rests].
  rewrite Idle, Rest. match goal with |- context [if ?rest then _ else _] => destruct rest end; lia.
Qed.

Local Definition missing (n : positive) f e :=
  match e with
  | ECall head ((_::_::_) as es) =>
      if candidate head && negb (at_heap_level f) &&
         negb (referred head && (forallb plan (retained es) || moved_literal (scope_of f) es))
      then [(n,SExpr e)] else []
  | _ => [] end.
Local Lemma all_checked :
  flat_map (fun row => flat_map (missing (fst row) (snd row)) (text (snd row))) kernel_functions =
    [(443%positive,F.record_variable)].
Proof. vm_compute. reflexivity. Qed.

Local Lemma classified : forall n f head es,
  kernel_function n = Some f -> In (ECall head es) (text f) ->
  candidate head = true -> 2 <= List.length es ->
  (n = 443%positive /\ SExpr (ECall head es) = F.record_variable) \/
    (referred head = true /\ (forallb plan (retained es) = true \/ moved_literal (scope_of f) es = true)).
Proof.
  intros n f head [|x [|y es]] Found Site Group Many; try solve [cbn [List.length] in Many; lia].
  unfold kernel_function in Found. destruct (table_lookup n kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Body; [discriminate|]. injection Found as ->.
  pose proof (NativeUnrSpecialCode.table_lookup_in _ _ _ _ Look) as Fn.
  destruct (referred head && (forallb plan (retained (x::y::es)) ||
    moved_literal (scope_of f) (x::y::es))) eqn:Good;
    [right; now rewrite andb_true_iff, orb_true_iff in Good|left].
  assert (InAll : In (n,SExpr (ECall head (x::y::es)))
    (flat_map (fun row => flat_map (missing (fst row) (snd row)) (text (snd row))) kernel_functions)).
  { apply in_flat_map. exists (n,f). split; [exact Fn|].
    apply in_flat_map. eexists. split; [exact Site|].
    cbn [missing fst snd]. rewrite Body,Group,Good. now left. }
  rewrite all_checked in InAll. destruct InAll as [Eq|[]].
  exact (conj (f_equal fst (eq_sym Eq)) (f_equal snd (eq_sym Eq))).
Qed.

Local Lemma ordinary : forall prior i sigma pi trace E rho K own h sc ls es k ret,
  let H := integrated prior in let s := launch i sigma pi in let ws := P.units sc ls es in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s trace (run E rho (L.operands false ws k ret) K own h) ->
  forallb plan (retained es) = true ->
  delivered prior i trace E rho K own h ws k ret.
Proof.
  intros * Start Here Good.
  pose proof (proj1 (forallb_forall _ _) Good _ (D.possible_args ls es)) as Checked.
  apply andb_true_iff in Checked as [Free Valid]. apply negb_true_iff in Free.
  destruct (roles (Scope [] "" "" []) [] (D.source_args ls es) sc ls) as [Spent Ask].
  rewrite Spent in Free. rewrite Ask in Valid.
  assert (Units : ws = map (unit_at sc ls) (D.source_args ls es))
    by exact (NativeUnrArgumentPositions.roles_filter _ _ _ _).
  rewrite <- Units in Free, Valid.
  apply (deliver prior _ _ _ _ _ _ _ _ _ _ _ _ Start Here); [congruence|].
  intro Skip. rewrite Skip in Valid. rewrite Units. exact (quiet sc ls _ Valid k ret).
Qed.

(* The single competing move belongs to Builder::variable. Its
   published source proof supplies the same call for every pick. *)
Definition moving key index :=
  [L.Operand NativeCxxOperands.Name true true (L.done (RMove key));
   L.Operand NativeCxxOperands.Name false true (L.done (RLoc index))].
Definition insertion a := T.table_method kernel_layout kernel_tables kernel_marks true
  "emplace" (RLoc (F.vars a)).
Definition registration prior i trace u :=
  forall E rho K own h a index key frame t ty factors kind cur tail cont ret q,
    let next := F.after_variables a index key frame t ty factors kind cur tail cont ret q in
    let cmd := Entry.term_live a index key frame t ty factors (F.variable_tail kind cur tail cont) ret q in
    let ws := moving key index in
    let k := insertion a in let resume := fun _ : rv => next in
    cmd = L.operands false ws k resume /\
    (forall order, Permutation order (indexed 0 ws) ->
      arranged ws order k resume = F.vars_call a index key next) /\
    (forall st, NativeUnrTableSearch.goes E kernel_enter kernel_open [] (Running cmd K st)
      (Running (F.vars_call a index key next) K st)) /\
    (u = run E rho cmd K own h -> delivered prior i trace E rho K own h ws k resume).

Local Lemma registered : forall prior i sigma pi trace u,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s -> NativeUnrTarget.path H s trace u ->
  registration prior i trace u.
Proof.
  intros prior i sigma pi trace u H s Start Here
    E rho K own h a index key frame t ty factors kind cur tail cont ret q next cmd ws k resume.
  assert (At : cmd = L.operands false ws k resume) by reflexivity.
  split; [exact At|]. split.
  - intros order Perm. rewrite binding.
    assert (Raw : Forall2 P.instant ws [RMove key;RLoc index]).
    { constructor; [reflexivity|]. constructor; [reflexivity|constructor]. }
    rewrite (P.raw _ _ Raw _ Perm k resume). unfold k,insertion.
    rewrite (NativeUnrTableDispatch.table_method_insert "emplace" 137 _ _ _ ltac:(left; now split)).
    reflexivity.
  - split; [intro st; exact (F.variable_emplace E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)|].
    intro Eq. rewrite Eq,At in Here.
    apply (deliver prior _ _ _ _ _ _ _ _ _ _ _ _ Start Here); [intros; exact (Nat.le_0_l _)|discriminate].
Qed.

Definition called sc ls head es : L.prog rv :=
  let args := P.units sc ls es in
  match head with
  | EId name [] =>
      match assoc name ls with
      | Some (LFun g) => L.operands false args (T.apply g)
      | Some _ => L.fault Control
      | None => L.operands false args (T.library_function kernel_layout name [])
      end
  | EMember obj m =>
      L.sequel (evaluate sc ls obj) (fun r =>
        match T.object_class kernel_marks sc ls obj with
        | Some c => L.operands false args (T.marked_method kernel_layout kernel_tables kernel_marks c m r)
        | None => L.operands false args (T.table_method kernel_layout kernel_tables kernel_marks
            (NativeUnrMarks.table_here kernel_marks sc obj) m r)
        end)
  | EArrow obj m =>
      L.sequel (evaluate sc ls obj) (fun r => L.sequel (T.arrow (arrows kernel_tables) r)
        (fun q => L.operands false args (T.library_method kernel_layout (functors kernel_tables) m q)))
  | _ => L.fault Control end.

Local Lemma direct : forall sc ls head es, candidate head = true ->
  evaluate sc ls (ECall head es) = called sc ls head es.
Proof.
  intros sc ls head es Chosen. destruct head; try discriminate; try reflexivity.
  destruct l; try discriminate. apply orb_true_iff in Chosen as [Name|Name];
    apply String.eqb_eq in Name; subst; reflexivity.
Qed.

Definition bindings prior i trace u ws :=
  forall k ret E rho K own h, u = run E rho (L.operands false ws k ret) K own h ->
    delivered prior i trace E rho K own h ws k ret.

Definition references prior i trace u :=
  forall n f head es, kernel_function n = Some f ->
    In (ECall head es) (text f) -> candidate head = true -> 2 <= List.length es ->
    (forall sc ls, evaluate sc ls (ECall head es) = called sc ls head es) /\
    ((n = 443%positive /\ SExpr (ECall head es) = F.record_variable /\ registration prior i trace u) \/
     (referred head = true /\
       (forall ls, bindings prior i trace u (P.units (scope_of f) ls es)) /\
       ((forall sc ls, bindings prior i trace u (P.units sc ls es)) \/
        (moved_literal (scope_of f) es = true /\
         forall ws, L.interfere ws = true -> L.working ws <= 1 -> bindings prior i trace u ws)))).

Theorem forward_at : forall prior f i sigma pi trace u, let H := integrated prior in
  let s := launch i sigma pi in
  start H source_octets f s -> NativeUnrTarget.path H s trace u -> references prior i trace u.
Proof.
  intros prior f i sigma pi trace u H s Start Here n body head es Fn Site Chosen Many.
  destruct (NativeUnrIntegrated.original prior _ _ Start) as (j & Read & Sym & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite NativeUnrAnswering.symbol_answered in Sym. subst f.
  split; [intros; exact (direct _ _ _ _ Chosen)|].
  destruct (classified n body head es Fn Site Chosen Many) as [[At Code]|[Ref Plan]].
  - left. exact (conj At (conj Code (registered prior _ _ _ _ _ Start Here))).
  - right. split; [exact Ref|]. destruct Plan as [Plan|Pair].
    + assert (All : forall sc ls, bindings prior i trace u (P.units sc ls es)).
      { intros sc ls k ret E rho K own h ->.
        exact (ordinary prior _ _ _ _ _ _ _ _ _ sc ls es k ret Start Here Plan). }
      exact (conj (All _) (or_introl All)).
    + assert (All : forall ws, L.interfere ws = true -> L.working ws <= 1 ->
        bindings prior i trace u ws).
      { intros ws Ask Few k ret E rho K own h ->.
        apply (deliver prior _ _ _ _ _ _ _ _ _ _ _ _ Start Here); [exact (fun _ => Few)|congruence]. }
      split; [|exact (or_intror (conj Pair All))]. intro ls.
      destruct (literal_order _ _ Pair ls) as [Ask Few]. exact (All _ Ask Few).
Qed.
