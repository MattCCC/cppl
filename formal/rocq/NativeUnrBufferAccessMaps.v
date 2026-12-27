(* Map operations preserve permissions on retained keys and values.
   Comparisons receive the real keys in the direction selected by each
   search, including the comparisons repeated after allocation. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxValue NativeCxxMachine
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrMarks
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferVisible
  NativeUnrBufferDirect NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferRangeShape
  NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessOperands NativeUnrBufferAccessArithmetic
  NativeUnrBufferAccessLibrary.
From CppL Require NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.

Section Maps.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation yields := (delivers i a n).

Definition permitted_row (row : value * value) := results (fst row) /\ results (snd row).
Definition entries (table : option sym * rty * rty * list (value * value)) :=
  Forall permitted_row (snd table).

Lemma row_values : forall o k w rows,
  results (VMap o k w rows) <-> Forall permitted_row rows.
Proof.
  intros *; rewrite Forall_forall. split.
  - intros All row InRow. split; intros x Here; apply All; right; apply in_flat_map;
      (exists row; split; [exact InRow|apply in_or_app; first [now left|now right]]).
  - intros All x [<-|Inside]; [exact I|].
    apply in_flat_map in Inside as [row [InRow One]]. destruct (All row InRow) as [Key Value].
    apply in_app_or in One as [Part|Part]; [exact (Key x Part)|exact (Value x Part)].
Qed.

Lemma as_map_result : forall p, reads p -> yields (L.as_map p) entries.
Proof.
  intros p Read. unfold L.as_map. eapply bind_result; [apply load_result; exact Read|].
  intros v V. destruct v; try apply fault_result. apply done_result.
  exact (proj1 (row_values _ _ _ _) V).
Qed.

Lemma map_store : forall p o k w rows, writes p -> Forall permitted_row rows ->
  yields (L.store true p (VMap o k w rows)) (fun _ => True).
Proof.
  intros * Place Good K ret Catch Next. apply protect_write; [exact Place| |exact (Next tt I)].
  now apply row_values.
Qed.
Lemma insert_result : forall p o k w rows j key v, writes p ->
  Forall permitted_row rows -> results key -> results v ->
  yields (L.store true p (VMap o k w (insert_at j (key,v) rows))) (fun _ => True).
Proof.
  intros * Place All Key Value. apply map_store; [exact Place|].
  rewrite <- (firstn_skipn j rows), Forall_app in All. unfold insert_at.
  apply Forall_app. split; [exact (proj1 All)|]. constructor; [exact (conj Key Value)|exact (proj2 All)].
Qed.
Lemma remove_result : forall p o k w rows j, writes p ->
  Forall permitted_row rows ->
  yields (L.store true p (VMap o k w (remove_at j rows))) (fun _ => True).
Proof.
  intros * Place All. apply map_store; [exact Place|]. unfold remove_at. apply Forall_app. split.
  - rewrite <- (firstn_skipn j rows), Forall_app in All. exact (proj1 All).
  - rewrite <- (firstn_skipn (S j) rows), Forall_app in All. exact (proj2 All).
Qed.

Lemma map_position_read : forall r p j, gives r -> map_iter_position r = Some (p,j) -> reads p.
Proof.
  intros [v|q|q] p j Good At; try discriminate At. destruct v; try discriminate At.
  - cbn [map_iter_position] in At. repeat lazymatch type of At with
      | (match ?t with _ => _ end) = Some _ => destruct t; try discriminate At
    end.
    injection At as -> ->. apply (Good (VIter p j)). right. now left.
  - injection At as -> ->. exact (Good _ (O.nodes_self _)).
Qed.

Lemma iterator_pair : forall p j b, reads p ->
  yields (L.sequel (L.iterator p j) (fun it => L.done (RVal (VPair it (VBool b))))) gives.
Proof.
  intros * Place. eapply bind_result; [apply iterator_result; exact Place|]. intros it It.
  apply done_result, O.every_obj; [apply pair_range|].
  constructor; [exact It|]. constructor; [apply O.every_leaf; [reflexivity|exact I]|constructor].
Qed.

(* Comparisons get either a borrowed location or a value, never a
   request to move. The two dispatches are the captured functors. *)
Definition key_right r := match r with
  | RVal v => results v | RLoc p => reads p | RMove _ => False end.
Definition comparisons :=
  forall c j x y, for_class c (functors kernel_tables) = Some j ->
    key_right x -> key_right y ->
    yields (Text.call j [RVal (VObj c []);x;y]) gives.
Lemma comparator_sites : forall c j, for_class c (functors kernel_tables) = Some j ->
  (c,j) = (78%positive,293%positive) \/ (c,j) = (87%positive,433%positive).
Proof.
  assert (Names : functors kernel_tables =
    [(78%positive,293%positive);(87%positive,433%positive)]) by (vm_compute; reflexivity).
  intros c j. rewrite Names. cbn [for_class].
  destruct (Pos.eqb_spec c 78) as [->|]; [intros E; injection E as <-; now left|].
  destruct (Pos.eqb_spec c 87) as [->|]; [intros E; injection E as <-; now right|discriminate].
Qed.

Lemma comparator_operands : forall c x y, key_right x -> key_right y ->
  Forall gives [RVal (VObj c []);x;y].
Proof.
  intros * X Y. constructor; [apply O.every_leaf; [reflexivity|constructor]|].
  constructor; [destruct x; first [exact X|contradiction]|].
  constructor; [destruct y; first [exact Y|contradiction]|constructor].
Qed.

Definition orders_at (less : L.precedes_at) :=
  forall x y, key_right x -> key_right y -> yields (less x y) (fun _ => True).
Definition orders (less : L.precedes) :=
  forall x y, results x -> results y -> yields (less x y) (fun _ => True).

Lemma compare_result : forall c, comparisons -> orders_at (Text.map_compare (functors kernel_tables) c).
Proof.
  intros c Calls x y X Y. unfold Text.map_compare. destruct (for_class _ _) eqn:Find; [|apply fault_result].
  eapply bind_result; [exact (Calls c _ x y Find X Y)|]. intros r R.
  eapply bind_result; [apply read_result; exact R|]. intros v _. apply truthy_result.
Qed.
Lemma natural_result : orders L.natural_order.
Proof.
  intros x y _ _. destruct x; try apply fault_result. destruct y; try apply fault_result.
  cbn [L.natural_order]. destruct (ikind_eqb _ _); [apply done_result; exact I|apply fault_result].
Qed.
Lemma map_order_result : forall o, comparisons -> orders (Text.map_order (functors kernel_tables) o).
Proof.
  intros [c|] Calls; [|exact natural_result]. intros x y X Y.
  exact (compare_result c Calls (RVal x) (RVal y) X Y).
Qed.

Lemma position_result : forall less k rows j, orders less -> results k ->
  Forall permitted_row rows -> yields (L.position less k rows j) (fun _ => True).
Proof.
  intros less k rows. induction rows as [|[x v] rows IH]; intros j Order Key All.
  - apply done_result. exact I.
  - cbn [L.position]. pose proof (proj1 (Forall_inv All)) as X.
    eapply bind_result; [exact (Order x k X Key)|]. intros [|] _.
    + exact (IH _ Order Key (Forall_inv_tail All)).
    + eapply bind_result; [exact (Order k x Key X)|]. intros b _. apply done_result. exact I.
Qed.

Lemma map_find_result : forall less p k, orders less -> reads p -> results k ->
  yields (L.map_find kernel_layout less p k) gives.
Proof.
  intros * Order Read Key. unfold L.map_find.
  eapply bind_result; [apply as_map_result; exact Read|]. intros [[[o t] u] rows] All.
  eapply bind_result; [apply conversion_result; exact Key|]. intros x X.
  eapply bind_result; [apply position_result; assumption|]. intros at_ _.
  eapply bind_result; [apply iterator_result; exact Read|]. intros it It. apply done_result. exact It.
Qed.

Lemma map_emplace_result : forall less p k row, orders less -> writes p -> results k ->
  yields row results -> yields (L.map_emplace kernel_layout less p k row) gives.
Proof.
  intros * Order Place Key Row. unfold L.map_emplace.
  pose proof (writable_read _ _ _ Place) as Read.
  eapply bind_result; [apply as_map_result; exact Read|]. intros [[[o t] u] rows] All.
  eapply bind_result; [apply conversion_result; exact Key|]. intros x X.
  eapply bind_result; [apply position_result; assumption|]. intros at_ _.
  destruct (snd at_); [apply iterator_pair; exact Read|].
  eapply bind_result; [exact Row|]. intros v V.
  eapply bind_result; [apply conversion_result; exact V|]. intros w W.
  eapply bind_result; [apply acquire_result|]. intros _ _.
  eapply bind_result; [apply insert_result; assumption|]. intros _ _. now apply iterator_pair.
Qed.

Lemma map_erase_result : forall less p x, orders less -> writes p -> results x ->
  yields (L.map_erase kernel_layout less p x) gives.
Proof.
  intros * Order Place X. unfold L.map_erase.
  eapply bind_result; [apply as_map_result, writable_read; exact Place|]. intros [[[o t] u] rows] All.
  lazymatch goal with
  | |- yields (match x with VUnit => ?ordinary | _ => _ end) gives =>
    assert (ByKey : yields ordinary gives)
  end.
  { eapply bind_result; [apply conversion_result; exact X|]. intros key Key.
    eapply bind_result; [apply position_result; assumption|]. intros at_ _.
    destruct (snd at_); [|apply done_result, O.every_leaf; [reflexivity|exact I]].
    eapply bind_result; [apply remove_result; assumption|]. intros _ _.
    apply done_result, O.every_leaf; [reflexivity|exact I]. }
  destruct x; try exact ByKey.
  eapply bind_result; [apply load_result; exact (X _ (O.nodes_self _))|]. intros v _.
  destruct (_ && _); [|apply fault_result].
  eapply bind_result; [apply remove_result; assumption|]. intros _ _.
  apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.

Lemma mapped_place : forall p j, reads p ->
  yields (L.sequel (L.part p (PRow j)) (fun q =>
    L.done (RLoc (NativeCxxValue.member q s_second)))) gives.
Proof.
  intros * Read. eapply bind_result; [apply part_result; exact (proj1 Read)|]. intros q Q.
  apply done_result. exact (part_read _ _ q 0 (PField s_second) (proj1 Q)).
Qed.

Lemma blank_result : forall t,
  yields (L.given Construct (blank kernel_layout 8 t)) results.
Proof. intro t. apply given_result. intros w Eq. exact (permitted_blank _ _ _ _ _ Eq). Qed.

Lemma map_subscript_result : forall less p k, orders less -> writes p -> results k ->
  yields (L.map_subscript kernel_layout less p k) gives.
Proof.
  intros * Order Place Key. unfold L.map_subscript.
  pose proof (writable_read _ _ _ Place) as Read.
  eapply bind_result; [apply as_map_result; exact Read|]. intros [[[o t] u] rows] All.
  eapply bind_result; [apply conversion_result; exact Key|]. intros x X.
  eapply bind_result; [apply position_result; assumption|]. intros at_ _.
  eapply bind_result with (P := fun _ => True); [|intros; now apply mapped_place].
  destruct (snd at_); [apply done_result; exact I|].
  eapply bind_result; [apply blank_result|]. intros v V.
  eapply bind_result; [apply acquire_result|]. intros _ _. now apply insert_result.
Qed.

(* The comparison schedule is chosen one digit at a time. No bound
   or choice is specialized in this induction. *)
Lemma consult_result : forall rows, yields (L.consult rows) (fun _ => True).
Proof.
  intro rows. unfold L.consult. generalize 0. generalize (code_width rows).
  induction n0 as [|m IH]; intros z; cbn [L.turn_number]; [apply done_result; exact I|].
  eapply bind_result with (P := fun _ => True); [|intros; apply IH].
  intros K k Catch Next. apply protect_choose. intro d. apply Next. exact I.
Qed.

Lemma directed_result : forall rows ask fuel spare b,
  (forall q, yields (ask q) (fun _ => True)) ->
  yields (L.directed rows ask fuel spare b) (fun _ => True).
Proof.
  intros rows ask fuel. induction fuel as [|f IH]; intros spare b Ask; cbn [L.directed].
  - apply fault_result.
  - destruct (inconsistent b); [apply fault_result|].
    eapply bind_result; [apply consult_result|]. intros choice _.
    repeat lazymatch goal with
    | |- yields (L.done _) _ => apply done_result; exact I
    | |- yields (L.sequel (ask _) _) _ =>
        eapply bind_result; [apply Ask|]; intros ans _; apply IH; exact Ask
    | |- yields (match ?decision with _ => _ end) _ => destruct decision
    end.
Qed.

Lemma ask_result : forall less p key q, orders_at less -> reads p -> key_right key ->
  yields (L.ask_row less p key q) (fun _ => True).
Proof.
  intros * Order Read Key. unfold L.ask_row.
  eapply bind_result; [apply part_result; exact (proj1 Read)|]. intros r R.
  pose proof (part_read i a r 0 (PField s_first) (proj1 R)) as Field.
  destruct q; apply Order; assumption.
Qed.
Lemma find_row_result : forall less p key rows, orders_at less -> reads p -> key_right key ->
  yields (L.find_row less p key rows) (fun _ => True).
Proof.
  intros * Order Read Key. unfold L.find_row,L.sought.
  eapply bind_result with (P := fun _ => True); [|intros; apply done_result; exact I].
  destruct (Nat.eqb rows 0); [apply done_result; exact I|].
  apply directed_result. intro q. now apply ask_result.
Qed.
Lemma again_result : forall less p key rows b, orders_at less -> reads p -> key_right key ->
  yields (L.again rows (L.ask_row less p key) b) (fun _ => True).
Proof.
  intros * Order Read Key. unfold L.again. destruct (Nat.eqb rows 0); [apply done_result; exact I|].
  apply directed_result. intro q. now apply ask_result.
Qed.

(* On a temporary key, a nonempty search begins with a choice. On
   an empty map the miss continuation runs immediately. *)
Lemma search_not_ctor : forall less p key rows k b v,
  ~ builds b v (k (0,false)) -> ~ builds b v (L.find_row less p key rows k).
Proof.
  intros * Other. destruct rows; [exact Other|].
  intros (cl & j & ret & _ & Eq & _). discriminate.
Qed.

Lemma keyed_result : forall A t arg (body : rv -> place -> L.prog A) Q,
  gives arg ->
  (forall b v k, ~ builds b v (body (RMove (at_cell b)) (at_cell b) (fun u => Leave (k u)))) ->
  (forall key q, gives key -> reads q -> yields (body key q) Q) ->
  yields (L.keyed kernel_layout t arg body) Q.
Proof.
  intros A t [v|q|q] body Q Good Plain Body; cbn [L.keyed].
  - eapply bind_result; [apply conversion_result; exact Good|]. intros w W K k Catch Ret.
    apply protect_ordinary; [exact W|intro b; exact (Plain b w k)|]. intros b Place.
    apply Body; [exact Place|now apply writable_read|now apply catch_automatic|].
    intros x X. apply protect_leave. exact (Ret x X).
  - eapply bind_result; [apply load_result; exact Good|]. intros w _.
    destruct (has_type t w); [apply Body; exact Good|apply fault_result].
  - eapply bind_result; [apply load_result, writable_read; exact Good|]. intros w _.
    destruct (has_type t w); [apply Body; [exact Good|apply writable_read; exact Good]|apply fault_result].
Qed.

Lemma compared_find_result : forall less p arg, orders_at less -> reads p -> gives arg ->
  yields (L.compared_find kernel_layout less p arg) gives.
Proof.
  intros * Order Read Good. unfold L.compared_find.
  eapply bind_result; [apply as_map_result; exact Read|]. intros [[[o t] u] rows] All.
  apply keyed_result; [exact Good| |].
  - intros b v k. apply search_not_ctor. intros (cl & j & ret & _ & Eq & _). discriminate.
  - intros key q Key Q.
    eapply bind_result; [apply find_row_result; assumption|]. intros at_ _.
    eapply bind_result; [apply iterator_result; exact Read|]. intros it It.
    apply done_result. exact It.
Qed.

Lemma compared_emplace_result : forall less p arg row, orders_at less -> writes p -> gives arg ->
  yields row results -> yields (L.compared_emplace kernel_layout less p arg row) gives.
Proof.
  intros * Order Place Good Row. unfold L.compared_emplace.
  pose proof (writable_read _ _ _ Place) as Read.
  eapply bind_result; [apply as_map_result; exact Read|]. intros [[[o t] u] rows] All.
  apply keyed_result; [exact Good| |].
  - intros b v k. apply search_not_ctor. intros (cl & j & ret & _ & Eq & _). discriminate.
  - intros key q Key Q.
    eapply bind_result; [apply find_row_result; assumption|]. intros at_ _.
    destruct (snd at_); [apply iterator_pair; exact Read|].
    eapply bind_result; [apply acquire_result|]. intros _ _.
    eapply bind_result; [apply obtain_result; exact Key|]. intros x X.
    eapply bind_result; [apply conversion_result; exact X|]. intros y Y.
    eapply bind_result; [exact Row|]. intros v V.
    eapply bind_result; [apply conversion_result; exact V|]. intros w W.
    eapply bind_result; [apply again_result; assumption|]. intros _ _.
    eapply bind_result; [apply insert_result; assumption|]. intros _ _. now apply iterator_pair.
Qed.

(* The first read identifies map receivers. If a separate shape proof
   rules out VMap there, the ordinary subscript needs only reads. *)
Theorem index_read_result : forall r key R, gives r -> gives key ->
  yields (L.read r) R ->
  (forall o t u rows, R (VMap o t u rows) -> write_target i a r /\ comparisons) ->
  yields (Text.index_any kernel_layout (functors kernel_tables) r key) gives.
Proof.
  intros * Good Key Read Map. unfold Text.index_any.
  assert (Sequence : yields (L.sequel (L.read key) (L.subscript r)) gives).
  { eapply bind_result; [apply read_result; exact Key|]. intros v _. now apply subscript_result. }
  eapply bind_result; [exact Read|]. intros v V. destruct v; try exact Sequence.
  destruct (Map _ _ _ _ V) as [Target Calls].
  destruct order as [c|], r as [obj|p|p]; try apply fault_result; try exact Sequence.
  all: assert (Place : writes p) by first [exact Good|exact (Target p eq_refl)].
  all: try solve [eapply bind_result; [apply obtain_result; exact Key|]; intros x X;
    unfold Text.with_order; eapply bind_result; [apply as_map_result, writable_read; exact Place|];
    intros table _; apply map_subscript_result; [now apply map_order_result|exact Place|exact X]].
  all: destruct key; try apply fault_result.
  all: eapply bind_result;
    [apply compared_emplace_result; [now apply compare_result|exact Place|exact Key|apply blank_result]|];
    intros pair Pair; destruct (map_iter_position pair) as [[q j]|] eqn:At; [|apply fault_result];
    apply mapped_place; exact (map_position_read _ _ _ Pair At).
Qed.

Theorem index_any_result : forall r key, gives r -> gives key -> write_target i a r ->
  comparisons -> yields (Text.index_any kernel_layout (functors kernel_tables) r key) gives.
Proof.
  intros * Good Key Right Calls.
  eapply index_read_result; [exact Good|exact Key|apply read_result; exact Good|].
  intros. now split.
Qed.

Lemma init_pair : forall x y, results x -> results y -> results (VInit [x;y]).
Proof.
  intros * X Y z [<-|Inside]; [exact I|]. apply in_flat_map in Inside as [w [[<-|[<-|[]]] Here]].
  - exact (X z Here).
  - exact (Y z Here).
Qed.

(* Dispatch selects insertion by arity. Even a name used with the
   wrong number of operands must follow the actual operation. *)
Definition map_change (name : string) (args : list rv) :=
  match args with
  | [_] => String.eqb name "erase"
  | [_;_] | [_;_;_] => true
  | _ => false
  end.

Lemma compared_method_result : forall less name p args, orders_at less ->
  reads p -> (map_change name args = true -> writes p) -> Forall gives args ->
  yields (Text.compared_method kernel_layout less name p args) gives.
Proof.
  intros less name p [|x [|y [|z [|u args]]]] Order Read Right All;
    cbn [Text.compared_method map_change] in *; try apply fault_result.
  - pose proof (Forall_inv All) as X. destruct (String.eqb name "find").
    + now apply compared_find_result.
    + destruct (String.eqb name "erase"); [|apply fault_result]. specialize (Right eq_refl).
      eapply bind_result; [apply read_result; exact X|]. intros v V.
      destruct (iterator_argument v).
      * apply map_erase_result; [exact natural_result|exact Right|exact V].
      * eapply bind_result; [apply compared_find_result; assumption|]. intros it It.
        destruct (map_iter_position it) as [[q j]|] eqn:At; [|apply fault_result].
        pose proof (map_position_read _ _ _ It At) as Q.
        eapply bind_result; [apply as_map_result; exact Q|]. intros table _.
        destruct (Nat.eqb _ _); [apply done_result, O.every_leaf; [reflexivity|exact I]|].
        eapply bind_result;
          [apply map_erase_result;
            [exact natural_result|exact Right|apply O.every_leaf; [reflexivity|exact Q]]|].
        intros _ _. apply done_result, O.every_leaf; [reflexivity|exact I].
  - apply compared_emplace_result; [exact Order|exact (Right eq_refl)|exact (Forall_inv All)|].
    apply obtain_result. exact (Forall_inv (Forall_inv_tail All)).
  - apply compared_emplace_result; [exact Order|exact (Right eq_refl)|exact (Forall_inv All)|].
    eapply bind_result; [apply obtain_result; exact (Forall_inv (Forall_inv_tail All))|]. intros b B.
    eapply bind_result; [apply obtain_result; exact (Forall_inv (Forall_inv_tail (Forall_inv_tail All)))|].
    intros c C. apply done_result. now apply init_pair.
Qed.

Lemma map_method_at : forall name p args, comparisons -> reads p ->
  (map_change name args = true -> writes p) -> Forall gives args ->
  yields (Text.map_method kernel_layout (functors kernel_tables) name (RLoc p) args) gives.
Proof.
  intros * Calls Read Right All. cbn [Text.map_method L.located]. unfold Text.by_order.
  eapply bind_result; [apply as_map_result; exact Read|]. intros [[[[c|] t] u] rows] _.
  - apply compared_method_result; [now apply compare_result|exact Read|exact Right|exact All].
  - destruct args as [|x [|y [|z [|arg args]]]]; try apply fault_result;
      (eapply bind_result; [apply obtain_result; exact (Forall_inv All)|]); intros key Key.
    + destruct (String.eqb name "find");
        [apply map_find_result; [exact natural_result|exact Read|exact Key]|].
      destruct (String.eqb name "erase") eqn:Erase; [|apply fault_result].
      apply map_erase_result; [exact natural_result|exact (Right Erase)|exact Key].
    + eapply bind_result; [apply obtain_result; exact (Forall_inv (Forall_inv_tail All))|]. intros v V.
      apply map_emplace_result; [exact natural_result|exact (Right eq_refl)|exact Key|].
      apply done_result. exact V.
    + eapply bind_result; [apply obtain_result; exact (Forall_inv (Forall_inv_tail All))|]. intros v V.
      eapply bind_result; [apply obtain_result; exact (Forall_inv (Forall_inv_tail (Forall_inv_tail All)))|].
      intros w W. apply map_emplace_result; [exact natural_result|exact (Right eq_refl)|exact Key|].
      apply done_result. now apply init_pair.
Qed.

Theorem map_method_result : forall name r args, comparisons -> gives r ->
  (map_change name args = true -> write_target i a r) -> Forall gives args ->
  yields (Text.map_method kernel_layout (functors kernel_tables) name r args) gives.
Proof.
  intros name [v|p|p] args Calls Good Right All.
  - intros K k Catch Ret. apply protect_ordinary; [exact Good| |].
    + intros b (cl & j & h & _ & Eq & _). discriminate.
    + intros b Place.
      apply (map_method_at name (at_cell b) args Calls (writable_read i a _ Place) (fun _ => Place) All).
      * now apply catch_automatic.
      * intros x X. apply protect_leave. exact (Ret x X).
  - exact (map_method_at name p args Calls Good (fun Yes => Right Yes p eq_refl) All).
  - exact (map_method_at name p args Calls (writable_read i a _ Good) (fun _ => Good) All).
Qed.
End Maps.

(* Source uses of find cannot enter an insertion by arity. Dropping
   a recursive lambda's self argument only decreases the length. *)
Definition find_form e :=
  match e with
  | ECall (EMember _ "find" | EArrow _ "find") es => Nat.leb (List.length es) 1
  | _ => true
  end.

Lemma captured_find : forall j f obj es, kernel_function j = Some f ->
  (In (ECall (EMember obj "find") es) (function_expressions f) \/
   In (ECall (EArrow obj "find") es) (function_expressions f)) ->
  List.length es <= 1.
Proof.
  assert (Checked : forallb (fun row => at_heap_level (snd row) ||
    forallb find_form (function_expressions (snd row))) kernel_functions = true)
    by (vm_compute; reflexivity).
  intros * Found Site. unfold kernel_function in Found.
  destruct (table_lookup j kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Level; [discriminate|]. injection Found as ->.
  apply forallb_forall with (x := (j,f)) in Checked; [|exact (lookup_in _ _ _ _ Look)].
  cbn [snd] in Checked. rewrite Level in Checked. cbn [orb] in Checked.
  apply Nat.leb_le. destruct Site as [Here|Here];
    exact (proj1 (forallb_forall _ _) Checked _ Here).
Qed.

Lemma change_mutable : forall name args,
  member_of name ["find";"erase";"emplace";"try_emplace"] = true ->
  (name = "find" -> List.length args <= 1) ->
  map_change name args = true -> mutable_method name = true.
Proof.
  intros name args Map Short Change. cbn [member_of] in Map.
  rewrite !orb_true_iff, !String.eqb_eq in Map.
  destruct Map as [->|[->|[->|[->|Bad]]]]; try reflexivity; [|discriminate].
  specialize (Short eq_refl). destruct args as [|x [|y args]]; try discriminate Change.
  exact (False_rect _ (Nat.nle_succ_0 _ (proj2 (Nat.succ_le_mono _ _) Short))).
Qed.

Theorem library_dispatch_result {refs : reference_policy} {track : route} :
  forall z i a n name r args,
  @comparisons refs (FirstPrefix z) i a n ->
  permitted_result i a r -> Forall (permitted_result i a) args ->
  (name = "find" -> List.length args <= 1) ->
  (mutable_method name = true -> write_target i a r) ->
  @delivers refs (FirstPrefix z) i a n _ (Text.library_method kernel_layout (functors kernel_tables)
    name r args) (permitted_result i a).
Proof.
  intros * Calls Good All Short Right.
  destruct (member_of name ["find";"erase";"emplace";"try_emplace"]) eqn:Map.
  - unfold Text.library_method. rewrite Map. apply map_method_result; [exact Calls|exact Good| |exact All].
    intros Need. apply Right. exact (change_mutable _ _ Map Short Need).
  - apply library_method_result; [exact Map|now apply receiver_right|exact All].
Qed.
