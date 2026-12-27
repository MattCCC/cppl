(* A range reference follows the address and the index used by
   check_under. The exceptional alternatives describe an actual overwrite
   or an observed field which differs from the original argument. *)
From Stdlib Require Import List String Bool ZArith Arith Relations.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxLogic NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine
  NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferOperandHistory
  NativeUnrBufferCountOrigin NativeUnrBufferLinks NativeUnrBufferDefinitions NativeUnrBufferFactRows
  NativeUnrBufferRoots NativeUnrBufferUnwind NativeUnrBufferActive.
From CppL Require NativeUnrBufferOrigins NativeUnrBufferSelector NativeUnrBufferPremise
  NativeUnrBufferEvidence NativeUnrBufferFields NativeUnrBufferSelected NativeUnrBufferDirect
  NativeUnrBufferRetained NativeUnrBufferFactSource NativeUnrBufferVisible.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module Direct := NativeUnrBufferDirect.
Module History := NativeUnrBufferOrigins.
Module Selection := NativeUnrBufferSelector.AtSelection.
Module Premise := NativeUnrBufferPremise.
Module Retained := NativeUnrBufferRetained.
Module Source := NativeUnrBufferFactSource.
Module Slots := NativeUnrBufferSelected.

Lemma node_projection : forall seen p a q,
  from_node seen p a (Some q) -> projects p q.
Proof.
  intros * (n & t & j & w & J & h & s & k & _ & _ & _ & Choice & _).
  unfold chosen_pointer in Choice. destruct (has_type t w); [|discriminate Choice].
  destruct Choice as (cl & _ & Eq). injection Eq as ->.
  split; [reflexivity|]. exists [PField F_node; PAlt j].
  cbn [extend NativeCxxValue.member NativeCxxValue.path]. now rewrite <- app_assoc.
Qed.

Definition overwritten_on i path p :=
  exists a picked k G sigma h K s after,
    let start := Selection.positioned G sigma (Load (at_cell a) h) K s in
    path start after /\ from_node (on_path path) p a picked /\
    Direct.allocation i start a (VPtr picked) k /\
    Retained.dereferenced a start /\ Retained.overwritten i start a (VPtr picked) k.
Definition rows_at path p b :=
  exists a q, from_node (on_path path) p a (Some q) /\
    at_rows (on_path path) (NativeCxxValue.member q F_facts) b.
Lemma from_reference : forall i target path p a picked b,
  checking i -> owed i -> linear i target path ->
  from_node (on_path path) p a picked -> reference_from (on_path path) a b ->
  overwritten_on i path p \/ rows_at path p b.
Proof.
  intros * Check Ow Whole Chosen (h & K & s & v & (G & sigma & y & There) & Read & NonNull & Other & Result).
  pose proof Chosen as (n & t & j & w & J & call & start & k & _ & _ & _ & _ & r & _ & Begin & Bound & _).
  pose proof (born_before_read i target path G sigma a h K s y (VPtr picked) k
    Check Ow Whole There (ex_intro _ J (ex_intro _ r (conj Begin Bound)))) as Alloc.
  pose proof (proj1 (proj1 Whole _ _ There)) as Run.
  destruct (Retained.loaded_pointer i G sigma a picked k h K s Check Ow Run Alloc)
    as [Changed|[Ptr _]].
  - left. exists a,picked,k,G,sigma,h,K,s,y.
    refine (conj There (conj Chosen (conj Alloc (conj _ Changed)))).
    exists s,v. exact (conj eq_refl (conj Read Other)).
  - right. rewrite Ptr in Read. injection Read as <-.
    destruct picked as [q|]; [|contradiction]. exists a,q. exact (conj Chosen (Result q eq_refl)).
Qed.
Definition row_at p b j :=
  root b = root p /\ NativeCxxValue.path b = NativeCxxValue.path p ++ [PField F_facts; PIdx j].
Lemma row_projected : forall q b j, row_at q b j -> projects q b.
Proof. intros * [R P]. split; [exact R|eexists; exact P]. Qed.
Lemma row_bound : forall q b xs,
  selected_element (NativeCxxValue.member q F_facts) (Source.rows xs) b ->
  exists j, j < List.length xs /\ row_at q b j.
Proof.
  intros * (j & [_ Bound] & R & P). exists j. split; [exact Bound|].
  split; [exact R|]. cbn [NativeCxxValue.member NativeCxxValue.path] in P. now rewrite <- app_assoc in P.
Qed.
Lemma shaped_rows : forall i M q v, incoming i v ->
  fetch M q = Some v -> forall r, fetch M (NativeCxxValue.member q F_facts) = Some r ->
  exists xs, r = Source.rows xs.
Proof.
  intros * [Tree _] Read r Get.
  destruct (parent_read _ _ _ _ Get) as (w & Fetch & Field).
  rewrite Read in Fetch. injection Fetch as <-.
  specialize (Tree v (O.nodes_self _)). destruct v; try discriminate Field.
  cbn [input_node] in Tree. cbn [step_get] in Field. rewrite Field in Tree.
  destruct r; try contradiction. match goal with t : rty |- _ => destruct t; try contradiction end.
  subst. eexists. reflexivity.
Qed.
Definition initial_cell i addr :=
  if Nat.ltb addr (next (store_at i)) then lookup addr (memory (store_at i))
  else lookup addr (memory (placed i)).
Lemma checked_slot : forall detail i q M v,
  checking i -> owed i -> argument_slot i q ->
  lookup (root q) M = initial_cell i (root q) ->
  fetch M q = Some v -> checked_value detail i v.
Proof.
  intros detail * Check Ow Slot Eq Read. unfold initial_cell in Eq.
  unfold fetch in Read. rewrite Eq in Read.
  destruct Slot as [(p & suffix & Here & R & Route)|Temp].
  - assert (Low : root q < next (store_at i)).
    { exact (NativeUnrBufferVisible.argument_low _ _ Check Ow
        (ex_intro _ p (ex_intro _ suffix (conj Here (conj R Route))))). }
    rewrite (proj2 (Nat.ltb_lt _ _) Low),R,Route in Read.
    destruct (checked_argument_at detail _ _ Check Ow Here) as (w & Fetch & Input).
    unfold fetch in Fetch. destruct (lookup (root p) (memory (store_at i))) as [c|]; [|discriminate Fetch].
    destruct (current p c), (current q c); try discriminate Fetch; try discriminate Read.
    rewrite path_get_app,Fetch in Read. exact (checked_part detail _ _ _ _ Input Read).
  - destruct (checked_parameter detail _ _ Check Ow Temp) as (w & Found & Input).
    rewrite (proj2 (Nat.ltb_ge _ _) (proj1 Temp)),Found in Read.
    destruct (current q (Cell 0 w)); [exact (checked_part detail _ w _ _ Input Read)|discriminate Read].
Qed.

Lemma original_slot : forall i q M v,
  checking i -> owed i -> argument_slot i q ->
  lookup (root q) M = initial_cell i (root q) ->
  fetch M q = Some v -> incoming i v.
Proof. exact (checked_slot false). Qed.

Definition field_changed i path p :=
  exists a q h K s v, let field := NativeCxxValue.member q F_facts in
    from_node (on_path path) p a (Some q) /\
    on_path path (Running (Load field h) K s) /\ fetch (memory s) field = Some v /\
    (forall xs, v <> Source.rows xs) /\
    lookup (root p) (memory s) <> initial_cell i (root p).
Definition indexed_row path p b :=
  exists a q h K s xs j, let field := NativeCxxValue.member q F_facts in
    from_node (on_path path) p a (Some q) /\
    on_path path (Running (Load field h) K s) /\ fetch (memory s) field = Some (Source.rows xs) /\
    j < List.length xs /\ row_at q b j.

Lemma row_or_changed : forall i path p b, checking i -> owed i -> argument_slot i p ->
  rows_at path p b -> field_changed i path p \/ indexed_row path p b.
Proof.
  intros * Check Ow Slot (a & q & Chosen & h & K & s & v & Seen & Read & Selected).
  assert (Shape : (forall xs, v <> Source.rows xs) \/ exists xs, v = Source.rows xs).
  { unfold Source.rows. destruct v; try solve [left; discriminate].
    match goal with t : rty |- _ => destruct t; try solve [left; discriminate] end.
    match goal with c : sym |- _ => destruct (Pos.eq_dec c C_ArithmeticFact) as [->|Other] end.
    - right. eexists. reflexivity.
    - left. intros ys Eq. injection Eq as E _. contradiction. }
  destruct Shape as [Malformed|[xs ->]].
  - left. exists a,q,h,K,s,v. split; [exact Chosen|]. split; [exact Seen|].
    split; [exact Read|]. split; [exact Malformed|].
    intros Same. pose proof (node_projection _ _ _ _ Chosen) as Project.
    destruct (parent_read _ _ _ _ Read) as (w & Fetch & Field).
    assert (Good : incoming i w).
    { apply (original_slot i q (memory s) w Check Ow
        (Slots.projected_slot _ _ _ Slot Project)); [now rewrite (proj1 Project)|exact Fetch]. }
    destruct (shaped_rows _ _ _ _ Good Fetch _ Read) as [xs Eq]. exact (Malformed xs Eq).
  - right. destruct (row_bound _ _ _ Selected) as (j & Bound & Route).
    exists a,q,h,K,s,xs,j. exact (conj Chosen (conj Seen (conj Read (conj Bound Route)))).
Qed.
Lemma indexed_slot : forall i path p b, argument_slot i p -> indexed_row path p b -> argument_slot i b.
Proof.
  intros * Slot (a & q & h & K & s & xs & j & Chosen & _ & _ & _ & Route).
  exact (Slots.projected_slot _ _ _ (Slots.projected_slot _ _ _ Slot (node_projection _ _ _ _ Chosen))
    (row_projected _ _ _ Route)).
Qed.
Theorem fact_path : forall i target path p env, checking i -> owed i -> linear i target path ->
  argument_slot i p -> watched (on_path path) p env "fact" ->
  exists b, source_binding env "fact" b /\
    (overwritten_on i path p \/ field_changed i path p \/
       indexed_row path p b /\ argument_slot i b).
Proof.
  intros * Check Ow Whole Slot (b & Bind & a & picked & Chosen & Row).
  exists b. split; [exists (RClass C_ArithmeticFact); now right|].
  destruct (from_reference _ _ _ _ _ _ _ Check Ow Whole Chosen Row) as [Changed|Rows]; [now left|right].
  destruct (row_or_changed _ _ _ _ Check Ow Slot Rows) as [Changed|Index]; [now left|right].
  exact (conj Index (indexed_slot _ _ _ _ Slot Index)).
Qed.
