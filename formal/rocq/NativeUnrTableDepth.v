From Stdlib Require Import List String ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelInterface NativeKernelLinearState
  NativeKernelOrderedTable NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableTree NativeUnrTableStored NativeUnrTableSites NativeUnrTableBound
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement NativeUnrSpecialSource
  NativeUnrTableCompared NativeUnrTableCallbacks NativeUnrTablePickedDivisions NativeUnrTablePickedHost
  NativeUnrTableProjection NativeUnrTablePicks NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeKernelProjectionApart NativeKernelLinearValues
  NativeKernelDefine NativeKernelLinearMembers NativeKernelTrees NativeKernelOrderedTableHeights
  NativeCxxOperands NativeKernelPathReplacement NativeUnrTableTurns NativeUnrRun NativeUnrSource
  NativeUnrBufferTags NativeUnrBufferJoin NativeUnrBufferAgreement
  NativeUnrBufferClient NativeUnrBufferSource NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeUnrOpaque NativeUnrTableStable.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* A call of Builder::variable that reaches define_division has registered
   a variable in system_.variables. Each successful registration permits
   one insertion in divisions_. Account for this using the actual vector,
   including the call where an append or an insertion throws. *)

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged_length xs := (Z.of_nat (List.length xs) <= difference_max)%Z.
Definition variables_at a :=
  NativeCxxValue.member (NativeCxxValue.member (at_cell a) F_system_) F_variables.
Definition variables xs := VVec (RClass C_ArithmeticVariable) xs.

(* k counts registrations not yet used by a division. *)
Definition registered a t M k :=
  exists xs, fetch M (variables_at a) = Some (variables xs) /\
    List.length (rows t) + k <= List.length xs /\ charged_length xs.

Lemma registered_empty : forall M a pc pl q first count,
  registered a Leaf (memory (born (empty_builder pc pl q first count) (State M a))) 0.
Proof.
  intros. exists []. split.
  - cbn [born memory next]. unfold fetch. change (root (variables_at a)) with a.
    cbn [lookup]. rewrite Nat.eqb_refl. reflexivity.
  - split; [reflexivity|]. vm_compute. discriminate.
Qed.

Lemma registered_forget : forall a t M k, registered a t M (S k) -> registered a t M k.
Proof.
  intros * (xs & Read & Count & Bound). exists xs. split; [exact Read|]. split; [lia|exact Bound].
Qed.

Theorem registered_depth : forall B cq gq t a M k,
  table_in B cq gq t -> registered a t M k -> (depth t < 2 ^ 28)%Z.
Proof.
  intros * (_ & _ & _ & Heights & Balance) (xs & _ & Count & Bound).
  assert (Len : List.length (rows t) <= 2 ^ 63).
  { apply Nat2Z.inj_le. rewrite Nat2Z.inj_pow.
    change (Z.of_nat (List.length (rows t)) <= 2 ^ 63)%Z.
    change (Z.of_nat (List.length xs) <= 2 ^ 63 - 1)%Z in Bound. lia. }
  pose proof (depth_bounded t 63 Heights Balance Len) as Depth.
  assert (Small : (2 * Z.of_nat (63 + 2) < 2 ^ 28)%Z) by reflexivity.
  clear - Depth Small. lia.
Qed.

(* Start the count in the same store and at the same occurrence of the
   declaration as builder_birth. No layout of the variable vector is
   assumed of the client. *)
Theorem counted_birth : forall i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl,
  let run := declaring_builder pc pl ps goal facts kind current k ret in
  let start := (sigma, Running run K (State M c)) in
  let initial := at_host i sigma own h run K in
  client_at i initial start ->
  fetch M pc = Some (VObj C_Context fc) ->
  fetch M ps = Some (VSpan q first count) ->
  fetch M pl = Some (VObj C_CoreLimits fl) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S c))) in
  let after := born v (State M a) in
  let call := builder_live pc pl ps goal facts k ret (at_cell a) in
  let K' := Automatic a :: K in
  let target := (sigma,Running call K' after) in
  exists es entry,
    let final := at_host i sigma own entry call K' in
    host_walk initial es final /\
    (forall pi, through_call i start pi es target) /\
    client_at i final target /\ linked (first_site a) entry 0 Leaf [] 0 /\
    registered a Leaf (memory after) 0.
Proof.
  intros i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl
    run start initial Client Ctx Span Lim v a after call frames dst.
  destruct (builder_birth i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl
    Client Ctx Span Lim)
    as (es & saved & _ & _ & _ & _ & Walk & Through & _ & Final & _ & Link & _).
  exists (es ++ [BeginCell v]),(NativeUnrBufferClient.declared v saved).
  exact (conj Walk (conj Through (conj Final (conj Link (registered_empty M a pc pl q first count))))).
Qed.

Lemma variable_readback : forall M N a b v,
  assign b M (variables_at a) v = Some N -> fetch N (variables_at a) = Some v.
Proof.
  intros * Put. unfold assign in Put. unfold fetch.
  destruct (lookup _ M) as [cl|] eqn:Here; [|discriminate].
  destruct (current _ cl); [|discriminate].
  destruct (path_set _ _ _) as [w|] eqn:At; [|discriminate].
  injection Put as <-. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
  eapply NativeKernelLinearMembers.path_get_set; [|exact At].
  repeat constructor; eexists; reflexivity.
Qed.

Lemma divisions_sibling : forall M N a v,
  assign true M (divisions_field a) v = Some N ->
  fetch N (variables_at a) = fetch M (variables_at a).
Proof.
  intros * Put. unfold assign in Put. unfold fetch.
  change (root (variables_at a)) with (root (divisions_field a)).
  destruct (lookup _ M) as [cl|] eqn:Here; [|discriminate].
  destruct (current _ cl); [|discriminate].
  destruct (path_set _ _ _) as [w|] eqn:At; [|discriminate].
  injection Put as <-. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
  exact (NativeKernelProjectionApart.path_write_frame _ _ _ _ At
    (NativeCxxValue.path (variables_at a)) eq_refl).
Qed.

(* Exactly one row is charged on a granted miss. A hit, a comparator
   exception, or a refused allocation leaves both counts untouched. *)
Theorem division_count : forall E t row a M g res d ns t' N g' b f r,
  division_change E t row (divisions_field a) M g res d ns t' N g' b f r ->
  fetch N (variables_at a) = fetch M (variables_at a) /\
  match ns with
  | [Acquired _ _ None] => List.length (rows t') = S (List.length (rows t))
  | _ => t' = t /\ N = M
  end.
Proof.
  intros E t row a M g [[i [|]]|e] d ns t' N g' b f r Change.
  - destruct Change as (-> & _ & _ & _ & -> & -> & _). repeat split.
  - destruct Change as (-> & _ & Change). destruct (serve E d 0 [Row (i_key T_divisions) (i_value T_divisions)]).
    + destruct Change as (_ & _ & -> & -> & _). repeat split.
    + destruct Change as (_ & _ & _ & _ & Rows & Put).
      split; [eapply divisions_sibling; exact Put|]. rewrite Rows.
      exact (Permutation_length (NativeKernelOrderedTableHeights.insert_at_perm _ _ _ _)).
  - destruct Change as (-> & _ & _ & _ & -> & -> & _). repeat split.
Qed.

Theorem registered_change : forall E t row a M g res d ns t' N g' b f r k,
  division_change E t row (divisions_field a) M g res d ns t' N g' b f r ->
  registered a t M (S k) -> registered a t' N k.
Proof.
  intros * Change (xs & Read & Count & Bound).
  destruct (division_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as [Same Delta].
  exists xs. rewrite Same. split; [exact Read|]. split; [|exact Bound].
  destruct ns as [|head ns]; [destruct Delta as [-> _]; lia|].
  destruct head as [| | | | |op ds denial]; try solve [destruct Delta as [-> _]; lia].
  destruct denial; [destruct Delta as [-> _]; lia|].
  destruct ns; [rewrite Delta; lia|destruct Delta as [-> _]; lia].
Qed.

Definition variable_push a fields k :=
  call_method kernel_layout MPushBack (RLoc (variables_at a))
    [RVal (VObj C_ArithmeticVariable fields)] k.
Definition variable_cost (xs : list value) := [Append (RClass C_ArithmeticVariable) (S (List.length xs))].
Definition variable_write a fields xs k :=
  Write true (variables_at a) (variables (xs ++ [VObj C_ArithmeticVariable fields])) (k (RVal VUnit)).

Lemma variable_member : forall a fields k,
  exists h, variable_push a fields k = Load (variables_at a) h /\
    forall xs, h (variables xs) = Acquire (variable_cost xs) (variable_write a fields xs k).
Proof. intros. eexists. split; [reflexivity|]. intros. reflexivity. Qed.

Lemma variable_grant : forall E n xs,
  serve E n 0 (variable_cost xs) = None -> (Z.of_nat (S (List.length xs)) <= difference_max)%Z.
Proof.
  intros * Grant. pose proof (Forall_inv (serve_held _ _ _ _ Grant)) as Held.
  exact (existing_distance _ _ _ Held).
Qed.

Definition registration_expr :=
  ECall (EMember (EMember (EId "system_" []) "variables") "push_back")
    [EBraced (TyName "ArithmeticVariable" [])
      [EId "VariableRole::Value" []; EId "type" [];
       EMember (EId "key" []) "term"; EInt 0 SufNone; EInt 0 SufNone]].

Lemma registration_site : exists f frame check key lookup limit index rest,
  kernel_function 443 = Some f /\ scope_of f = division_scope /\
  fn_body f = Some (SBlock (SSeq frame (SSeq check (SSeq key (SSeq lookup
    (SSeq limit (SSeq index (SSeq (SExpr registration_expr) rest)))))))).
Proof.
  let decl := eval vm_compute in (kernel_function 443) in
  let code := match decl with Some ?f => f end in
  exists code. do 7 eexists. split; [vm_compute; reflexivity|]. split; reflexivity.
Qed.

Definition registration_at a index key frame t ty factors :=
  [("index",LObj (RInt (KU 32)) index); ("key",LObj (RClass C_TypedTerm) key);
   ("frame",LObj t frame); ("type",LRef (RClass C_IntType) ty);
   ("factors",LRef (RVec (RClass C_Term)) factors); ("this",LRef RAny (at_cell a))].

Definition register_code a index key frame t ty factors :=
  NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks division_scope
    (registration_at a index key frame t ty factors) registration_expr.

Local Ltac command_head :=
  lazymatch goal with |- ?c = ?r => let cmd := eval hnf in c in change (cmd = r) end.

Definition variable_fields w s u :=
  [(F_role,VEnum E_VariableRole 0); (F_type,type_value w s); (F_term,enc_of_term u);
   (F_lowest,V_wide 0); (F_highest,V_wide 0)].

Lemma register_site_head : forall a index key frame t ty factors k,
  exists h f g,
    register_code a index key frame t ty factors k = Peek (NativeCxxValue.member (at_cell a) F_system_) h /\
    (forall xs cons disj, h (enc_system xs cons disj) = Load ty f) /\
    (forall w s, f (type_value w s) = Load (NativeCxxValue.member key F_term) (g w s)) /\
    forall w s op x y, let u := Syntax.Prim op w s [x;y] in
      NativeKernelTrees.term_fits u -> g w s (enc_of_term u) =
        Acquire (copy_needs (enc_of_term u)) (variable_push a (variable_fields w s u) k).
Proof.
  intros. do 3 eexists. split; [command_head; reflexivity|].
  do 2 (split; [intros; command_head; reflexivity|]).
  intros w s op x y u H. cbv beta. unfold copy at 1.
  rewrite (NativeKernelTrees.tree_copies _ H). reflexivity.
Qed.

Definition appended xs fields := variables (xs ++ [VObj C_ArithmeticVariable fields]).
Definition push_events a xs fields n :=
  [Action Access; RequestAt n 0 (variable_cost xs); ChangeCell true (variables_at a) (appended xs fields)].

Lemma append_shown : forall i sigma own h M n K a fields k xs N,
  let c := variable_write a fields xs k in
  assign true M (variables_at a) (appended xs fields) = Some N ->
  client_at i (at_host i sigma own h c K) (sigma,Running c K (State M n)) ->
  exists saved,
    let ev := ChangeCell true (variables_at a) (appended xs fields) in
    let cmd := k (RVal VUnit) in
    let target := (sigma,Running cmd K (State N n)) in
    let last := at_host i sigma own saved cmd K in
    NativeUnrBufferEndpoint.stepP (at_host i sigma own h c K) = Some (ev,last) /\
    (forall b, stepping i b (sigma,Running c K (State M n)) = Some (ev,target)) /\
    client_at i last target.
Proof.
  intros i sigma own h M n K a fields k xs N c Put Client.
  eapply (host_head _ _ _ _ _ _ _ _ (k (RVal VUnit)) K (State N n)); [| |exact Client].
  - split; [reflexivity|]. intros o Tags. split; [exact I|].
    exact (writes_field o true M (variables_at a) F_system_ [PField F_variables] _ _ Tags eq_refl Put).
  - intros E pick. cbn [step NativeUnrMachine.perform c variable_write memory next].
    unfold appended in Put. rewrite Put. reflexivity.
Qed.

Lemma registration_read : forall a fields k M n K xs,
  fetch M (variables_at a) = Some (variables xs) ->
  ordinary (variable_push a fields k) K (State M n) /\
  fixed (variable_push a fields k) K (State M n) (Action Access)
    (Acquire (variable_cost xs) (variable_write a fields xs k)) K (State M n).
Proof.
  intros * Read. destruct (variable_member a fields k) as (h & Start & Loaded). rewrite Start.
  split.
  - split; [reflexivity|]. intros o H. split; [exact I|].
    change (NativeUnrBufferHost.whole o (variables_at a) = false).
    unfold NativeUnrBufferHost.whole. destruct (o (root (variables_at a))); reflexivity.
  - intros E pick. cbn [step NativeUnrMachine.perform memory]. rewrite Read,Loaded. reflexivity.
Qed.

(* A vector update advances the generation of Builder. This must not
   invalidate the projection of the neighboring OrderedTable. *)
Lemma registration_link : forall i sigma own h M c cmd K a entry N f k r cq A B op j gq t dt g,
  let area := Site (divisions_field a) cq A B op j in
  client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K (State M c)) ->
  client_at i (response_point (actual i) sigma own entry k K r 0) (sigma,ends k K (State N f) r) ->
  (N = M \/ exists w, assign true M (variables_at a) w = Some N) ->
  linked area h gq t dt g -> exists g', linked area entry gq t dt g'.
Proof.
  intros i sigma own h M c cmd K a entry N f k r cq A B op j gq t dt g area Start Final Update Link.
  pose proof (projected_view i sigma (fun _ => cmd) K own h M c (Normal (RVal VUnit)) Start) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct Start as ([_ Seen] & _); inversion Seen; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  assert (New : exists g', map_at T_divisions (rows t) g' (State N f) (divisions_field a)).
  { destruct Update as [->|(w & Put)].
    - exists g. exact (map_clock _ _ _ _ _ f Map).
    - exact (sibling_write _ _ _ _ _ (State N f) true (variables_at a) w Map eq_refl eq_refl eq_refl Put). }
  destruct New as [g' New]. exists g'.
  destruct Link as (Table & Nodes & Rows & Fit & _ & Own).
  split; [exact Table|]. split; [exact Nodes|]. split; [exact Rows|]. split; [exact Fit|]. split; [|exact Own].
  pose proof (projected_view _ _ _ _ _ _ _ _ _ Final) as End.
  destruct Final as (_ & (G & _ & _ & Tags) & _).
  assert (Tag : NativeUnrBufferTags.tagged own N) by (destruct r; exact Tags).
  exact (projected_map _ _ _ _ _ _ _ New End (separate_map _ _ _ _ _ _ _ Tag New Own)).
Qed.

(* This is the ordinary library push_back of the Builder field. Neither
   the source step nor the physical host consumes an operand-order pick.
   On refusal the old vector and all pending registrations survive. *)
Theorem register_step : forall i sigma own h M n K a fields k t pending,
  let c := variable_push a fields k in
  let start := (sigma,Running c K (State M n)) in
  let initial := at_host i sigma own h c K in
  client_at i initial start -> registered a t M pending ->
  exists xs N entry,
    let r := granted i n (variable_cost xs) in
    let es := match r with
              | Normal _ => push_events a xs fields n
              | Thrown _ => [Action Access; RequestAt n 0 (variable_cost xs)]
              end in
    let dst := (sigma,ends k K (State N (S n)) r) in
    let last := response_point (actual i) sigma own entry k K r 0 in
    fetch M (variables_at a) = Some (variables xs) /\
    host_walk initial es last /\
    (forall u, through_call i start (table_reply i u) es dst) /\
    client_at i last dst /\
    (forall cq A B op j gq dt g,
      let area := Site (divisions_field a) cq A B op j in
      linked area h gq t dt g -> exists g', linked area entry gq t dt g') /\
    match r with
    | Normal _ => assign true M (variables_at a) (appended xs fields) = Some N /\
                  registered a t N (S pending)
    | Thrown e => N = M /\ caused (actual i) es e /\ registered a t N pending
    end.
Proof.
  intros i sigma own h M n K a fields k t pending c start initial Client (xs & Read & Count & Bound).
  destruct (registration_read a fields k M n K xs Read) as [Safe First].
  destruct (host_head _ _ _ _ _ _ _ _ _ _ _ Safe First Client) as (saved & Get & Load & Ready).
  destruct (paying_copy _ _ _ _ _ _ _ _ _ Ready) as (Paid & Source & After).
  unfold granted in Paid, Source, After |- *.
  exists xs. destruct (serve (actual i) n 0 (variable_cost xs)) as [err|] eqn:Serve.
  - exists M,(ticked saved). split; [exact Read|]. split.
    + econstructor; [exact Get|]. econstructor; [exact Paid|constructor].
    + split.
      * intro u. apply keep_course; [|intros [Bad|Bad]; discriminate].
        econstructor; [exact (Load _)|]. econstructor; [exact (Source _)|constructor].
      * split; [exact After|]. split.
        { intros cq A B op j gq dt g.
          exact (registration_link i sigma own h M n c K a (ticked saved) M (S n) k
            (Thrown err) cq A B op j gq t dt g Client After (or_introl eq_refl)). }
        split; [reflexivity|]. split.
        -- exists n,0,(variable_cost xs). split; [right; left; reflexivity|exact Serve].
        -- exists xs. exact (conj Read (conj Count Bound)).
  - destruct (NativeKernelDefine.assign_some true M _ _ (appended xs fields) Read ltac:(intros; discriminate))
      as (cl & Put).
    destruct (append_shown _ _ _ _ _ _ _ _ _ _ _ _ Put After) as (entry & Write & Store & End).
    exists (update a cl M),entry. split; [exact Read|]. split.
    + econstructor; [exact Get|]. econstructor; [exact Paid|]. econstructor; [exact Write|constructor].
    + split.
      * intro u. apply keep_course; [|intros [Bad|Bad]; discriminate].
        econstructor; [exact (Load _)|]. econstructor; [exact (Source _)|].
        econstructor; [exact (Store _)|constructor].
      * split; [exact End|]. split.
        { intros cq A B op j gq dt g.
          exact (registration_link i sigma own h M n c K a entry (update a cl M) (S n) k
            (Normal (RVal VUnit)) cq A B op j gq t dt g Client End (or_intror (ex_intro _ _ Put))). }
        split; [exact Put|].
        exists (xs ++ [VObj C_ArithmeticVariable fields]).
        split; [exact (variable_readback _ _ _ _ _ Put)|].
        rewrite length_app, Nat.add_1_r. split; [lia|exact (variable_grant _ _ _ Serve)].
Qed.

Lemma registered_fresh : forall a t M pending n cl,
  a < n -> registered a t M pending -> registered a t ((n,cl) :: M) pending.
Proof.
  intros * Below (xs & Read & Rest). exists xs. rewrite NativeCxxLogic.fetch_there
    by (change (a <> n); lia). exact (conj Read Rest).
Qed.

(* The argument factory leaves one of these two images at the
   endpoint, according to which copy was granted. *)
Theorem registered_arguments : forall i sigma own h cmd K M n a t pending w s x y,
  client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K (State M n)) ->
  registered a t M pending ->
  registered a t (argument_heap M n w s) pending /\
  registered a t (quotient_in M n w s x y) pending.
Proof.
  intros * Seen Before. assert (Lt : a < n).
  { destruct Before as (xs & Read & _).
    exact (NativeCxxLogic.fetch_root _ _ _ _ Read (running_below _ _ _ _ _ _ _ _ Seen)). }
  split.
  - apply registered_fresh; [lia|]. apply registered_fresh; assumption.
  - apply registered_fresh; [unfold quotient_cell,arg_cell; lia|exact Before].
Qed.

(* Enter the physical table from division_arguments. The same client
   trace covers construction of the key and the table call. In particular
   all exceptions from the comparator or row allocation resume with the
   registered vector and a table ready for the next operation. *)
(* The comparison results are the ones from the physical lookup.
   Retaining them lets clients justify the exact rank of a fresh row. *)
Definition registration_search E A B op j cq t key M c p g res ns h r :=
  let kv := NativeKernelLinearValues.enc_key key in
  let ks := Auto (at_cell (next A)) in
  let x := entering_table [HLoc (Slot (at_cell cq)); HVal kv; HVal (VBool true)]
    (HStore (State [] (S c)) A B op j) in
  exists labels,
    NativeUnrTablePickedPolicy.search_result ks (eq (Some kv)) t labels res /\
    NativeUnrTablePickedWalk.picked_walk E ks t (held_key key c M) p (at_cell c) g (S c) x
      (labels ++ noting ns) (lands TReturn [] h r).

Theorem registered_walk : forall i initial start sigma own qs a cq A B op j gq t dt g key k K M c pending,
  let p := divisions_field a in
  let site := Site p cq A B op j in
  argument_endpoint i initial start sigma own qs site gq t dt g key k K M c (Normal (RVal VUnit)) ->
  NativeKernelLinearValues.key_fits key -> registered a t M (S pending) ->
  forall base,
  exists prefix entry ns res d h r t' dt' N g' f r' u tau fs es saved,
    let E := actual i in
    let y := invoked E sigma p (NativeKernelLinearValues.enc_key key) k K own entry in
    let b := next (client h) in
    let site' := stored_at p cq h in
    let back := response_point E tau own (at_clock saved b) k K r' (f - b) in
    let final := response_point E tau own (at_clock saved f) k K r' 0 in
    let dst := (tau, ends k K (State N f) r') in
    let delay := List.repeat Tick (f - b) in
    let events := es ++ exit_event r :: delay in
    host_walk initial prefix y /\ requests prefix = qs /\
    walk segment event segment_step (AtSite site y) (es ++ [exit_event r]) (AtClient site' back) /\
    host_walk back delay final /\
    through_call i start (table_reply i u) (prefix ++ fs) dst /\
    NativeUnrTableTurns.outside (S c) f base u /\
    Forall NativeUnrTarget.defined events /\ requests events = requests fs /\
    (forall F e, caused F fs e -> caused F events e) /\
    division_change E t (division_row key) p M g res d ns t' N g' b f r' /\
    client_at i final dst /\ linked site' (at_clock saved f) gq t' dt' g' /\
    registered a t' N pending /\ (depth t' < 2 ^ 28)%Z /\
    registration_search E A B op j cq t key M c p g res ns h r.
Proof.
  intros i initial start sigma own qs a cq [A n] [B m] op j gq t dt g key k K M c pending
    p site (pre & old & Costs & Get & Before & Client & Link & Map & _) Fit Prior base.
  destruct Link as (Table & Bl & Rows & Keys & _ & Own).
  pose proof (registered_depth _ _ _ _ _ _ _ Table Prior) as Depth.
  assert (Low : NativeCxxLogic.below c M).
  { exact (running_below i sigma own old (Invoke 136 (division_args p key) k) K M c Client). }
  destruct (divisions_picks i A n B m op j cq gq t dt key M c p g Table Bl Depth Rows Keys Fit Low Map Own base)
    as (labels & ns & res & d & h & r & t' & dt' & N & g' & f & r' & u & W & Search &
        Change & Out & _ & _ & _ & _ & _ & _ & _ & _ & Continue).
  destruct (Continue sigma k K own old Client)
    as (fs & tau & es & saved & _ & Through & _ & Run & Delay & Defined & Paid &
        _ & Caused & _ & Last & _ & Next).
  pose proof (registered_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Prior) as Count.
  exists pre,old,ns,res,d,h,r,t',dt',N,g',f,r',u,tau,fs,es,saved.
  split; [exact Get|]. split; [exact Costs|].
  split; [exact Run|]. split; [exact Delay|]. split.
  - apply keep_course.
    + eapply course_app; [exact (proj1 (Before u))|exact (proj1 Through)].
    + destruct r'; intros [Bad|Bad]; discriminate.
  - split; [exact Out|]. split; [exact Defined|]. split; [exact Paid|].
    split; [exact Caused|]. split; [exact Change|]. split; [exact Last|]. split; [exact Next|].
    split; [exact Count|]. split; [exact (registered_depth _ _ _ _ _ _ _ (proj1 Next) Count)|].
    exists labels. exact (conj Search W).
Qed.

Theorem registered_picks : forall i initial start sigma own qs a cq A B op j gq t dt g key k K M c pending,
  let p := divisions_field a in
  let site := Site p cq A B op j in
  argument_endpoint i initial start sigma own qs site gq t dt g key k K M c (Normal (RVal VUnit)) ->
  NativeKernelLinearValues.key_fits key -> registered a t M (S pending) ->
  forall base,
  exists prefix entry ns res d h r t' dt' N g' f r' u tau fs es saved,
    let E := actual i in
    let y := invoked E sigma p (NativeKernelLinearValues.enc_key key) k K own entry in
    let b := next (client h) in
    let site' := stored_at p cq h in
    let back := response_point E tau own (at_clock saved b) k K r' (f - b) in
    let final := response_point E tau own (at_clock saved f) k K r' 0 in
    let dst := (tau, ends k K (State N f) r') in
    let delay := List.repeat Tick (f - b) in
    let events := es ++ exit_event r :: delay in
    host_walk initial prefix y /\ requests prefix = qs /\
    walk segment event segment_step (AtSite site y) (es ++ [exit_event r]) (AtClient site' back) /\
    host_walk back delay final /\
    through_call i start (table_reply i u) (prefix ++ fs) dst /\
    NativeUnrTableTurns.outside (S c) f base u /\
    Forall NativeUnrTarget.defined events /\ requests events = requests fs /\
    (forall F e, caused F fs e -> caused F events e) /\
    division_change E t (division_row key) p M g res d ns t' N g' b f r' /\
    client_at i final dst /\ linked site' (at_clock saved f) gq t' dt' g' /\
    registered a t' N pending /\ (depth t' < 2 ^ 28)%Z.
Proof.
  intros i initial start sigma own qs a cq A B op j gq t dt g key k K M c pending
    p site Args Fit Count base.
  destruct (registered_walk i initial start sigma own qs a cq A B op j gq t dt g key k K M c pending
    Args Fit Count base) as (prefix & entry & ns & res & d & h & r & t' & dt' & N & g' & f & r' &
    u & tau & fs & es & saved & Head & Price & Path & Tail & Through & Out & Safe & Costs & Cause &
    Change & Next & Link & Kept & Depth & _).
  exists prefix,entry,ns,res,d,h,r,t',dt',N,g',f,r',u,tau,fs,es,saved.
  exact (conj Head (conj Price (conj Path (conj Tail (conj Through (conj Out (conj Safe
    (conj Costs (conj Cause (conj Change (conj Next (conj Link (conj Kept Depth))))))))))))).
Qed.

(* A change below the vector can change elements but not its size.
   Even a structural change of generation cannot debit an unversioned
   field path. *)
Definition variable_ancestor q :=
  NativeCxxValue.path q = [] \/
  NativeCxxValue.path q = [PField F_system_] \/
  NativeCxxValue.path q = [PField F_system_; PField F_variables].

Lemma registration_write : forall M N a t k b q w,
  registered a t M k -> assign b M q w = Some N ->
  root q = a -> ~ registered a t N k -> variable_ancestor q.
Proof.
  intros * (xs & Read & Count & Bound) Put Root Lost.
  assert (Diff : forall ys, List.length ys = List.length xs ->
            fetch N (variables_at a) <> Some (variables ys)).
  { intros ys Len Get. apply Lost. exists ys. rewrite Len. exact (conj Get (conj Count Bound)). }
  clear Lost. unfold assign in Put. unfold fetch in Diff,Read.
  change (root (variables_at a)) with a in Diff,Read.
  rewrite Root in Put. destruct (lookup a M) as [cl|] eqn:Here; [|discriminate].
  destruct (current q cl); [|discriminate].
  destruct (path_set _ _ _) as [v|] eqn:At; [|discriminate].
  injection Put as <-. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here) in Diff.
  change (path_get [PField F_system_; PField F_variables] (contents cl) = Some (variables xs)) in Read.
  change (forall ys, List.length ys = List.length xs ->
    path_get [PField F_system_; PField F_variables] v <> Some (variables ys)) in Diff.
  pose proof (NativeKernelProjectionApart.different_observation _ _ _ _ _ At
    (fun Eq => Diff xs eq_refl (eq_trans Eq Read))) as Hit.
  unfold variable_ancestor. destruct (NativeCxxValue.path q) as [|s rest]; [now left|right].
  cbn [NativeKernelProjectionApart.divergent] in Hit.
  destruct (NativeCxxOperands.step_same _ _) eqn:Head; [|discriminate].
  apply NativeCxxOperands.step_same_iff in Head. subst s.
  destruct rest as [|u rest]; [now left|right].
  cbn [NativeKernelProjectionApart.divergent] in Hit.
  destruct (NativeCxxOperands.step_same _ _) eqn:Next; [|discriminate].
  apply NativeCxxOperands.step_same_iff in Next. subst u.
  destruct rest as [|st tail]; [reflexivity|exfalso].
  apply NativeKernelPathReplacement.path_write_parts in At as (x & y & Get & SetAt & Put).
  pose proof (NativeKernelPathReplacement.written_child _ _ _ (PField F_variables :: st :: tail) _ _ _
    ltac:(discriminate) Get SetAt Put) as New.
  apply NativeKernelPathReplacement.path_write_parts in SetAt as (j & l & Sub & SetAt & Inside).
  cbn [path_get] in Read. rewrite Get,Sub in Read. injection Read as ->.
  pose proof (NativeKernelPathReplacement.written_child _ _ _ (st :: tail) _ _ _
    ltac:(discriminate) Sub SetAt Inside) as Last.
  apply NativeKernelPathReplacement.path_write_parts in SetAt as (r & z & _ & _ & Change).
  destruct st; try discriminate Change. cbn [variables step_set] in Change.
  destruct (list_set _ z xs) as [ys|] eqn:Alter; [|discriminate]. injection Change as <-.
  apply (Diff ys (NativeCxxHeapLogic.list_set_length _ _ _ _ _ Alter)).
  cbn [path_get]. now rewrite New,Last.
Qed.

Lemma registered_dec : forall a t M k, registered a t M k \/ ~registered a t M k.
Proof.
  intros a t M k. unfold registered.
  destruct (fetch M (variables_at a)) as [v|]; [|right; intros [found [Bad _]]; discriminate].
  destruct v; try solve [right; intros [found [Bad _]]; discriminate].
  match goal with
  | |- context [VVec ?T ?vs] => rename T into ty; rename vs into items
  end.
  destruct ty; try solve [right; intros [found [Bad _]]; discriminate].
  match goal with
  | |- context [VVec (RClass ?c) items] => destruct (Pos.eq_dec c C_ArithmeticVariable) as [->|Ne]
  end.
  - destruct (le_dec (List.length (rows t) + k) (List.length items)),
      (Z_le_dec (Z.of_nat (List.length items)) difference_max);
      try solve [left; exists items; split; [reflexivity|auto]].
    all: right; intros (xs & Eq & Count & Bound); injection Eq as <-; contradiction.
  - right. intros [xs [Bad _]]. injection Bad. congruence.
Qed.

Local Abbreviation store_of := NativeUnrOpaque.store_of.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).

Definition interrupts i pi d es z a t pending :=
  exists prefix suffix sigma c K s b q w N,
    es = prefix ++ ChangeCell b q w :: suffix /\
    source i pi d prefix (sigma,Running (Write b q w c) K s) /\
    source i pi (sigma,Running c K (State N (next s))) suffix z /\
    root q = a /\ variable_ancestor q /\ assign b (memory s) q w = Some N /\
    registered a t (memory s) pending /\ ~registered a t N pending.

Lemma registration_path : forall i pi d es z, source i pi d es z ->
  forall s u a t k, store_of (snd d) = Some s -> store_of (snd z) = Some u ->
  a < count d -> ~ In (EndCell a) es ->
  registered a t (memory s) k -> ~registered a t (memory u) k ->
  interrupts i pi d es z a t k.
Proof.
  intros i pi d es z Run. induction Run as [d|[sigma x] ev y es z One Steps IH];
    intros s u a t k Before After Low Live Prior Lost.
  - rewrite Before in After. injection After as <-. contradiction.
  - pose proof One as Edge. unfold on, stepping, pace in Edge. cbn [snd fst] in Edge.
    destruct (step _ _ _ _ _) as [[e v]|] eqn:Step; [|discriminate].
    injection Edge as <- <-.
    assert (Good : ~ spoiled v).
    { intros [Bad|Bad]; subst v; inversion Steps; subst; discriminate. }
    assert (Ready : exists w, store_of v = Some w).
    { destruct v as [| |[| | |]]; try (eexists; reflexivity); exfalso; apply Good;
        [left|right]; reflexivity. }
    destruct Ready as [w Kept].
    destruct (registered_dec a t (memory w) k) as [Same|Break].
    + assert (Low' : a < clock_of v).
      { change (a < clock_of x) in Low.
        destruct (NativeUnrPlatforms.step_clock _ _ _ _ _ _ _ Step) as [Lt|[_ [Bad|Eq]]];
          [lia|contradiction|rewrite Eq; exact Low]. }
      destruct (IH _ _ _ _ _ Kept After Low' (fun I => Live (or_intror I)) Same Lost)
        as (pre & post & tau & c & K & s' & b & q & val & N & -> & Prefix & Rest).
      exists (e :: pre),post,tau,c,K,s',b,q,val,N. split; [reflexivity|]. split; [|exact Rest].
      econstructor; [exact One|exact Prefix].
    + assert (Here : ~NativeUnrBufferEvidence.spares a e).
      { intro Free. apply Break. cbn [snd] in Before.
        assert (Cell : NativeUnrBufferEvidence.cell_at a (memory s) x)
          by (unfold NativeUnrBufferEvidence.cell_at; rewrite Before; reflexivity).
        pose proof (NativeUnrBufferEvidence.cell_step _ _ _ _ _ _ _ _ _ Cell Low Step Free) as Protected.
        unfold NativeUnrBufferEvidence.cell_at in Protected. rewrite Kept in Protected.
        destruct Prior as (xs & Read & Rest). exists xs. split; [|exact Rest].
        unfold fetch in Read |- *. change (root (variables_at a)) with a in Read |- *. now rewrite Protected. }
      destruct e as [| |addr|b q val| | | | |]; try solve [exfalso; exact (Here I)].
      { exfalso. apply Here. intro Eq. apply Live. left. now rewrite Eq. }
      assert (Root : root q = a).
      { destruct (Nat.eq_dec (root q) a); [assumption|]. exfalso. apply Here.
        unfold NativeUnrBufferEvidence.spares. congruence. }
      pose proof (changed_image _ _ _ _ _ _ _ _ _ _ _ Step Before Kept) as Write.
      destruct (NativeUnrTableStable.change_command _ _ _ _ _ _ _ _ _ Step Before Kept)
        as (c & K & -> & -> & Clock).
      destruct w as [N n]. cbn [next] in Clock. subst n.
      exists [],es,sigma,c,K,s,b,q,val,N. split; [reflexivity|]. split; [constructor|].
      split; [exact Steps|]. split; [exact Root|].
      split; [eapply registration_write; eassumption|]. exact (conj Write (conj Prior Break)).
Qed.

(* On a reachable path the live map rules out retirement. Any lost
   registration therefore identifies the actual write to the whole
   Builder, system_, or system_.variables. Changes to other members
   and writes to vector elements are excluded. *)
Theorem interrupted_registration : forall i pi sigma own h k K M c r es
    tau held entry cmd F N n a cq A B op j gq t dt g pending,
  let d := (sigma,ends k K (State M c) r) in
  let z := (tau,Running cmd F (State N n)) in
  owed i -> client_at i (response_point (actual i) sigma own h k K r 0) d ->
  source i pi d es z ->
  client_at i (at_host i tau held entry cmd F) z ->
  linked (Site (divisions_field a) cq A B op j) entry gq t dt g ->
  registered a t M pending -> ~registered a t N pending ->
  interrupts i pi d es z a t pending.
Proof.
  intros i pi sigma own h k K M c r es tau held entry cmd F N n a cq A B op j gq t dt g pending
    d z Ow Client Run Final Link Prior Break.
  pose proof (projected_view _ _ _ _ _ _ _ _ _ Client) as View.
  destruct Client as ([_ Seen] & (G & Lead & _) & _).
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h).
  { destruct r; cbn [d response_point ends snd turn_number done] in Seen; inversion Seen; assumption. }
  assert (Low : a < count d).
  { destruct Prior as (xs & Read & _).
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read (caller_below _ _ _ _ _ Tidy View)) as Bound.
    destruct r; exact Bound. }
  refine (registration_path _ _ _ _ _ Run (State M c) (State N n) _ _ _ _ eq_refl Low _ Prior Break).
  - destruct r; reflexivity.
  - intro End. destruct (NativeUnrTableStable.retired_along _ _ _ _ _ Run _ _ Ow Lead (or_introl End))
      as [_ Gone].
    pose proof (projected_view i tau (fun _ => cmd) F held entry N n (Normal (RVal VUnit)) Final) as Visible.
    assert (Clean : NativeUnrBufferHost.tidy (actual i) held entry)
      by (destruct Final as ([_ At] & _); inversion At; assumption).
    destruct (linked_view _ _ _ _ _ _ _ _ _ Link Clean Visible) as (v & Look & _).
    apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look)).
Qed.
