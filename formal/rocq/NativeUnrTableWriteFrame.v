From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxHeapLogic NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelLinearState NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeUnrBufferSource NativeUnrLibrary NativeUnrTableLogic.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin.
From CppL Require Import NativeUnrTableCompared NativeUnrTableHeaderFrame NativeUnrTableCopyFrame
  NativeUnrTableStored NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableAddressPath NativeUnrTableReclamation
  NativeUnrTableRegionUpdate NativeUnrTableSecured.
From CppL Require NativeUnrTableCacheTag NativeUnrTableCache NativeUnrTableCacheRegions NativeKernelLinearValues.
From CppL Require NativeKernelObjectMatch NativeUnrRun NativeUnrMarks NativeUnrSource.
From CppL Require NativeKernelProjectionApart NativeUnrTableCacheOrigin NativeUnrTableBuilder NativeUnrTableStable NativeUnrOpaque NativeCxxOperands NativeUnrBufferAgreement NativeUnrBufferClient.
From CppL Require Import NativeUnrTableRevisit NativeUnrBufferJoin.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTablePathFind NativeUnrTableRegistrationFlow.
From CppL Require NativeUnrTableBirth NativeUnrBufferTags.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).

Lemma other_root : forall M N b q w p,
  assign b M q w = Some N -> root p <> root q -> fetch N p = fetch M p.
Proof.
  intros * Put Diff. unfold assign in Put.
  destruct (lookup _ _) as [old|];[|discriminate].
  destruct (current _ _);[|discriminate].
  destruct (path_set _ _ _);[|discriminate].
  injection Put as <-. unfold fetch. now rewrite lookup_update_other by exact Diff.
Qed.

Lemma separate_field : forall M a f T rows q U rs,
  fetch M (field a f) = Some (map_value T rows) ->
  fetch M q = Some (map_value U rs) -> own_object q -> q <> field a f ->
  root (field a f) <> root q \/
    NativeKernelProjectionApart.divergent (NativeCxxValue.path q) [PField f] = true.
Proof.
  intros * Get Read [Plain Shape] Diff.
  destruct (Nat.eq_dec a (root q)) as [Same|Other];[right|now left].
  unfold fetch in Get,Read. rewrite <- Same in Read.
  change (root (field a f)) with a in Get. destruct (lookup a M) as [[g v]|];[|discriminate].
  change (path_get [PField f] v = Some (map_value T rows)) in Get.
  unfold current in Read. rewrite Plain in Read. cbn [contents] in Read.
  destruct q as [b ver path]. cbn [root version NativeCxxValue.path] in *. subst b ver.
  destruct path as [|st tail].
  - injection Read as ->. discriminate.
  - cbn [NativeKernelProjectionApart.divergent].
    destruct (NativeCxxOperands.step_same st (PField f)) eqn:Test;[|reflexivity].
    apply NativeCxxOperands.step_same_iff in Test. subst st.
    destruct tail as [|st tail];[contradiction|].
    inversion Shape as [|? ? _ Steps]. inversion Steps as [|? ? [fld Eq] _]. subst st.
    cbn [path_get] in Get,Read. destruct (step_get (PField f) v);[|discriminate].
    injection Get as ->. discriminate.
Qed.

Lemma assign_other_field : forall M N a f T rows q U rs b w,
  fetch M (field a f) = Some (map_value T rows) ->
  fetch M q = Some (map_value U rs) -> own_object q -> q <> field a f ->
  assign b M q w = Some N ->
  fetch N (field a f) = Some (map_value T rows).
Proof.
  intros M N a f [key val order] rows q U rs b w Get Map Own Diff Write.
  destruct (separate_field _ _ _ _ _ _ _ _ Get Map Own Diff) as [Other|Apart].
  { rewrite (other_root _ _ _ _ _ (field a f) Write Other). exact Get. }
  destruct (Nat.eq_dec a (root q)) as [Same|Other].
  2: { rewrite (other_root _ _ _ _ _ (field a f) Write Other). exact Get. }
  destruct (fetched_rows (State M 0) (field a f) order key val rows Get) as (g & At).
  destruct (NativeUnrTableBuilder.sibling_write _ _ _ _ _ (State N 0) _ _ _ At eq_refl Same Apart Write) as [j Wrote].
  exact (map_fetch _ _ _ _ _ Wrote).
Qed.

Definition updated w saved :=
  let m := saved_call w in let own := H.p_held m in let entry := H.p_store m in
  saved = entry \/
  (exists x, NativeUnrBufferClient.assigned own true entry (object w) x = Some saved) \/
  exists q key idx kv moved x,
    H.p_args m = [RLoc q;RMove key;RLoc idx] /\
    fetch (memory (src own entry)) key = Some kv /\
    NativeUnrBufferClient.assigned own false entry key (moved_from kv) = Some moved /\
    NativeUnrBufferClient.assigned own true moved (object w) x = Some saved.

Lemma term_update : forall w t made z saved r width,
  term_result (saved_call w) (object w) t made z = Some (saved,r,width) -> updated w saved.
Proof.
  intros * Step. unfold term_result in Step.
  destruct made;[|injection Step as <- _ _;now left].
  destruct (NativeUnrBufferClient.assigned _ _ _ _ _) eqn:Put;[|discriminate].
  injection Step as <- _ _. right. left. eexists. exact Put.
Qed.

Lemma subscript_update : forall w t x saved r width,
  read_term w t x = Some (saved,r,width) \/ read_erasure w t x = Some (saved,r,width) ->
  updated w saved.
Proof.
  intros * [Read|Read];[unfold read_term in Read|unfold read_erasure in Read].
  all: repeat match type of Read with
    | term_result _ _ _ _ _ = _ => eapply term_update;exact Read
    | context [match ?a with _ => _ end] => destruct a;try discriminate Read
    end.
Qed.

Lemma row_update : forall w t j saved,
  write_rows (saved_call w) (object w) t j = Some saved -> updated w saved.
Proof.
  intros * Read. unfold write_rows in Read.
  destruct (H.p_args (saved_call w)) as [|a rest] eqn:Args;[discriminate|].
  destruct a;try discriminate. destruct rest as [|b rest];[discriminate|].
  destruct b;try discriminate.
  all: destruct rest as [|c rest];try discriminate;destruct c;try discriminate;
    destruct rest;try discriminate.
  all: try solve [right;left;eexists;exact Read].
  all: try solve [destruct (fetch _ _) eqn:Key;[|discriminate];
    destruct (NativeUnrBufferClient.assigned _ false _ _ _) eqn:Move;[|discriminate];
    right;right;do 6 eexists;split;[exact Args|];split;[exact Key|];exact (conj Move Read)].
  all: repeat match type of Read with
    | NativeUnrBufferClient.assigned _ true _ _ _ = _ => right;left;eexists;exact Read
    | context [match ?w with _ => _ end] => destruct w;try discriminate Read
    end.
Qed.

Lemma read_update : forall w h result saved r width,
  read_end w h result = Some (saved,r,width) -> updated w saved.
Proof.
  intros * Read. unfold read_end in Read.
  destruct result as [v|e];[|injection Read as <- _ _;now left].
  destruct (read_table _ _) as [t|];[|discriminate].
  match type of Read with context [if ?c then _ else _] => destruct c end.
  { repeat match type of Read with
    | Some _ = Some _ => injection Read as <- _ _;now left
    | context [match ?w with _ => _ end] => destruct w;try discriminate Read
    end. }
  destruct (Pos.eqb _ 132).
  { repeat match type of Read with
    | Some _ = Some _ => injection Read as <- _ _;now left
    | context [match ?w with _ => _ end] => destruct w;try discriminate Read
    end. }
  match type of Read with context [if ?c then _ else _] => destruct c end.
  { destruct (read_iterator _ _);[injection Read as <- _ _;now left|discriminate]. }
  destruct (Pos.eqb _ 138);[eapply subscript_update;left;exact Read|].
  destruct (Pos.eqb _ 139);[eapply subscript_update;right;exact Read|].
  destruct (read_put _ _) as [[j [|]]|];[|injection Read as <- _ _;now left|discriminate].
  destruct (write_rows _ _ _ _) as [done|] eqn:Change.
  all: repeat match type of Read with
    | Some _ = Some _ => injection Read as <- _ _;eapply row_update;exact Change
    | context [match NativeUnrBufferClient.assigned ?o true ?h ?p ?x with _ => _ end] =>
        destruct (NativeUnrBufferClient.assigned o true h p x) eqn:Put;[|discriminate];
        injection Read as <- _ _;right;left;eexists;exact Put
    | context [match ?x with _ => _ end] => destruct x;try discriminate Read
    end.
Qed.

Lemma received_update : forall E wait final site back,
  receive E wait final = Some (site,back) ->
  exists saved, updated wait saved /\
    client_memory back = memory (src (H.p_held (saved_call wait)) saved).
Proof.
  intros E wait [m tau code|] site back Receive;[|discriminate].
  destruct code as [| |result];try discriminate.
  destruct result;try discriminate.
  all: cbn [receive receive_site] in Receive;unfold resume_site in Receive;
    destruct (read_end _ _ _) as [[[saved r] digits]|] eqn:Read;[|discriminate];
    injection Receive as _ <-;exists saved;split;[eapply read_update;exact Read|destruct r;reflexivity].
Qed.

Lemma assigned_writes : forall own b h q val saved,
  NativeUnrBufferClient.assigned own b h q val = Some saved -> own (root q) = false ->
  assign b (memory (src own h)) q val = Some (memory (src own saved)).
Proof.
  intros * Put Free. pose proof (NativeUnrBufferClient.assigned_view _ b h _ val Free) as Same.
  rewrite Put in Same. destruct (assign _ _ _ _) as [M|] eqn:SetAt;[|discriminate].
  injection Same as <-. reflexivity.
Qed.

Lemma other_update : forall wait saved a f T rows U rs,
  let m := saved_call wait in let own := H.p_held m in
  let M := memory (src own (H.p_store m)) in let q := object wait in
  updated wait saved ->
  fetch M (field a f) = Some (map_value T rows) ->
  fetch M q = Some (map_value U rs) -> own_object q -> q <> field a f ->
  own (root q) = false ->
  (forall r key idx, H.p_args m = [RLoc r;RMove key;RLoc idx] ->
    own (root key) = false /\ root q <> root key /\ a <> root key) ->
  fetch (memory (src own saved)) (field a f) = Some (map_value T rows).
Proof.
  intros wait saved a f T rows U rs m own M q [->|[(x & Put)|(r & key & idx & kv & moved & x & Args & Get & Move & Put)]] Before Map Obj Diff Free Dist.
  - exact Before.
  - exact (assign_other_field _ _ _ _ _ _ _ _ _ _ _ Before Map Obj Diff
      (assigned_writes _ _ _ _ _ _ Put Free)).
  - destruct (Dist _ _ _ Args) as (Off & Receiver & Apart).
    pose proof (assigned_writes _ _ _ _ _ _ Move Off) as Moved.
    refine (assign_other_field _ _ _ _ _ _ _ U rs _ _ _ _ Obj Diff
      (assigned_writes _ _ _ _ _ _ Put Free)).
    + rewrite (other_root _ _ _ _ _ (field a f) Moved Apart). exact Before.
    + rewrite (other_root _ _ _ _ _ q Moved Receiver). exact Map.
Qed.

Lemma key_separate : forall M a f T rows addr w sign v,
  fetch M (field a f) = Some (map_value T rows) ->
  fetch M (at_cell addr) = Some (enc_typed w sign v) ->
  a <> addr.
Proof.
  intros * Get Key <-. unfold fetch in Get,Key.
  change (root (field a f)) with a in Get. change (root (at_cell a)) with a in Key.
  destruct (lookup a M) as [[g x]|];[|discriminate].
  change (Some x = Some (enc_typed w sign v)) in Key. injection Key as ->.
  change (path_get [PField f] (enc_typed w sign v) = Some (map_value T rows)) in Get.
  cbn [enc_typed path_get step_get field_get] in Get.
  destruct (Pos.eqb f F_type) eqn:First;destruct (Pos.eqb f F_term) eqn:Second;discriminate.
Qed.

Definition keeps_values M N a :=
  forall rs, fetch M (field a F_values_) = Some (map_value T_values rs) ->
    fetch N (field a F_values_) = Some (map_value T_values rs).

Definition keeps_field M N a f T :=
  forall rs, fetch M (field a f) = Some (map_value T rs) -> fetch N (field a f) = Some (map_value T rs).

Lemma other_field : forall wait saved M c q U rs g a f T,
  let m := saved_call wait in let own := H.p_held m in
  updated wait saved -> object wait = q ->
  src own (H.p_store m) = State M c ->
  NativeUnrBufferTags.tagged own M ->
  map_at U rs g (State M c) q -> own_object q ->
  (forall rows, fetch M (field a f) = Some (map_value T rows) -> q <> field a f) ->
  (forall r key idx rows, H.p_args m = [RLoc r;RMove key;RLoc idx] ->
    fetch M (field a f) = Some (map_value T rows) ->
    own (root key) = false /\ root q <> root key /\ a <> root key) ->
  keeps_field M (memory (src own saved)) a f T.
Proof.
  intros wait saved M c q U rs g a f T m own Put Receiver View Tags Map Obj Apart Move rows Get.
  pose proof (map_fetch _ _ _ _ _ Map) as Read. cbn [memory] in Read.
  unfold own,m in View. apply (other_update wait saved a f T rows U rs Put).
  - rewrite View. exact Get.
  - rewrite View,Receiver. exact Read.
  - rewrite Receiver. exact Obj.
  - rewrite Receiver. exact (Apart _ Get).
  - rewrite Receiver. exact (separate_map _ _ _ _ _ _ _ Tags Map Obj).
  - rewrite Receiver. intros * Args. exact (Move _ _ _ _ Args Get).
Qed.

Lemma keep_sibling : forall wait saved M c q U rs g a,
  let m := saved_call wait in let own := H.p_held m in
  updated wait saved -> object wait = q ->
  src own (H.p_store m) = State M c ->
  NativeUnrBufferTags.tagged own M ->
  map_at U rs g (State M c) q -> own_object q ->
  (forall rows, fetch M (field a F_values_) = Some (map_value T_values rows) -> q <> field a F_values_) ->
  (forall r key idx rows, H.p_args m = [RLoc r;RMove key;RLoc idx] ->
    fetch M (field a F_values_) = Some (map_value T_values rows) ->
    own (root key) = false /\ root q <> root key /\ a <> root key) ->
  keeps_values M (memory (src own saved)) a.
Proof. intros. eapply (other_field _ _ _ _ _ _ _ _ _ F_values_ T_values);eassumption. Qed.

Lemma received_slot : forall E wait final site back,
  receive E wait final = Some (site,back) -> slot site = header wait.
Proof.
  intros E wait [m tau code|] site back Receive;[|discriminate].
  destruct code as [| |result];try discriminate.
  destruct result;try discriminate.
  all: cbn [receive receive_site] in Receive;unfold resume_site in Receive;
    destruct (read_end _ _ _) as [[[saved r] digits]|] eqn:Read;[|discriminate];
    injection Receive as <- _;destruct (suspended_locals wait);reflexivity.
Qed.

Definition writes_at (M : NativeCxxLogic.heap) cmd p :=
  ((forall rs, fetch M p = Some (map_value T_values rs) -> False) /\
   ((exists id key tail k ix, cmd = Invoke id (inserting p key tail) k /\ fetch M key = Some (V_index ix)) \/
    (exists key k, cmd = Invoke 136 (division_args p key) k) \/
    (exists a addr idx k, p = vars a /\ cmd = Invoke 137 [RLoc p;RMove (at_cell addr);RLoc (at_cell idx)] k))) \/
   exists a addr idx k, p = values_field a /\
     cmd = Invoke 137 [RLoc p;RLoc (at_cell addr);RLoc (at_cell idx)] k.
Lemma assigned_generation : forall (M N : NativeCxxLogic.heap) q x v,
  assign true M q x = Some N -> lookup (root q) N <> Some (Cell 0 v).
Proof.
  intros * Write Read. unfold assign in Write.
  destruct (lookup (root q) M) as [[h w]|] eqn:Found;[|discriminate].
  destruct (current q (Cell h w));[|discriminate].
  destruct (path_set (NativeCxxValue.path q) x w) eqn:New;
    cbn [contents] in Write;rewrite New in Write;[|discriminate].
  injection Write as <-. rewrite (lookup_update_same _ _ _ _ Found) in Read. discriminate.
Qed.

Lemma fresh_reply : forall wait saved M c q U rs g a v,
  let m := saved_call wait in let own := H.p_held m in
  updated wait saved -> object wait = q ->
  src own (H.p_store m) = State M c ->
  NativeUnrBufferTags.tagged own M ->
  map_at U rs g (State M c) q -> own_object q ->
  q = field a F_terms ->
  lookup a (memory (src own saved)) = Some (Cell 0 v) ->
  memory (src own saved) = M.
Proof.
  intros wait saved M c q U rs g a v m own Put Receiver View Tags Map Obj Eq Read.
  assert (Free : own (root (object wait)) = false).
  { rewrite Receiver. exact (separate_map _ _ _ _ _ _ _ Tags Map Obj). }
  destruct Put as [->|[(x & Put)|(temp & key & idx & kv & moved & x & _ & _ & _ & Put)]].
  { unfold own,m in *. now rewrite View. }
  all: exfalso;pose proof (assigned_writes _ _ _ _ _ _ Put Free) as Write;
    apply (assigned_generation _ _ _ _ v Write);rewrite Receiver,Eq;exact Read.
Qed.

Definition fresh_footprint (M D N : NativeCxxLogic.heap) slot p :=
  forall a v, p = field a F_terms -> lookup a N = Some (Cell 0 v) ->
  N = M /\ exists tag t T, table_in D slot tag t /\
    fetch M p = Some (map_value T (rows t)).

Theorem write_at_generation : forall i R sigma own h K M c D cmd s es E wait ctx st final site back,
  let start := (sigma,Running cmd K (State M c)) in
  let here := at_host i sigma own h cmd K in
  B.observes i here start -> linked R M c D cmd -> mutates cmd = true ->
  locate R here = Some s ->
  body (AtSite s here) es (AtText E wait ctx st) ->
  receive E wait final = Some (site,back) ->
  exists p, addresses R p = Some (slot site) /\ own_object p /\
    fresh_footprint M D (client_memory back) (slot site) p /\ writes_at M cmd p /\
    forall b f T, p <> field b f -> keeps_field M (client_memory back) b f T.
Proof.
  intros i R sigma own h K M c D cmd s es E wait ctx st final site back start here View Link Change Found Path Receive.
  pose proof (received_slot _ _ _ _ _ Receive) as Slot. rewrite Slot.
  destruct (received_update _ _ _ _ _ Receive) as (saved & Put & After).
  rewrite After. clear After Receive.
  assert (Client : B.client_at i here start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  unfold here,start in *. clear here start View.
  destruct Link as
    [T rs g p id t slot tag k Addr Id Size Map Table
    |T rs g p id t slot tag k x index Addr Id Plain Size Map Table Valid It
    |T g p q v t keys slot tag k Addr Order Key Table Keys Map Got Fit
    |T same rs slot tag t w sign v p n g k Addr Order Key Table Shown Keys Fit Got Map
    |T slot tag t keys g p q ix id args raw x k Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    |slot tag t dt key p g k Addr Table Depth Rows Keys Fit Map Object
    |a slot tag t addr idx ix w sign v budget fields k Addr Tabled Read Obj Key Index Fit Limit Valid
    |a ds L G budget builder rs slot tag t w sign v addr idx g x te seq limit k q tg Addr Terms
        Physical Builder Room Bound Table Kept Map Fit Key Expr Held
    |slot tag t keys g p q ix seq k Addr Tabled Keys Map Object Got Fit Rows
    |slot tag t keys g seq a env q scale kind cur ret v y acc p scope cont Addr Tabled Keys Map Rows Tab Bind Std Other Got Fit Scaled FitY
    |slot tag t keys g seq a env donor kind cur ret v y p q cont Addr Tabled Keys Map Rows Other Pair Fit FitY];
    try discriminate Change.
  1,2: destruct Id as [-> | [-> | ->]];discriminate Change.
  all: destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (_ & See & Tags & _).
  { assert (Target : target (memory (src own h)) id (inserting p q args) = Some p)
      by (destruct Args;reflexivity).
    rewrite (located_at _ _ _ _ _ _ _ _ _ _ _ _ Target Addr Found) in Path.
    pose proof (dispatch_insert (actual i) sigma T id args raw x p slot (local_store s)
      (space R) (calls R) (claims R) g q k K own h M c t Args Order Key Map See) as Dispatch.
    pose proof (text_pending _ _ _ _ _ _ _ _ _ Dispatch Path) as Eq. subst wait.
    exists p. split;[exact Addr|]. split;[exact Object|]. split.
    { intros z val Eq ReadCell. split.
      - exact (fresh_reply _ _ _ _ _ _ _ _ _ _ Put eq_refl See Tags Map Object Eq ReadCell).
      - exists tag,t. eexists. exact (conj Tabled (map_fetch _ _ _ _ _ Map)). }
    split.
    + left. split.
      * intros rs Get. pose proof (map_fetch _ _ _ _ _ Map) as At. cbn [memory] in At.
        rewrite Get in At. unfold map_value in At. rewrite Order in At. discriminate.
      * left. exists id,q,args,k,ix. exact (conj eq_refl Got).
    + intros b f U Apart. apply (other_field _ _ _ _ p _ _ _ b f U Put eq_refl See Tags Map Object).
      * intros. exact Apart.
      * intros * Args' _. discriminate.
  }
  { rewrite (located_at R (actual i) sigma own h 136 (division_args p key)
      k K p slot s eq_refl Addr Found) in Path.
    pose proof (dispatch_exact (actual i) sigma p slot (local_store s) (space R) (calls R)
      (claims R) g t (NativeKernelLinearValues.enc_key key) k K own h M c Map Object See
      (separate_map _ _ _ _ _ _ _ Tags Map Object)) as Dispatch.
    pose proof (text_pending _ _ _ _ _ _ _ _ _ Dispatch Path) as Eq. subst wait.
    exists p. split;[exact Addr|]. split;[exact Object|]. split.
    { intros z val Eq ReadCell. split.
      - exact (fresh_reply _ _ _ _ _ _ _ _ _ _ Put eq_refl See Tags Map Object Eq ReadCell).
      - exists tag,t. eexists. exact (conj Table (map_fetch _ _ _ _ _ Map)). }
    split.
    + left. split.
      * intros rs Get. pose proof (map_fetch _ _ _ _ _ Map) as At. cbn [memory] in At.
        rewrite Get in At. discriminate.
      * right. left. exists key,k. reflexivity.
    + intros b f U Apart. apply (other_field _ _ _ _ p _ _ _ b f U Put eq_refl See Tags Map Object).
      * intros. exact Apart.
      * intros * Args _. discriminate.
  }
  { rewrite (located_at R (actual i) sigma own h 137 [RLoc (vars a);RMove (at_cell addr);RLoc (at_cell idx)]
      k K (vars a) slot s eq_refl Addr Found) in Path.
    destruct (fetched_rows (State M c) (vars a) (Some C_TypedTermOrder)
      (RClass C_TypedTerm) (RInt (KU 32)) (rows t) Read) as (g & Map).
    pose proof (dispatch_variable (actual i) sigma (vars a) slot (local_store s) (space R) (calls R)
      (claims R) g addr idx k K own h M c t Map See) as Dispatch.
    pose proof (text_pending _ _ _ _ _ _ _ _ _ Dispatch Path) as Eq. subst wait.
    assert (Object : own_object (vars a)).
    { split;[reflexivity|]. constructor;[eexists;reflexivity|constructor]. }
    exists (vars a). split;[exact Addr|]. split;[exact Object|]. split.
    { intros z v0 Bad. discriminate. }
    split.
    { left. split.
      - intros rs Get. rewrite Read in Get. discriminate.
      - right. right. exists a,addr,idx,k. auto. }
    intros b f U Apart. apply (other_field _ _ _ _ (vars a) _ _ _ b f U Put eq_refl See Tags Map Object).
    + intros. exact Apart.
    + intros r loc endp rs Args Get. injection Args as <- <- <-.
      pose proof (NativeUnrTableBirth.reads_value _ _ _ _ Tags Key ltac:(intros;discriminate)) as Free.
      change (own addr && true = false) in Free. rewrite andb_true_r in Free.
      split;[exact Free|]. split.
      * change (a <> addr). intros Eq. subst addr. rewrite Key in Obj. discriminate.
      * exact (key_separate _ _ _ _ _ _ _ _ _ Get Key).
  }
  { rewrite (located_at R (actual i) sigma own h 137
      [RLoc (values_field a);RLoc (at_cell addr);RLoc (at_cell idx)]
      k K (values_field a) slot s eq_refl Addr Found) in Path.
    pose proof (dispatch_values (actual i) sigma (values_field a) slot (local_store s)
      (space R) (calls R) (claims R) g addr idx k K own h M c t rs
      (shown_length _ _ _ _ (proj1 Kept)) Map See) as Dispatch.
    pose proof (text_pending _ _ _ _ _ _ _ _ _ Dispatch Path) as Eq. subst wait.
    assert (Object : own_object (values_field a)).
    { split;[reflexivity|]. constructor;[eexists;reflexivity|constructor]. }
    exists (values_field a). split;[exact Addr|]. split;[exact Object|]. split.
    { intros z v0 Bad. discriminate. }
    split.
    + right. exists a,addr,idx,k. auto.
    + intros b f U Apart. apply (other_field _ _ _ _ (values_field a) _ _ _ b f U Put eq_refl See Tags Map Object).
      * intros. exact Apart.
      * intros * Args _. discriminate.
  }
  { rewrite (located_at R (actual i) sigma own h 139 [RLoc p;RLoc q] k K p slot s eq_refl Addr Found) in Path.
    pose proof (dispatch_term (actual i) sigma 139 p slot (local_store s)
      (space R) (calls R) (claims R) g q k K own h M c t (or_intror eq_refl) Map See) as Dispatch.
    pose proof (text_pending _ _ _ _ _ _ _ _ _ Dispatch Path) as Eq. subst wait.
    exists p. split;[exact Addr|]. split;[exact Object|]. split.
    { intros z val Eq ReadCell. split.
      - exact (fresh_reply _ _ _ _ _ _ _ _ _ _ Put eq_refl See Tags Map Object Eq ReadCell).
      - exists tag,t. eexists. exact (conj Tabled (map_fetch _ _ _ _ _ Map)). }
    split.
    + left. split.
      * intros rs Get. pose proof (map_fetch _ _ _ _ _ Map) as At. cbn [memory] in At.
        rewrite Get in At. discriminate.
      * left. exists 139%positive,q,[],k,ix. exact (conj eq_refl Got).
    + intros b f U Apart. apply (other_field _ _ _ _ p _ _ _ b f U Put eq_refl See Tags Map Object).
      * intros. exact Apart.
      * intros * Args _. discriminate.
  }
  all: rewrite (located_at R (actual i) sigma own h 138 [RLoc p;RLoc q] cont K p slot s eq_refl Addr Found) in Path;
    pose proof (dispatch_term (actual i) sigma 138 p slot (local_store s)
      (space R) (calls R) (claims R) g q cont K own h M c t (or_introl eq_refl) Map See) as Dispatch;
    pose proof (text_pending _ _ _ _ _ _ _ _ _ Dispatch Path) as Eq; subst wait;
    assert (Object : own_object p) by
      (split;[reflexivity|];first [exact (Forall_nil _)|constructor;[eexists;reflexivity|constructor]]);
    exists p; split;[exact Addr|];split;[exact Object|];split.
  1,3: intros z val Eq ReadCell;split;
    [exact (fresh_reply _ _ _ _ _ _ _ _ _ _ Put eq_refl See Tags Map Object Eq ReadCell)|
     exists tag,t,T_terms;exact (conj Tabled (map_fetch _ _ _ _ _ Map))].
  all: split.
  1,3: left; split;[intros rs Get;pose proof (map_fetch _ _ _ _ _ Map) as At;cbn [memory] in At;rewrite Get in At;discriminate|left; exists 138%positive,q,[],cont,v; split;[reflexivity|]].
  all: first [exact Got|exact (NativeCxxLogic.fetch_member _ _ F_first _ (V_index v) Pair eq_refl)|
    intros b f U Apart;apply (other_field _ _ _ _ p _ _ _ b f U Put eq_refl See Tags Map Object);
    [intros;exact Apart|intros * Args _;discriminate]].
Qed.

Theorem write_footprint : forall i R sigma own h K M c D cmd s es E wait ctx st final site back,
  let start := (sigma,Running cmd K (State M c)) in
  let here := at_host i sigma own h cmd K in
  B.observes i here start -> linked R M c D cmd -> mutates cmd = true ->
  locate R here = Some s ->
  body (AtSite s here) es (AtText E wait ctx st) ->
  receive E wait final = Some (site,back) ->
  exists p, addresses R p = Some (slot site) /\ own_object p /\ writes_at M cmd p /\
    forall b f T, p <> field b f -> keeps_field M (client_memory back) b f T.
Proof.
  intros * View Link Change Found Path Receive.
  destruct (write_at_generation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ View Link Change Found Path Receive)
    as (p & Addr & Owner & _ & Rest).
  exists p. exact (conj Addr (conj Owner Rest)).
Qed.

Theorem write_return : forall i R sigma own h K M c D cmd s es E wait ctx st final site back b,
  let start := (sigma,Running cmd K (State M c)) in
  let here := at_host i sigma own h cmd K in
  B.observes i here start -> linked R M c D cmd -> mutates cmd = true ->
  locate R here = Some s ->
  body (AtSite s here) es (AtText E wait ctx st) ->
  receive E wait final = Some (site,back) ->
  keeps_values M (client_memory back) b \/
  exists addr idx k, cmd = Invoke 137
    [RLoc (field b F_values_);RLoc (at_cell addr);RLoc (at_cell idx)] k.
Proof.
  intros i R sigma own h K M c D cmd s es E wait ctx st final site back b start here View Link Change Found Path Receive.
  destruct (write_footprint i R sigma own h K M c D cmd s es E wait ctx st final site back
    View Link Change Found Path Receive) as (p & _ & _ & Edit & Rest).
  destruct (NativeKernelObjectMatch.place_dec p (field b F_values_)) as [->|Other].
  - destruct Edit as [[Never _]|(a & addr & idx & k & Eq & Cmd)].
    + left. intros rs Get. exact (False_rect _ (Never rs Get)).
    + right. exists addr,idx,k. exact Cmd.
  - left. exact (Rest b F_values_ T_values Other).
Qed.

Definition preserves_map a f T (v w : P.point) :=
  match snd (A.active (fst v)),snd (A.active (fst w)) with
  | AtText _ _ _ _,AtClient _ back =>
      keeps_field (client_memory (A.client_point (fst v))) (client_memory back) a f T
  | _,_ => True
  end.

Definition protected_map a f T x es :=
  forall pre y e w post, es = pre ++ e :: post -> runs x pre y ->
    stepP y = Some (e,w) -> preserves_map a f T (snd y) (snd w).

Definition text_preserves a := preserves_map a F_values_ T_values.
Definition protected_suffix a := protected_map a F_values_ T_values.

Lemma include_return : forall z es x e y, body z es x ->
  segment_step x = Some (e,y) -> body z (es ++ [e]) y.
Proof.
  intros * Path One. induction Path as [z|z j w fs x Step Rest IH].
  - econstructor;[exact One|constructor].
  - econstructor;[exact Step|exact (IH One)].
Qed.
