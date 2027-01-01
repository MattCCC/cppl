(* Birth and use of direct operands on the same prefix. *)
From Stdlib Require Import List String Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferUnwind NativeUnrBufferVisible NativeUnrBufferSlots
  NativeUnrBufferWorld NativeUnrBufferLinks NativeUnrBufferOrigins.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeUnrBufferTags.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.

Definition prefix_at i (z : O.ghost * drawing) := led i (fst z) (snd z).
Definition world_at (z : O.ghost * drawing) := at_step (fst z) (snd (snd z)).

Lemma suffix_later : forall i u v, checking i -> owed i -> follows i u v ->
  prefix_at i u -> prefix_at i v /\ O.later (world_at u) (world_at v).
Proof.
  intros * Check Ow Walk. induction Walk as [u v Edge|u|u w v First F Second S].
  - destruct u as [H [sigma x]], v as [G d].
    unfold advances in Edge. cbn [fst snd] in Edge. intros Run.
    destruct Edge as [-> (a & e & Step)].
    pose proof (LedNext i _ _ _ _ _ Run Step) as Next.
    split; [exact Next|].
    unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as _ <-. exact (later_step _ _ _ _ _ _ _ _ _ Check Ow Run Next One).
  - destruct u as [H [sigma x]]. intros Run.
    split; [exact Run |exact (O.later_refl _ (sound_step _ _ _ _ Check Ow Run))].
  - intros Run. destruct (F Run) as [R A]. destruct (S R) as [T B].
    exact (conj T (O.later_trans _ _ _ A B)).
Qed.

Definition allocation i endpoint a v k :=
  exists H sigma K t,
    let start := Running (Begin v k) K t in
    led i H (sigma,start) /\ next t = a /\
    follows i (ghosted H start,
      (sigma, Running (k (at_cell a)) (Automatic a :: K) (born v t))) endpoint.

Definition builds a v (c : command) :=
  exists t j ret, v = VVec (RClass t) [] /\
    c = Invoke j [RLoc (at_cell a)] ret /\ mark_begins marks j = true.

Lemma held_allocation : forall i z a v k, checking i -> owed i ->
  allocation i z a v k -> In a (O.held (world_at z)) -> builds a v (k (at_cell a)).
Proof.
  intros * Check Ow (H & sigma & K & s & Run & <- & Walk) Held.
  set (x := Running (Begin v k) K s) in *.
  set (y := Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s)) in *.
  assert (Edge : stepping i (reply_at (environment i) 0) (sigma,x) =
       Some (BeginCell v,(sigma,y))) by reflexivity.
  pose proof (LedNext i _ _ _ _ _ Run Edge) as Next.
  pose proof (proj2 (suffix_later _ _ _ Check Ow Walk Next)) as After.
  pose proof (proj1 (O.later_old _ _ (next s) After (Nat.lt_succ_diag_r _)) Held) as Built.
  change (In (next s) (O.objects (ghosted (ghosted H x) y))) in Built.
  destruct (O.after_held (mark_begins marks) (mark_member marks) (fun _ => O.Shared)
    (fun _ => O.Shared) (ghosted H x) y) as [Eq|(j & p & r & frames & store & Eq & Beg & _) ].
  - unfold ghosted at 1 in Built. rewrite Eq in Built.
    exact (False_rect _ (Nat.lt_irrefl _ (proj1 (sound_step _ _ _ _ Check Ow Run) _ Built))).
  - destruct (history_ordered _ _ _ (checking_history _ _ _ Check Ow Run)) as (_ & fresh & Cmd & _).
    specialize (Cmd (next s) I).
    injection Eq as E _ _. rewrite E in Cmd.
    destruct (proj1 Cmd Beg) as (q & Args & Q & t & V).
    injection Args as P. subst q p. exists t,j,r. exact (conj V (conj E Beg)).
Qed.

(* A closed continuation cannot issue a marked constructor at this birth. *)
Lemma allocation_scoped : forall i point a v k K, checking i -> owed i ->
  allocation i point a v k -> scoped K closed (k (at_cell a)) ->
  ~ In a (O.held (world_at point)).
Proof.
  intros * Check Ow Alloc Sc H.
  destruct (held_allocation _ _ _ _ _ Check Ow Alloc H) as (t & j & r & _ & E & Beg).
  rewrite E in Sc. destruct (proj1 Sc Beg) as [p [_ []]].
Qed.

Definition allocations i point (M : list (nat * cell)) :=
  forall a, In a (map fst M) -> next (store_at i) <= a ->
    exists v k, allocation i point a v k.

Lemma allocated_step : forall i G sigma x a e d,
  checking i -> owed i -> led i G (sigma,x) ->
  holds_memory (allocations i (G,(sigma,x))) x ->
  stepping i a (sigma,x) = Some (e,d) ->
  holds_memory (allocations i (ghosted G x,d)) (snd d).
Proof.
  intros * Check Ow Run Prev Step.
  set (z := (ghosted G x,d)).
  assert (Before : holds_memory (allocations i z) x).
  { assert (Edge : advances i (G,(sigma,x)) z) by (split; [reflexivity|now exists a,e]).
    destruct x; [| |exact I].
    all: intros addr InM Bound;
      destruct (Prev addr InM Bound) as (w & k & H & tau & K' & t & Old & Clock & Past);
      exists w,k,H,tau,K',t; exact (conj Old (conj Clock (rt_trans _ _ _ _ _ Past
        (rt_step _ _ _ _ Edge)))). }
  assert (New : supplied_at (fun a v => exists k, allocation i z a v k)
    (fun _ _ _ => True) x).
  { destruct x as [c K s| |]; [destruct c| |]; try exact I; try exact (fun _ _ => I).
    unfold z.
    injection Step as _ <-. exists k,G,sigma,K,s. split; [exact Run|].
    split; [reflexivity|apply rt_refl]. }
  unfold stepping, pace in Step. cbn [snd] in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
  injection Step as _ <-.
  refine (preserve_supplied _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Before New One).
  - intros M b p w N P Write _ addr Name Bound.
    apply (P addr); [now rewrite <- (assign_names _ _ _ _ _ Write)|exact Bound].
  - intros s v _ Old Added addr [Eq|Name] Bound; [subst addr; exists v; exact Added|exact (Old addr Name Bound)].
  - intros b [M n] t _ P R addr Name Bound.
    unfold release in R. cbn [memory] in R.
    destruct M as [|[a' cl] M]; [discriminate|]. destruct (Nat.eqb _ _); [|discriminate].
    injection R as <-. exact (P addr (or_intror Name) Bound).
Qed.

Theorem prefix_allocations : forall i G d, checking i -> owed i -> led i G d ->
  holds_memory (allocations i (G,d)) (snd d).
Proof.
  intros * Check Ow Run. induction Run as [sigma|G [sigma x] a e d Run IH Step].
  - intros addr Name Bound. exact (False_rect _
      (proj1 (Nat.lt_nge _ _) (checking_below _ Check Ow addr Name) Bound)).
  - exact (allocated_step _ _ _ _ _ _ _ Check Ow Run IH Step).
Qed.

Lemma written_address : forall i G sigma b p w k K s, checking i -> owed i ->
  led i G (sigma,Running (Write b p w k) K s) ->
  root p < next s /\
  (root p < next (store_at i) \/
   exists v body, allocation i (G,(sigma,Running (Write b p w k) K s)) (root p) v body).
Proof.
  intros * Check Ow Run.
  destruct (successful_fetch _ _ _
    (actual_access _ _ _ _ _ _ p Check Ow Run eq_refl)) as [u Read].
  unfold fetch in Read. destruct (lookup _ _) as [c|] eqn:Found; [|discriminate].
  pose proof (in_map fst _ _ (O.lookup_in _ _ _ Found)) as Addr.
  destruct (history_ordered _ _ _ (checking_history _ _ _ Check Ow Run)) as [[_ [_ [Bound _]]] _].
  split; [exact (Bound _ Addr)|].
  destruct (Nat.lt_ge_cases (root p) (next (store_at i))) as [Old|New]; [now left|right].
  exact (prefix_allocations _ _ _ Check Ow Run _ Addr New).
Qed.

(* The root determines the write right, for arbitrary projections. *)
Theorem local_write : forall i G sigma b p w k K s v body, checking i -> owed i ->
  led i G (sigma,Running (Write b p w k) K s) ->
  allocation i (G,(sigma,Running (Write b p w k) K s)) (root p) v body ->
  ~ builds (root p) v (body (at_cell (root p))) ->
  operand_rights i (now G s) (Write b p w k).
Proof.
  intros * Check Ow Run Alloc Plain. split.
  - exact (conj (proj1 (written_address _ _ _ _ _ _ _ _ _ Check Ow Run)) (fun H => H)).
  - intro Held. exact (Plain (held_allocation _ _ _ _ _ Check Ow Alloc Held)).
Qed.

(* Only writes here need an installation. Reading an element was legal
   already. Any projection rooted at a whole object and using only fields
   fails to name a vector element. *)
Lemma member_installed : forall i z M q f,
  installed_element i z M (NativeCxxValue.member q f) -> installed_element i z M q.
Proof.
  intros * (g & t & xs & j & tail & w & Look & Post & Path & InXs & Ver).
  destruct q as [a b [|st route]]; [discriminate|].
  injection Path as -> _. exists g,t,xs,j,route,w.
  exact (conj Look (conj Post (conj eq_refl (conj InXs Ver)))).
Qed.

(* Keep the original question for reads. For a direct write recover the
   actual allocating command, not just another empty cell of the right type. *)
Definition not_write c := match c with Write _ _ _ _ => False | _ => True end.
Definition direct_reads := @clients_meet WriteLinks (fun i W c =>
  not_write c -> ~ from_caller i c -> ~ through_link i W c -> operand_rights i W c).

Definition direct_writes := forall i G sigma b p w k K s cl body j ret,
  let c := Write b p w k in
  let z := (G,(sigma,Running c K s)) in
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  client_target i G sigma c K s p ->
  ~ through_link i (now G s) c ->
  allocation i z (root p) (VVec (RClass cl) []) body ->
  body (at_cell (root p)) = Invoke j [RLoc (at_cell (root p))] ret ->
  mark_begins marks j = true -> False.

Lemma direct_access : @value_sites WriteLinks -> direct_reads -> direct_writes -> client_access.
Proof.
  intros Sites Reads Writes. apply client_targets.
  intros i G sigma c K s p Check Ow Fit Hit.
  pose proof Hit as (Run & A & T & _ & [Held _] & RW & _).
  assert (Bad : ~ operand_rights i (now G s) c).
  { intros Right. exact (rights_exclude i G s c p Right RW Held). }
  assert (NoLink : ~ through_link i (now G s) c).
  { intro Link. exact (Bad (carried_link Sites _ _ _ Check Ow Fit Link)). }
  assert (NoCaller : ~ from_caller i c).
  { intro Caller. exact (Bad (caller_rights _ _ _ _ _ _ Check Ow Run Caller)). }
  destruct (heap_with_boundary Sites _ _ _ Check Ow Fit Run) as [Heap Slots].
  destruct c; try contradiction.
  - exact (Bad (Reads _ _ _ _ _ _ Check Ow Fit Run Heap Slots A T I NoCaller NoLink)).
  - exact (Bad (Reads _ _ _ _ _ _ Check Ow Fit Run Heap Slots A T I NoCaller NoLink)).
  - cbn [reads_writes] in RW. subst p.
    destruct (proj2 (written_address _ _ _ _ _ _ _ _ _ Check Ow Run)) as [Old|(u & body & Alloc)].
    + exact (NoCaller Old).
    + destruct (held_allocation _ _ _ _ _ Check Ow Alloc Held) as (cl & j & ret & -> & Eq & Begins).
      exact (Writes _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit Hit NoLink Alloc Eq Begins).
Qed.

Theorem direct_split : @value_sites WriteLinks ->
  direct_operands <-> direct_reads /\ direct_writes.
Proof.
  intros Sites. split.
  - intros D. split.
    + intros i G sigma c K s Check Ow Fit Run Heap Slots A T _.
      exact (D _ _ _ _ _ _ Check Ow Fit Run Heap Slots A T).
    + intros i G sigma b p v k K s cl body j ret c z Check Ow Fit Hit.
      exact (False_rect _ (proj1 client_targets
        (access_by_contradiction Sites (remaining_operands Sites D)) _ _ _ _ _ _ _ Check Ow Fit Hit)).
  - intros [Reads Writes] i G sigma c K s Check Ow Fit Run Heap Slots A T Caller Link.
    destruct c; try exact I;
      try exact (Reads _ _ _ _ _ _ Check Ow Fit Run Heap Slots A T I Caller Link).
    split.
    + exact (conj (proj1 (written_address _ _ _ _ _ _ _ _ _ Check Ow Run)) (fun H => H)).
    + intro Held. exact (outside_access (direct_access Sites Reads Writes)
        _ _ _ _ _ _ Check Ow Fit Run A T p eq_refl (proj2 (listed_in _ _) Held)).
Qed.

(* Assignment destinations in the captured functions. The static check also
   bounds the forms of mutating method receivers and explicit moves. *)
Local Abbreviation evaluate :=
  (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).

Definition destination (e : expr) :=
  match e with
  | EAssign a _ | EOpAssign _ a _ | EUn (UPreInc | UPreDec) a => Some a
  | _ => None
  end.

Definition field_slot (name : string) :=
  if member_of name (reference_fields kernel_tables) then None else intern kernel_names name.
Definition named_slot (e : expr) : option (string * option sym) :=
  let slot x f := if String.eqb x "std::is_same_v" then None else Some (x,f) in
  match e with
  | EId x [] => slot x None
  | EMember (EId x []) name =>
      match field_slot name with Some f => slot x (Some f) | None => None end
  | _ => None
  end.

Definition namedb e := match named_slot e with Some _ => true | None => false end.

(* The const-reference and forwarding instantiations of Reader::accumulate. *)
Definition accumulate_id (moving : bool) := if moving then 513%positive else 299%positive.
Definition is_accumulate j := Pos.eqb j (accumulate_id false) || Pos.eqb j (accumulate_id true).

Definition directb i e :=
  match destination e with
  | None => true
  | Some a =>
      namedb a || match a with
        | EArrow (EId x []) f => String.eqb x "entry" && String.eqb f "second" && is_accumulate i
        | _ => false
        end
  end.

Definition mutable_method m :=
  member_of m ["clear"; "reserve"; "pop_back"; "push_back"; "emplace_back"; "erase";
    "emplace"; "try_emplace"; "reset"].
Definition methodb e :=
  match e with
  | ECall (EMember a m) _ => negb (mutable_method m) || namedb a
  | ECall (EArrow _ m) _ => negb (mutable_method m)
  | _ => true
  end.
Definition moveb e :=
  match e with
  | ECall (EId ("std::move" | "std::forward") _) [a] =>
      namedb a ||
        match a with EIndex (EId "operands" []) _ | EUn UDeref (EId _ []) => true | _ => false end
  | _ => true
  end.

Definition tested_site i e := directb i e && methodb e && moveb e.
Definition tested_body (item : positive * func) :=
  at_heap_level (snd item) || forallb (tested_site (fst item)) (function_expressions (snd item)).
Theorem checked_targets : forallb tested_body kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem kernel_site : forall i f e, kernel_function i = Some f -> In e (function_expressions f) ->
  directb i e = true /\ methodb e = true /\ moveb e = true.
Proof.
  intros * Found Here. unfold kernel_function in Found.
  destruct (table_lookup i kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Level; [discriminate|]. injection Found as ->.
  pose proof (proj1 (forallb_forall _ _) checked_targets (i,f) (lookup_in _ _ _ _ Look)) as Body.
  unfold tested_body in Body. cbn [snd fst] in Body. rewrite Level in Body.
  pose proof (proj1 (forallb_forall _ _) Body _ Here) as Site.
  unfold tested_site in Site. rewrite !andb_true_iff in Site.
  exact (conj (proj1 (proj1 Site)) (conj (proj2 (proj1 Site)) (proj2 Site))).
Qed.

Theorem destination_name : forall i f e a,
  kernel_function i = Some f -> In e (function_expressions f) -> destination e = Some a ->
  (exists x slot, named_slot a = Some (x,slot)) \/
  (is_accumulate i = true /\ a = EArrow (EId "entry" []) "second").
Proof.
  intros * Found Here Dest.
  pose proof (proj1 (kernel_site _ _ _ Found Here)) as Form.
  unfold directb in Form. rewrite Dest in Form. apply orb_prop in Form as [Form|Form].
  - left. unfold namedb in Form. destruct (named_slot a) as [[x slot]|]; [now exists x,slot|discriminate].
  - right. destruct a; try discriminate. destruct a; try discriminate.
    match goal with args : list cty |- _ => destruct args; [|discriminate] end.
    rewrite !andb_true_iff, !String.eqb_eq in Form.
    destruct Form as [[-> ->] Reader]. now split.
Qed.

Definition binding_at env x p :=
  exists t, assoc x env = Some (LObj t p) \/ assoc x env = Some (LRef t p).
Definition selected (p : place) (slot : option sym) :=
  match slot with None => p | Some f => NativeCxxValue.member p f end.

Lemma eval_bound : forall sc env x p, String.eqb x "std::is_same_v" = false ->
  binding_at env x p -> evaluate sc env (EId x []) = L.done (RLoc p).
Proof.
  intros * Plain (t & Bound). cbn [Text.eval]. rewrite Plain.
  unfold Text.variable_named. destruct Bound as [Eq|Eq]; now rewrite Eq.
Qed.

Theorem eval_named_slot : forall sc env e x slot p,
  named_slot e = Some (x,slot) -> binding_at env x p ->
  evaluate sc env e = L.done (RLoc (selected p slot)).
Proof.
  intros * Name Bound. destruct e; try discriminate.
  - match goal with args : list cty |- _ => destruct args; [|discriminate] end.
    cbn [named_slot] in Name. destruct (String.eqb _ _) eqn:Test; [discriminate|].
    injection Name as -> <-. exact (eval_bound _ _ _ _ Test Bound).
  - destruct e; try discriminate.
    match goal with args : list cty |- _ => destruct args; [|discriminate] end.
    cbn [named_slot] in Name. unfold field_slot in Name.
    destruct (member_of _ _) eqn:Ref; [discriminate|].
    destruct (intern _ _) as [f|] eqn:Field; [|discriminate].
    destruct (String.eqb _ _) eqn:Test; [discriminate|].
    injection Name as -> <-. cbn [Text.eval].
    rewrite Test, Field, Ref. unfold Text.variable_named.
    destruct Bound as (t & [Eq|Eq]); now rewrite Eq.
Qed.

Definition assignment_at sc env e p : L.prog rv :=
  match e with
  | EAssign _ b => L.sequel (evaluate sc env b) (L.assign_from kernel_layout p)
  | EOpAssign op _ b => L.sequel (evaluate sc env b) (L.compound kernel_layout op p)
  | EUn UPreInc _ => L.compound kernel_layout BAdd p (RVal (VInt (KI 32) 1))
  | EUn UPreDec _ => L.compound kernel_layout BSub p (RVal (VInt (KI 32) 1))
  | _ => L.fault Access
  end.

Theorem eval_assignment : forall sc env e a x slot p,
  destination e = Some a -> named_slot a = Some (x,slot) -> binding_at env x p ->
  evaluate sc env e = assignment_at sc env e (selected p slot).
Proof.
  intros * Dest Name Bound.
  pose proof (eval_named_slot sc env a x slot p Name Bound) as E.
  destruct e; try discriminate.
  all: try match goal with op : unop |- _ => destruct op; try discriminate end.
  all: injection Dest as ->; cbn [Text.eval assignment_at]; rewrite E; reflexivity.
Qed.

Lemma mutable_receiver : forall i f a m es,
  kernel_function i = Some f -> In (ECall (EMember a m) es) (function_expressions f) ->
  mutable_method m = true -> exists x slot, named_slot a = Some (x,slot).
Proof.
  intros * Found Here Mut.
  pose proof (proj1 (proj2 (kernel_site _ _ _ Found Here))) as Form.
  cbn [methodb] in Form. rewrite Mut in Form.
  unfold namedb in Form. destruct (named_slot a) as [[x slot]|]; [now exists x,slot|discriminate].
Qed.

Lemma mutable_arrow : forall i f a m es,
  kernel_function i = Some f -> In (ECall (EArrow a m) es) (function_expressions f) ->
  mutable_method m = false.
Proof.
  intros * Found Here.
  exact (proj1 (negb_true_iff _) (proj1 (proj2 (kernel_site _ _ _ Found Here)))).
Qed.

(* A direct assignment with an actual object or reference binding never
   manufactures the indexed step of a held destination. If such a target
   were installed, the binding itself would already be inside it. *)
Theorem assignment_base : forall j f e a,
  kernel_function j = Some f -> In e (function_expressions f) -> destination e = Some a ->
  (is_accumulate j = true /\ a = EArrow (EId "entry" []) "second") \/
  exists x slot, named_slot a = Some (x,slot) /\
    forall sc env p, binding_at env x p ->
      evaluate sc env e = assignment_at sc env e (selected p slot) /\
      forall i z M, installed_element i z M (selected p slot) ->
        installed_element i z M p /\ ~ O.whole p.
Proof.
  intros * Found Here Dest.
  destruct (destination_name _ _ _ _ Found Here Dest) as [(x & slot & S)|Arrow]; [right|now left].
  exists x,slot. split; [exact S|]. intros sc env p B. split.
  - exact (eval_assignment _ _ _ _ _ _ _ Dest S B).
  - intros i z M I.
    assert (Base : installed_element i z M p).
    { destruct slot as [f'|]; [exact (member_installed _ _ _ _ _ I)|exact I]. }
    split; [exact Base|]. unfold O.whole.
    destruct Base as (g & t & xs & j' & tail & w & _ & _ & Path & _).
    rewrite Path. discriminate.
Qed.

Definition entry_arrow := EArrow (EId "entry" []) "second".
Lemma unmarked_entry : forall j f, is_accumulate j = true -> kernel_function j = Some f ->
  iterator_here marks (scope_of f) (EId "entry" []) = false.
Proof.
  intros * Which Found.
  assert (Eq : option_map (fun f => iterator_here marks (scope_of f) (EId "entry" []))
       (kernel_function j) = Some false).
  { unfold is_accumulate in Which. apply orb_prop in Which as [Code|Code];
    apply Pos.eqb_eq in Code; subst j; vm_compute; reflexivity. }
  rewrite Found in Eq. exact (f_equal (fun o => match o with Some b => b | _ => true end) Eq).
Qed.

Section Accumulator.
Variable moving : bool.

Lemma entry_access : forall f env q k,
  kernel_function (accumulate_id moving) = Some f -> binding_at env "entry" q ->
  evaluate (scope_of f) env entry_arrow k =
    Text.arrow (arrows kernel_tables) (RLoc q) (fun r => Text.field_access false s_second r k).
Proof.
  intros * Found Bound.
  pose proof (unmarked_entry (accumulate_id moving) f ltac:(destruct moving;reflexivity) Found) as Mark.
  unfold entry_arrow. cbn [Text.eval]. rewrite Mark. unfold Text.variable_named.
  destruct Bound as (t & [Eq|Eq]); rewrite Eq; reflexivity.
Qed.

Lemma read_next : forall i G sigma q k K s,
  checking i -> owed i -> led i G (sigma,Running (Load q k) K s) ->
  exists v, fetch (memory s) q = Some v /\ led i G (sigma,Running (k v) K s).
Proof.
  intros * Check Ow Run.
  pose proof (checking_fault _ _ _ _ _ _ Access Check Ow Run) as No.
  cbn [perform] in No. destruct (fetch (memory s) q) as [v|] eqn:Read; [|contradiction].
  exists v. split; [reflexivity|].
  assert (Step : stepping i (reply_at (environment i) 0) (sigma,Running (Load q k) K s) =
      Some (Action Access,(sigma,Running (k v) K s))).
  { unfold stepping, pace. cbn [fst snd NativeUnrMachine.step perform]. rewrite Read.
    destruct v; first [reflexivity|contradiction No; reflexivity]. }
  exact (LedNext i _ _ _ _ _ Run Step).
Qed.

Lemma part_next : forall i G sigma q st k K s,
  checking i -> owed i -> led i G (sigma,Running (Part q st k) K s) ->
  exists g, led i G (sigma,Running (k (extend g q st)) K s).
Proof.
  intros * Check Ow Run.
  pose proof (checking_fault _ _ _ _ _ _ Access Check Ow Run) as No.
  cbn [perform] in No. destruct (lookup _ _) as [c|] eqn:Read; [|contradiction].
  destruct (current _ _) eqn:Cur; [|contradiction].
  exists (generation c).
  assert (Step : stepping i (reply_at (environment i) 0) (sigma,Running (Part q st k) K s) =
      Some (Action Access,(sigma,Running (k (extend (generation c) q st)) K s))).
  { unfold stepping, pace. cbn [fst snd NativeUnrMachine.step perform]. rewrite Read, Cur. reflexivity. }
  exact (LedNext i _ _ _ _ _ Run Step).
Qed.

Theorem iterator_destination : forall i G sigma K s f env src q n k,
  checking i -> owed i -> kernel_function (accumulate_id moving) = Some f -> binding_at env "entry" src ->
  led i G (sigma,Running (evaluate (scope_of f) env entry_arrow k) K s) ->
  fetch (memory s) src = Some (VIter q n) ->
  exists g st,
    (st = PRow n \/ st = PIdx n) /\
    led i G (sigma,Running (k (RLoc (NativeCxxValue.member (extend g q st) s_second))) K s).
Proof.
  intros * Check Ow Found Bound Run Read.
  rewrite (entry_access _ _ _ _ Found Bound) in Run.
  unfold Text.arrow, L.pointee, L.read, L.sequel, L.load in Run.
  destruct (read_next _ _ _ _ _ _ _ Check Ow Run) as (v & V & Second).
  rewrite Read in V. injection V as <-.
  destruct (read_next _ _ _ _ _ _ _ Check Ow Second) as (w & W & Third).
  rewrite Read in W. injection W as <-.
  destruct (read_next _ _ _ _ _ _ _ Check Ow Third) as (container & _ & End).
  clear Run Second Third.
  destruct container; cbv beta iota in End;
    try solve [exact (False_rect _
      (checking_fault _ _ _ _ _ _ Access Check Ow End eq_refl))].
  - destruct (Nat.ltb n (List.length xs)) eqn:B;
      [|exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow End eq_refl))].
    destruct (part_next _ _ _ _ _ _ _ _ Check Ow End) as [g Out].
    exists g,(PIdx n). exact (conj (or_intror eq_refl) Out).
  - destruct (part_next _ _ _ _ _ _ _ _ Check Ow End) as [g Out].
    exists g,(PRow n). exact (conj (or_introl eq_refl) Out).
Qed.

(* Any eventual write to that particular destination, however many
   calls intervene, has the earlier iterator as its witness. *)
Theorem iterator_assignment : forall i G sigma K s f env src q n k,
  checking i -> owed i -> kernel_function (accumulate_id moving) = Some f -> binding_at env "entry" src ->
  led i G (sigma,Running (evaluate (scope_of f) env entry_arrow k) K s) ->
  visible i src -> fetch (memory s) src = Some (VIter q n) ->
  exists g st,
    let target := NativeCxxValue.member (extend g q st) s_second in
    let x := Running (k (RLoc target)) K s in
    (st = PRow n \/ st = PIdx n) /\ led i G (sigma,x) /\
    forall H tau b w k' K' t,
      let c := Write b target w k' in
      follows i (G,(sigma,x)) (H,(tau,Running c K' t)) ->
      through_link i (now H t) c.
Proof.
  intros * Check Ow Found Bind Run Seen Read.
  destruct (iterator_destination _ _ _ _ _ _ _ _ _ _ _ Check Ow Found Bind Run Read)
    as (g & st & Kind & End).
  exists g,st. split; [exact Kind|]. split; [exact End|].
  intros H tau b w k' K' t c Walk.
  pose proof (proj2 (suffix_later _ _ _ Check Ow Walk End)) as Later.
  eexists G,sigma,_,K,s,src,(VIter q n),(VIter q n).
  exact (conj End (conj Later (conj Seen (conj Read (conj (O.nodes_self _) eq_refl))))).
Qed.
End Accumulator.
