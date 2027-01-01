(* The implicit calls in a FrameBuffer member. Argument conversions
   read spots and check bounds. Neither argument has begun to construct,
   move or deallocate a value when the two reads can change places. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxParser NativeCxxSemantics NativeCxxHeap NativeKernelProgram NativeKernelSourceDispatch
  NativeSourceOctets NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrIntegrated NativeUnrIntegratedAllocation NativeUnrPublishedHeap.
From CppL Require NativeCxxLogic NativeUnrBufferLibrary NativeUnrCallCoverage.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrBufferLibrary.
Module T := NativeUnrBufferSource.
Local Abbreviation enter E := (kernel_buffer E).
Local Abbreviation host_at E tau m c K h :=
  (Within point (E,(tau,PInside m (BRunning c K h)))).
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation access := (NativeUnrTarget.Action Access).
Local Abbreviation active prior i sigma pi trace E tau m c K h :=
  (NativeUnrTarget.path (integrated prior) (launch i sigma pi) trace (host_at E tau m c K h)).
Local Abbreviation invoked prior i sigma pi :=
  (start (integrated prior) source_octets (symbol i) (launch i sigma pi)).

(* Reuse the values established by the actual member permissions.
   Changing the continuation cannot change a spot read or its notes. *)
Definition reads_only {A} (p : L.bprog A) :=
  forall prior i sigma pi es E tau m k K h,
    invoked prior i sigma pi -> active prior i sigma pi es E tau m (p k) K h ->
    exists x n ns, active prior i sigma pi (es ++ List.repeat access n) E tau m (k x) K h /\
      forall done frames, bruns E (enter E) (BRunning (p done) frames h)
        (List.repeat access n) ns (BRunning (done x) frames h).

Local Lemma value_read : forall A (x : A), reads_only (L.done x).
Proof.
  intros A x prior i sigma pi es E tau m k K h Start Path.
  exists x,0,[]. split; [now rewrite app_nil_r|intros; constructor].
Qed.
Local Lemma impossible : forall prior i sigma pi es E tau m op K h,
  invoked prior i sigma pi -> active prior i sigma pi es E tau m (BStuck op) K h -> False.
Proof.
  intros * Start Path.
  exact (proj1 (NativeUnrCallCoverage.client_step prior _ _ _ _ _ (Fault op)
    (E,(tau,PStopped Undefined)) Start Path eq_refl)).
Qed.
Local Lemma failed_read : forall A op, reads_only (@L.fault A op).
Proof. intros A op prior i sigma pi es E tau m k K h Start Path.
  exact (False_rect _ (impossible prior _ _ _ _ _ _ _ _ _ _ Start Path)).
Qed.
Local Lemma next_read : forall A B (p : L.bprog A) (q : A -> L.bprog B),
  reads_only p -> (forall x, reads_only (q x)) -> reads_only (L.sequel p q).
Proof.
  intros A B p q Left Right prior i sigma pi es E tau m k K h Start Path.
  destruct (Left _ _ _ _ _ _ _ _ (fun x => q x k) _ _ Start Path) as (x & n & ns & Next & Load).
  destruct (Right x _ _ _ _ _ _ _ _ k _ _ Start Next) as (y & r & rs & Last & Read).
  exists y,(n+r),(ns++rs). rewrite List.repeat_app. split; [now rewrite app_assoc|].
  intros done frames. exact (bruns_trans _ _ _ _ _ _ _ _ _ (Load (fun a => q a done) frames) (Read done frames)).
Qed.
Local Lemma load_read : forall l, reads_only (L.load l).
Proof.
  intros l prior i sigma pi es E tau m k K h Start Path.
  destruct (proj2 (memory_prefix prior _ _ _ _ Start Path)) as (x & [Fetch _] & Ok).
  assert (Go : forall cont frames, bstep E (enter E) (BRunning (BLoad l cont) frames h) =
    Some (access,BRunning (cont x) frames h)).
  { intros. cbn [bstep NativeUnrBufferMachine.perform]. now rewrite Fetch,Ok. }
  exists x,1,(noted E (BRunning (BLoad l k) K h)). split.
  - exact (NativeUnrIntegratedAllocation.inside_run prior _ _ _ _ tau m _ _ _ _ Start
      (bruns_one _ _ _ _ _ (Go k K)) _ Path).
  - intros. exact (bruns_one _ _ _ _ _ (Go _ _)).
Qed.
Local Lemma peek_read : forall l, reads_only (L.peek l).
Proof.
  intros l prior i sigma pi es E tau m k K h Start Path.
  destruct (proj2 (memory_prefix prior _ _ _ _ Start Path)) as (x & Fetch & _).
  assert (Go : forall cont frames, bstep E (enter E) (BRunning (BPeek l cont) frames h) =
    Some (access,BRunning (cont x) frames h)).
  { intros. cbn [bstep NativeUnrBufferMachine.perform]. now rewrite Fetch. }
  exists x,1,(noted E (BRunning (BPeek l k) K h)). split.
  - exact (NativeUnrIntegratedAllocation.inside_run prior _ _ _ _ tau m _ _ _ _ Start
      (bruns_one _ _ _ _ _ (Go k K)) _ Path).
  - intros. exact (bruns_one _ _ _ _ _ (Go _ _)).
Qed.

Definition same_call prior i sigma pi es E tau m h K (p q : L.bprog hrv)
    (k : hrv -> hrv -> bcommand) :=
  exists x y n ns ms,
    let target := BRunning (k x y) K h in let fs := List.repeat access n in
    active prior i sigma pi (es ++ fs) E tau m (k x y) K h /\
    bruns E (enter E) (BRunning (p (fun a => q (k a))) K h) fs ns target /\
    bruns E (enter E) (BRunning (q (fun b => p (fun a => k a b))) K h) fs ms target /\
    Permutation ns ms.

Local Lemma both : forall prior i sigma pi es E tau m h K p q k,
  reads_only p -> reads_only q -> invoked prior i sigma pi ->
  active prior i sigma pi es E tau m (p (fun x => q (k x))) K h ->
  same_call prior i sigma pi es E tau m h K p q k.
Proof.
  intros * Left Right Start Path.
  destruct (Left _ _ _ _ _ _ _ _ (fun x => q (k x)) _ _ Start Path) as (x & n & ns & Next & One).
  destruct (Right _ _ _ _ _ _ _ _ (k x) _ _ Start Next) as (y & r & rs & Last & Two).
  exists x,y,(n+r),(ns++rs),(rs++ns). cbv zeta.
  split; [now rewrite List.repeat_app,app_assoc|]. split.
  - rewrite List.repeat_app. exact (bruns_trans _ _ _ _ _ _ _ _ _ (One _ K) (Two _ K)).
  - split; [|apply Permutation_app_comm]. rewrite Nat.add_comm, List.repeat_app.
    exact (bruns_trans _ _ _ _ _ _ _ _ _ (Two (fun b => p (fun a => k a b)) K) (One _ K)).
Qed.

Local Lemma locations : forall r, reads_only (L.read r).
Proof. intros []; first [apply value_read|apply load_read]. Qed.
Local Lemma named : forall sc env x, (exists l, T.name kernel_names sc env x = L.done (HLoc l)) \/
  T.name kernel_names sc env x = L.fault Access.
Proof.
  intros. unfold T.name. destruct (assoc x env) as [b|]; [destruct b; left; eexists; reflexivity|].
  destruct (field_type kernel_names sc x), (intern kernel_names x), (T.this_spot env);
    first [left; eexists; reflexivity|right; reflexivity].
Qed.
Local Lemma named_read : forall sc env x, reads_only (T.name kernel_names sc env x).
Proof. intros. destruct (named sc env x) as [[l ->]| ->]; [apply value_read|apply failed_read]. Qed.
Local Lemma optional_read : forall A op (o : option A), reads_only (L.given op o).
Proof. intros A op []; [apply value_read|apply failed_read]. Qed.
Local Lemma length_read : forall a, reads_only (L.block_length a).
Proof.
  intros. unfold L.block_length. apply next_read; [apply peek_read|].
  intros []; first [apply value_read|apply failed_read].
Qed.
Local Lemma offset_read : forall p z, reads_only (L.offset p z).
Proof.
  intros p z. unfold L.offset.
  repeat match goal with
    | |- context [match ?r with _ => _ end] => destruct r
  end; first [apply value_read|apply failed_read|idtac].
  apply next_read; [apply length_read|]. intros n.
  destruct (_ && _); [apply value_read|apply failed_read].
Qed.
Local Lemma pointed_read : forall p, reads_only (L.pointed p).
Proof.
  intro p. unfold L.pointed.
  repeat match goal with
    | |- context [match ?r with _ => _ end] => destruct r
  end; try apply failed_read.
  apply next_read; [apply length_read|]. intros n.
  destruct (Nat.ltb _ _); [apply value_read|apply failed_read].
Qed.
Local Lemma plus_read : forall x y, reads_only (L.combine BAdd x y).
Proof.
  intros x y. destruct x; try solve [apply failed_read].
  all: destruct y; first [apply failed_read|apply offset_read|idtac].
  cbn [L.combine L.binary]. unfold L.integer.
  destruct (NativeCxxInteger.arith _ _ _ _ _) as [[kind result]|]; [apply value_read|apply failed_read].
Qed.
Local Lemma element_read : forall x y, reads_only (L.element x y).
Proof.
  intros x y. unfold L.element.
  apply next_read; [apply locations|]. intros p. apply next_read; [apply locations|]. intros n.
  apply next_read; [apply optional_read|]. intros j. apply next_read; [apply offset_read|]. intros q.
  apply next_read; [apply pointed_read|]. intros. apply value_read.
Qed.

Local Abbreviation evaluate E t sc env := (T.eval kernel_names E t T.kernel_ops sc env).
Local Abbreviation arg x := (EId x []).
Definition by_value (p : L.bprog hrv) :=
  L.sequel p (fun r => L.sequel (L.read r) (fun v => L.done (HVal v))).
Local Lemma value_unit : forall p, reads_only p -> reads_only (by_value p).
Proof.
  intros p Read. apply next_read; [exact Read|]. intro. apply next_read; [apply locations|].
  intro. apply value_read.
Qed.
Local Lemma identifier : forall E t sc env x, reads_only (evaluate E t sc env (arg x)).
Proof.
  intros. cbn [T.eval]. destruct (String.eqb x "sizeof"); [apply failed_read|apply named_read].
Qed.
Local Lemma sum_unit : forall E t sc env a b,
  reads_only (by_value (evaluate E t sc env (EBin BAdd (arg a) (arg b)))).
Proof.
  intros. apply value_unit. cbn [T.eval].
  apply next_read; [exact (identifier E t sc env a)|]. intro. apply next_read; [apply locations|]. intro.
  apply next_read; [exact (identifier E t sc env b)|]. intro. apply next_read; [apply locations|]. intro.
  apply next_read; [apply plus_read|]. intro. apply value_read.
Qed.
Definition moving := ECall (arg "std::move") [EIndex (arg "data_") (arg "i")].
Definition forwarding := ECall (EId "std::forward" [TyName "U" []]) [arg "value"].
Local Lemma moved_unit : forall E t sc env, reads_only (evaluate E t sc env moving).
Proof.
  intros. unfold moving. cbn [T.eval].
  apply next_read; [|intro; apply value_read].
  apply next_read; [apply named_read|]. intro.
  apply next_read; [apply named_read|]. intro. apply element_read.
Qed.
Local Lemma forwarded_unit : forall E t sc env, reads_only (evaluate E t sc env forwarding).
Proof.
  intros. unfold forwarding. cbn [T.eval].
  destruct (assoc "value" env) as [b|]; [destruct b; apply value_read|apply failed_read].
Qed.

(* Both parameters of deallocate and cmp_less are values. Only the
   destination pointer is taken by value at construct_at. *)
Definition dispatch t sc (env : T.benv) head x y :=
  match head with
  | EId f ts => T.call_named kernel_names t T.kernel_ops sc f ts [x;y]
  | EMember (EId a _) f =>
      match assoc a env, allocator_of (field_type kernel_names sc a) with
      | None, Some u => T.allocator kernel_names t T.kernel_ops sc u f [x;y]
      | _,_ => L.fault Control end
  | _ => L.fault Control end.
Local Abbreviation construct := (arg "std::construct_at").
Local Abbreviation release := (EMember (arg "allocator_") "deallocate").
Local Abbreviation compare := (arg "std::cmp_less").
Definition second head p :=
  match head with EId f _ => if String.eqb f "std::construct_at" then p else by_value p
  | _ => by_value p end.
Definition initializes E t sc env head a b ret :=
  let p := by_value (evaluate E t sc env a) in
  let q := second head (evaluate E t sc env b) in
  let k := fun x y => dispatch t sc env head x y ret in
  let text := evaluate E t sc env (ECall head [a;b]) ret in
  reads_only p /\ reads_only q /\
    (text = p (fun x => q (k x)) \/ exists op, text = BStuck op).

Local Lemma scalar : forall E t sc env head x y ret, head = compare \/ head = release ->
  initializes E t sc env head (arg x) (arg y) ret.
Proof.
  intros * Kind. split; [apply value_unit, identifier|]. split.
  { destruct Kind as [->| ->]; apply value_unit, identifier. }
  destruct Kind as [->| ->]; cbn [T.eval].
  all: destruct (String.eqb x "sizeof"), (String.eqb y "sizeof");
    destruct (named sc env x) as [[p R]|R]; destruct (named sc env y) as [[q S]|S]; rewrite ?R, ?S;
    try solve [left; reflexivity|right; eexists; reflexivity].
  all: unfold dispatch; destruct (assoc "allocator_" env), (allocator_of (field_type kernel_names sc "allocator_"))
    as [u|]; try solve [right; eexists; reflexivity].
  all: unfold T.allocator; destruct (htyped kernel_names [("T",t)] sc u);
    first [left; reflexivity|right; eexists; reflexivity].
Qed.
Local Lemma moving_or_forwarded : forall E t sc env x y r ret, r = moving \/ r = forwarding ->
  initializes E t sc env construct (EBin BAdd (arg x) (arg y)) r ret.
Proof.
  intros * Kind. split; [apply sum_unit|]. split.
  - destruct Kind as [->| ->]; first [apply moved_unit|apply forwarded_unit].
  - left. reflexivity.
Qed.

Module C := NativeUnrCallCoverage.
Definition unnumbered e :=
  match e with
  | ECall head ((_::_::_) as args) =>
      match C.number head with Some _ => [] | None => [(head,args)] end
  | _ => [] end.
Definition implicit_groups class :=
  flat_map (fun row => if String.eqb (fn_class (snd row)) class
    then flat_map unnumbered (C.text (snd row)) else []) kernel_functions.

Lemma captured : forall n f head args,
  In (n,f) kernel_functions -> In (ECall head args) (C.text f) ->
  C.number head = None -> 2 <= List.length args ->
  In (head,args) (implicit_groups (fn_class f)).
Proof.
  intros n f head [|a [|b args]] Fn Site Class Many; try solve [cbn [List.length] in Many; lia].
  apply in_flat_map. exists (n,f). split; [exact Fn|].
  cbn [snd]. rewrite String.eqb_refl. apply in_flat_map.
  eexists. split; [exact Site|]. cbn [unnumbered]. rewrite Class. now left.
Qed.

Definition group call := forall E t sc env ret,
  match snd call with
  | [a;b] => initializes E t sc env (fst call) a b ret
  | _ => False end.

Local Lemma all_checked : Forall group (implicit_groups T.buffer_class).
Proof.
  let calls := eval vm_compute in (implicit_groups T.buffer_class) in change (Forall group calls).
  repeat apply Forall_cons; try apply Forall_nil.
  all: unfold group; intros; cbn [fst snd]; first [apply scalar|apply moving_or_forwarded];
    first [left; reflexivity|right; reflexivity].
Qed.

Definition arguments_at prior i sigma pi es u :=
  match u with
  | Within _ (E,(tau,PInside m (BRunning cmd K h))) =>
      forall n f head args t sc env ret, In (n,f) kernel_functions ->
        fn_class f = T.buffer_class -> In (ECall head args) (C.text f) ->
        C.number head = None -> 2 <= List.length args ->
        cmd = evaluate E t sc env (ECall head args) ret ->
        exists a b, args = [a;b] /\
          let p := by_value (evaluate E t sc env a) in
          let q := second head (evaluate E t sc env b) in
          let k := fun x y => dispatch t sc env head x y ret in
          cmd = p (fun x => q (k x)) /\ same_call prior i sigma pi es E tau m h K p q k
  | _ => True end.

Theorem both_orders : forall prior f i sigma pi es u,
  start (integrated prior) source_octets f (launch i sigma pi) ->
  NativeUnrTarget.path (integrated prior) (launch i sigma pi) es u ->
  arguments_at prior i sigma pi es u.
Proof.
  intros prior f i sigma pi es [|[E [tau [| |m [cmd K h| |]|]]]] Start Path; try exact I.
  intros n body head args t sc env ret Fn Class Site No Many ->.
  pose proof (captured _ _ _ _ Fn Site No Many) as Found. rewrite Class in Found.
  pose proof (proj1 (Forall_forall _ _) all_checked _ Found E t sc env ret) as Init.
  destruct args as [|a [|b [|c rest]]]; try exact (False_rect _ Init).
  destruct (original prior _ _ Start) as (j & Read & Symbol & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite symbol_answered in Symbol. subst f.
  cbn [fst snd] in Init. destruct Init as [P [Q [Eq|[op Eq]]]].
  - exists a,b. split; [reflexivity|]. split; [exact Eq|]. rewrite Eq in Path.
    exact (both _ _ _ _ _ _ _ _ _ _ _ _ _ P Q Start Path).
  - rewrite Eq in Path. exact (False_rect _ (impossible prior _ _ _ _ _ _ _ _ _ _ Start Path)).
Qed.
