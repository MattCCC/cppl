(* The only numbered calls with competing arguments in frame_buffer.hpp
   pass a pointer and a size to relocate. The second read is still
   possible before the pointer parameter begins its lifetime. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxParser NativeCxxSemantics NativeCxxLogic NativeCxxHeapLogic NativeCxxHeap NativeKernelProgram
  NativeKernelSourceDispatch
  NativeSourceOctets NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrIntegrated NativeUnrIntegratedAllocation NativeUnrBufferCode.
From CppL Require NativeCxxUnits NativeCxxUnitRules NativeUnrBufferLibrary
  NativeUnrCallCoverage NativeUnrMemberOrders.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrBufferLibrary.
Module T := NativeUnrBufferSource.
Module C := NativeUnrCallCoverage.
Local Abbreviation enter E := (kernel_buffer E).
Local Abbreviation safe E := (ends_well E (enter E)).
Local Abbreviation access := (NativeUnrTarget.Action Access).
Local Abbreviation control := (NativeUnrTarget.Action Control).
Local Abbreviation construct := (NativeUnrTarget.Action Construct).
Local Abbreviation here E tau m c K h := (Within point (E,(tau,PInside m (BRunning c K h)))).
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).

Local Opaque kernel_names kernel_functions kernel_layout.
Local Lemma member_ends : forall prior f i sigma pi es E tau m cmd K h,
  start (integrated prior) source_octets f (launch i sigma pi) ->
  NativeUnrTarget.path (integrated prior) (launch i sigma pi) es (here E tau m cmd K h) ->
  safe E (BRunning cmd K h).
Proof.
  intros * Start Path.
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Path)
    as (events & _ & _ & _ & _ & _ & [_ All] & W).
  destruct (All _ _ W) as (gs & j & (Env & _ & _ & [_ Seen] & _) & _).
  cbn [fst snd] in Env,Seen. subst E. inversion Seen. assumption.
Qed.

Local Lemma scalar_no_storage : forall layout ty v y, NativeCxxUnits.scalar_type ty = true ->
  coerce layout conversion_depth ty v = Some y -> owns_storage v = false.
Proof.
  intros * Scalar Result. exact (proj1 (NativeCxxUnitRules.scalar_coerce layout 11 ty v y Scalar Result)).
Qed.

Section ValidBinding.
Variable enter_body : rty -> positive -> list hrv -> bcommand.
Local Abbreviation defined_end E := (ends_well E enter_body).
Local Opaque conversion_depth.
Local Lemma after_step : forall E x e y,
  defined_end E x -> bstep E enter_body x = Some (e,y) -> defined_end E y.
Proof.
  intros E x e y (fs & ms & h & r & Run & Good) Step.
  inversion Run as [|? j q gs ns ? First More]; subst.
  - destruct r; discriminate.
  - rewrite Step in First. injection First as <- <-.
    exists gs,ns,h,r. split; [exact More|now inversion Good].
Qed.
Local Lemma stopped : forall E x,
  x = Undefined \/ x = Terminated -> defined_end E (BStopped x) -> False.
Proof.
  intros E x End (fs & ns & h & r & Run & _).
  destruct End as [->| ->]; destruct r; inversion Run; discriminate.
Qed.
Local Lemma stuck : forall E op K h, defined_end E (BRunning (BStuck op) K h) -> False.
Proof.
  intros * Good. exact (stopped E Undefined (or_introl eq_refl)
    (after_step E _ (Fault op) _ Good eq_refl)).
Qed.

(* A throw cannot reach a handler through the noexcept frame. *)
Local Definition guarded K := exists tail, K = BNoexcept :: tail \/
  exists a, K = BAutomatic a :: BNoexcept :: tail.
Local Lemma unwound : forall E e K h, guarded K -> defined_end E (BUnwound e K h) -> False.
Proof.
  intros E e K h (tail & [->|(a & ->)]) Good.
  - exact (stopped E Terminated (or_intror eq_refl)
      (after_step E _ (NativeUnrTarget.Action Unwind) _ Good eq_refl)).
  - destruct (popped a h) as [g|] eqn:Pop.
    + assert (After : defined_end E (BUnwound e (BNoexcept :: tail) g)).
      { eapply after_step; [exact Good|]. cbn [bstep NativeUnrBufferMachine.unwind]. now rewrite Pop. }
      exact (stopped E Terminated (or_intror eq_refl)
        (after_step E _ (NativeUnrTarget.Action Unwind) _ After eq_refl)).
    + apply (stopped E Undefined (or_introl eq_refl)). eapply after_step; [exact Good|].
      cbn [bstep NativeUnrBufferMachine.unwind]. now rewrite Pop.
Qed.

Local Lemma paid : forall E ds k K h, guarded K ->
  defined_end E (BRunning (BAcquire ds k) K h) -> defined_end E (BRunning k K (ticked h)).
Proof.
  intros E ds k K h Scope Good.
  destruct (serve E (next (client h)) 0 ds) as [e|] eqn:Answer.
  - exfalso. eapply (unwound E e K (ticked h) Scope). eapply after_step; [exact Good|].
    cbn [bstep NativeUnrBufferMachine.perform]. now rewrite Answer.
  - eapply after_step; [exact Good|]. cbn [bstep NativeUnrBufferMachine.perform]. now rewrite Answer.
Qed.

Local Definition size := RInt (KU 64).
Local Definition converted layout ty v := coerce layout conversion_depth ty v.
Local Lemma converts : forall layout E ty v k K h, ty = RPtr \/ ty = size ->
  defined_end E (BRunning (L.initialize layout ty v k) K h) ->
  exists y, converted layout ty v = Some y /\ defined_end E (BRunning (k y) K h).
Proof.
  intros * Scalar Good.
  assert (Eq : L.initialize layout ty v k = L.given Construct (converted layout ty v) k)
    by (destruct Scalar as [->| ->]; reflexivity).
  rewrite Eq in Good. destruct (converted layout ty v) as [y|]; [now exists y|].
  exact (False_rect _ (stuck _ _ _ _ Good)).
Qed.

Local Definition readable layout ty l h y :=
  exists v, spot_fetch h l = Some v /\ proper v = true /\ holds_unique_ptr v = false /\
    copying v = CopyOk /\ owns_storage v = false /\ converted layout ty v = Some y.
Local Lemma loads : forall layout E ty l k K h,
  ty = RPtr \/ ty = size -> guarded K ->
  defined_end E (BRunning (L.into_own layout ty (HLoc l) k) K h) ->
  exists y, readable layout ty l h y /\ defined_end E (BRunning (k y) K h).
Proof.
  intros * Scalar Scope Good.
  assert (Typed : NativeCxxUnits.scalar_type ty = true).
  { clear - Scalar. destruct Scalar as [->| ->]; reflexivity. }
  set (action := fun v =>
    (if holds_unique_ptr v then L.fault Construct else L.copy v)
      (fun r => L.initialize layout ty r k)).
  change (defined_end E (BRunning (BLoad l action) K h)) in Good.
  assert (Read : exists v, spot_fetch h l = Some v /\ proper v = true /\
    defined_end E (BRunning (action v) K h)).
  { destruct (spot_fetch h l) as [v|] eqn:F.
    - destruct (proper v) eqn:Ok.
      + exists v. split; [reflexivity|]. split; [exact Ok|]. eapply after_step; [exact Good|].
        cbn [bstep NativeUnrBufferMachine.perform]. now rewrite F,Ok.
      + exfalso. apply (stopped E Undefined (or_introl eq_refl)). eapply after_step; [exact Good|].
        cbn [bstep NativeUnrBufferMachine.perform]. now rewrite F,Ok.
    - exfalso. apply (stopped E Undefined (or_introl eq_refl)). eapply after_step; [exact Good|].
      cbn [bstep NativeUnrBufferMachine.perform]. now rewrite F. }
  destruct Read as (v & F & Ok & Rest). unfold action in Rest.
  destruct (holds_unique_ptr v) eqn:Own; [exact (False_rect _ (stuck _ _ _ _ Rest))|].
  unfold L.copy in Rest. destruct (copying v) eqn:Copy.
  - destruct (owns_storage v) eqn:Storage.
    + pose proof (paid _ _ _ _ _ Scope Rest) as More.
      destruct (converts layout _ ty v _ _ _ Scalar More) as (y & Cvt & _).
      pose proof (scalar_no_storage _ _ _ _ Typed Cvt) as No.
      rewrite No in Storage. discriminate.
    + destruct (converts layout _ ty v _ _ _ Scalar Rest) as (y & Cvt & Done).
      exists y. split; [exists v; tauto|exact Done].
  - pose proof (paid _ _ _ _ _ Scope Rest) as More.
    exfalso. eapply (unwound E InvalidBoxFailure K (ticked h) Scope).
    eapply after_step; [exact More|reflexivity].
  - exact (False_rect _ (stuck _ _ _ _ Rest)).
Qed.

End ValidBinding.
Local Opaque conversion_depth.

Local Lemma settled : forall layout ty l h y, readable layout ty l h y ->
  ty = RPtr \/ ty = size ->
  L.into_own layout ty (HVal y) = L.done y.
Proof.
  intros * (v & _ & _ & _ & _ & _ & Conv) Kind.
  pose proof (proj2 (NativeCxxUnitRules.coerce_settled layout _ _ _ Conv)) as Same.
  change (L.initialize layout ty y = L.done y).
  destruct Kind as [->| ->]; unfold L.initialize; rewrite Same; reflexivity.
Qed.

Local Transparent conversion_depth.
Local Lemma pointer : forall l h v, readable kernel_layout RPtr l h v -> exists p, v = VPtr p.
Proof.
  intros * (x & _ & _ & _ & _ & _ & Conv).
  destruct (NativeCxxUnitRules.coerce_settled kernel_layout _ _ _ Conv) as [Plain Same].
  destruct v; try discriminate Same; [now eexists|].
  exfalso; eapply Plain; reflexivity.
Qed.

(* If this were a reference into the newborn cell, its value could
   only be the pointer itself, which cannot initialize a size. *)
Local Lemma before : forall p h l y,
  readable kernel_layout size l (pushed (VPtr p) h) y -> readable kernel_layout size l h y /\
  spot_fetch (pushed (VPtr p) h) l = spot_fetch h l.
Proof.
  intros p h l y (v & F & Rest). assert (Earlier : spot_fetch h l = Some v).
  {
  induction l as [a| | |l IH]; try exact F; [|exact (IH F)].
  cbn [spot_fetch pushed autos memory] in F |- *. unfold fetch in F.
  destruct (Nat.eq_dec (root a) (next (autos h))) as [Eq|Diff].
  - rewrite Eq,lookup_cons_eq in F. destruct (current a (Cell 0 (VPtr p))); [|discriminate].
    destruct (NativeCxxValue.path a) as [|[] path]; try discriminate.
    injection F as <-. destruct Rest as (_ & _ & _ & _ & Conv). discriminate Conv.
  - rewrite lookup_cons_ne in F by exact Diff. exact F. }
  split; [exists v; now split|congruence].
Qed.

Local Abbreviation body := (value -> spot -> (hrv -> bcommand) -> value -> bcommand).
Local Definition entering r s (cont : body) :=
  BEnter BNoexcept (L.into_own kernel_layout RPtr r (fun x =>
    T.local x (fun l k => L.into_own kernel_layout size s (cont x l k))
      (fun a => BLeave (BReturn a)))).

Local Opaque T.local L.into_own conversion_depth.
Local Lemma parameters : forall E t a, exists cont,
  forall r s, kernel_buffer E t 101 [HLoc a;r;s] = entering r s cont.
Proof.
  intros E t a. eexists. intros r s.
  unfold kernel_buffer, T.entered. rewrite code_101_eq. unfold code_101,entering.
  reflexivity.
Qed.
Local Transparent T.local L.into_own.

Local Lemma binding : forall layout E h ty l y, readable layout ty l h y ->
  ty = RPtr \/ ty = size -> forall k K,
  bstep E (enter E) (BRunning (L.into_own layout ty (HLoc l) k) K h) =
    Some (access,BRunning (k y) K h).
Proof.
  intros * (v & F & Ok & Own & Copy & Storage & Conv) Kind k K.
  cbn [L.into_own L.obtain_own L.sequel L.load bstep NativeUnrBufferMachine.perform].
  rewrite F,Ok,Own. unfold L.copy. rewrite Copy,Storage.
  change (Some (access,BRunning (L.initialize layout ty v k) K h) =
    Some (access,BRunning (k y) K h)).
  unfold converted in Conv. destruct Kind as [->| ->]; unfold L.initialize; now rewrite Conv.
Qed.

Local Abbreviation ret := (fun a => BLeave (BReturn a)).
Local Abbreviation inside_body x l k y := (k x (Auto l) (fun a => BLeave (ret a)) y).
Local Abbreviation remaining h x cont y := (inside_body x (at_cell (next (autos h))) cont y).
Local Abbreviation stacked h K := (BAutomatic (next (autos h)) :: BNoexcept :: K).

Local Lemma later : forall E h K l m cont, safe E (BRunning (entering (HLoc l) (HLoc m) cont) K h) ->
  exists p y, readable kernel_layout RPtr l h (VPtr p) /\
    readable kernel_layout size m (pushed (VPtr p) h) y /\ readable kernel_layout size m h y /\
    spot_fetch (pushed (VPtr p) h) m = spot_fetch h m.
Proof.
  intros E h K l m cont Good.
  unfold entering in Good.
  pose proof (after_step (enter E) E _ control _ Good eq_refl) as Open.
  destruct (loads (enter E) kernel_layout _ RPtr l _ _ _ (or_introl eq_refl)
    (ex_intro _ K (or_introl eq_refl)) Open) as (x & Read & Body).
  destruct (pointer _ _ _ Read) as (p & ->).
  pose proof (after_step (enter E) E _ construct _ Body eq_refl) as First.
  assert (Scope : guarded (stacked h K)) by (exists K; right; eexists; reflexivity).
  destruct (loads (enter E) kernel_layout _ size m _ _ _ (or_intror eq_refl) Scope First) as (y & ReadAgain & _).
  exists p,y. exact (conj Read (conj ReadAgain (before _ _ _ _ ReadAgain))).
Qed.

Local Abbreviation call t a r s k := (BCall t 101 [HLoc a;r;s] k).
Local Abbreviation reads l h :=
  (if is_seen l then match spot_fetch h l with Some v => [Looked l v] | None => [] end else []).
Definition eager (backwards : bool) t a l m k :=
  let enter := fun x y => call t a (HVal x) (HVal y) k in
  if backwards then L.into_own kernel_layout size (HLoc m) (fun y =>
    L.into_own kernel_layout RPtr (HLoc l) (fun x => enter x y))
  else L.into_own kernel_layout RPtr (HLoc l) (fun x =>
    L.into_own kernel_layout size (HLoc m) (enter x)).
Local Definition delayed := [control;control;access;construct;access].
Local Definition early := [access;access;control;control;construct].
Local Abbreviation invoked h k K x y cont :=
  (BRunning (remaining h x cont y) (stacked h (BCaller k :: K)) (pushed x h)).

Local Lemma direct : forall E h t a l m k K p y cont,
  kernel_buffer E t 101 [HLoc a;HLoc l;HLoc m] = entering (HLoc l) (HLoc m) cont ->
  readable kernel_layout RPtr l h (VPtr p) ->
  readable kernel_layout size m (pushed (VPtr p) h) y ->
  bruns E (enter E) (BRunning (call t a (HLoc l) (HLoc m) k) K h)
    delayed (reads l h ++ reads m (pushed (VPtr p) h)) (invoked h k K (VPtr p) y cont).
Proof.
  intros * Shape Read Next. unfold delayed.
  refine (BNext _ _ _ _ (BRunning (enter E t 101 [HLoc a;HLoc l;HLoc m]) (BCaller k::K) h)
    _ (reads l h ++ reads m (pushed (VPtr p) h)) _ _ _); [reflexivity|].
  rewrite Shape. unfold entering.
  refine (BNext _ _ _ _ _ _ (reads l h ++ reads m (pushed (VPtr p) h)) _ _ _); [reflexivity|].
  refine (BNext _ _ _ _ _ _ (reads m (pushed (VPtr p) h)) _
    (binding kernel_layout E _ _ _ _ Read (or_introl eq_refl) _ _) _).
  refine (BNext _ _ _ _ _ _ (reads m (pushed (VPtr p) h)) _ _ _); [reflexivity|].
  exact (bruns_one _ _ _ _ _ (binding kernel_layout E _ _ _ _ Next (or_intror eq_refl) _ _)).
Qed.

Local Lemma entered : forall E h t a x y k K cont,
  kernel_buffer E t 101 [HLoc a; HVal (VPtr x); HVal y] = entering (HVal (VPtr x)) (HVal y) cont ->
  L.into_own kernel_layout RPtr (HVal (VPtr x)) = L.done (VPtr x) ->
  L.into_own kernel_layout size (HVal y) = L.done y ->
  bruns E (enter E) (BRunning (call t a (HVal (VPtr x)) (HVal y) k) K h)
    [control;control;construct] [] (invoked h k K (VPtr x) y cont).
Proof.
  intros * Shape First Second.
  refine (BNext _ _ _ _ (BRunning (enter E t 101 [HLoc a;HVal (VPtr x);HVal y]) (BCaller k::K) h)
    _ [] _ _ _); [reflexivity|].
  rewrite Shape. unfold entering. rewrite First,Second.
  refine (BNext _ _ _ _ _ _ [] _ _ _); [reflexivity|].
  refine (BNext _ _ _ _ _ _ [] _ _ _); [reflexivity|]. constructor.
Qed.

Local Lemma evaluated : forall E h t a l m k K p y cont,
  (forall r s, kernel_buffer E t 101 [HLoc a;r;s] = entering r s cont) ->
  readable kernel_layout RPtr l h (VPtr p) -> readable kernel_layout size m h y ->
  forall order, exists ns, Permutation ns (reads l h ++ reads m h) /\
    bruns E (enter E) (BRunning (eager order t a l m k) K h)
      early ns (invoked h k K (VPtr p) y cont).
Proof.
  intros * Shape Left Right.
  pose proof (binding kernel_layout E _ _ _ _ Left (or_introl eq_refl)) as First.
  pose proof (binding kernel_layout E _ _ _ _ Right (or_intror eq_refl)) as Second.
  pose proof (entered E h t a p y k K cont (Shape _ _)
    (settled _ _ _ _ _ Left (or_introl eq_refl))
    (settled _ _ _ _ _ Right (or_intror eq_refl))) as End.
  intros [|]; unfold early,eager.
  - exists (reads m h ++ reads l h). split; [apply Permutation_app_comm|].
    refine (BNext _ _ _ _ _ _ (reads l h) _ (Second _ K) _).
    rewrite <- (app_nil_r (reads l h)) at 1.
    exact (BNext _ _ _ _ _ _ [] _ (First _ K) End).
  - exists (reads l h ++ reads m h). split; [reflexivity|].
    refine (BNext _ _ _ _ _ _ (reads m h) _ (First _ K) _).
    rewrite <- (app_nil_r (reads m h)) at 1.
    exact (BNext _ _ _ _ _ _ [] _ (Second _ K) End).
Qed.

Definition relocation prior i sigma pi es E tau m t a l n k K h :=
  exists p y ns cmd,
  let b := pushed (VPtr p) h in
  let frames := stacked h (BCaller k :: K) in let target := BRunning cmd frames b in
  readable kernel_layout RPtr l h (VPtr p) /\ readable kernel_layout size n h y /\
  bruns E (enter E) (BRunning (call t a (HLoc l) (HLoc n) k) K h) delayed ns target /\
  NativeUnrTarget.path (integrated prior) (launch i sigma pi) (es ++ delayed)
    (here E tau m cmd frames b) /\
  forall order, exists ms, Permutation ms ns /\
    bruns E (enter E) (BRunning (eager order t a l n k) K h) early ms target.

Local Lemma relocate : forall prior i sigma pi es E tau m t a l n k K h,
  start (integrated prior) source_octets (symbol i) (launch i sigma pi) ->
  NativeUnrTarget.path (integrated prior) (launch i sigma pi) es
    (here E tau m (call t a (HLoc l) (HLoc n) k) K h) ->
  relocation prior i sigma pi es E tau m t a l n k K h.
Proof.
  intros * Start Path.
  pose proof (member_ends prior _ _ _ _ _ _ _ _ _ _ _ Start Path) as Good.
  destruct (parameters E t a) as (cont & Shape).
  assert (Go : safe E (BRunning (kernel_buffer E t 101 [HLoc a;HLoc l;HLoc n]) (BCaller k::K) h))
    by exact (after_step (enter E) E _ control _ Good eq_refl).
  rewrite Shape in Go.
  destruct (later _ _ _ _ _ _ Go) as (p & y & Left & Right & Earlier & Same).
  pose proof (direct E h t a l n k K p y cont (Shape _ _) Left Right) as Run.
  exists p,y,(reads l h ++ reads n (pushed (VPtr p) h)),(remaining h (VPtr p) cont y).
  split; [exact Left|]. split; [exact Earlier|]. split; [exact Run|]. split.
  - exact (NativeUnrIntegratedAllocation.inside_run prior _ _ _ _ tau m _ _ _ _ Start Run _ Path).
  - rewrite Same. exact (evaluated _ _ _ _ _ _ _ _ _ _ _ Shape Left Earlier).
Qed.

Local Abbreviation evaluate E t sc env := (T.eval kernel_names E t T.kernel_ops sc env).
Local Definition site :=
  ECall (EMethod EThis true 20 101) [EId "fresh" []; EId "requested" []].
Local Definition scan e :=
  match e with
  | ECall head (_::_::_) => match C.number head with Some _ => [e] | None => [] end
  | _ => [] end.
Local Definition sites := flat_map (fun row =>
  if String.eqb (fn_class (snd row)) T.buffer_class then flat_map scan (C.text (snd row))
    else []) kernel_functions.
Local Lemma all_sites : sites = [site;site].
Proof. vm_compute. reflexivity. Qed.

Local Lemma captured : forall j body head args id, In (j,body) kernel_functions ->
  fn_class body = T.buffer_class -> In (ECall head args) (C.text body) ->
  C.number head = Some id -> 2 <= List.length args -> ECall head args = site.
Proof.
  intros j body head [|x [|y args]] id Fn Class Site Id Many; try solve [cbn [List.length] in Many; lia].
  assert (There : In (ECall head (x::y::args)) sites).
  { apply in_flat_map. exists (j,body). split; [exact Fn|].
    cbn [snd]. rewrite Class,String.eqb_refl. apply in_flat_map.
    eexists. split; [exact Site|]. cbn [scan]. rewrite Id. now left. }
  rewrite all_sites in There. cbn [In] in There. intuition congruence.
Qed.

Local Lemma receives : forall E h t a l n k K,
  safe E (BRunning (T.call_member t 20 101 a [HLoc l;HLoc n] k) K h) ->
  bstep E (enter E) (BRunning (T.call_member t 20 101 a [HLoc l;HLoc n] k) K h) =
    Some (access, BRunning (call t a (HLoc l) (HLoc n) k) K h).
Proof.
  intros * Good.
  cbn [T.call_member L.sequel L.peek bstep NativeUnrBufferMachine.perform].
  destruct (spot_fetch h a) as [v|] eqn:F.
  - destruct v; try solve [exfalso; eapply (stuck (enter E) E Access K h);
      eapply after_step; [exact Good|cbn [T.call_member L.sequel L.peek bstep
        NativeUnrBufferMachine.perform]; now rewrite F]].
    match goal with |- context [Pos.eqb ?c ?d] => destruct (Pos.eqb c d) eqn:Class end.
    + reflexivity.
    + exfalso. eapply (stuck (enter E) E Access K h). eapply after_step; [exact Good|].
      cbn [T.call_member L.sequel L.peek bstep NativeUnrBufferMachine.perform]. now rewrite F,Class.
  - exfalso. apply (stopped (enter E) E Undefined (or_introl eq_refl)). eapply after_step; [exact Good|].
    cbn [T.call_member L.sequel L.peek bstep NativeUnrBufferMachine.perform]. now rewrite F.
Qed.

Definition ordered prior i sigma pi es u :=
  match u with
  | Within _ (E,(tau,PInside m (BRunning cmd K h))) =>
      forall j body head args id t sc env k, In (j,body) kernel_functions ->
        fn_class body = T.buffer_class -> In (ECall head args) (C.text body) ->
        C.number head = Some id -> 2 <= List.length args ->
        cmd = evaluate E t sc env (ECall head args) k ->
        exists a l n, let c := call t a (HLoc l) (HLoc n) k in
          bstep E (enter E) (BRunning cmd K h) = Some (access,BRunning c K h) /\
          NativeUnrTarget.path (integrated prior) (launch i sigma pi) (es ++ [access])
            (here E tau m c K h) /\
          relocation prior i sigma pi (es ++ [access]) E tau m t a l n k K h
  | _ => True end.

Theorem both_orders : forall prior f i sigma pi es u,
  start (integrated prior) source_octets f (launch i sigma pi) ->
  NativeUnrTarget.path (integrated prior) (launch i sigma pi) es u ->
  ordered prior i sigma pi es u.
Proof.
  intros prior f i sigma pi es [|[E [tau [| |m [cmd K h| |]|]]]] Start Path; try exact I.
  intros j body head args id t sc env k Fn Class Site Id Many Eq.
  rewrite (captured _ _ _ _ _ Fn Class Site Id Many) in Eq.
  destruct (original prior _ _ Start) as (r & Read & Symbol & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some r) in Read.
  injection Read as <-. rewrite symbol_answered in Symbol. subst f.
  pose proof (member_ends prior _ _ _ _ _ _ _ _ _ _ _ Start Path) as Good.
  cbn [site T.eval] in Eq.
  destruct (T.this_spot env) as [a|]; [|subst cmd; exfalso; exact (stuck _ _ _ _ _ Good)].
  destruct (NativeUnrMemberOrders.named sc env "fresh") as [[l Left]|Left];
    rewrite Left in Eq; [|subst cmd; exfalso; exact (stuck _ _ _ _ _ Good)].
  destruct (NativeUnrMemberOrders.named sc env "requested") as [[n Right]|Right];
    rewrite Right in Eq; subst cmd; [|exfalso; exact (stuck _ _ _ _ _ Good)].
  pose proof (receives E h t a l n k K Good) as Step.
  pose proof (NativeUnrIntegratedAllocation.inside_run prior _ _ _ _ tau m _ _ _ _
    Start (bruns_one _ _ _ _ _ Step) _ Path) as More.
  exists a,l,n. split; [exact Step|]. split; [exact More|].
  exact (relocate prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start More).
Qed.
