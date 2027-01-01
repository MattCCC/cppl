(* The empty destination of a Context assignment is an automatic
   object. Use the actual declaration and return the storage even
   when a refused copy unwinds its scope. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLentPlaces
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialLibrary
  NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialStores NativeUnrSpecialCode
  NativeUnrSpecialEffects NativeUnrSpecialGive NativeUnrSpecialContext NativeUnrSpecialEnd
  NativeUnrCapabilityMove NativeUnrContextAssignment.
From CppL Require NativeUnrMachine NativeUnrSource NativeUnrTableSource NativeUnrRun
  NativeUnrDefinitionParameter NativeUnrBufferContracts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation view := NativeUnrDefinitionParameter.local_view.
Local Abbreviation empty := (enc_context [] None).
Module A := NativeUnrMachine.
Module B := NativeUnrTableSource.

Definition begins E h z :=
  let s := client h in let a := next s in let ty := RClass C_Context in
  let sc := Scope [""] "" "" [] in
  forall (braces : bool) kind name,
    let decl := SDecl (TyName "Context" []) name (if braces then IBrace [] else NativeCxxSyntax.INone) in
    (forall current body k K pick,
      A.step E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open pick
        (A.Running (NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout
          kernel_tables NativeUnrRun.kernel_marks sc kind current [] decl body k) K s) =
      Some (BeginCell empty, A.Running
        (body [(name,A.LObj ty (at_cell a))] (fun x => A.Leave (k x)))
        (A.Automatic a :: K) (client z))) /\
    forall batch T env body k,
      B.exec_stmt kernel_names batch T (B.kernel_ops batch T) sc kind env decl body k =
      TBegin empty (fun p => body ((name,B.BObj ty (Auto p)) :: env) (fun x => TLeave (k x))).

Local Lemma start : forall E h, begins E h (lent_store h empty).
Proof. intros E h. unfold begins. intros [] kind name; split; intros; reflexivity. Qed.

Definition closes E a t ds r M :=
  let v := enc_context ds r in let s := client t in let u := State M (next s) in
  (exists g, memory s = (a, Cell g v) :: M) /\
  (forall k K, reach E kernel_special (TRunning (TDelete v k) K t)
    (fun ns y => ns = [] /\ y = TRunning k K t)) /\
  forall K pick,
    (forall k, A.step E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open pick
      (A.Running (A.Leave k) (A.Automatic a :: K) s) =
        Some (EndCell a, A.Running k K u)) /\
    forall e, A.step E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open pick
      (A.Unwound e (A.Automatic a :: K) s) = Some (EndCell a, A.Unwound e K u).

Local Lemma close : forall E a t ds r M g, numbered t ->
  memory (client t) = (a, Cell g (enc_context ds r)) :: M -> closes E a t ds r M.
Proof.
  intros * Nu Head. unfold closes. split; [now exists g|]. split.
  - intros k K. eapply (end_goal_holds eq E t _ _ [] k K _
      (inline_stands _ (inline_context ds r) eq _) (NoDup_nil _) Nu).
    rewrite without_nil. apply reach_here. split; reflexivity.
  - assert (End : NativeCxxMachine.release a (client t) = Some (State M (next (client t)))).
    { unfold NativeCxxMachine.release. now rewrite Head, Nat.eqb_refl. }
    intros K pick. split; intro; cbn [A.step A.perform A.unwind]; now rewrite End.
Qed.

Local Lemma overwrite : forall a v u M N n,
  rewritten n (at_cell a) u ((a,Cell 0 v) :: M) = Some N ->
  N = (a, Cell (n + 0) u) :: M.
Proof.
  intros * W. unfold rewritten in W. cbn [root at_cell] in W.
  rewrite lookup_cons_eq in W. cbn [current version at_cell NativeCxxValue.path path_set contents generation] in W.
  rewrite update_cons_eq in W. now injection W.
Qed.

Local Lemma moved : forall h p v t, root p <> next (client h) ->
  exchanged (Raw (at_cell (next (client h)))) v (view p) empty [] (lent_store h empty) t ->
  exists n M g, rewritten n (spot_place (view p)) empty (memory (client h)) = Some M /\
    memory (client t) = (next (client h), Cell g v) :: M.
Proof.
  intros h p v t D (n & j & k & y & b & U & W & ->).
  destruct (putting_some _ _ _ _ _ U) as (N & R & ->).
  destruct (putting_some _ _ _ _ _ W) as (M & F & ->).
  set (q := spot_place (view p)) in *.
  change (rewritten n q empty ((next (client h),Cell 0 empty) :: memory (client h)) = Some N) in R.
  change (rewritten j (at_cell (next (client h))) v N = Some M) in F.
  destruct (rewritten_inv _ _ _ _ _ R eq_refl) as (g & x & w & L & Put & H).
  rewrite lookup_cons_ne in L by exact D. rewrite update_cons_ne in H by exact D.
  subst N. do 3 eexists. split.
  - exact (rewritten_intro n q empty _ g x w L eq_refl Put).
  - exact (overwrite _ _ _ _ _ _ F).
Qed.

Definition temporary h p ds r :=
  let v := enc_context ds r in let s := client h in let a := next s in
  let l := Raw (at_cell a) in let m := view p in let z := lent_store h empty in
  forall E, begins E h z /\
  (forall k K,
    let c := next (client z) in
    exists es t x,
      truns E kernel_special (TRunning (TCall false of_any 44%positive [HLoc l; HLoc m] k) K z)
        es (spelled E c v) (lands k K t x) /\ Forall defined es /\
      next (client t) = NativeUnrBufferContracts.copy_clock c v /\
      inspected (client t) m r /\
      match gives E c v v with
      | Normal _ => x = Normal (HLoc l) /\ blocks t = blocks h /\
          inspected (client t) l r /\ closes E a t ds r (memory s)
      | Thrown e => x = Thrown e /\ restored z t /\ rested z t /\ caused E es e /\
          inspected (client t) l None /\ closes E a t [] None (memory s)
      end) /\
  twp E kernel_special (call false of_any 46%positive [HLoc l; HMove m]) z
    (fun ns t x => ns = [] /\ x = Normal (HLoc l) /\
      exchanged l v m empty [] z t /\ inspected (client t) l r /\ inspected (client t) m None /\
      exists n M, rewritten n (spot_place m) empty (memory s) = Some M /\
        fetch M (spot_place m) = Some empty /\ closes E a t ds r M).

Theorem automatic_context : forall h p ds r,
  numbered h -> below (next (client h)) (memory (client h)) ->
  fetch (memory (client h)) p = Some (enc_context ds r) -> temporary h p ds r.
Proof.
  intros h p ds r Nu Low Read. cbv beta delta [temporary]. intros v s a l m z E.
  split; [exact (start E h)|].
  pose proof (Nat.lt_neq _ _ (fetch_root _ _ _ _ Read Low)) as D.
  assert (Fresh : below (next (client z)) (memory (client z))).
  { apply below_cons; [eapply below_later; [exact Low|apply Nat.le_succ_diag_r]|apply Nat.lt_succ_diag_r]. }
  pose proof (assign_retained z p ds r Nu Fresh (loan_below _ _ _ _ Low Read)
    (at_cell a) [] None (fetch_cell _ _ _ _ (loan_there s empty)) E) as Both.
  assert (Diff : same_spot (view (at_cell a)) (view p) = false).
  { apply beside_differs. left. exact (not_eq_sym D). }
  cbv beta zeta in Both. rewrite Diff in Both. destruct Both as [Copy Move]. split.
  - intros k K c. destruct (Copy k K) as (es & t & x & Run & Def & Clock & Test & End).
    exists es,t,x. split; [exact Run|]. split; [exact Def|]. split; [exact Clock|]. split; [exact Test|].
    change (gives E (next (client z)) (enc_context ds r) (enc_context ds r)) with (gives E c v v) in End.
    destruct (gives E c v v) as [w|e].
    + destruct End as (X & B & _ & _ & _ & I & n & W).
      split; [exact X|]. split; [exact B|]. split; [exact I|].
      eapply close; [unfold numbered; rewrite B; exact Nu|].
      exact (overwrite a empty v (memory s) _ n W).
    + destruct End as (X & B & R & Cause & I).
      split; [exact X|]. split; [exact B|]. split; [exact R|]. split; [exact Cause|]. split; [exact I|].
      apply (close _ _ _ _ _ _ 0); [|exact (proj1 R)].
      unfold numbered. rewrite (proj1 B). split; [exact (proj1 Nu)|].
      exact (below_later _ _ _ (proj2 Nu) (proj2 B)).
  - intros k K. eapply reach_mono; [exact (Move k K)|].
    intros ns y (t & x & -> & N & X & Ex & _ & [F _] & L & R).
    exists t,x. split; [reflexivity|]. split; [exact N|]. split; [exact X|].
    split; [exact Ex|]. split; [exact L|]. split; [exact R|].
    destruct (moved h p v t D Ex) as (n & M & g & W & H).
    exists n,M. split; [exact W|]. split.
    + change (fetch (memory (client t)) (spot_place m) = Some empty) in F.
      rewrite H, fetch_there in F by exact D. exact F.
    + exact (close E a t ds r M g (exchanged_numbered _ _ _ _ _ _ _ Ex eq_refl eq_refl Nu) H).
Qed.
