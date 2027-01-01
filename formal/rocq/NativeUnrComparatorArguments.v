(* In a call of Less{}, binding either reference can read a pointer
   through the node or an argument. Once both are bound, the same
   query reaches the comparator with the same picks and the same heap. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxParser NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrAdaptive NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableProjection NativeUnrSpecialSource NativeUnrTablePicks.
From CppL Require NativeUnrTableLibrary NativeUnrTableSource NativeUnrCallCoverage.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrTableLibrary.
Module T := NativeUnrTableSource.
Module C := NativeUnrCallCoverage.
Local Abbreviation to_client := (walk segment event segment_step).
Local Abbreviation in_text E w ctx c sigma cmd K h :=
  (AtText E w ctx (InTable c sigma (TRunning cmd K h))).
Local Abbreviation access := (NativeUnrTarget.Action Access).

(* A completed segment cannot hit a malformed access or an obsolete
   address. A comparison can suspend the owner, but not retire it. *)
Local Lemma passes : forall E w ctx c sigma x t q es,
  walk segment event segment_step (AtText E w ctx (InTable c sigma x)) es (AtClient t q) ->
  forall op, tstep E kernel_special x <> Some (Fault op,TStopped Undefined).
Proof.
  intros * Path op Step. inversion Path as [|? e y fs ? One More]; subst.
  cbn [segment_step table_step] in One. rewrite Step in One. injection One as _ <-.
  inversion More as [|? ? ? ? ? Bad]; discriminate.
Qed.

Local Lemma impossible : forall E w ctx c sigma cmd K h op t q es,
  tstep E kernel_special (TRunning cmd K h) = Some (Fault op,TStopped Undefined) ->
  to_client (in_text E w ctx c sigma cmd K h) es (AtClient t q) -> False.
Proof.
  intros * Step Path. exact (passes _ _ _ _ _ _ _ _ _ Path op Step).
Qed.

Definition reads_only {A} (p : L.tprog A) :=
  forall E w ctx c sigma k K h t q es,
    to_client (in_text E w ctx c sigma (p k) K h) es (AtClient t q) ->
    exists x n ns fs,
      es = List.repeat access n ++ fs /\
      to_client (in_text E w ctx c sigma (k x) K h) fs (AtClient t q) /\
      forall done frames, truns E kernel_special (TRunning (p done) frames h)
        (List.repeat access n) ns (TRunning (done x) frames h).
Local Lemma value_read : forall A (x : A), reads_only (L.done x).
Proof.
  intros A x E w ctx c sigma k K h t q es Path. exists x,0,[],es.
  split; [reflexivity|]. split; [exact Path|intros; constructor].
Qed.
Local Lemma failed_read : forall A op, reads_only (@L.fault A op).
Proof.
  intros A op E w ctx c sigma k K h t q es Path.
  exact (False_rect _ (impossible E w ctx c sigma (TStuck op) K h op t q es eq_refl Path)).
Qed.
Local Lemma next_read : forall A B (p : L.tprog A) (q : A -> L.tprog B),
  reads_only p -> (forall x, reads_only (q x)) -> reads_only (L.sequel p q).
Proof.
  intros A B p q Left Right E w ctx c sigma k K h t r es Path.
  destruct (Left _ _ _ _ _ (fun x => q x k) _ _ _ _ _ Path) as (x & n & ns & fs & -> & Next & One).
  destruct (Right x _ _ _ _ _ k _ _ _ _ _ Next) as (y & m & ms & gs & -> & Last & Two).
  exists y,(n+m),(ns++ms),gs. rewrite List.repeat_app. split; [apply app_assoc|].
  split; [exact Last|]. intros done frames.
  exact (truns_trans _ _ _ _ _ _ _ _ _ (One (fun a => q a done) frames) (Two done frames)).
Qed.
Local Lemma load_read : forall l, reads_only (L.load l).
Proof.
  intros l E w ctx c sigma k K h t q es Path.
  assert (Ok : exists x, spot_fetch h l = Some x /\ proper x = true).
  { destruct (spot_fetch h l) as [v|] eqn:Read.
    - destruct (proper v) eqn:Ok; [now exists v|].
      exfalso. refine (impossible _ _ _ _ _ _ _ _ Access _ _ _ _ Path).
      cbn [L.load tstep tperform]. now rewrite Read,Ok.
    - exfalso. refine (impossible _ _ _ _ _ _ _ _ Access _ _ _ _ Path).
      cbn [L.load tstep tperform]. now rewrite Read. }
  destruct Ok as (v & Read & Ok).
  assert (Go : forall cont frames, tstep E kernel_special (TRunning (TLoad l cont) frames h) =
    Some (access,TRunning (cont v) frames h)).
  { intros. cbn [tstep tperform]. now rewrite Read,Ok. }
  inversion Path as [|? e y fs ? One More]; subst.
  cbn [segment_step table_step L.load] in One. rewrite Go in One. injection One as <- <-.
  exists v,1,(tnoted E (TRunning (TLoad l k) K h) ++ []),fs.
  split; [reflexivity|]. split; [exact More|]. intros.
  refine (TNext _ _ _ _ _ [] [] _ (Go done frames) _). constructor.
Qed.

Definition same_call E w ctx c sigma h K t r es (p q : L.tprog hrv)
    (k : hrv -> hrv -> tcommand) :=
  exists x y n ns ms fs,
    let target := TRunning (k x y) K h in let gs := List.repeat access n in
    es = gs ++ fs /\
    to_client (in_text E w ctx c sigma (k x y) K h) fs (AtClient t r) /\
    truns E kernel_special (TRunning (p (fun a => q (k a))) K h) gs ns target /\
    truns E kernel_special (TRunning (q (fun b => p (fun a => k a b))) K h) gs ms target /\
    Permutation ns ms.

Local Lemma both : forall E w ctx c sigma h K t r es p q k,
  reads_only p -> reads_only q ->
  to_client (in_text E w ctx c sigma (p (fun x => q (k x))) K h) es (AtClient t r) ->
  same_call E w ctx c sigma h K t r es p q k.
Proof.
  intros * Left Right Path.
  destruct (Left _ _ _ _ _ (fun x => q (k x)) _ _ _ _ _ Path)
    as (x & n & ns & fs & -> & Next & One).
  destruct (Right _ _ _ _ _ (k x) _ _ _ _ _ Next)
    as (y & m & ms & gs & -> & Last & Two).
  exists x,y,(n+m),(ns++ms),(ms++ns),gs. cbv zeta.
  split; [now rewrite List.repeat_app,app_assoc|]. split; [exact Last|]. split.
  - rewrite List.repeat_app. exact (truns_trans _ _ _ _ _ _ _ _ _ (One _ K) (Two _ K)).
  - split; [|apply Permutation_app_comm]. rewrite Nat.add_comm, List.repeat_app.
    exact (truns_trans _ _ _ _ _ _ _ _ _ (Two (fun b => p (fun a => k a b)) K) (One _ K)).
Qed.

Local Lemma locations : forall r, reads_only (L.read r).
Proof. intros []; first [apply value_read|apply load_read]. Qed.
Local Lemma named : forall sc env x, reads_only (T.name kernel_names sc env x).
Proof.
  intros. unfold T.name. destruct (assoc x env) as [b|].
  - destruct b; first [apply value_read|apply failed_read].
  - destruct (field_type kernel_names sc x), (intern kernel_names x), (T.this_spot env);
      try apply value_read; destruct (String.eqb x _); first [apply value_read|apply failed_read].
Qed.
Local Lemma projected : forall f r, reads_only (T.select kernel_names f r).
Proof.
  intros. unfold T.select. destruct (intern kernel_names f); [|apply failed_read].
  destruct r as [v| |]; try apply value_read.
  destruct v; try apply failed_read.
  destruct (option_map _ _); first [apply value_read|apply failed_read].
Qed.
Local Lemma pointed_read : forall p, reads_only (L.pointed p).
Proof.
  intro p. unfold L.pointed.
  repeat match goal with
    | |- context [match ?r with _ => _ end] => destruct r
  end; first [apply value_read|apply failed_read].
Qed.
Local Lemma through_pointer : forall r, reads_only (L.dereference r).
Proof.
  intros. unfold L.dereference. apply next_read; [apply locations|].
  intros []; first [apply failed_read|apply next_read; [apply pointed_read|intro; apply value_read]].
Qed.

Local Abbreviation evaluate batch I := (T.eval kernel_names batch I (T.kernel_ops batch I)).
Local Abbreviation less := (EBraced (TyName "Less" []) []).
Local Abbreviation arg x := (EId x []).
Local Lemma key : forall batch I sc env x, reads_only (evaluate batch I sc env (arg x)).
Proof. intros; apply named. Qed.
Local Lemma boundary : forall batch I sc env x,
  reads_only (evaluate batch I sc env (EUn UDeref (arg x))).
Proof. intros. cbn [T.eval]. apply next_read; [apply named|apply through_pointer]. Qed.
Local Lemma row : forall batch I sc env x,
  reads_only (evaluate batch I sc env (EMember (EArrow (arg x) "row") "first")).
Proof.
  intros. cbn [T.eval]. apply next_read; [|apply projected]. apply next_read; [apply named|].
  intro. apply next_read; [apply locations|]. intro. apply next_read; [apply pointed_read|].
  intro; apply projected.
Qed.

From CppL Require NativeUnrMemberOrders NativeUnrIntegratedExecution.
Local Definition ordered_table := "detail::OrderedTable".
Local Definition group call := forall batch I sc env,
  match snd call with
  | [a;b] => fst call = less /\ reads_only (evaluate batch I sc env a) /\
      reads_only (evaluate batch I sc env b)
  | _ => False end.

Local Lemma all_checked : Forall group (NativeUnrMemberOrders.implicit_groups ordered_table).
Proof.
  let calls := eval vm_compute in (NativeUnrMemberOrders.implicit_groups ordered_table) in
    change (Forall group calls).
  repeat apply Forall_cons; try apply Forall_nil.
  all: unfold group; intros; cbn [fst snd]; split; [reflexivity|];
    split;
    lazymatch goal with
    | |- reads_only (_ (EId _ _)) => apply key
    | |- reads_only (_ (EMember _ _)) => apply row
    | |- reads_only (_ (EUn _ _)) => apply boundary
    end.
Qed.

From CppL Require Import NativeSourceOctets NativeUnrMachine NativeUnrAnswering NativeUnrSortedHost
  NativeUnrTableRouting NativeUnrTableSorted.
From CppL Require NativeUnrTableLoan NativeUnrTableRecorded.
Local Abbreviation host rho b E w ctx c sigma x a rs u :=
  (Within point (rho,(A.Point (b,AtText E w ctx (InTable c sigma x)) a rs u,0))).
Local Definition moved rho (es : list event) : store :=
  match es with [] => rho | _ => (fst rho,(None,None)) end.

Local Lemma one : forall rho b E w ctx c sigma x a rs u y,
  tstep E kernel_special x = Some (access,y) -> receive E w (InTable c sigma y) = None ->
  valid (host rho b E w ctx c sigma x a rs u) ->
  transition sorted_table (host rho b E w ctx c sigma x a rs u) access
    (host (moved rho [access]) b E w ctx c sigma y a rs u).
Proof.
  intros rho b E w ctx c sigma x a rs u y Step No Live.
  left; split; [exact Live|]; eexists; split; [|reflexivity].
  destruct rho as [R [[[l v]|] mark]].
  all: unfold stepP; cbn [select calling A.active prepare copying fst snd];
    unfold P.stepP,A.stepP,NativeUnrTableLoan.loan_step;
    cbn [A.active segment_step table_step]; rewrite Step;
    unfold deliver; rewrite No;
    cbn [NativeUnrTableLoan.forward NativeUnrTableLoan.delivered A.advance
      NativeUnrTableRecorded.heard NativeUnrTableRecorded.remember_row
      A.active A.client_point A.sent A.replies P.advance snd fst];
    rewrite Step; rewrite app_nil_r; reflexivity.
Qed.

Local Lemma through : forall E x es ns z, truns E kernel_special x es ns z ->
  forall rho b w ctx c sigma a rs u cmd K h, z = TRunning cmd K h ->
  Forall (eq access) es -> valid (host rho b E w ctx c sigma x a rs u) ->
  NativeUnrTarget.path sorted_table (host rho b E w ctx c sigma x a rs u) es
    (host (moved rho es) b E w ctx c sigma z a rs u).
Proof.
  intros * Run. induction Run as [x|x e y fs ms z Step Tail IH];
    intros rho b w ctx c sigma a rs u cmd K h End Only Live; [constructor|].
  inversion Only as [|? ? Eq Rest]; subst e.
  assert (No : receive E w (InTable c sigma y) = None).
  { destruct y; try reflexivity. inversion Tail; subst; discriminate. }
  econstructor; [exact (one _ _ _ _ _ _ _ _ _ _ _ _ Step No Live)|].
  pose proof (IH (moved rho [access]) b w ctx c sigma a rs u cmd K h End Rest Live) as Next.
  destruct fs; exact Next.
Qed.

Local Lemma all_members : forall j body head args,
  In (j,body) kernel_functions -> fn_file body = T.table_text ->
  In (ECall head args) (C.text body) -> C.number head = None -> 2 <= List.length args ->
  fn_class body = ordered_table.
Proof.
  let other := constr:(fun row : positive * func =>
    if String.eqb (fn_file (snd row)) T.table_text && negb (String.eqb (fn_class (snd row)) ordered_table)
    then flat_map NativeUnrMemberOrders.unnumbered (C.text (snd row)) else []) in
  assert (Empty : flat_map other kernel_functions = []) by (vm_compute; reflexivity).
  intros j body head args Fn File Site No Many.
  destruct (String.eqb (fn_class body) ordered_table) eqn:Class; [now apply String.eqb_eq|].
  exfalso. apply (@in_nil _ (head,args)). rewrite <- Empty.
  apply in_flat_map. exists (j,body). split; [exact Fn|].
  cbn [snd]. rewrite File,String.eqb_refl,Class. cbn [negb andb].
  apply in_flat_map. exists (ECall head args). split; [exact Site|].
  destruct args as [|a [|b args]]; try solve [cbn [List.length] in Many; lia].
  cbn [NativeUnrMemberOrders.unnumbered]. rewrite No. now left.
Qed.

Local Abbreviation compare_at I ret x y := (L.order I x y (fun b => ret (HVal (VBool b)))).

Local Lemma client_segment : forall i b E w ctx c sigma x a rs u d,
  P.observes i (A.Point (b,AtText E w ctx (InTable c sigma x)) a rs u,0) d ->
  exists t r events, to_client (AtText E w ctx (InTable c sigma x)) events (AtClient t r).
Proof.
  intros * View.
  let y := constr:(A.Point (b,AtText E w ctx (InTable c sigma x)) a rs u) in
  change (if P.duration y then P.returning i y d else A.observes i y d) in View.
  destruct (P.duration _) in View.
  - destruct View as [_ (t & r & events & _ & _ & _ & More & _)]. now exists t,r,events.
  - destruct View as [_ (t & r & events & _ & _ & More & _)]. now exists t,r,events.
Qed.

Lemma returns_to_client : forall f s es rho b E w ctx c sigma h cmd K a rs u n,
  let node := Within point (rho,(A.Point (b,in_text E w ctx c sigma cmd K h) a rs u,n)) in
  start sorted_table source_octets f s -> NativeUnrTarget.path sorted_table s es node ->
  n = 0 /\ valid node /\
  exists t r events, to_client (in_text E w ctx c sigma cmd K h) events (AtClient t r).
Proof.
  intros f s es rho b E w ctx c sigma h cmd K a rs u n node St Path.
  pose proof (proj1 (same_table_paths f s St es _) Path) as Run.
  assert (Live : valid node) by (apply live_table; now exists f,s,es).
  destruct (NativeUnrTableSorted.table_prefix _ _ _ _ St Run)
    as (i & _ & _ & _ & d & _ & _ & _ & _ & _ & _ & _ & [View _] & _).
  destruct n; [|exact (False_rect _ View)]. split; [reflexivity|]. split; [exact Live|].
  exact (client_segment _ _ _ _ _ _ _ _ _ _ _ _ View).
Qed.

Theorem both_orders : forall f s es rho b E w ctx c sigma h cmd K a rs u n,
  let node := Within point (rho,(A.Point (b,in_text E w ctx c sigma cmd K h) a rs u,n)) in
  start sorted_table source_octets f s -> NativeUnrTarget.path sorted_table s es node ->
  forall j body head args batch I sc env ret, In (j,body) kernel_functions ->
  fn_file body = T.table_text -> In (ECall head args) (C.text body) ->
  C.number head = None -> 2 <= List.length args ->
  cmd = evaluate batch I sc env (ECall head args) ret ->
  exists lhs rhs x y m ns ms,
    head = less /\ args = [lhs;rhs] /\
    let p := evaluate batch I sc env lhs in
    let q := evaluate batch I sc env rhs in
    let backwards := q (fun v => p (fun r => compare_at I ret r v)) in
    let target := TRunning (compare_at I ret x y) K h in
    let gs := List.repeat access m in
    let result := host (moved rho gs) b E w ctx c sigma target a rs u in
    truns E kernel_special (TRunning cmd K h) gs ns target /\
    truns E kernel_special (TRunning backwards K h) gs ms target /\ Permutation ns ms /\
    NativeUnrTarget.path sorted_table s (es ++ gs) result /\
    NativeUnrTarget.path sorted_table
      (host rho b E w ctx c sigma (TRunning backwards K h) a rs u) gs result.
Proof.
  intros f s es rho b E w ctx c sigma h cmd K a rs u n node St Path.
  destruct (returns_to_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ St Path)
    as (Eq & Live & t & r & events & End).
  subst n. unfold node in *; clear node.
  intros j body head args batch I sc env ret Fn File Site No Many DefinitionOf.
  pose proof (NativeUnrMemberOrders.captured _ _ _ _ Fn Site No Many) as Found.
  rewrite (all_members _ _ _ _ Fn File Site No Many) in Found.
  pose proof (proj1 (Forall_forall _ _) all_checked _ Found batch I sc env) as Read.
  destruct args as [|lhs [|rhs [|extra rest]]]; try exact (False_rect _ Read).
  cbn [fst snd] in Read. destruct Read as [-> [Left Right]]. subst cmd.
  destruct (both _ _ _ _ _ _ _ _ _ _ _ _ (fun x y => compare_at I ret x y) Left Right End)
    as (x & y & m & ns & ms & fs & _ & _ & Normal & Reverse & Perm).
  exists lhs,rhs,x,y,m,ns,ms. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Normal|]. split; [exact Reverse|]. split; [exact Perm|].
  assert (Only : Forall (eq access) (List.repeat access m)).
  { clear. induction m; constructor; auto. }
  split.
  - pose proof (through _ _ _ _ _ Normal rho b w ctx c sigma a rs u _ _ _ eq_refl Only Live) as More.
    exact (NativeUnrIntegratedExecution.through _ _ _ _ _ _ Path More).
  - exact (through _ _ _ _ _ Reverse rho b w ctx c sigma a rs u _ _ _ eq_refl Only Live).
Qed.
