(* What the machine of source_host does in a call of a member of FrameBuffer.

   Place under the M7 theorem. The host of FrameBuffer runs the text of a
   member function and the machine A of source_host runs the operation of the
   library on its sequence. NativeUnrBufferAgreement compares the text with
   the evaluator's operation. This module says that A does what the
   evaluator's operation says, in the form NativeUnrAdaptive asks for: as a
   course of A with its picks, on the platform that says pi.

   NativeUnrRealize has the same for every operation of the library, but it
   says nothing where the evaluator found no meaning
   (`reaches (Some Undefined)` is True by definition), and nothing about the
   ghost of a run, which the strays are read off. `meets` is the relation
   needed here. Where the evaluator returns, throws or finds no meaning, A
   returns the same value, throws the same exception or is lost. On the way it
   leaves the ghost as it was, and the only request it is refused, if any, is
   the one that made the exception. It is proved of the operations the members
   of FrameBuffer are, and of those only.

   `comes_back` is the whole call: from the body of the member under
   `Caller k` to what follows the call. The grant of the call is given back
   then.

   Nothing here names the number of a function or how many entries the kernel
   has. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeKernelProgram NativeKernelSourceDispatch NativeUnrBufferHost NativeUnrMachine NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrHost NativeUnrCalls NativeUnrBufferJoin.
From CppL Require NativeCxxParser NativeCxxSemantics NativeUnrSource NativeUnrLibrary NativeUnrMarks NativeUnrRun NativeUnrOpaque.
Module L := NativeUnrLibrary.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* The members of the class in the kernel, computed once from its marks. *)
Definition mark_table : list (positive * Marks.mark) := Eval vm_compute in Marks.mk_members NativeUnrRun.kernel_marks.
Lemma marked_in : forall j mk, Marks.mark_at NativeUnrRun.kernel_marks j = Some mk -> In (j, mk) mark_table.
Proof.
  intros j mk H. replace mark_table with (Marks.mk_members NativeUnrRun.kernel_marks) by (vm_compute; reflexivity).
  exact (Marks.lookup_in _ _ _ _ H).
Qed.

Section Calls.
(* The call, and what the platform of A says in it. *)
Variable i : invocation.
Variable pi : nat -> reply.
Local Abbreviation E' := (replying (environment i) pi).
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation course_of := (course drawing reply event count (stepping i) pi).

(* ------------------------------------------------------------------------ *)
(* A course of A that leaves the ghost of every run that came to it.         *)
Definition along (d : drawing) (fs : list event) (d' : drawing) : Prop :=
  course_of d fs d' /\ forall G, led i G d -> exists G', led i G' d' /\ O.objects G' = O.objects G /\ O.grants G' = O.grants G.
Definition uncaused (fs : list event) : Prop := forall x, ~ caused E' fs x.

Lemma along_nil : forall d, along d [] d.
Proof. intros d. split; [constructor|]. intros G H. exists G. repeat split. exact H. Qed.
Lemma along_app : forall d fs e gs f, along d fs e -> along e gs f -> along d (fs ++ gs) f.
Proof.
  intros d fs e gs f [C1 G1] [C2 G2]. split; [exact (course_app _ _ _ _ _ _ _ _ _ _ _ C1 C2)|].
  intros G H. destruct (G1 G H) as (G' & H' & Ob & Gr). destruct (G2 G' H') as (G'' & H'' & Ob' & Gr').
  exists G''. split; [exact H'' | split; congruence].
Qed.
(* One step of the machine is a step of A with its picks, whatever is picked. *)
Lemma step_here : forall sigma x e y, step E' enter open (sigma 0) x = Some (e, y) -> arranges x = false ->
  stepping i (pi (count (sigma, x))) (sigma, x) = Some (e, (sigma, y)).
Proof.
  intros sigma x e y S Na. unfold stepping.
  change (on drawing reply event count (pace (environment i) enter open) pi (sigma, x) = Some (e, (sigma, y))).
  rewrite pace_on. cbn [fst snd]. rewrite S. unfold rest_of. rewrite Na. reflexivity.
Qed.
Lemma course_one : forall sigma x e y, step E' enter open (sigma 0) x = Some (e, y) -> arranges x = false ->
  course_of (sigma, x) [e] (sigma, y).
Proof. intros sigma x e y S Na. econstructor; [exact (step_here sigma x e y S Na) | constructor]. Qed.
Lemma along_one : forall sigma x e y, step E' enter open (sigma 0) x = Some (e, y) -> arranges x = false ->
  (forall G, O.objects (ghosted G x) = O.objects G /\ O.grants (ghosted G x) = O.grants G) ->
  along (sigma, x) [e] (sigma, y).
Proof.
  intros sigma x e y S Na Gh. split; [exact (course_one sigma x e y S Na)|].
  intros G H. exists (ghosted G x). split; [exact (LedNext i G (sigma, x) _ e (sigma, y) H (step_here sigma x e y S Na)) | exact (Gh G)].
Qed.

Lemma caused_app : forall fs gs x, caused E' (fs ++ gs) x -> caused E' fs x \/ caused E' gs x.
Proof.
  intros fs gs x (op & part & ds & In' & S). apply in_app_or in In' as [H|H]; [left | right]; exists op, part, ds; exact (conj H S).
Qed.
Lemma uncaused_nil : uncaused [].
Proof. intros x (op & part & ds & [] & _). Qed.
Lemma uncaused_app : forall fs gs, uncaused fs -> uncaused gs -> uncaused (fs ++ gs).
Proof. intros fs gs F G x C. destruct (caused_app _ _ _ C) as [H|H]; [exact (F x H) | exact (G x H)]. Qed.
Lemma uncaused_one : forall e, match e with RequestAt op part ds => serve E' op part ds = None | _ => True end -> uncaused [e].
Proof. intros e H x (op & part & ds & [->|[]] & S). congruence. Qed.

(* ------------------------------------------------------------------------ *)
(* The relation, in one store and in all.                                    *)
Definition meets_at {A} (m : exec A) (p : L.prog A) (s : state) : Prop := forall sigma k K,
  match m 0 s with
  | Some (Returned t a) => exists fs, along (sigma, Running (p k) K s) fs (sigma, Running (k a) K t) /\ uncaused fs
  | Some (Raised t e) => exists fs, along (sigma, Running (p k) K s) fs (sigma, Unwound e K t) /\ forall x, caused E' fs x -> x = e
  | Some Undefined => exists fs, along (sigma, Running (p k) K s) fs (sigma, Stopped Undefined)
  | _ => False
  end.
Definition meets {A} (m : exec A) (p : L.prog A) : Prop := forall s, meets_at m p s.

(* A step that asks the platform nothing. *)
Ltac plain_step F :=
  apply along_one;
    [ cbn [step perform]; rewrite ?F; try match goal with C : current _ _ = _ |- _ => rewrite C end; reflexivity
    | reflexivity | intros G; split; reflexivity ].
Ltac one_step F :=
  first [ eexists; split; [plain_step F | apply uncaused_one; exact I] | eexists; plain_step F ].

Lemma meets_ret : forall A (a : A), meets (ret a) (L.done a).
Proof. intros A a s sigma k K. exists []. split; [apply along_nil | exact uncaused_nil]. Qed.
Lemma meets_undefined : forall A op, meets (A := A) undefined (L.fault op).
Proof. intros A op s sigma k K. cbn. eexists. apply along_one; [reflexivity | reflexivity | intros G; split; reflexivity]. Qed.
Lemma meets_throw : forall A e, meets (A := A) (raise e) (L.throw e).
Proof.
  intros A e s sigma k K. cbn. eexists.
  split; [apply along_one; [reflexivity | reflexivity | intros G; split; reflexivity]|].
  intros x C. exfalso. revert C. apply uncaused_one. exact I.
Qed.
Lemma meets_at_sequel : forall A B (m : exec A) (p : L.prog A) (f : A -> exec B) (q : A -> L.prog B) s,
  meets_at m p s -> (forall t a, m 0 s = Some (Returned t a) -> meets_at (f a) (q a) t) ->
  meets_at (chain m f) (L.sequel p q) s.
Proof.
  intros A B m p f q s M F sigma k K. unfold chain. specialize (M sigma (fun a => q a k) K).
  destruct (m 0 s) as [[t a|t e| |]|]; try exact M. destruct M as (fs & M & Um).
  specialize (F t a eq_refl sigma k K). unfold L.sequel.
  destruct (f a 0 t) as [[u b|u e| |]|]; try exact F.
  - destruct F as (gs & F & Uf). exists (fs ++ gs). split; [exact (along_app _ _ _ _ _ M F) | exact (uncaused_app _ _ Um Uf)].
  - destruct F as (gs & F & Uf). exists (fs ++ gs). split; [exact (along_app _ _ _ _ _ M F)|].
    intros x C. destruct (caused_app _ _ _ C) as [H|H]; [contradiction (Um x H) | exact (Uf x H)].
  - destruct F as (gs & F). exists (fs ++ gs). exact (along_app _ _ _ _ _ M F).
Qed.
Lemma meets_sequel : forall A B (m : exec A) (p : L.prog A) (f : A -> exec B) (q : A -> L.prog B),
  meets m p -> (forall a, meets (f a) (q a)) -> meets (chain m f) (L.sequel p q).
Proof. intros A B m p f q M F s. apply meets_at_sequel; [apply M | intros t a _; apply F]. Qed.

Lemma meets_load : forall p, meets (load p) (L.load p).
Proof.
  intros p s sigma k K. unfold load, L.load. destruct (fetch (memory s) p) as [v|] eqn:F; [destruct v|];
    one_step F.
Qed.
Lemma meets_store : forall b p v, meets (store b p v) (L.store b p v).
Proof.
  intros b p v s sigma k K. unfold store, L.store. destruct (assign b (memory s) p v) as [M|] eqn:F; one_step F.
Qed.
Lemma meets_part : forall p st, meets (part p st) (L.part p st).
Proof.
  intros p st s sigma k K. unfold part, L.part. destruct (lookup (root p) (memory s)) as [c|] eqn:F; [|one_step F].
  destruct (current p c) eqn:C; one_step F.
Qed.
Lemma meets_acquire : forall ds, meets (acquire E' ds) (L.acquire ds).
Proof.
  intros ds s sigma k K. unfold acquire, L.acquire. destruct (serve E' (next s) 0 ds) as [e|] eqn:F.
  - eexists. split; [apply along_one; [cbn [step perform]; rewrite F; reflexivity | reflexivity | intros G; split; reflexivity]|].
    intros x (op & part & es & [H|[]] & S). injection H as <- <- <-. congruence.
  - eexists. split; [apply along_one; [cbn [step perform]; rewrite F; reflexivity | reflexivity | intros G; split; reflexivity]|].
    apply uncaused_one. exact F.
Qed.

(* ------------------------------------------------------------------------ *)
(* The operations the members are made of.                                   *)
Create HintDb meeting.
Local Hint Resolve meets_ret meets_undefined meets_throw meets_load meets_store meets_part meets_acquire : meeting.
Local Ltac meet_step :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- meets (chain _ _) (L.sequel _ _) => apply meets_sequel
  | |- meets (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x
  | |- _ => solve [eauto 2 with meeting]
  end.
Local Ltac meet := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with meeting] | meet_step]).

Lemma meets_given : forall A op (o : option A), meets (of_option o) (L.given op o).
Proof. intros A op o. unfold of_option, L.given. meet. Qed.
Lemma meets_read : forall r, meets (read r) (L.read r).
Proof. intros r. unfold read, L.read. meet. Qed.
Local Hint Resolve meets_given meets_read : meeting.
Lemma meets_copy : forall v, meets (copy E' v) (L.copy v).
Proof. intros v. unfold copy, L.copy. meet. Qed.
Local Hint Resolve meets_copy : meeting.
Lemma meets_obtain : forall r, meets (obtain E' r) (L.obtain r).
Proof. intros r. unfold obtain, L.obtain. meet. Qed.
Local Hint Resolve meets_obtain : meeting.
Lemma meets_initialize : forall la t v, meets (initialize E' la t v) (L.initialize la t v).
Proof. intros la t v. unfold initialize, L.initialize. meet. Qed.
Local Hint Resolve meets_initialize : meeting.
Lemma meets_into : forall la t r, meets (into E' la t r) (L.into la t r).
Proof. intros la t r. unfold into, L.into. meet. Qed.
Local Hint Resolve meets_into : meeting.
Lemma meets_subscript : forall r j, meets (subscript r j) (L.subscript r j).
Proof. intros r j. unfold subscript, L.subscript. meet. Qed.
Lemma meets_append : forall p row row', (forall t, meets (row t) (row' t)) -> meets (append E' p row) (L.append p row').
Proof. intros p row row' R. unfold append, L.append. meet; apply R. Qed.
(* The operations of a sequence the class has a member for, on a place. *)
Lemma meets_method : forall la m p args, In m [MSize; MClear; MPopBack; MReserve; MPushBack] ->
  meets (call_method E' la m (RLoc p) args) (L.call_method la m (RLoc p) args).
Proof.
  intros la m p args In'. cbn [In] in In'.
  repeat destruct In' as [<-|In']; [| | | | |destruct In'];
    destruct args as [|x [|y [|z args]]]; unfold call_method, L.call_method, located, L.located;
    try solve [eauto with meeting].
  - unfold observe, L.observe. meet.
  - meet.
  - meet.
  - meet.
  - apply meets_append. intros t. eauto with meeting.
Qed.

(* ------------------------------------------------------------------------ *)
(* The whole call: from the body under `Caller k` to what follows it.        *)
Definition back (d : drawing) (fs : list event) (d' : drawing) : Prop :=
  course_of d fs d' /\ fs <> [] /\
  forall G, led i G d -> exists G', led i G' d' /\ O.objects G' = O.objects G /\ O.grants G' = tl (O.grants G).
Definition comes_back (j : positive) (args : list rv) (s : state) (o : outcome state rv) : Prop := forall sigma k K,
  match o with
  | Returned t r => exists fs, back (sigma, Running (enter j args) (Caller k :: K) s) fs (sigma, Running (k r) K t) /\ uncaused fs
  | Raised t e => exists fs, back (sigma, Running (enter j args) (Caller k :: K) s) fs (sigma, Unwound e K t) /\
      forall x, caused E' fs x -> x = e
  | Undefined => exists fs, course_of (sigma, Running (enter j args) (Caller k :: K) s) fs (sigma, Stopped Undefined)
  | Terminated => False
  end.

Lemma back_after : forall d fs sigma x e y, along d fs (sigma, x) -> step E' enter open (sigma 0) x = Some (e, y) ->
  arranges x = false ->
  (forall G, O.objects (ghosted G x) = O.objects G /\ O.grants (ghosted G x) = tl (O.grants G)) ->
  back d (fs ++ [e]) (sigma, y).
Proof.
  intros d fs sigma x e y [C Gh] S Na Up. split; [|split].
  - exact (course_app _ _ _ _ _ _ _ _ _ _ _ C (course_one sigma x e y S Na)).
  - intros H. apply app_eq_nil in H as [_ H]. discriminate H.
  - intros G H. destruct (Gh G H) as (G' & H' & Ob & Gr). exists (ghosted G' x). destruct (Up G') as [Ob' Gr'].
    split; [exact (LedNext i G' (sigma, x) _ e (sigma, y) H' (step_here sigma x e y S Na))|]. split; congruence.
Qed.
Theorem meets_back : forall j args m (p : L.prog rv) s o, enter j args = p Return -> meets_at m p s -> m 0 s = Some o ->
  comes_back j args s o.
Proof.
  intros j args m p s o En M Ev sigma k K. specialize (M sigma Return (Caller k :: K)). rewrite Ev in M. rewrite En.
  destruct o as [t r|t e| |].
  - destruct M as (fs & M & U). exists (fs ++ [Action Control]).
    split; [|apply uncaused_app; [exact U | apply uncaused_one; exact I]].
    eapply back_after; [exact M | reflexivity | reflexivity | intros G; split; reflexivity].
  - destruct M as (fs & M & U). exists (fs ++ [Action Unwind]).
    split; [eapply back_after; [exact M | reflexivity | reflexivity | intros G; split; reflexivity]|].
    intros x C. destruct (caused_app _ _ _ C) as [H|H]; [exact (U x H)|].
    exfalso. revert H. apply uncaused_one. exact I.
  - destruct M as (fs & M & _). exists fs. exact M.
  - exact M.
Qed.

(* ------------------------------------------------------------------------ *)
(* What A runs for a member of the class. The marks of the kernel are looked
   at once, computed.                                                        *)
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation program := (NativeUnrSource.member_program kernel_layout kernel_tables kernel_marks).
Lemma entered_member : forall j mk args, Marks.mark_at kernel_marks j = Some mk -> enter j args = program j mk args Return.
Proof. intros j mk args H. rewrite same_entered. exact (NativeUnrRun.kernel_marked j mk args H). Qed.

(* The evaluator's operation for what a member does to a sequence. *)
Definition operation_of (d : deed) (p : place) : exec rv :=
  match d with
  | DDestroy => ret (RVal VUnit)
  | DSpan => v <- into E' kernel_layout RSpan (RLoc p) ; ret (RVal v)
  | DSize => call_method E' kernel_layout MSize (RLoc p) []
  | DClear => call_method E' kernel_layout MClear (RLoc p) []
  | DPop => call_method E' kernel_layout MPopBack (RLoc p) []
  | DIndex j => _ <- load p ; n <- read j ; subscript (RLoc p) n
  | DReserve n => call_method E' kernel_layout MReserve (RLoc p) [n]
  | DCopy q => call_method E' kernel_layout MPushBack (RLoc p) [RLoc q]
  | DMove v => call_method E' kernel_layout MPushBack (RLoc p) [RVal v]
  end.

(* A member of the table, with its role and what it takes. *)
Ltac each_mark H :=
  apply marked_in in H; unfold mark_table in H; cbn [In] in H;
  repeat (destruct H as [H|H]; [injection H as <- <- | ]); try contradiction H.
(* The program of a member on arguments whose forms are known. *)
Ltac program_known :=
  unfold NativeUnrSource.member_program; cbn [Marks.mark_role Marks.mark_class];
  try match goal with |- context [Marks.chosen ?M ?c ?r ?f] =>
        let x := eval vm_compute in (Marks.chosen M c r f) in
        replace (Marks.chosen M c r f) with x by (vm_compute; reflexivity) end;
  cbv beta iota delta [Pos.eqb];
  try match goal with |- context [NativeUnrSource.library_method ?la ?us ?m ?o ?a] =>
        let k := eval vm_compute in (NativeCxxParser.assoc m NativeCxxSemantics.library_methods) in
        lazymatch k with
        | Some ?k => change (NativeUnrSource.library_method la us m o a) with (L.call_method la k o a)
        | None => change (NativeUnrSource.library_method la us m o a) with (L.fault (A := rv) Library)
        end end.

Theorem deed_meets : forall j mk rest d p s, Marks.mark_at kernel_marks j = Some mk -> deed_of mk rest = Some d ->
  (exists t xs, fetch (memory s) p = Some (VVec t xs)) -> meets_at (operation_of d p) (program j mk (RLoc p :: rest)) s.
Proof.
  intros j mk rest d p s Mk D Vec.
  each_mark Mk; unfold deed_of in D; cbn [Marks.mark_role Marks.mark_takes] in D;
    destruct rest as [|x [|y rest]]; try discriminate D; cbn [String.eqb Ascii.eqb Bool.eqb] in D;
    try discriminate D; try (injection D as <-); cbn [operation_of].
  - program_known. apply meets_ret.
  - program_known. apply meets_method. cbn [In]. tauto.
  - program_known. apply meets_sequel; [apply meets_into | intros v; apply meets_ret].
  - program_known. unfold NativeUnrSource.index_any. apply meets_at_sequel; [apply meets_load|].
    intros t v Ld. destruct Vec as (u & xs & Vec). unfold load in Ld. rewrite Vec in Ld. injection Ld as <- <-.
    apply meets_sequel; [apply meets_read | intros n; apply meets_subscript].
  - destruct x; program_known; apply meets_method; cbn [In]; tauto.
  - destruct x as [v|q|q]; try discriminate D. injection D as <-. cbn [operation_of].
    program_known. apply meets_method. cbn [In]. tauto.
  - destruct x as [v|q|q]; try discriminate D. injection D as <-. cbn [operation_of].
    program_known. apply meets_method. cbn [In]. tauto.
  - program_known. apply meets_method. cbn [In]. tauto.
  - program_known. apply meets_method. cbn [In]. tauto.
Qed.
(* So a member call on a sequence goes in A as the evaluator's operation. *)
Theorem deed_back : forall j mk rest d p s o, Marks.mark_at kernel_marks j = Some mk -> deed_of mk rest = Some d ->
  (exists t xs, fetch (memory s) p = Some (VVec t xs)) -> operation_of d p 0 s = Some o ->
  comes_back j (RLoc p :: rest) s o.
Proof.
  intros j mk rest d p s o Mk D Vec Ev.
  exact (meets_back j _ _ _ s o (entered_member j mk _ Mk) (deed_meets j mk rest d p s Mk D Vec) Ev).
Qed.
Theorem constructor_back : forall j mk p s, Marks.mark_at kernel_marks j = Some mk -> Marks.mark_role mk = Marks.Constructs ->
  comes_back j [RLoc p] s (Returned s (RVal VUnit)).
Proof.
  intros j mk p s Mk R.
  refine (meets_back j _ (ret (RVal VUnit)) _ s _ (entered_member j mk _ Mk) _ eq_refl).
  unfold NativeUnrSource.member_program. rewrite R. apply meets_ret.
Qed.

(* ------------------------------------------------------------------------ *)
(* Where the class gives client code nothing, A is lost or it strays.        *)
Definition amissed (d : drawing) : Prop := exists fs d', course_of d fs d' /\
  (lost d' \/ exists G, led i G d' /\ wayward (environment i) G (snd d')).
Lemma amissed_step : forall sigma x e y, step E' enter open (sigma 0) x = Some (e, y) -> arranges x = false ->
  amissed (sigma, y) -> amissed (sigma, x).
Proof.
  intros sigma x e y S Na (fs & d' & C & Bad). exists (e :: fs), d'. split; [|exact Bad].
  exact (course_app _ _ _ _ _ _ _ _ _ _ _ (course_one sigma x e y S Na) C).
Qed.
Lemma amissed_stuck : forall sigma op K s, amissed (sigma, Running (Stuck op) K s).
Proof.
  intros sigma op K s. eapply amissed_step; [reflexivity | reflexivity|]. exists [], (sigma, Stopped Undefined).
  split; [constructor | left; left; reflexivity].
Qed.
(* The whole place of an object cell read without its grant. *)
Lemma amissed_load : forall G sigma p k K s, led i G (sigma, Running (Load p k) K s) -> object_place G p ->
  O.grant G <> Some (root p) -> amissed (sigma, Running (Load p k) K s).
Proof.
  intros G sigma p k K s Le [Wh Ob] Gr. exists [], (sigma, Running (Load p k) K s). split; [constructor|]. right.
  exists G. split; [exact Le|]. apply WayAstray, O.AstrayLoad. exact (conj Wh (conj Ob Gr)).
Qed.
(* A command that has no meaning, or begins by reading p, perhaps after one
   read of another place. *)
Definition strands (p : place) (c : command) : Prop :=
  (exists op, c = Stuck op) \/ (exists k, c = Load p k) \/
  exists q k, c = Load q k /\ forall v, (exists op, k v = Stuck op) \/ exists k', k v = Load p k'.
Lemma strands_amissed : forall G sigma p c K s, led i G (sigma, Running c K s) -> object_place G p ->
  O.grant G <> Some (root p) -> strands p c -> amissed (sigma, Running c K s).
Proof.
  intros G sigma p c K s Le Ob Gr [[op ->]|[[k ->]|(q & k & -> & Next)]].
  - apply amissed_stuck.
  - exact (amissed_load G sigma p k K s Le Ob Gr).
  - destruct (step E' enter open (sigma 0) (Running (Load q k) K s)) as [[e y]|] eqn:S; [|discriminate S].
    apply (amissed_step sigma _ e y S eq_refl).
    pose proof (LedNext i G (sigma, Running (Load q k) K s) _ e (sigma, y) Le (step_here sigma _ e y S eq_refl)) as Le'.
    cbn [step perform] in S.
    destruct (fetch (memory s) q) as [v|]; [destruct v|]; injection S as <- <-;
      try (exists [], (sigma, Stopped Undefined); split; [constructor | left; left; reflexivity]);
      match goal with |- amissed (sigma, Running (k ?v) K s) => destruct (Next v) as [[op Eq]|[k' Eq]]; rewrite Eq in * end;
      first [apply amissed_stuck | exact (amissed_load _ sigma p k' K s Le' Ob Gr)].
Qed.

Lemma object_held : forall own G p, (forall a, own a = true -> In a (O.objects G)) -> whole own p = true -> object_place G p.
Proof.
  intros own G p Held W. unfold whole in W. apply andb_prop in W as [Ow Wh]. split; [|exact (Held _ Ow)].
  unfold O.whole. destruct (NativeCxxValue.path p); [reflexivity | discriminate Wh].
Qed.
(* The step into the body of a member. The grant is the object's cell, or none
   where the object is given up. *)
Lemma entered_led : forall G sigma j args k K s, led i G (sigma, Running (Invoke j args k) K s) ->
  Marks.mark_begins kernel_marks j = false ->
  exists G', led i G' (sigma, Running (enter j args) (Caller k :: K) s) /\ O.objects G' = O.objects G /\
    O.grants G' = ((if Marks.mark_member kernel_marks j then O.receiver args else None), O.Shared) :: O.grants G.
Proof.
  intros G sigma j args k K s Le Nb. exists (ghosted G (Running (Invoke j args k) K s)). split.
  - exact (LedNext i G _ _ (Action Control) (sigma, Running (enter j args) (Caller k :: K) s) Le
             (step_here sigma (Running (Invoke j args k) K s) _ _ eq_refl eq_refl)).
  - unfold ghosted, O.after. rewrite Nb. split; reflexivity.
Qed.
Lemma marked_role : forall j mk, Marks.mark_at kernel_marks j = Some mk ->
  Marks.mark_begins kernel_marks j = Marks.role_eqb (Marks.mark_role mk) Marks.Constructs /\
  Marks.mark_member kernel_marks j = negb (Marks.role_eqb (Marks.mark_role mk) Marks.Constructs).
Proof. intros j mk H. unfold Marks.mark_begins, Marks.mark_member. rewrite H. split; reflexivity. Qed.

(* The programs of a member where `deed_of` names nothing. *)
Lemma lacking_program : forall j mk rest p, Marks.mark_at kernel_marks j = Some mk -> Marks.mark_role mk <> Marks.Constructs ->
  deed_of mk rest = None ->
  (exists op, program j mk (RLoc p :: rest) Return = Stuck op) \/
  (Marks.mark_role mk = Marks.Method "push_back" /\ exists q, rest = [RMove q]).
Proof.
  intros j mk rest p Mk Nc D.
  each_mark Mk; try (exfalso; apply Nc; reflexivity); clear Nc; unfold deed_of in D; cbn [Marks.mark_role Marks.mark_takes] in D;
    destruct rest as [|x [|y [|z rest]]]; cbn [String.eqb Ascii.eqb Bool.eqb] in D; try discriminate D;
    try (destruct x as [v|q|q]); try discriminate D; try (right; split; [reflexivity | exists q; reflexivity]);
    left; try (destruct y); program_known; eexists; reflexivity.
Qed.
Lemma given_up_program : forall j mk rest p, Marks.mark_at kernel_marks j = Some mk -> Marks.mark_role mk <> Marks.Constructs ->
  strands p (program j mk (RMove p :: rest) Return).
Proof.
  intros j mk rest p Mk Nc.
  each_mark Mk; try (exfalso; apply Nc; reflexivity); clear Nc;
    destruct rest as [|x [|y [|z rest]]]; try (destruct x as [v|q|q]); try (destruct y); program_known;
    first [ left; eexists; reflexivity
          | right; left; eexists; reflexivity
          | right; right; do 2 eexists; split; [reflexivity | intros u; right; eexists; reflexivity] ].
Qed.

Theorem lacking_amiss : forall own G sigma j args k K s, join own j args = JLacking ->
  (forall a, own a = true -> In a (O.objects G)) -> led i G (sigma, Running (Invoke j args k) K s) ->
  amissed (sigma, Running (Invoke j args k) K s).
Proof.
  intros own G sigma j args k K s J Held Le. unfold join in J.
  destruct (Marks.mark_at kernel_marks j) as [mk|] eqn:Mk; [|discriminate J].
  destruct (marked_role j mk Mk) as [Be Me].
  assert (Here : wayward (environment i) G (Running (Invoke j args k) K s) -> amissed (sigma, Running (Invoke j args k) K s)).
  { intros W. exists [], (sigma, Running (Invoke j args k) K s). split; [constructor|]. right. exists G. split; [exact Le | exact W]. }
  assert (Cs : Marks.mark_role mk = Marks.Constructs \/ Marks.mark_role mk <> Marks.Constructs)
    by (destruct (Marks.mark_role mk); (left; reflexivity) || (right; discriminate)).
  destruct Cs as [Cs|Nc].
  - rewrite Cs in J, Be. apply Here, WayAstray, O.AstrayInvoke; [exact Be|]. intros (p & -> & Wh & Out).
    apply O.wholeb_whole in Wh. rewrite Wh in J. destruct (own (root p)) eqn:Ow; [exact (Out (Held _ Ow)) | discriminate J].
  - assert (Be' : Marks.mark_begins kernel_marks j = false) by (rewrite Be; destruct (Marks.mark_role mk); try reflexivity; contradiction Nc; reflexivity).
    assert (Me' : Marks.mark_member kernel_marks j = true) by (rewrite Me; destruct (Marks.mark_role mk); try reflexivity; contradiction Nc; reflexivity).
    destruct (entered_led G sigma j args k K s Le Be') as (G' & Le' & Ob & Gr). rewrite Me' in Gr.
    assert (Step : amissed (sigma, Running (enter j args) (Caller k :: K) s) -> amissed (sigma, Running (Invoke j args k) K s)).
    { exact (amissed_step sigma (Running (Invoke j args k) K s) (Action Control) (Running (enter j args) (Caller k :: K) s) eq_refl eq_refl). }
    assert (J' : match args with
                 | RLoc p :: rest => if whole own p then match deed_of mk rest with
                     | Some d => if fair own d then JMember else JLacking | None => JLacking end else JOutside
                 | RMove p :: _ => if whole own p then JLacking else JOutside
                 | _ => JOutside end = JLacking)
      by (destruct (Marks.mark_role mk); try exact J; contradiction Nc; reflexivity).
    clear J. destruct args as [|[v|p|p] rest]; try discriminate J'; destruct (whole own p) eqn:Wh; try discriminate J'.
    + pose proof (object_held own G p Held Wh) as Op.
      destruct (deed_of mk rest) as [d|] eqn:D.
      * destruct d; cbn [fair] in J'; try discriminate J'. destruct (whole own p0) eqn:Wq; [|discriminate J'].
        assert (Is : Marks.mark_role mk = Marks.Method "push_back" /\ rest = [RLoc p0]).
        { clear - Mk D. each_mark Mk; unfold deed_of in D; cbn [Marks.mark_role Marks.mark_takes] in D;
            destruct rest as [|x [|y rest]]; cbn [String.eqb Ascii.eqb Bool.eqb] in D; try discriminate D;
            destruct x; try discriminate D; injection D as <-; split; reflexivity. }
        destruct Is as [Ro ->]. exact (Here (WayPushed (environment i) G j mk p p0 k K s Mk Ro Op (object_held own G p0 Held Wq))).
      * destruct (lacking_program j mk rest p Mk Nc D) as [[op Eq]|[Ro [q ->]]].
        -- apply Step. rewrite (entered_member j mk _ Mk), Eq. apply amissed_stuck.
        -- exact (Here (WayMoved (environment i) G j mk p q k K s Mk Ro Op)).
    + pose proof (object_held own G p Held Wh) as [Wp Op]. apply Step.
      refine (strands_amissed G' sigma p _ _ s Le' _ _ _).
      * split; [exact Wp | rewrite Ob; exact Op].
      * unfold O.grant, O.grant_of. rewrite Gr. discriminate.
      * rewrite (entered_member j mk _ Mk). exact (given_up_program j mk rest p Mk Nc).
Qed.
End Calls.
