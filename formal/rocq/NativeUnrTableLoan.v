From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeKernelOrderedTable
  NativeUnrTableAgreement NativeUnrTableTree NativeUnrTableStored NativeUnrTableMachine NativeUnrTableProjection NativeUnrTableQuestions
  NativeUnrTableMembers NativeUnrTableSites NativeUnrTableSubtractCalls NativeUnrTableClientPath
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableRangeSteps NativeUnrSpecialSource NativeUnrTableResident NativeUnrTableSubtractReference.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrRun NativeCxxFrames.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module B := NativeUnrBufferEndpoint.
Module H := NativeUnrBufferHost.

(* A receiver can be a field of an expression or a complete object.
   While a subscript result is borrowed, the next client store writes
   through the stamped row into the receiver's actual mapped object.
   The client step checks the generation. The node identity comes from
   the tree still in the slot, not a reconstruction from the client map. *)
Definition write_through (s : site) (p : place) (v : value) : option site :=
  match version p, skipn (List.length (NativeCxxValue.path (receiver s))) (NativeCxxValue.path p) with
  | Some g, [PRow j; PField _] =>
    if same_place (referenced_term (receiver s) g j) p then
      let B := node_store s in
      match read_table (memory B) (slot s) with
      | Some t =>
        match nth_error (cells t) j with
        | Some n =>
          let h := HStore (State [] 0) (local_store s) B (call_number s) (claim_number s) in
          match spot_assign false h (mapped_spot n) v with
          | Some out => Some (stored_at (receiver s) (slot s) out)
          | None => None end
        | None => None end
      | None => None end
    else None
  | _,_ => None
  end.

Definition loan_site p cq A h := Site p cq A (blocks h) (operation h) (asked h).

Lemma write_through_exact : forall p cq A full gq t j n g v updated,
  table_in (memory (blocks full)) cq gq t ->
  nth_error (cells t) j = Some n ->
  spot_assign false full (mapped_spot n) v = Some updated ->
  write_through (loan_site p cq A full) (referenced_term p g j) v =
    Some (loan_site p cq A updated).
Proof.
  intros * Table Slot Put.
  unfold write_through. cbn [loan_site receiver].
  assert (Path : NativeCxxValue.path (referenced_term p g j) =
    NativeCxxValue.path p ++ [PRow j;PField s_second]).
  { unfold referenced_term,NativeCxxValue.member,row_at,stamped. cbn [NativeCxxValue.path].
    now rewrite <- app_assoc. }
  rewrite Path,skipn_app,skipn_all,Nat.sub_diag.
  change (version (referenced_term p g j)) with (Some g). cbn [skipn app].
  rewrite (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl). cbn [loan_site node_store slot].
  rewrite (read_table_exact _ _ _ _ Table). cbn beta iota. rewrite Slot.
  cbn [mapped_spot spot_assign blocks] in Put |- *.
  match type of Put with context [match ?r with Some _ => _ | None => _ end] =>
    destruct r; [|discriminate] end.
  injection Put as <-. reflexivity.
Qed.

Definition delivered (armed : bool) (x : segment) :=
  match x with
  | AtClient _ p => match snd (snd p) with H.PRunning _ _ _ _ => armed | _ => false end
  | _ => armed end.

Definition forward (armed : bool) (step : option (event * segment)) :=
  match step with
  | Some (e,x) => Some (e,(delivered armed x,x))
  | None => None end.

Definition loan_step (state : bool * segment) :=
  let '(armed,x) := state in
  match x with
  | AtClient s p =>
    if at_table p then forward (subscript p) (segment_step (AtSite s p))
    else match B.stepP p with
         | Some (e,q) =>
           match armed,e with
           | true, ChangeCell false d v =>
             match write_through s d v with
             | Some t => Some (e,(false,AtClient t q))
             | None => None end
           | _,_ => Some (e,(armed,AtClient s q))
           end
         | None => None end
  | _ => forward armed (segment_step x)
  end.

Local Abbreviation runs := (walk (bool * segment)%type event loan_step).

Lemma loan_client : forall s p es q,
  walk B.point event non_table_step p es q ->
  runs (false,AtClient s p) es (false,AtClient s q).
Proof.
  intros * Run. induction Run as [x|x e y fs z Step Rest IH];[constructor|].
  destruct (non_table_step_exact _ _ _ Step) as [Outside Next].
  econstructor;[cbn [loan_step];rewrite Outside,Next;reflexivity|exact IH].
Qed.

Lemma loan_text : forall x es y, walk segment event segment_step x es y ->
  forall b, runs (delivered b x,x) es (delivered b y,y).
Proof.
  intros * Run. induction Run as [x|x e y fs z Step Rest IH];intro b;[constructor|].
  eapply Move;[|exact (IH b)]. destruct x;[| |discriminate];
    unfold loan_step; cbn [delivered]; now rewrite Step.
Qed.

Lemma loan_member : forall s p es t q,
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  runs (false,AtClient s p) es (delivered (subscript p) (AtClient t q),AtClient t q).
Proof.
  intros * Run. inversion Run as [|? e y tail ? Step Rest]; subst.
  eapply Move;[|exact (loan_text _ _ _ Rest (subscript p))].
  assert (Member : at_table p = true).
  { cbn [segment_step] in Step. unfold launch_site in Step.
    destruct (dispatch_site s p) as [[w x]|] eqn:Dispatch;[|discriminate Step].
    exact (dispatch_is_marked _ _ _ _ Dispatch). }
  cbn [loan_step]. now rewrite Member,Step.
Qed.

Lemma loan_join : forall x es y fs z, runs x es y -> runs y fs z -> runs x (es ++ fs) z.
Proof.
  intros * Run Tail. induction Run; [exact Tail|econstructor; eauto].
Qed.

Lemma loan_store : forall s t p es q d v,
  walk B.point event non_table_step p es q ->
  effects es = [ChangeCell false d v] -> write_through s d v = Some t ->
  runs (true,AtClient s p) es (false,AtClient t q).
Proof.
  intros * Run. induction Run as [x|x e y fs z Step Rest IH];[discriminate|].
  intros Only Put.
  destruct (non_table_step_exact _ _ _ Step) as [Outside Next].
  destruct e; try discriminate Only;
    try solve [eapply Move; [|exact (IH Only Put)];cbn [loan_step]; now rewrite Outside,Next].
  cbn [effects flat_map observed write_event] in Only. inversion Only; subst.
  eapply Move;[|exact (loan_client _ _ _ _ Rest)].
  cbn [loan_step]. now rewrite Outside,Next,Put.
Qed.

(* Both addition and subtraction expose a loan run ending in a
   discharged reference. At any prefix still carrying that reference,
   an actual store by the client has a corresponding physical write. *)
Lemma loan_write_valid : forall x es z, runs x es (false,z) ->
  forall prefix s p l v q,
  runs x prefix (true,AtClient s p) -> List.length prefix <= List.length es ->
  at_table p = false -> B.stepP p = Some (ChangeCell false l v,q) ->
  exists t, write_through s l v = Some t.
Proof.
  intros x es z Run. remember (false,z) as dest eqn:End.
  induction Run as [x|x e y es dest One Tail IH].
  - intros pre s p l v q Steps Bound. destruct pre;[inversion Steps;subst;discriminate|inversion Bound].
  - intros pre s p l v q Steps Bound Off Write. inversion Steps as [|? f a fs ? Move Rest];subst.
    + cbn [loan_step] in One. rewrite Off,Write in One.
      destruct (write_through s l v) as [t|];[now exists t|discriminate].
    + rewrite One in Move. injection Move as <- <-.
      exact (IH eq_refl fs s p l v q Rest (le_S_n _ _ Bound) Off Write).
Qed.
