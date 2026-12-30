From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableStored NativeUnrTableOrigin NativeUnrTableOwnership
  NativeUnrTableBufferFrame NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAgreement
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableRequests NativeUnrTableRevisit.
From CppL Require NativeCxxLogic NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableRegistrationInput
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationHost NativeUnrTableSites
  NativeUnrTableSubtractReference NativeUnrTableSubtractText NativeUnrTableInitialBuilder
  NativeUnrTableConstraintReturn NativeUnrTableArguments NativeUnrTableCacheMiss.
From CppL Require Import NativeUnrTableAddressPath NativeUnrBufferJoin NativeUnrBufferStoreSites
  NativeUnrTableBuilderFrame NativeUnrTableSumCalls NativeUnrTableBirth.
From CppL Require NativeCxxHeapLogic NativeUnrBufferEvidence NativeUnrTableBuilder NativeUnrOpaque
  NativeUnrTableCacheTag NativeUnrTableCombination.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
From CppL Require Import NativeUnrTableExpressionFrame NativeUnrTableSave NativeUnrTableCopiedRows
  NativeUnrTablePickedHost NativeUnrTableSearch NativeUnrTableLogic.
From CppL Require NativeUnrTablePosted.
Local Abbreviation body := (walk segment event segment_step).

Definition after_literal i init es z a :=
  exists prefix entry suffix tau own h K key d k,
    let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    calling (snd entry) = Some first /\ literal_birth i init prefix entry tau own h cmd K d /\
    literal_frame i a tau own h K key d k /\
    ((prior_tree i init prefix d /\ previous_write i init prefix) \/
     known_read i init (List.length es) (fst (fst entry)) (src own h) (terms (S d)) /\
     saving_value i init (List.length es) (fst (fst entry)) (src own h) cmd /\
     exists e rest s fs y post site back num,
       suffix = e :: rest /\ locate (fst (fst entry)) first = Some s /\
       suffix = fs ++ post /\ runs entry fs y /\ runs y post z /\
       body (AtSite s first) fs (AtClient site back) /\
       snd y = (A.outside false site back,num) /\ fst (fst y) = save (fst (fst entry)) site /\
       client_ending back).

Lemma literal_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  literal_request i init es z a ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ after_literal i init es z a.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End
    (prefix & entry & suffix & tau & own & h & K & key & d & k & Cut & Beg & Tail & Call & Birth & Frame & Saving).
  assert (Len : List.length prefix <= List.length es) by (rewrite Cut,length_app;lia).
  destruct (literal_history _ _ _ Ready Ow Fit Earlier prefix entry tau own h
    (save_call a key (S d) k) K d Len Call Birth) as [Pending|Known].
  - right. exists prefix,entry,suffix,tau,own,h,K,key,d,k.
    split;[exact Cut|]. split;[exact Beg|]. split;[exact Tail|]. split;[exact Call|]. split;[exact Birth|].
    split;[exact Frame|].
    left. split;[exact Pending|].
    destruct Pending as (pre & post & data & site & picks & owner & live & F & bind & Split & Start & _ & Debt).
    rewrite Split. apply write_prefix.
    destruct (reads_from_launch _ _ _ Ready Ow Fit Earlier Prior _ _ _ Start
      ltac:(rewrite Split,length_app in Len;lia) (ex_intro _ site eq_refl)) as [Write|[[_ Empty] _]].
    + exact Write.
    + exfalso. exact (Debt Empty).
  - specialize (Saving (or_introl Known)). destruct suffix as [|e rest].
    + assert (Same : entry = z) by (inversion Tail;reflexivity). subst entry.
      rewrite End in Call. injection Call as -> -> -> -> ->. left. right. right. left. exact Saving.
    + destruct (member_until _ _ _ _ _ _ Tail Call End) as
        (s & fs & y & post & site & back & num & Found & Parts & Head & Rest & Text & Back & Save & Ended & _).
      right. exists prefix,entry,(e::rest),tau,own,h,K,key,d,k.
      split;[exact Cut|]. split;[exact Beg|]. split;[exact Tail|]. split;[exact Call|]. split;[exact Birth|].
      split;[exact Frame|]. right. split;[exact Known|]. split;[exact Saving|].
      exists e,rest,s,fs,y,post,site,back,num. split;[reflexivity|]. split;[exact Found|].
      split;[exact Parts|]. split;[exact Head|]. split;[exact Rest|].
      assert (Free : NativeUnrTableLoan.delivered false (AtClient site back) = false)
        by (unfold NativeUnrTableLoan.delivered;destruct (snd (snd back));reflexivity).
      change (snd y = (A.outside (NativeUnrTableLoan.delivered false (AtClient site back)) site back,num)) in Back.
      rewrite Free in Back.
      exact (conj Text (conj Back (conj Save Ended))).
Qed.
