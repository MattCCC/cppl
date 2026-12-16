(* describe(const ProofTerm&) of kernel/src/proof.cpp, run from its source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface
  NativeKernelDescriptions NativeKernelContext.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/proof.cpp" name nth) (only parsing).

(* The loop over the facts of a linear arithmetic step keeps the index and
   the text so far. *)
Ltac facts_loop fs :=
  lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?x, Cell ?g (VInt (KU 64) _)) :: (?t, Cell _ (VStr _)) :: ?R) ?k) =>
    eapply (wp_repeat (fun v s => exists i text g' k', v = List.length fs - i /\ i <= List.length fs /\ k <= k' /\
      s = State ((x, Cell g (VInt (KU 64) (Z.of_nat i))) :: (t, Cell g' (VStr text)) :: R) k') _ _ _ _ _ (List.length fs));
    [ exists 0; do 3 eexists; split; [lia|]; split; [lia|]; split; [|reflexivity]; lia
    | let v := fresh "v" in let s := fresh "s" in let i := fresh "i" in let text := fresh "text" in let g' := fresh "g" in let k' := fresh "k" in
      let Hi := fresh "Hi" in let Hk := fresh "Hk" in
      intros v s (i & text & g' & k' & -> & Hi & Hk & ->); crun;
      try some_text_tac;
      try (exfalso; rewrite ?length_map in *; lia);
      try (let P0 := fresh "P" in let e0 := fresh "e" in let Ei := fresh "Ei" in
           destruct (nth_error fs i) as [[P0 e0]|] eqn:Ei; [|apply nth_error_None in Ei; rewrite ?length_map in *; lia];
           rewrite ?Nat2Z.id;
           match goal with F : fetch ?M0 _ = Some _ |- wp (part _ (PIdx _)) _ _ _ =>
             eapply (wp_part_element M0); [fetch_tac | cbn [memory]; extends_tac | rewrite nth_error_map, Ei; reflexivity |] end;
           let q := fresh "q" in let Fq := fresh "Fq" in let Rq := fresh "Rq" in intros q Fq Rq; cbv beta;
           match goal with H : every _ fs |- _ => pose proof (every_nth _ _ _ _ _ H Ei) as (? & ?) end;
           crun; try some_text_tac;
           match goal with |- exists _, _ /\ exists _ _ _ _, _ /\ _ /\ _ /\ State _ ?k2 = _ =>
             exists (List.length fs - S i); split; [lia|]; eexists (S i), _, _, k2 end;
           split; [lia|]; split; [lia|]; split; [lia|]; repeat f_equal; lia) ]
  end.

(* The measure the description descends on: the number of nodes of the evidence. *)
Fixpoint evid_nodes (e : native_evid) : nat :=
  match e with
  | NERefl | NEHyp _ | NEFloat _ _ | NEInt _ _ => 1
  | NEAllI _ e | NEAllE _ e _ | NEImpI _ e | NEAndE _ e _ | NEOrI e _ | NEFalseE e | NEExI _ _ _ e => S (evid_nodes e)
  | NEImpE _ e1 e2 | NEEqE _ _ _ _ e1 e2 | NECond _ _ _ _ _ e1 e2 | NEAndI e1 e2 | NEInd _ e1 e2 | NEExE _ e1 e2 =>
      S (evid_nodes e1 + evid_nodes e2)
  | NEOrE _ e e1 e2 => S (evid_nodes e + evid_nodes e1 + evid_nodes e2)
  | NELin fs _ => S ((fix facts (fs : list (native_prop * native_evid)) : nat :=
                        match fs with [] => 0 | (_, f) :: fs => evid_nodes f + facts fs end) fs)
  end.
Lemma evid_nodes_fact : forall fs x i P e, nth_error fs i = Some (P, e) -> evid_nodes e < evid_nodes (NELin fs x).
Proof.
  intros fs x. cbn [evid_nodes]. induction fs as [|[Q f] fs IH]; intros [|i] P e H; cbn [nth_error] in H; try discriminate.
  - injection H as -> ->. lia.
  - specialize (IH i P e H). lia.
Qed.
Ltac evid_nodes_tac :=
  cbn [fst snd];
  first [ match goal with E : nth_error ?fs _ = Some (_, ?e), Z : evid_nodes (NELin ?fs ?x) < _ |- evid_nodes ?e < _ =>
            pose proof (evid_nodes_fact fs x _ _ _ E); lia end
        | cbn [evid_nodes] in *; lia ].
#[local] Hint Extern 2 (evid_nodes _ < _) => solve [evid_nodes_tac] : kernel_specs.

Lemma describe_evid_below : forall refuse jn a e M n, below n M -> gives M a (enc_evid e) -> fits_evid e -> evid_nodes e < jn ->
  pure (kernel refuse (here "describe" 0) [a]) M n some_text only_allocation.
Proof.
  intros refuse jn. induction jn as [|jn IH]; intros a e M n B A W Z; [lia|].
  enter. repeat bind. destruct e; known_members; shapes; texts.
  all: try some_text_tac.
  all: try (appending enc_type fits_type (fun (_ : nat) (_ : string) => True);
    [ exact Logic.I
    | intros j x q0 pre g1 m1 Kont Hj Fq Rx _ Ln _ Xq Next; texts; eapply Next; [exact Logic.I | lia]
    | intros post g1 m1 _ Ln; texts; some_text_tac ]).
  all: try facts_loop fs.
Qed.
Lemma describe_evid_spec : describes (here "describe" 0) enc_evid fits_evid.
Proof. intros refuse a e M n B A W. exact (describe_evid_below refuse _ a e M n B A W (Nat.lt_succ_diag_r _)). Qed.
Definition describe_evid_rule := rule describe_evid_spec.
#[export] Hint Resolve describe_evid_rule | 1 : kernel_specs.
