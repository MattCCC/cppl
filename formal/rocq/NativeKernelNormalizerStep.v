(* Route recursive normalization, preserving the caller's step cell
   when a nested operation returns or raises. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute
  NativeCxxPlatform NativeKernelNormalizationLeaves NativeKernelComparisonMoves
  NativeKernelExchangeOrder NativeKernelFloatSchedule NativeKernelNormalizerTargets.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition integer_dispatch_ok : dispatch -> Prop :=
  ltac:(let T := eval lazy beta delta [normalize_primitive_refines] in normalize_primitive_refines in
        let lifted := eval pattern kernel in T in
        lazymatch lifted with ?f _ => exact f end).
Definition float_dispatch_ok : dispatch -> Prop :=
  ltac:(let T := eval lazy beta delta [normalize_float_primitive_refines] in normalize_float_primitive_refines in
        let lifted := eval pattern kernel in T in
        lazymatch lifted with ?f _ => exact f end).

Ltac enter_normalizer_step :=
  lazymatch goal with
  | |- wp (normalizer_step ?E ?child ?ints ?floats ?args) ?Q ?X ?s =>
      let body := eval lazy beta iota zeta delta [normalizer_step normalizer_code] in
          (normalizer_step E child ints floats args) in
      let int_id := constr:(int_normal_id) in
      let float_id := constr:(primitive_float) in
      lazymatch body with
      | context [child _] => lazymatch body with
        | context [ints E int_id _] => lazymatch body with
          | context [floats E float_id _] => change (wp body Q X s)
          end
        end
      end
  end.

Ltac begin_normalizer :=
  intros pa pb pc q l z ds r L st M n B Fa Hds Fb Ht Fc HL HD Hdk Lq Hst Ra Rb Rc Hj;
  pose proof (proj2 Hdk) as Hz; pose proof HL as HL'; destruct HL' as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6);
  pose proof (B _ _ Lq) as Hqn;
  pose proof (fetch_root_below _ _ _ _ B Fa) as Hpa; pose proof (fetch_root_below _ _ _ _ B Fb) as Hpb;
  pose proof (fetch_root_below _ _ _ _ B Fc) as Hpc;
  pose proof (fetch_drop _ _ _ _ Fa Ra) as Fa'; pose proof (fetch_drop _ _ _ _ Fb Rb) as Fb';
  pose proof (fetch_drop _ _ _ _ Fc Rc) as Fc'; pose proof (extends_drop q M) as Xq; pose proof (below_drop _ q _ B) as Bq;
  clear Fa Fb Fc; enter_normalizer_step; known_members; numerals.

Ltac enter_child IH :=
  lazymatch goal with |- wp (?child [_; RLoc ?pb; _; _; _]) _ _ _ => reduce_place pb end;
  lazymatch goal with |- wp (?child [RLoc ?pa; RLoc ?pb; RLoc ?pc; RLoc (at_cell ?q); RVal (VInt ?l ?z)]) _ _ (State ?M ?k) =>
    eapply wp_mono;
    [ eapply (IH _ pa pb pc q l z _ _ _ _ M k);
      [ below_tac | fetch_tac | assumption | fetch_tac | first [assumption | eapply proj1; eassumption] | fetch_tac
      | assumption | assumption
      | eauto with kernel_specs | lookup_tac | first [assumption | unfold fits_word; apply Z.mod_pos_bound; lia] | assumption | cbn [root member at_cell] in *; first [congruence | lia]
      | assumption | rewrite ?Z.mod_small by lia; lia ]
    | let t := fresh "t" in let r := fresh "r" in let st := fresh "st" in let Hs := fresh "Hs" in let Lt := fresh "Lt" in
      let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(st & Hs & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt;
      settle_count; rebase
    | let t := fresh "t" in let r := fresh "e" in let st := fresh "st" in let Hs := fresh "Hs" in let Lt := fresh "Lt" in
      let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(st & Hs & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt;
      settle_count ]
  end.

Ltac normalizer_loop IH z :=
  let j := fresh "j" in let x := fresh "x" in let qe := fresh "qe" in let g := fresh "g" in let rest := fresh "rest" in
  let k := fresh "k" in let Ex := fresh "Ex" in let Fx := fresh "Fx" in let Rx := fresh "Rx" in let Re := fresh "Re" in
  let Lk := fresh "Lk" in let RD := fresh "RD" in let st := fresh "st" in let Hs := fresh "Hs" in
  intros j x qe g rest k Ex Fx Rx Re Lk RD (st & Hs & ->); settle_count; rebase; nrun;
  enter_child IH; next_depth z; nrun; try nfinish; try norm_next.

Ltac receive_integer H :=
  lazymatch goal with |- wp (?chosen _ _ [?a; ?b; RMove (at_cell ?p); ?d; RLoc (at_cell ?q)]) _ _ (State ?N ?k) =>
    repeat match goal with R : context [root (member _ _)] |- _ => progress cbn [root member] in R end;
    lazymatch N with context [(p, Cell _ (VVec _ (map enc_of_term ?ts)))] =>
    eapply wp_mono;
    [ eapply (H _ a b d _ _ _ ts _ _ _ p q N k);
      [ below_tac | gives_tac | gives_tac | split; [eassumption | gives_tac] | assumption | rewrite ?length_map; assumption
      | assumption | lia | lookup_tac | lookup_tac | first [assumption | unfold fits_word; apply Z.mod_pos_bound; lia] ]
    | let t := fresh "t" in let r := fresh "r" in let st := fresh "st" in let g := fresh "g" in let Hs := fresh "Hs" in
      let Lt := fresh "Lt" in let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(st & g & Hs & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt;
      rewrite ?update_head; settle_count; rebase
    | let t := fresh "t" in let r := fresh "e" in let st := fresh "st" in let g := fresh "g" in let Hs := fresh "Hs" in
      let Lt := fresh "Lt" in let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(st & g & Hs & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt;
      rewrite ?update_head; settle_count ] end
  end.
Ltac receive_float H :=
  lazymatch goal with |- wp (?chosen _ _ [?a; ?b; RMove (at_cell ?p)]) _ _ (State ?N ?k) =>
    repeat match goal with R : context [root (member _ _)] |- _ => progress cbn [root member] in R end;
    lazymatch N with context [(p, Cell _ (VVec _ (map enc_of_term ?ts)))] =>
    eapply wp_mono;
    [ eapply (H _ a b _ _ ts _ p N k);
      [ below_tac | gives_tac | gives_tac | assumption | rewrite ?length_map; assumption | assumption | lookup_tac ]
    | let t := fresh "t" in let r := fresh "r" in let g := fresh "g" in
      let Lt := fresh "Lt" in let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(g & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt; rewrite ?update_head
    | let t := fresh "t" in let r := fresh "e" in let g := fresh "g" in
      let Lt := fresh "Lt" in let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      let exit := fresh "exit" in
      intros t r [exit Y]; destruct (annotation_refused _ _ _ _) in exit;
      [ subst t | destruct exit as (g & Lt & Et); destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt; rewrite ?update_head ] ] end
  end.

Section OneStep.
Variables (E : platform) (child : normalizer) (ints floats : dispatch).

Lemma normalize_variable : forall j i, normalizer_at E (normalizer_step E child ints floats) (S j) (Var i).
Proof. intros j i. begin_normalizer. nrun. all: try nfinish. Qed.

Lemma normalize_literal : forall j w s v,
  normalizer_at E (normalizer_step E child ints floats) (S j) (Lit w s v).
Proof. intros j w s v. begin_normalizer. nrun. all: try nfinish. Qed.

Lemma normalize_bits : forall j F bb,
  normalizer_at E (normalizer_step E child ints floats) (S j) (FLit F bb).
Proof. intros j F bb. begin_normalizer. nrun. all: try nfinish. Qed.

Hypothesis integer_ok : integer_dispatch_ok ints.
Hypothesis float_ok : float_dispatch_ok floats.

Lemma normalize_integer : forall j o w s ts, normalizes_below E child j ->
  normalizer_at E (normalizer_step E child ints floats) (S j) (Prim o w s ts).
Proof.
  intros j o w s ts IH. begin_normalizer. nrun. all: try nfinish.
  all: try (norm_loop (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) q;
    [normalizer_loop IH z | norm_end]).
  all: try (receive_integer integer_ok; nrun).
  all: try (unfold fits_word in *; lia).
  all: try nfinish. all: try nnode.
Qed.

Lemma normalize_float : forall j o T ts, normalizes_below E child j ->
  normalizer_at E (normalizer_step E child ints floats) (S j) (FPrim o T ts).
Proof.
  intros j o T ts IH. begin_normalizer. nrun. all: try nfinish.
  all: try (norm_loop (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) q;
    [normalizer_loop IH z | norm_end]).
  all: try (receive_float float_ok; nrun).
  all: try (unfold fits_word in *; lia).
  all: try nfinish. all: try nnode.
Qed.
End OneStep.
