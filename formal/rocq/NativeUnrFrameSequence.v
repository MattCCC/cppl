(* The names needed on a routed execution are obtained from its actual
   states. Reuse one bank and the same two address maps for the walk. *)
From Stdlib Require Import List Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeX86Wide NativeX86Linear NativeUnrTarget
  NativeUnrAdaptive NativeUnrBufferMachine NativeUnrTableRouting.
From CppL Require NativeUnrFrameImages NativeUnrFrameAddresses NativeUnrFrameBank
  NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope list_scope.

Module Q := NativeUnrTableRouting.
Module D := NativeUnrFrameAddresses.
Module I := NativeUnrFrameImages.
Module K := NativeUnrFrameBank.
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation raw p := (snd (snd (p : B.point))).

Definition current_names p :=
  match raw p with
  | H.PRunning _ _ own h | H.PUnwound _ _ own h =>
    filter own (map fst (memory (client h)))
  | _ => [] end.

Definition seen x es a :=
  exists fs gs y, es = fs ++ gs /\ walks x fs y /\ In a (current_names (D.project y)).
Definition roster x es names :=
  NoDup names /\ forall a, In a names <-> seen x es a.

Local Lemma first : forall x es a, In a (current_names (D.project x)) -> seen x es a.
Proof. intros * Used. exists [],es,x. split; [reflexivity|]. split; [constructor|exact Used]. Qed.

Local Lemma later : forall x e y es a, Q.stepP x = Some (e,y) ->
  seen x (e :: es) a <-> In a (current_names (D.project x)) \/ seen y es a.
Proof.
  intros * Step. split.
  - intros (fs & gs & z & Cut & Run & Used).
    inversion Run as [|? j w vs ? Next Tail]; subst; [now left|right].
    injection Cut as <- ->. rewrite Step in Next. injection Next as <-.
    exists vs,gs,z. now split.
  - intros [Now|(fs & gs & z & -> & Run & Used)]; [now apply first|].
    exists (e :: fs),gs,z. split; [reflexivity|]. split; [econstructor; eassumption|exact Used].
Qed.

Lemma collect : forall x es y, walks x es y -> exists names, roster x es names.
Proof.
  intros x es y Run. induction Run as [x|x e y es z Step Tail (names & _ & Found)].
  - exists (nodup Nat.eq_dec (current_names (D.project x))). split; [apply NoDup_nodup|].
    intro a. rewrite nodup_In. split; [apply first|].
    intros (fs & gs & y & Cut & Prefix & Used).
    destruct fs; [inversion Prefix; subst; assumption|discriminate].
  - exists (nodup Nat.eq_dec (current_names (D.project x) ++ names)).
    split; [apply NoDup_nodup|]. intro a.
    rewrite nodup_In,in_app_iff,Found. symmetry. exact (later _ _ _ _ _ Step).
Qed.

Definition update names addr bs f p m n :=
  match raw p with
  | H.PRunning _ _ own h | H.PUnwound _ _ own h =>
      (forall a cl, lookup a (memory (client h)) = Some cl -> own a = true -> In a names) /\
      K.simultaneous bs f (fst p) own h names addr m n
  | _ => n = m end.

Local Lemma install : forall names addr bs f p m,
  NoDup names -> K.locations bs names addr -> I.display bs f p ->
  (forall a, In a (current_names p) -> In a names) -> data_words m ->
  exists n, update names addr bs f p m n /\ data_words n.
Proof.
  intros names addr bs f [E [tau p]] m Unique Given Images Cover Words.
  destruct p as [cmd K own h|ex K own h| |]; try (exists m; exact (conj eq_refl Words)).
  all: destruct (K.assemble bs f E own h names addr m Images Unique Given Words) as (n & All);
    exists n; split; [split; [|exact All]|exact (proj1 All)].
  all: intros a cl Read Own; apply Cover; apply filter_In; split; [|exact Own];
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read)).
Qed.

Inductive sequence names addr bs f :
  Q.point -> list event -> Q.point -> bank -> bank -> Prop :=
| Last : forall x m n, update names addr bs f (D.project x) m n ->
    sequence names addr bs f x [] x m n
| Next : forall x e y es z m n u,
    update names addr bs f (D.project x) m n -> Q.stepP x = Some (e,y) ->
    sequence names addr bs f y es z n u -> sequence names addr bs f x (e :: es) z m u.

Lemma realise : forall names addr bs f x es z,
  NoDup names -> K.locations bs names addr -> walks x es z ->
  (forall a, seen x es a -> In a names) -> I.realised bs f x es ->
  forall m, data_words m -> exists n, sequence names addr bs f x es z m n /\ data_words n.
Proof.
  intros names addr bs f x es z Unique Places Run.
  induction Run as [x|x e y es z Step Tail IH]; intros Cover [Layout Images] m Words.
  - destruct (install _ _ _ _ _ _ Unique Places (proj2 (proj2 (Images [] [] x eq_refl (Stay _ _ _ _))))
      (fun a Used => Cover a (first _ _ _ Used)) Words) as (n & Write & Good).
    exists n. split; [now constructor|exact Good].
  - destruct (install _ _ _ _ _ _ Unique Places (proj2 (proj2 (Images [] (e :: es) x eq_refl (Stay _ _ _ _))))
      (fun a Used => Cover a (first _ _ _ Used)) Words) as (n & Write & Good).
    assert (Rest : I.realised bs f y es).
    { split; intros fs gs w Cut Pre.
      - refine (Layout (e :: fs) gs w _ _); [now rewrite Cut|econstructor; eassumption].
      - refine (Images (e :: fs) gs w _ _); [now rewrite Cut|econstructor; eassumption]. }
    destruct (IH (fun a Used => Cover a (proj2 (later _ _ _ _ _ Step) (or_intror Used))) Rest _ Good)
      as (u & Built & End).
    exists u. split; [econstructor; eassumption|exact End].
Qed.
