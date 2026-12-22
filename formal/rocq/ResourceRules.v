(* RFC 0031, MEM-018: structural resource-state transitions for the nine
   ghost operations in resource/src/check_steps.cpp.

   These transitions deliberately overapproximate successful native steps:
   logical bounds, term typing, freshness of versions and all proof-evidence
   discharges are NOT checked here.  The source checker checks those before
   accepting a step.  This file is NOT source-to-C++ execution refinement. *)
From Stdlib Require Import List.
From CppL Require Import Syntax Resource ResourcePermissionSound.
Import ListNotations.

Definition region_of (c : chunk) : region := fp_region (ch_fp c).

Definition with_chunks (s : rstate) (xs : list chunk) : rstate :=
  {| rs_chunks := xs; rs_releases := rs_releases s;
     rs_guarded := rs_guarded s; rs_provs := rs_provs s;
     rs_extents := rs_extents s; rs_null := rs_null s; rs_stored := rs_stored s |}.

Definition with_releases (s : rstate) (xs : list release) : rstate :=
  {| rs_chunks := rs_chunks s; rs_releases := xs;
     rs_guarded := rs_guarded s; rs_provs := rs_provs s;
     rs_extents := rs_extents s; rs_null := rs_null s; rs_stored := rs_stored s |}.

Definition with_guarded (s : rstate) (xs : list guarded) : rstate :=
  {| rs_chunks := rs_chunks s; rs_releases := rs_releases s;
     rs_guarded := xs; rs_provs := rs_provs s;
     rs_extents := rs_extents s; rs_null := rs_null s; rs_stored := rs_stored s |}.

Definition set_hi (c : chunk) (hi : term) : chunk :=
  {| ch_fp := {| fp_region := fp_region (ch_fp c);
                 fp_gen := fp_gen (ch_fp c);
                 fp_lo := fp_lo (ch_fp c); fp_hi := hi |};
     ch_perm := ch_perm c; ch_state := ch_state c;
     ch_version := ch_version c |}.

Definition set_lo (c : chunk) (lo : term) : chunk :=
  {| ch_fp := {| fp_region := fp_region (ch_fp c);
                 fp_gen := fp_gen (ch_fp c);
                 fp_lo := lo; fp_hi := fp_hi (ch_fp c) |};
     ch_perm := ch_perm c; ch_state := ch_state c;
     ch_version := ch_version c |}.

Definition joined_range (low high : chunk) (v : version) : chunk :=
  {| ch_fp := {| fp_region := fp_region (ch_fp low);
                 fp_gen := fp_gen (ch_fp low);
                 fp_lo := fp_lo (ch_fp low);
                 fp_hi := fp_hi (ch_fp high) |};
     ch_perm := ch_perm low; ch_state := ch_state low;
     ch_version := v |}.

Definition set_state (c : chunk) (st : ostate) : chunk :=
  {| ch_fp := ch_fp c; ch_perm := ch_perm c;
     ch_state := st; ch_version := ch_version c |}.

Definition set_version (c : chunk) (v : version) : chunk :=
  {| ch_fp := ch_fp c; ch_perm := ch_perm c;
     ch_state := ch_state c; ch_version := v |}.

(* Remove the earlier-indexed atom first in the specification's notation;
   the C++ routine removes the later index first, then the earlier, obtaining
   precisely the same retained atoms. Both indices must be distinct. *)
Inductive ghost_transition : ghost -> rstate -> rstate -> Prop :=
| GhostSplitRange : forall s pre c post boundary,
    rs_chunks s = pre ++ c :: post ->
    ghost_transition (GSplitRange (length pre) boundary) s
      (with_chunks s ((pre ++ post) ++ [set_hi c boundary; set_lo c boundary]))
| GhostJoinRange : forall s pre low middle high post v,
    rs_chunks s = pre ++ low :: middle ++ high :: post ->
    region_of low = region_of high ->
    fp_gen (ch_fp low) = fp_gen (ch_fp high) ->
    fp_hi (ch_fp low) = fp_lo (ch_fp high) ->
    ch_perm low = ch_perm high -> ch_state low = ch_state high ->
    ghost_transition (GJoinRange (length pre) (S (length pre + length middle)) v) s
      (with_chunks s ((pre ++ middle ++ post) ++ [joined_range low high v]))
| GhostJoinRangeReverse : forall s pre high middle low post v,
    rs_chunks s = pre ++ high :: middle ++ low :: post ->
    region_of low = region_of high ->
    fp_gen (ch_fp low) = fp_gen (ch_fp high) ->
    fp_hi (ch_fp low) = fp_lo (ch_fp high) ->
    ch_perm low = ch_perm high -> ch_state low = ch_state high ->
    ghost_transition (GJoinRange (S (length pre + length middle)) (length pre) v) s
      (with_chunks s ((pre ++ middle ++ post) ++ [joined_range low high v]))
| GhostSplitPermission : forall s pre c post left right,
    rs_chunks s = pre ++ c :: post ->
    split_chunk c = Some (left,right) ->
    ghost_transition (GSplitPerm (length pre)) s
      (with_chunks s ((pre ++ post) ++ [left;right]))
| GhostJoinPermission : forall s pre a middle b post joined,
    rs_chunks s = pre ++ a :: middle ++ b :: post ->
    ch_fp a = ch_fp b -> ch_state a = ch_state b ->
    ch_version a = ch_version b ->
    frac_sum (ch_perm a) (ch_perm b) = Some (ch_perm joined) ->
    joined = with_permission a (ch_perm joined) ->
    ghost_transition (GJoinPerm (length pre) (S (length pre + length middle))) s
      (with_chunks s ((pre ++ middle ++ post) ++ [joined]))
| GhostJoinPermissionReverse : forall s pre b middle a post joined,
    rs_chunks s = pre ++ b :: middle ++ a :: post ->
    ch_fp a = ch_fp b -> ch_state a = ch_state b ->
    ch_version a = ch_version b ->
    frac_sum (ch_perm a) (ch_perm b) = Some (ch_perm joined) ->
    joined = with_permission a (ch_perm joined) ->
    ghost_transition (GJoinPerm (S (length pre + length middle)) (length pre)) s
      (with_chunks s ((pre ++ middle ++ post) ++ [joined]))
| GhostForget : forall s pre c post,
    rs_chunks s = pre ++ c :: post ->
    ch_state c = Initialized ->
    ghost_transition (GForget (length pre)) s
      (with_chunks s ((pre ++ post) ++ [set_state c Indeterminate]))
| GhostDropChunk : forall s pre c post,
    rs_chunks s = pre ++ c :: post ->
    ghost_transition (GDropChunk (length pre)) s (with_chunks s (pre ++ post))
| GhostDropRelease : forall s pre t post,
    rs_releases s = pre ++ t :: post ->
    ghost_transition (GDropRelease (length pre)) s (with_releases s (pre ++ post))
| GhostDropGuarded : forall s pre g post,
    rs_guarded s = pre ++ g :: post ->
    ghost_transition (GDropGuarded (length pre)) s (with_guarded s (pre ++ post))
| GhostRevise : forall s pre c post v,
    rs_chunks s = pre ++ c :: post ->
    ghost_transition (GRevise (length pre) v) s
      (with_chunks s ((pre ++ post) ++ [set_version c v])).

Inductive ghost_trace : list ghost -> rstate -> rstate -> Prop :=
| GhostStop : forall s, ghost_trace [] s s
| GhostNext : forall op ops before middle after,
    ghost_transition op before middle ->
    ghost_trace ops middle after ->
    ghost_trace (op :: ops) before after.
