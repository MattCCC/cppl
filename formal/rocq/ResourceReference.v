(* The reference resource checker (SPEC.md 32.7, MEM-021; RFC 0031 MSP-035,
   MSP-036, MSP-049; TRUST.md TCB-RES-005).

   One record of a compile's resource check (compiler/driver/src/
   resource_capture.cpp) carries the logical evidence, the certificate the
   native checker (resource/src/check.cpp) was given and that checker's verdict.
   This module reads the record into the model's own types and decides it with
   the model's procedure:

     d_snapshot         the record, field by field: each certificate former is
                        read into the constructor of Resource.v it stands for,
                        each kernel object by CompilationKernelDecode;
     reference_accepts  the evidence's definitions admitted by the kernel's
                        procedure (ReplayExecution.replay_execution_prepare),
                        the certificate's calculus this model's, the binding's
                        kernel and core the evidence's, every obligation used
                        by functions of one list of logical types, and
                        ResourceCheckProgram.check_program true with the oracle
                        of ResourceEvidenceOracle over that evidence;
     reference_check    the answer with the native verdict the record states;
     reference_disagrees whether the native checker accepted, within what the
                        procedure transcribes, a certificate the procedure
                        refuses (or the record is malformed).

   The program extracted from reference_check (resource/reference) is run on
   the records of the tests' compiles and fails on a disagreement. What that
   establishes of one record is reference_accepts_checked: the procedure the
   theorems of ResourceCheckProgram are about accepted the certificate read,
   with every discharge by evidence it took proven by the kernel as the closure
   over the using function's logical types; ResourceReferenceSound proves what
   that gives of the executions of the program the record states. What it does
   not establish: that the record is the certificate the native checker checked
   (the writer of the record and this reader are the correspondence, reviewed),
   and anything of a certificate no record was checked for. The procedure
   refuses every Assume, so a verdict resting on a trusted boundary or on
   evidence relative to premises is outside it (native_within). *)
From Stdlib Require Import ZArith List Bool String Arith NArith.
Import ListNotations.
From CppL Require Import Syntax Semantics Certificate Checker Linear EvidenceReplay ReplayExecution RefinementWire
  CompilationKernelDecode Resource ResourceValid ResourceProgram ResourceCheckProgram ResourceEvidenceOracle.
Import RefinementWire CompilationKernelDecode.
Local Open Scope string_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b))
  (at level 100, a at next level, right associativity).

(* The transport's constructors, as CompilationValidationEntry states them:
   the reader of a record's text (resource/reference/reference_driver.ml)
   builds a datum with these and with nothing else. *)
Definition wire_record := DRecord.
Definition wire_list := DList.
Definition wire_some := DSome.
Definition wire_none := DNone.
Definition wire_bool := DBool.
Definition wire_bytes s := DBytes (encode_bytes s).
Definition wire_integer (z : Z) :=
  if ((- (2^127) <=? z) && (z <? 2^127))%Z then Some (DInt z) else None.
Definition wire_natural (z : Z) :=
  if ((0 <=? z) && (z <? 2^64))%Z then Some (DNat (Z.to_N z)) else None.

(* ------------------------------------------------------------------------ *)
(* The record's formers. An enumeration is read by its position, which the   *)
(* writer asserts of the native enumeration (resource_capture.cpp).          *)

Section Decode.
Variable k : nat.

Definition d_ostate := enum_value [Absent; Indeterminate; Initialized].
Definition d_storage := enum_value [Automatic; Temporary; Static; ThreadLocal; Dynamic; Caller].
Definition d_rform := enum_value [ScopeEnd; DeleteScalar; DeleteArray; OperatorDelete; Free; Custom; Unspecified].
Definition d_nullness := enum_value [SNotNull; SNull; SMaybeNull].
Definition d_edge_kind := enum_value [ENormal; EExceptional; ETrue; EFalse; ENotNull; ENull].
Definition d_origin := enum_value [SChecked; SImported; SAsserted].

Definition d_footprint (d : datum) : option footprint :=
  match fields "RFootprint" d with
  | Some [r; g; lo; hi] =>
      r' <- nat32 r ;; g' <- nat32 g ;; lo' <- decode_term k lo ;; hi' <- decode_term k hi ;;
      Some {| fp_region := r'; fp_gen := g'; fp_lo := lo'; fp_hi := hi' |}
  | _ => None
  end.

Definition d_chunk (d : datum) : option chunk :=
  match fields "RChunk" d with
  | Some [fp; num; ex; st; v] =>
      fp' <- d_footprint fp ;; n <- bits64 num ;; e <- nat32 ex ;; st' <- d_ostate st ;; v' <- nat32 v ;;
      Some {| ch_fp := fp'; ch_perm := {| fnum := n; fexp := e |}; ch_state := st'; ch_version := v' |}
  | _ => None
  end.

Definition d_release (d : datum) : option release :=
  match fields "RRelease" d with
  | Some [r; f; name; owned] =>
      r' <- nat32 r ;; f' <- d_rform f ;; name' <- bytes name ;; o <- boolean owned ;;
      Some {| rl_region := r'; rl_form := f'; rl_dealloc := name'; rl_owned := o |}
  | _ => None
  end.

Definition d_provenance (d : datum) : option provenance :=
  match fields "RProvenance" d with
  | Some [p; r; g; off; lo; hi; stride] =>
      p' <- nat32 p ;; r' <- nat32 r ;; g' <- nat32 g ;; off' <- decode_term k off ;; lo' <- decode_term k lo ;;
      hi' <- decode_term k hi ;; s <- nat32 stride ;;
      Some {| pv_ptr := p'; pv_region := r'; pv_gen := g'; pv_off := off'; pv_lo := lo'; pv_hi := hi';
              pv_stride := s |}
  | _ => None
  end.

Definition d_extent (d : datum) : option extent :=
  match fields "RExtent" d with
  | Some [r; leaves; st] =>
      r' <- nat32 r ;; l <- decode_term k leaves ;; s <- d_storage st ;;
      Some {| ex_region := r'; ex_leaves := l; ex_storage := s |}
  | _ => None
  end.

Definition d_guarded (d : datum) : option guarded :=
  match fields "RGuarded" d with
  | Some [p; prov; cs; rs; es] =>
      p' <- nat32 p ;; prov' <- d_provenance prov ;; cs' <- list_of d_chunk cs ;; rs' <- list_of d_release rs ;;
      es' <- list_of d_extent es ;;
      Some {| gd_ptr := p'; gd_prov := prov'; gd_chunks := cs'; gd_releases := rs'; gd_extents := es' |}
  | _ => None
  end.

Definition d_ownership (d : datum) : option ownership :=
  match fields "ROwnership" d with
  | Some [l; s; st; f; name] =>
      l' <- nat32 l ;; s' <- nat32 s ;; st' <- d_ostate st ;; f' <- d_rform f ;; name' <- bytes name ;;
      Some {| ow_leaves := l'; ow_stride := s'; ow_state := st'; ow_form := f'; ow_dealloc := name' |}
  | _ => None
  end.

Definition d_stored (d : datum) : option stored :=
  match fields "RStored" d with
  | Some [holder; opened; nl; owns] =>
      h <- d_chunk holder ;; o <- optional nat32 opened ;; n <- d_nullness nl ;; w <- optional d_ownership owns ;;
      Some {| sd_holder := h; sd_opened := o; sd_nullness := n; sd_owns := w |}
  | _ => None
  end.

Definition d_state (d : datum) : option rstate :=
  match fields "RState" d with
  | Some [cs; rs; gs; ps; es; ns; ss] =>
      cs' <- list_of d_chunk cs ;; rs' <- list_of d_release rs ;; gs' <- list_of d_guarded gs ;;
      ps' <- list_of d_provenance ps ;; es' <- list_of d_extent es ;; ns' <- list_of nat32 ns ;;
      ss' <- list_of d_stored ss ;;
      Some {| rs_chunks := cs'; rs_releases := rs'; rs_guarded := gs'; rs_provs := ps'; rs_extents := es';
              rs_null := ns'; rs_stored := ss' |}
  | _ => None
  end.

Definition d_outcome (d : datum) : option outcome :=
  match fields "ROutcome" d with
  | Some [st; facts] =>
      st' <- d_state st ;; fs <- list_of (decode_prop k) facts ;; Some {| oc_state := st'; oc_facts := fs |}
  | _ => None
  end.

Definition d_summary (d : datum) : option summary :=
  match fields "RSummary" d with
  | Some [sym; impl; origin; logical; ghosts; pointers; regions; lresults; presults; fresh; pre; preconditions;
          live; normal; exceptional] =>
      sym' <- bytes sym ;; impl' <- bytes impl ;; origin' <- d_origin origin ;;
      logical' <- list_of (decode_type k) logical ;; ghosts' <- list_of (decode_type k) ghosts ;;
      pointers' <- nat32 pointers ;; regions' <- nat32 regions ;; lresults' <- list_of (decode_type k) lresults ;;
      presults' <- nat32 presults ;; fresh' <- nat32 fresh ;; pre' <- d_state pre ;;
      preconditions' <- list_of (decode_prop k) preconditions ;; live' <- list_of d_footprint live ;;
      normal' <- d_outcome normal ;; exceptional' <- optional d_outcome exceptional ;;
      Some {| sm_symbol := sym'; sm_implementation := impl'; sm_origin := origin'; sm_logical := logical';
              sm_ghosts := ghosts'; sm_pointers := pointers'; sm_regions := regions';
              sm_logical_results := lresults'; sm_pointer_results := presults'; sm_fresh := fresh';
              sm_pre := pre'; sm_preconditions := preconditions'; sm_live := live'; sm_normal := normal';
              sm_exceptional := exceptional' |}
  | _ => None
  end.

(* program.hpp Operation, one former for each of the 23. *)
Definition d_operation (d : datum) : option operation :=
  match d with
  | DRecord t xs =>
      if t =? "OAssign" then
        match xs with [a; v; s] => a' <- nat32 a ;; v' <- decode_term k v ;; s' <- nat32 s ;; Some (OAssign a' v' s')
        | _ => None end
      else if t =? "OBranch" then match xs with [p] => option_map OBranch (decode_prop k p) | _ => None end
      else if t =? "OTestNull" then match xs with [p] => option_map OTestNull (nat32 p) | _ => None end
      else if t =? "OAcquire" then
        match xs with
        | [p; r; st; f; name; leaves; stride; null] =>
            p' <- nat32 p ;; r' <- nat32 r ;; st' <- d_storage st ;; f' <- d_rform f ;; name' <- bytes name ;;
            l <- decode_term k leaves ;; s <- nat32 stride ;; n <- boolean null ;;
            Some (OAcquire p' r' st' f' name' l s n)
        | _ => None end
      else if t =? "OBegin" then
        match xs with
        | [p; q; leaves; stride; st; v] =>
            p' <- nat32 p ;; q' <- nat32 q ;; l <- nat32 leaves ;; s <- nat32 stride ;; st' <- d_ostate st ;;
            v' <- nat32 v ;; Some (OBegin p' q' l s st' v')
        | _ => None end
      else if t =? "ORead" then
        match xs with
        | [x; s; p; leaves; v] =>
            x' <- nat32 x ;; s' <- nat32 s ;; p' <- nat32 p ;; l <- nat32 leaves ;; v' <- nat32 v ;;
            Some (ORead x' s' p' l v')
        | _ => None end
      else if t =? "OReadPointer" then
        match xs with [x; p; v] => x' <- nat32 x ;; p' <- nat32 p ;; v' <- nat32 v ;; Some (OReadPointer x' p' v')
        | _ => None end
      else if t =? "OWrite" then
        match xs with [p; l; v] => p' <- nat32 p ;; l' <- nat32 l ;; v' <- nat32 v ;; Some (OWrite p' l' v')
        | _ => None end
      else if t =? "OEnd" then
        match xs with [p; l; v] => p' <- nat32 p ;; l' <- nat32 l ;; v' <- nat32 v ;; Some (OEnd p' l' v')
        | _ => None end
      else if t =? "ORelease" then
        match xs with [p; f; name] => p' <- nat32 p ;; f' <- d_rform f ;; name' <- bytes name ;; Some (ORelease p' f' name')
        | _ => None end
      else if t =? "OLaunder" then
        match xs with
        | [r; p; l; s] => r' <- nat32 r ;; p' <- nat32 p ;; l' <- nat32 l ;; s' <- nat32 s ;; Some (OLaunder r' p' l' s')
        | _ => None end
      else if t =? "OOffset" then
        match xs with [r; p; i] => r' <- nat32 r ;; p' <- nat32 p ;; i' <- decode_term k i ;; Some (OOffset r' p' i')
        | _ => None end
      else if t =? "OMember" then
        match xs with
        | [r; p; o; l; s] =>
            r' <- nat32 r ;; p' <- nat32 p ;; o' <- nat32 o ;; l' <- nat32 l ;; s' <- nat32 s ;;
            Some (OMember r' p' o' l' s')
        | _ => None end
      else if t =? "OCopy" then
        match xs with [r; s] => r' <- nat32 r ;; s' <- nat32 s ;; Some (OCopy r' s') | _ => None end
      else if t =? "ONull" then match xs with [r] => option_map ONull (nat32 r) | _ => None end
      else if t =? "OCall" then
        match xs with
        | [c; ls; ps; lr; sv; pr] =>
            c' <- nat32 c ;; ls' <- list_of (decode_term k) ls ;; ps' <- list_of nat32 ps ;;
            lr' <- list_of nat32 lr ;; sv' <- list_of nat32 sv ;; pr' <- list_of nat32 pr ;;
            Some (OCall c' ls' ps' lr' sv' pr')
        | _ => None end
      else if t =? "OAssume" then
        match xs with [st; name] => st' <- d_state st ;; name' <- bytes name ;; Some (OAssume st' name') | _ => None end
      else if t =? "OReturn" then
        match xs with
        | [ls; ps] => ls' <- list_of (decode_term k) ls ;; ps' <- list_of nat32 ps ;; Some (OReturn ls' ps')
        | _ => None end
      else if t =? "OUnwind" then match xs with [] => Some OUnwind | _ => None end
      else if t =? "OTerminate" then match xs with [] => Some OTerminate | _ => None end
      else if t =? "ORequire" then match xs with [p] => option_map ORequire (decode_prop k p) | _ => None end
      else if t =? "OStore" then
        match xs with
        | [p; l; s; v] => p' <- nat32 p ;; l' <- nat32 l ;; s' <- nat32 s ;; v' <- nat32 v ;; Some (OStore p' l' s' v')
        | _ => None end
      else if t =? "OReadStored" then
        match xs with
        | [x; p; l; r; v] =>
            x' <- nat32 x ;; p' <- nat32 p ;; l' <- nat32 l ;; r' <- nat32 r ;; v' <- nat32 v ;;
            Some (OReadStored x' p' l' r' v')
        | _ => None end
      else None
  | _ => None
  end.

Definition d_edge (d : datum) : option edge :=
  match fields "REdge" d with
  | Some [kd; t] => kd' <- d_edge_kind kd ;; t' <- nat32 t ;; Some {| e_kind := kd'; e_target := t' |}
  | _ => None
  end.

Definition d_node (d : datum) : option node :=
  match fields "RNode" d with
  | Some [op; es] => op' <- d_operation op ;; es' <- list_of d_edge es ;; Some {| n_op := op'; n_edges := es' |}
  | _ => None
  end.

Definition d_callee (d : datum) : option callee :=
  match fields "RCallee" d with
  | Some [s; i] => s' <- bytes s ;; i' <- bytes i ;; Some {| cl_symbol := s'; cl_implementation := i' |}
  | _ => None
  end.

Definition d_contents (d : datum) : option (version * lvar) :=
  match fields "RContents" d with
  | Some [v; x] => v' <- nat32 v ;; x' <- nat32 x ;; Some (v', x')
  | _ => None
  end.

Definition d_function (d : datum) : option function :=
  match fields "RFunction" d with
  | Some [contract; logical; pointers; regions; versions; callees; nodes; contents] =>
      c <- d_summary contract ;; ls <- list_of (decode_type k) logical ;; ps <- nat32 pointers ;;
      rs <- nat32 regions ;; vs <- nat32 versions ;; cs <- list_of d_callee callees ;; ns <- list_of d_node nodes ;;
      ks <- list_of d_contents contents ;;
      Some {| fn_contract := c; fn_logical := ls; fn_pointers := ps; fn_regions := rs; fn_versions := vs;
              fn_callees := cs; fn_nodes := ns; fn_contents := ks |}
  | _ => None
  end.

Definition d_discharge (d : datum) : option discharge :=
  match d with
  | DRecord t [n] =>
      if t =? "RFromContext" then option_map FromContext (nat32 n)
      else if t =? "RFromEvidence" then option_map FromEvidence (nat32 n)
      else None
  | _ => None
  end.

(* certificate.hpp GhostStep, one former for each of the 12. *)
Definition d_ghost (d : datum) : option ghost :=
  match d with
  | DRecord t xs =>
      if t =? "GSplitRange" then
        match xs with [c; a] => c' <- nat32 c ;; a' <- decode_term k a ;; Some (GSplitRange c' a') | _ => None end
      else if t =? "GJoinRange" then
        match xs with [a; b; v] => a' <- nat32 a ;; b' <- nat32 b ;; v' <- nat32 v ;; Some (GJoinRange a' b' v')
        | _ => None end
      else if t =? "GSplitPerm" then match xs with [c] => option_map GSplitPerm (nat32 c) | _ => None end
      else if t =? "GJoinPerm" then
        match xs with [a; b] => a' <- nat32 a ;; b' <- nat32 b ;; Some (GJoinPerm a' b') | _ => None end
      else if t =? "GForget" then match xs with [c] => option_map GForget (nat32 c) | _ => None end
      else if t =? "GDropChunk" then match xs with [c] => option_map GDropChunk (nat32 c) | _ => None end
      else if t =? "GDropRelease" then match xs with [c] => option_map GDropRelease (nat32 c) | _ => None end
      else if t =? "GDropGuarded" then match xs with [c] => option_map GDropGuarded (nat32 c) | _ => None end
      else if t =? "GRevise" then
        match xs with [c; v] => c' <- nat32 c ;; v' <- nat32 v ;; Some (GRevise c' v') | _ => None end
      else if t =? "GClose" then
        match xs with
        | [s; c; tk; o] =>
            s' <- nat32 s ;; c' <- optional nat32 c ;; tk' <- optional nat32 tk ;; o' <- d_ownership o ;;
            Some (GClose s' c' tk' o')
        | _ => None end
      else if t =? "GWeaken" then match xs with [s] => option_map GWeaken (nat32 s) | _ => None end
      else if t =? "GUnhold" then match xs with [s] => option_map GUnhold (nat32 s) | _ => None end
      else None
  | _ => None
  end.

Definition d_instantiation (d : datum) : option instantiation :=
  match fields "RInstantiation" d with
  | Some [rs; gs; fs; vs; ls] =>
      rs' <- list_of nat32 rs ;; gs' <- list_of nat32 gs ;; fs' <- list_of nat32 fs ;; vs' <- list_of nat32 vs ;;
      ls' <- list_of (decode_term k) ls ;;
      Some {| in_regions := rs'; in_generations := gs'; in_fresh := fs'; in_versions := vs'; in_logical := ls' |}
  | _ => None
  end.

Definition d_node_state (d : datum) : option node_state :=
  match fields "RNodeState" d with
  | Some [ctx; st] =>
      c <- list_of (decode_prop k) ctx ;; s <- d_state st ;; Some {| ns_context := c; ns_resources := s |}
  | _ => None
  end.

Definition d_node_proof (d : datum) : option node_proof :=
  match fields "RNodeProof" d with
  | Some [input; ds; chunk; inst] =>
      i <- d_node_state input ;; ds' <- list_of d_discharge ds ;; c <- optional nat32 chunk ;;
      n <- optional d_instantiation inst ;;
      Some {| np_input := i; np_discharges := ds'; np_chunk := c; np_instantiation := n |}
  | _ => None
  end.

Definition d_edge_proof (d : datum) : option edge_proof :=
  match fields "REdgeProof" d with
  | Some [n; e; inf; steps; ds] =>
      n' <- nat32 n ;; e' <- nat32 e ;; i <- boolean inf ;; ss <- list_of d_ghost steps ;;
      ds' <- list_of d_discharge ds ;;
      Some {| ep_node := n'; ep_edge := e'; ep_infeasible := i; ep_steps := ss; ep_discharges := ds' |}
  | _ => None
  end.

Definition d_function_certificate (d : datum) : option function_certificate :=
  match fields "RFunctionCertificate" d with
  | Some [f; nodes; edges] =>
      f' <- d_function f ;; ns <- list_of d_node_proof nodes ;; es <- list_of d_edge_proof edges ;;
      Some {| fc_program := f'; fc_nodes := ns; fc_edges := es |}
  | _ => None
  end.

Definition d_binding (d : datum) : option binding :=
  match fields "RBinding" d with
  | Some [a; b; c; e; f] =>
      a' <- bytes a ;; b' <- bytes b ;; c' <- bytes c ;; e' <- bytes e ;; f' <- bytes f ;;
      Some {| bd_calculus := a'; bd_kernel := b'; bd_core := c'; bd_configuration := e'; bd_evidence := f' |}
  | _ => None
  end.

Definition d_certificate (d : datum) : option Resource.certificate :=
  match fields "RCertificate" d with
  | Some [b; imports; functions] =>
      b' <- d_binding b ;; imps <- list_of d_summary imports ;; fs <- list_of d_function_certificate functions ;;
      Some {| ct_binding := b'; ct_imports := imps; ct_functions := fs |}
  | _ => None
  end.

(* One evidence obligation: how many premises it rests on, its goal and its
   proof. It is an entry of the oracle only with no premise and a proof. *)
Definition d_evidence (d : datum) : option (option (prop * evid Certificate.certificate)) :=
  match fields "REvidence" d with
  | Some [premises; goal; proof] =>
      n <- natural premises ;; Q <- decode_prop k goal ;; e <- optional (decode_evidence k) proof ;;
      Some (match n, e with O, Some p => Some (Q, p) | _, _ => None end)
  | _ => None
  end.

(* check.hpp Verdict: the assurance and the kind of each assumption. *)
Definition d_verdict (d : datum) : option (nat * list nat) :=
  match fields "RVerdict" d with
  | Some [a; kinds] => a' <- nat32 a ;; ks <- list_of nat32 kinds ;; Some (a', ks)
  | _ => None
  end.

Record snapshot : Type := {
  sn_kernel : string;
  sn_core : string;
  sn_definitions : list replay_definition;
  sn_evidence : evidence_entries;
  sn_certificate : Resource.certificate;
  sn_assurance : nat;
  sn_assumptions : list nat
}.

Definition d_snapshot (d : datum) : option snapshot :=
  match fields "ResourceCheck" d with
  | Some [version; kernel; core; defs; evs; cert; verdict] =>
      v <- natural version ;;
      kn <- bytes kernel ;; co <- bytes core ;; ds <- list_of (decode_definition k) defs ;;
      es <- list_of d_evidence evs ;; c <- d_certificate cert ;; vd <- d_verdict verdict ;;
      (if Nat.eqb v 1
       then Some {| sn_kernel := kn; sn_core := co; sn_definitions := ds; sn_evidence := es; sn_certificate := c;
                    sn_assurance := fst vd; sn_assumptions := snd vd |}
       else None)
  | _ => None
  end.

End Decode.

(* ------------------------------------------------------------------------ *)
(* The decision.                                                             *)

(* The depth a kernel object of the record may have. *)
Definition reference_fuel : nat := 4096.

Definition certificate_program (c : Resource.certificate) : program :=
  {| pg_functions := ct_functions c; pg_imports := ct_imports c |}.

Definition reference_oracle (C : context) (s : snapshot) : nat -> list prop -> prop -> bool :=
  evidence_oracle (replay_execution_check C) (sn_evidence s) (evidence_owner (ct_functions (sn_certificate s))).

Definition reference_accepts (s : snapshot) : bool :=
  let b := ct_binding (sn_certificate s) in
  (bd_calculus b =? calculus_version) && (bd_kernel b =? sn_kernel s) && (bd_core b =? sn_core s) &&
  match replay_execution_prepare (sn_kernel s) (sn_core s) (sn_definitions s) with
  | Some C =>
      owners_exact (ct_functions (sn_certificate s)) &&
      check_program (c_sig C) (reference_oracle C s) (certificate_program (sn_certificate s))
  | None => false
  end.

(* The procedure's answer, the native assurance, the kinds of the native
   assumptions and the symbols of the certificate's functions. *)
Inductive reference_result : Type :=
| ReferenceMalformed : reference_result
| ReferenceDecided : bool -> nat -> list nat -> list string -> reference_result.

Definition reference_check (d : datum) : reference_result :=
  match d_snapshot reference_fuel d with
  | Some s =>
      ReferenceDecided (reference_accepts s) (sn_assurance s) (sn_assumptions s)
        (map (fun fc => sm_symbol (fn_contract (fc_program fc))) (ct_functions (sn_certificate s)))
  | None => ReferenceMalformed
  end.

(* A native verdict within what the procedure transcribes: Checked (0) or
   Conditional (1), resting on imported (0) or asserted (1) summaries only.
   A trusted boundary (2) is an Assume, which the procedure refuses, and
   evidence relative to premises (3) is no entry of its oracle. *)
Definition native_within (assurance : nat) (kinds : list nat) : bool :=
  Nat.ltb assurance 2 && forallb (fun kd => Nat.ltb kd 2) kinds.

Definition reference_disagrees (r : reference_result) : bool :=
  match r with
  | ReferenceMalformed => true
  | ReferenceDecided accepted assurance kinds _ => native_within assurance kinds && negb accepted
  end.

(* What the procedure's acceptance of a record is. *)
Theorem reference_accepts_checked : forall s, reference_accepts s = true ->
  bd_calculus (ct_binding (sn_certificate s)) = calculus_version /\
  exists C, replay_execution_prepare (sn_kernel s) (sn_core s) (sn_definitions s) = Some C /\
    check_program (c_sig C) (reference_oracle C s) (certificate_program (sn_certificate s)) = true /\
    forall (M : model C) fc n G P, In fc (ct_functions (sn_certificate s)) -> In n (evidence_uses fc) ->
      reference_oracle C s n G P = true ->
      forall rho, Forall2 (dom (m_carrier C M) (m_interp C M)) (fn_logical (fc_program fc)) rho ->
        sat (m_interp C M) rho G -> holds (m_carrier C M) (m_interp C M) rho P.
Proof.
  intros s H. unfold reference_accepts in H. cbv zeta in H.
  rewrite !andb_true_iff in H. destruct H as [[[Hc _] _] H].
  split; [exact (proj1 (String.eqb_eq _ _) Hc)|].
  destruct (replay_execution_prepare (sn_kernel s) (sn_core s) (sn_definitions s)) as [C|]; [|discriminate H].
  apply andb_true_iff in H as [Ho Hp]. exists C. split; [reflexivity|]. split; [exact Hp|].
  intros M fc n G P Hfc Hn Hd. exact (evidence_uses_typed C M _ _ fc n G P Ho Hfc Hn Hd).
Qed.

(* An accepting answer is the acceptance of the record read. *)
Theorem reference_check_accepted : forall d assurance kinds symbols,
  reference_check d = ReferenceDecided true assurance kinds symbols ->
  exists s, d_snapshot reference_fuel d = Some s /\ reference_accepts s = true.
Proof.
  intros d assurance kinds symbols H. unfold reference_check in H.
  destruct (d_snapshot reference_fuel d) as [s|]; [|discriminate H].
  exists s. split; [reflexivity|]. inversion H. reflexivity.
Qed.

(* No disagreement: a record is read, and a native verdict within the
   procedure's slice is of a certificate the procedure accepts. *)
Theorem reference_agreement : forall d, reference_disagrees (reference_check d) = false ->
  exists accepted assurance kinds symbols,
    reference_check d = ReferenceDecided accepted assurance kinds symbols /\
    (native_within assurance kinds = true -> accepted = true).
Proof.
  intros d H. destruct (reference_check d) as [|accepted assurance kinds symbols]; [discriminate H|].
  exists accepted, assurance, kinds, symbols. split; [reflexivity|]. intro W.
  cbn [reference_disagrees] in H. rewrite W in H. destruct accepted; [reflexivity|discriminate H].
Qed.
