(* Extract the actual Coq checker, not a separately implemented one.
   The standard extraction mappings use Zarith for nat and Z; never native
   fixed-width OCaml integers for mathematical values or indices. *)
From Corelib Require Import Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNativeString
  ExtrOcamlNatBigInt ExtrOcamlZBigInt.
From CppL Require Import EvidenceReplay ReplayNormalization ReplayExecution ReplayLimits ReplayInventory.
From CppL Require TypedLawReplay CollectionTerms.
Extraction Language OCaml.
(* Preserve the standard Zarith mapping. At modulus zero, Normalize.v uses
   the identity residue to hold exact @Z coefficients. The executable may
   refuse a coefficient outside the native magnitude, never truncate it. *)
From Stdlib Require Import ZArith.
Extraction "replay_arithmetic.ml" Z.modulo Semantics.tin_rangeb.
Extract Constant Z.modulo => "Replay_limits.modulo".
Extract Constant Semantics.tin_rangeb => "Replay_limits.in_range".
Extraction "cppl_checker.ml" replay_execution_run replay_execution_prepare replay_execution_one
  replay_execution_certificate_case replay_execution_system_observe replay_constraint
  replay_terms_inputs replay_normalization Certificate.check_certificate Syntax.term_eqb
  replay_type_supported replay_context_observe replay_order_code replay_system_matches
  replay_certificate replay_term_budget replay_prop_budget replay_evidence_budget
  replay_bound_inventory TypedLawReplay.uniform TypedLawReplay.scalar_goal TypedLawReplay.pure_check
  TypedLawReplay.pure_statement TypedLawReplay.pure_apply TypedLawReplay.pure_cut
  TypedLawReplay.eq_check TypedLawReplay.eq_apply TypedLawReplay.eq_fact
  TypedLawReplay.case_split_check TypedLawReplay.gcheck TypedLawReplay.index_check
  TypedLawReplay.index_fact_typed TypedLawReplay.index_goal_typed TypedLawReplay.terminal_check
  TypedLawReplay.ttype TypedLawReplay.quotient_check TypedLawReplay.sequence_check
  TypedLawReplay.sequence_empty CollectionTerms.listing_check CollectionTerms.domain_check
  CollectionTerms.set_check CollectionTerms.map_check.
