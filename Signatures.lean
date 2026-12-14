import Boffa

/-! Explicit types of the principal checked component endpoints.
The separate FrozenComponents file checks the expected statement types.
-/

set_option format.width 100

-- v17: actual term representation, seed reduction, and ground finite evaluation.
#check @Boffa.InternalFiniteChoiceRecursion.exists_finite_choice_recursion
#check @Boffa.InternalFiniteChoiceRecursion.exists_finite_sequence_selection
#check @Boffa.InternalHierarchyInduction.of_inHierarchy
#check @Boffa.InternalTermInstructions.IsProgram
#check @Boffa.InternalTermEvaluation.exists_unique_evaluation
#check @Boffa.InternalTermExtensions.nodeValue_mono
#check @Boffa.InternalTermAssembly.exists_assembly
#check @Boffa.InternalTermClosure.inHierarchy_iff_hasTerm
#check @Boffa.InternalTermClosure.inHierarchy_iff_represented
#check @Boffa.InternalTermRecoding.exists_parameterized_nodeValue
#check @Boffa.InitialEmbedding.term_program_iff
#check @Boffa.InternalTermCodePreservation.no_new_programs
#check @Boffa.InternalTermCodePreservation.no_new_natural_programs
#check @Boffa.InternalOldTermRepresentation.inHierarchy_iff_hasOldProgram
#check @Boffa.InternalGraphReadout.recover_row
#check @Boffa.InternalGraphSeedCover.actual_seed_subset_cover
#check @Boffa.InternalBoundedAbsoluteness.realizeWithin_iff
#check @Boffa.InternalTermStandardDefinitions.represented_standard_subset
#check @Boffa.InternalTermStandardDefinitions.represented_pair
#check @Boffa.InternalBoundedProjections.represented_project
#check @Boffa.InternalBoundedRecovery.represented_recover
#check @Boffa.InternalGraphSeedTerms.hierarchy_hasTerm
#check @Boffa.InternalRowEnumeration.row_bijection
#check @Boffa.InternalRowTupleRecovery.exists_unique_ground_indices
#check @Boffa.InternalFiniteRangeUnion.exists_range_union
#check @Boffa.InternalFiniteRangeFamily.exists_range_union_family
#check @Boffa.InternalFiniteRangeFilter.exists_range_filter
#check @Boffa.InternalSeedTableDecoding.decode_unique
#check @Boffa.InternalSeedTableCoding.exists_coding
#check @Boffa.InternalGroundSeedTables.exists_ground_coding
#check @Boffa.InternalPackedTermEvaluation.realize_evalFormula
#check @Boffa.InternalPackedTermEvaluation.eval_unique
#check @Boffa.InternalPackedTermEvaluation.eval_iso
#check @Boffa.InternalGroundFiniteEvaluation.exists_ground_finite_evaluation
#check @Boffa.InternalGroundFiniteEvaluation.exists_unique_ground_finite_evaluation
#check @Boffa.InternalFiniteEvaluationExtension.established
#check @Boffa.InternalFiniteEvaluationExtension.exists_finite_evaluation_extension
#check @Boffa.InternalRowIndexFootprint.exists_footprint
#check @Boffa.InternalRowIndexFootprint.fixes_firstCoordinates_iff

-- v16: internal programs, concrete satisfaction, codes, hierarchy and total operations.
#check @Boffa.InternalSequenceCons.exists_unique_cons
#check @Boffa.InternalProgramEvaluation.exists_unique_finite_evaluation
#check @Boffa.InternalFormulaCodes.exists_unique_codes
#check @Boffa.InternalSatisfactionStep.exists_unique_operation
#check @Boffa.InternalSetSatisfaction.exists_unique_truthSet
#check @Boffa.InternalSatisfactionLaws.exists_unique_truthEvaluation
#check @Boffa.InternalFormulaProgramBuilders.append_sat_iff
#check @Boffa.InternalValuations.exists_representation
#check @Boffa.InternalFormulaCompilation.exists_compilation
#check @Boffa.InternalFormulaCompilation.exists_code_adequate
#check @Boffa.InternalDefinability.exists_unique_defSat
#check @Boffa.InternalSetDefinability.exists_unique_Def
#check @Boffa.InternalSetDefinability.code_exists_unique_truthSet
#check @Boffa.InternalDefinabilityAdequacy.exists_standard_defined_subset
#check @Boffa.InternalDefinabilityHierarchy.exists_unique_hierarchy
#check @Boffa.InternalSatisfactionHierarchy.exists_unique_hierarchy
#check @Boffa.InternalSatisfactionHierarchy.exists_unique_level
#check @Boffa.InternalSatisfactionHierarchy.isLevel_transitive
#check @Boffa.InternalSatisfactionHierarchy.levels_subset_of_subset
#check @Boffa.InternalSatisfactionHierarchy.seed_mem_level
#check @Boffa.InitialEmbedding.program_iff
#check @Boffa.InternalFormulaCodePreservation.no_new_codes
#check @Boffa.InternalFormulaCodePreservation.preserved_codes
#check @Boffa.InternalFormulaCodePreservation.exists_unique_ground_code
#check @Boffa.InternalDefinableOperation.exists_unique_value
#check @Boffa.InternalDefinableOperation.mem_successor_iff_good_value
#check @Boffa.InternalDefinableOperation.value_iso
#check @Boffa.InternalConstructibleClass.realize_inHierarchyFormula
#check @Boffa.InternalConstructibleClass.exists_stage_bound
#check @Boffa.InternalConstructibleClass.members_inHierarchy_iff_stage_bound
#check @Boffa.InternalConstructibleClass.value_mem
#check @Boffa.InternalSatisfactionExtension.exists_ground_code_adequate
#check @Boffa.InternalSatisfactionExtension.mem_successor_iff_ground_code
#check @Boffa.InternalSatisfactionExtension.established
#check @Boffa.InternalSatisfactionExtension.copied_graph_levels
#check @Boffa.InternalSatisfactionExtension.exists_satisfaction_extension

-- v15: ZFC, ordinals and short sequences, actual copied graph and tuple pullbacks.
#check @Boffa.InitialEmbedding
#check @Boffa.InitialEmbedding.map_omega
#check @Boffa.InitialEmbedding.function_iff
#check @Boffa.InternalCheckTransport.checkEmbedding
#check @Boffa.InternalSimultaneousSelection.generic_simultaneous
#check @Boffa.InternalGroundFunctionPreservation.no_new_functions
#check @Boffa.InternalGroundFunctionPreservation.no_new_short_functions
#check @Boffa.InternalGroundFunctionPreservation.no_new_finite_sequences
#check @Boffa.InternalGroundFunctionPreservation.preserved_finiteSequences
#check @Boffa.InternalOrdinalChoice.choice_of_ordinal_covers
#check @Boffa.InternalNameOperations.class_orderedPairName
#check @Boffa.InternalNameEvaluation.rel_evaluationName
#check @Boffa.InternalNameEvaluation.evaluation_functionOn
#check @Boffa.InternalSetNameChoice.ordinal_cover
#check @Boffa.InternalSetNameChoice.choice
#check @Boffa.InternalSetNameChoice.zfcModel
#check @Boffa.InternalSetNameChoice.manuscript_zfcModel
#check @Boffa.InternalSetNameChoice.exists_generic_zfcModel
#check @Boffa.InternalOrdinalPreservation.ordinal_value_subset_rank
#check @Boffa.InternalOrdinalPreservation.ordinal_is_ground
#check @Boffa.InternalOrdinalPreservation.manuscript_ordinal_is_ground
#check @Boffa.InternalFreshRows.exists_fresh_in_fiber
#check @Boffa.InternalFreshRows.disagreement_dense
#check @Boffa.InternalGenericRows.member_row
#check @Boffa.InternalGenericRows.row_eq_iff
#check @Boffa.InternalGenericVertices.member_vertex
#check @Boffa.InternalGenericVertices.vertex_disjoint
#check @Boffa.InternalGenericVertices.vertex_injective
#check @Boffa.InternalGraphCopy.exists_graph_copy
#check @Boffa.InternalTupleTransport.tupleMap_bijection
#check @Boffa.InternalCopyPullback.exists_ground_pullback_functional
#check @Boffa.InternalCopiedGraph.copy_bijection
#check @Boffa.InternalCopiedGraph.copied_edge_iff
#check @Boffa.InternalCopiedGraph.copied_color_iff
#check @Boffa.InternalCopiedGraph.subcopy_bijection
#check @Boffa.InternalCopiedTuples.tupleCopy_bijection
#check @Boffa.InternalCopiedTuples.copied_tuple_values
#check @Boffa.InternalCopiedTuples.exists_ground_tuple_pullback
#check @Boffa.InternalCopiedTuples.ground_tuple_pullback_unique
#check @Boffa.InternalFiniteLabelRecovery.mixed_labels_bound
#check @Boffa.InternalFiniteLabelRecovery.finite_labels_are_ground
#check @Boffa.InternalManuscriptExtension.Established
#check @Boffa.InternalManuscriptExtension.established
#check @Boffa.InternalManuscriptExtension.exists_manuscript_extension

-- v14: full internal names, a full ZF generic quotient, and no new subsets of D.
#check @Boffa.InternalTransitiveClosure.exists_unique_transitiveClosure
#check @Boffa.InternalSetRecursion.exists_unique_recursion
#check @Boffa.InternalSetNames.exists_unique_nameClosure
#check @Boffa.InternalSetNames.exists_common_closedNames
#check @Boffa.InternalSetNames.name_iff_children
#check @Boffa.InternalSetNameForcing.eqv_iff_rawEquality
#check @Boffa.InternalSetNameForcing.atomic
#check @Boffa.InternalCheckNames.exists_unique_check
#check @Boffa.InternalCheckNames.check_isName
#check @Boffa.InternalCheckNames.check_injective
#check @Boffa.InternalCheckNames.definableNames
#check @Boffa.InternalCheckEmbedding.groundMap_injective
#check @Boffa.InternalCheckEmbedding.groundMap_member_iff
#check @Boffa.InternalSetNameRepresentation.representation
#check @Boffa.InternalSetNameRepresentation.truth
#check @Boffa.InternalSetNameRepresentation.exists_generic_with_truth
#check @Boffa.InternalFullNameDecisions.representation
#check @Boffa.InternalFullNameDecisions.check_decisions_dense
#check @Boffa.InternalFullNameDecisions.ground_member_trace
#check @Boffa.InternalFullNameDecisions.finiteSequence_member_trace
#check @Boffa.InternalNameInterpretation.generic_occurrence
#check @Boffa.InternalNameInterpretation.member_check_iff_ground
#check @Boffa.InternalNoNewSubsets.no_new_subsets
#check @Boffa.InternalNoNewSubsets.no_new_subsets_reservoir
#check @Boffa.InternalNoNewSubsets.preserved_power_set
#check @Boffa.InternalSetNameQuotient.extensionality
#check @Boffa.InternalSetNameQuotient.empty_set
#check @Boffa.InternalSetNameQuotient.pairing
#check @Boffa.InternalSetNameQuotient.union_axiom
#check @Boffa.InternalSetNameSeparation.separation
#check @Boffa.InternalSetNameInfinity.quotient_infinity
#check @Boffa.InternalSetNamePowerSet.power_set
#check @Boffa.InternalSetRanks.exists_unique_rank
#check @Boffa.InternalSetRanks.rank_mem
#check @Boffa.InternalSetRanks.exists_level_containing
#check @Boffa.InternalSetNameFoundation.quotient_foundation
#check @Boffa.InternalCollection.collection
#check @Boffa.InternalCollection.partial_collection
#check @Boffa.InternalSetNameReplacement.collection
#check @Boffa.InternalSetNameReplacement.replacement
#check @Boffa.InternalSetNameZF.zfModel
#check @Boffa.InternalSetNameZF.exists_generic_zfModel
#check @Boffa.InternalSetNameZF.manuscript_zfModel
#check @Boffa.InternalSetNameZF.exists_manuscript_extension

-- v13: the exact internal rank reservoir and prescribed forcing cardinal.
#check @Boffa.InternalTransfiniteRecursion.recursions_agree
#check @Boffa.InternalTransfiniteRecursion.exists_unique_recursion
#check @Boffa.InternalCumulativeHierarchy.exists_unique_hierarchy
#check @Boffa.InternalCumulativeHierarchy.exists_unique_level
#check @Boffa.InternalCumulativeHierarchy.realize_levelFormula
#check @Boffa.InternalCumulativeHierarchy.level_zero
#check @Boffa.InternalCumulativeHierarchy.level_successor
#check @Boffa.InternalCumulativeHierarchy.level_limit_mem_iff
#check @Boffa.InternalCumulativeHierarchy.level_transitive
#check @Boffa.InternalCumulativeHierarchy.index_subset_level
#check @Boffa.InternalCumulativeHierarchy.level_pairClosed
#check @Boffa.InternalOmegaSquared.exists_unique_omegaSquared
#check @Boffa.InternalOmegaSquared.omegaSquared_isOrdinal
#check @Boffa.InternalOmegaSquared.omegaSquared_successorClosed
#check @Boffa.InternalOmegaSquared.omega_mem_omegaSquared
#check @Boffa.InternalOmegaSquared.omegaSquaredFormula_iff
#check @Boffa.InternalCantorBernstein.exists_bijection_of_injections
#check @Boffa.InternalCantorBernstein.exists_cardinal_bijection
#check @Boffa.InternalCardinality.exists_unique_cardinality
#check @Boffa.InternalCardinality.realize_cardinalityFormula
#check @Boffa.InternalCardinality.exists_exact_witnesses_of_pairClosed
#check @Boffa.InternalFiniteSequences.finiteFunction_mem_of_closed
#check @Boffa.InternalFiniteSequences.exists_finiteSequences
#check @Boffa.InternalFiniteSequences.finiteSequences_subset_of_closed
#check @Boffa.InternalRankReservoir.exists_unique_reservoir
#check @Boffa.InternalRankReservoir.reservoir_isLevel
#check @Boffa.InternalRankReservoir.omega_mem_reservoir
#check @Boffa.InternalRankReservoir.reservoir_pairClosed
#check @Boffa.InternalRankReservoir.finiteSequences_subset_reservoir
#check @Boffa.InternalRankReservoir.mu_isCardinality
#check @Boffa.InternalRankReservoir.isManuscriptKappa_iff_eq
#check @Boffa.InternalRankReservoir.exists_exact_witnesses
#check @Boffa.InternalRankReservoir.exists_exact_witnesses_for_finiteSequences
#check @Boffa.InternalManuscriptDecisions.condition_iff
#check @Boffa.InternalManuscriptDecisions.exists_generic
#check @Boffa.InternalManuscriptDecisions.exists_generic_bit_function
#check @Boffa.InternalManuscriptDecisions.finiteSequence_decisions_dense
#check @Boffa.InternalManuscriptDecisions.ground_truth_pullback
#check @Boffa.InternalManuscriptDecisions.exists_generic_with_ground_truth_pullback
#check @Boffa.InternalManuscriptDecisions.finiteSequence_ground_invariant_pullback

-- v12: internal Hartogs, wellordering, cardinal bounds, and pair-closed hulls.
#check @Boffa.InternalUnboundedFunctions.exists_fullRange
#check @Boffa.InternalUnboundedFunctions.union_functionOn
#check @Boffa.InternalWellOrders.definable_induction
#check @Boffa.InternalOrderTypes.exists_collapse
#check @Boffa.InternalOrderTypes.exists_orderType
#check @Boffa.InternalOrderTypes.exists_unique_orderType
#check @Boffa.InternalHartogs.exists_hartogs
#check @Boffa.InternalWellOrdering.exists_ordinal_bijection_of_bound
#check @Boffa.InternalOmega.omega_induction
#check @Boffa.InternalOmega.omega_isOrdinal
#check @Boffa.InternalInfiniteCardinals.natural_no_successor_injection
#check @Boffa.InternalInfiniteCardinals.omega_isCardinal
#check @Boffa.InternalInfiniteCardinals.exists_successor_injection
#check @Boffa.InternalInfiniteCardinals.infinite_cardinal_successor_closed
#check @Boffa.InternalCardinals.exists_cardinal_bound_of_ordinal_bound
#check @Boffa.InternalCardinalProducts.squareInjects_of_mutual
#check @Boffa.InternalChoiceWellOrdering.exists_ordinal_bijection
#check @Boffa.InternalChoiceWellOrdering.exists_cardinal_representation
#check @Boffa.InternalChoiceWellOrdering.exists_infinite_cardinal_bound
#check @Boffa.InternalSuccessorCardinals.exists_least_hartogs
#check @Boffa.InternalSuccessorCardinals.exists_successorCardinal
#check @Boffa.InternalSuccessorCardinals.successor_common_bound
#check @Boffa.InternalSuccessorCardinals.successorCardinal_iff_hartogs
#check @Boffa.InternalPairHull.exists_run
#check @Boffa.InternalPairHull.runs_agree
#check @Boffa.InternalPairHull.exists_unique_nth
#check @Boffa.InternalPairHull.exists_iteration_range
#check @Boffa.InternalPairRunOrder.runs_monotone
#check @Boffa.InternalPairClosedHull.exists_pairClosed_hull
#check @Boffa.InternalPairClosedHull.pairClosed_square
#check @Boffa.InternalPairClosedHull.exists_square_injective_bound
#check @Boffa.InternalForcingCardinals.exists_witnesses_of_pairClosed
#check @Boffa.InternalForcingCardinals.exists_witnesses
#check @Boffa.InternalZFCDecisions.exists_bound_with_indexed_decisions
#check @Boffa.InternalZFCDecisions.exists_bound_with_ground_pullbacks
#check @Boffa.InternalZFCDecisions.exists_bound_with_ground_invariant_pullbacks

-- v11: actual internal recursion, decision sequences, and ground pullbacks.
#check @Boffa.InternalFunctionRestrictions.realize_restrictionFormula
#check @Boffa.InternalFunctionRestrictions.restrict_function
#check @Boffa.InternalCompatibleUnions.union_partialFunction
#check @Boffa.InternalCompatibleUnions.union_domain_ordinal
#check @Boffa.InternalBoundedRecursion.exists_approximations
#check @Boffa.InternalBoundedRecursion.approximations_agree
#check @Boffa.InternalBoundedRecursion.exists_bounded_recursion
#check @Boffa.InternalBoundedRecursion.exists_unique_bounded_recursion
#check @Boffa.InternalChoiceRecursion.exists_bounded_choice_recursion
#check @Boffa.InternalHistoryInvariant.decision_invariant
#check @Boffa.InternalHistoryInvariant.decision_history
#check @Boffa.InternalDenseFamilies.definableFamily_function
#check @Boffa.InternalDecisionSequence.exists_decision_sequence
#check @Boffa.InternalDecisionSequence.exists_simultaneous_extension
#check @Boffa.InternalDecisionSequence.exists_simultaneous_definable_extension
#check @Boffa.InternalIndexedDecisions.exists_simultaneous_indexed_extension
#check @Boffa.InternalForcingDecisions.realize_assignedDecisionFormula
#check @Boffa.InternalForcingDecisions.exists_indexed_deciding_extension
#check @Boffa.InternalForcingDecisions.indexed_decisions_dense
#check @Boffa.InternalGroundSupport.generic_has_uniform_ground_pullback
#check @Boffa.InternalGroundSupport.exists_ground_truth_pullback
#check @Boffa.InternalGroundSupport.exists_ground_invariant_pullback

#check @Boffa.StagedGraph.realize_finite_pattern
#check @Boffa.StagedGraph.region_encoding_injective
#check @Boffa.Displacement.exists_perm_of_small
#check @Boffa.FiberPermutations.exists_compatible_bitPerm
#check @Boffa.FiniteEvaluation.exists_unique_evaluation
#check @Boffa.FiniteEvaluation.generated_iff_exists_instruction
#check @Boffa.FiniteEvaluation.Generated.exists_finite_parameter_support
#check @Boffa.MembershipLanguage.ZFModel
#check @Boffa.MembershipLanguage.realize_iso
#check @Boffa.MembershipLanguage.powerset_iso
#check @Boffa.codingMaps_powerset_equiv

#check @Boffa.StagedGraph.finite_homogeneity
#check @Boffa.IndexedGraph.ranked_encoding_injective
#check @Boffa.RecordRanks.recordCode_injective
#check @Boffa.RecordRanks.rank_recordCode_of_inputs
#check @Boffa.RecordRanks.small_rank_lt
#check @Boffa.RecordCollection.rank_collection_le
#check @Boffa.RecordCollection.exists_code_of_supported
#check @Boffa.GraphCoding.encode_injective
#check @Boffa.GraphCoding.exists_decode_of_supported
#check @Boffa.SmallBits.closed_chain
#check @Boffa.SmallBits.meets_dense_family
#check @Boffa.SmallBits.simultaneous_decision
#check @Boffa.SmallBits.row_separation_dense
#check @Boffa.GenericCopy.rowSet_injective
#check @Boffa.GenericCopy.unique_vertex_of_member

-- v6: actual transport, generic comparison, and the definability hierarchy.
#check @Boffa.GenericCopy.union_transport
#check @Boffa.CopyNames.graphValue_transport
#check @Boffa.CopyNames.tupleValue_transport
#check @Boffa.CountableGeneric.exists_filter_meeting
#check @Boffa.SupportComparison.exists_comparison_filters
#check @Boffa.CopyEvaluation.value_inverse_transport_of_fixed
#check @Boffa.CopyEvaluation.list_supported_of_local_evaluation
#check @Boffa.SetDefinability.mem_Def
#check @Boffa.SetDefinability.realize_iff_carrier
#check @Boffa.ConcreteHierarchy.LLevel_succ
#check @Boffa.ConcreteHierarchy.LLevel_limit
#check @Boffa.HierarchyEvaluation.inL_iff_term
#check @Boffa.HierarchyEvaluation.exists_instruction_of_seed_generated
#check @Boffa.CopySeed.tc_exists_instruction
#check @Boffa.ConstructibleCopy.exists_instruction_of_inL
#check @Boffa.ConstructibleCopy.exists_finite_parameter_dependence
#check @Boffa.ConstructibleCopy.list_supported_of_local_determination
#check @Boffa.OrdinalCoding.indexCode_injective
#check @Boffa.LocalDecoder.exists_code_of_local_determination

-- v7: recursive forcing, actual quotients, truth, uniform decisions, and symmetry.
#check @Boffa.ForcingSemantics.AtomicForcing
#check @Boffa.ForcingSemantics.forces_mono
#check @Boffa.ForcingSemantics.forces_stable
#check @Boffa.ForcingSemantics.not_forces_iff
#check @Boffa.ForcingSemantics.forall_test_dense
#check @Boffa.ForcingSemantics.forces_exists_iff
#check @Boffa.GenericQuotient.nameClass_eq_iff
#check @Boffa.GenericQuotient.relation_nameClass
#check @Boffa.ForcingTruth.Adequate
#check @Boffa.ForcingTruth.truth
#check @Boffa.ForcingTruth.local_decision
#check @Boffa.GeneralFilters.exists_filter_meeting
#check @Boffa.TruthGeneric.exists_adequate_filter_meeting
#check @Boffa.TruthGeneric.exists_quotient_with_truth
#check @Boffa.TruthGeneric.exists_adequate_counterexample
#check @Boffa.TruthGeneric.forces_iff_all_adequate
#check @Boffa.UniformTruth.exists_profile_below
#check @Boffa.UniformTruth.completeDecision_dense
#check @Boffa.UniformTruth.local_profile_of_meeting
#check @Boffa.UniformTruth.exists_realized_uniform_profile
#check @Boffa.BitForcing.atomic
#check @Boffa.BitForcing.quotient_member_iff_union
#check @Boffa.ForcingSymmetry.forces_iff
#check @Boffa.ForcingSymmetry.adequate_transport
#check @Boffa.ForcingSymmetry.quotientIso

-- v8: first-order forcing definitions and constructed ground pullbacks.
#check @Boffa.MembershipLanguage.realize_rename
#check @Boffa.ForcingSemantics.forces_rename
#check @Boffa.ForcingSemantics.forces_and
#check @Boffa.ForcingTranslation.Representation
#check @Boffa.ForcingTranslation.realize_translate
#check @Boffa.ForcingTranslation.realize_decision
#check @Boffa.ForcingTranslation.realize_universalTest
#check @Boffa.GroundPoset.exists_generic
#check @Boffa.GroundPoset.exists_dense_code_of_definable
#check @Boffa.GroundPoset.Generic.meets_definable
#check @Boffa.GroundForcing.generic_adequate
#check @Boffa.GroundForcing.truth
#check @Boffa.GroundForcing.exists_generic_with_truth
#check @Boffa.GroundForcing.forces_iff_all_ground_generic
#check @Boffa.GroundGenericTransport.DefinableMap.symm
#check @Boffa.GroundGenericTransport.exists_preimage_code
#check @Boffa.GroundPoset.Generic.transport
#check @Boffa.GroundGenericTransport.exists_comparison_generics
#check @Boffa.GroundTruthSet.exists_trace
#check @Boffa.GroundTruthSet.generic_has_uniform_ground_trace
#check @Boffa.GroundNameMap.exists_name_image
#check @Boffa.GroundNameMap.exists_preimage
#check @Boffa.GroundNameMap.forces_code_congr
#check @Boffa.GroundNameMap.generic_meets_indexed_decisions
#check @Boffa.GroundNameMap.generic_has_uniform_ground_pullback
#check @Boffa.ForcingPullback.invariant_of_compatible
#check @Boffa.UniqueEvaluation.forces_nonmember_of_unique
#check @Boffa.GroundSupport.describes_of_unique
#check @Boffa.GroundSupport.generic_has_ground_description
#check @Boffa.GroundSupport.exists_ground_invariant_pullback
#check @Boffa.InternalInduction.bounded_induction
#check @Boffa.InternalInduction.dependency_induction

-- v9: actual internal set/graph constructions and concrete generic functions.
#check @Boffa.InternalSets.orderedPair_eq_iff
#check @Boffa.InternalSets.realize_orderedPairFormula
#check @Boffa.InternalSets.not_mem_self
#check @Boffa.InternalFunctionFormulas.realize_injectionFormula
#check @Boffa.InternalFunctionFormulas.realize_smallPartialFunctionFormula
#check @Boffa.InternalFunctions.exists_product
#check @Boffa.InternalFunctions.mem_allPartialFunctions
#check @Boffa.InternalFunctions.isDomain_domain
#check @Boffa.InternalFunctions.isPartialFunction_binaryUnion_iff
#check @Boffa.InternalFunctionUpdates.rel_update
#check @Boffa.InternalFunctionUpdates.injection_update
#check @Boffa.InternalForcing.mem_conditions
#check @Boffa.InternalForcing.condition_formula_iff
#check @Boffa.InternalForcing.exists_ground_generic
#check @Boffa.InternalFreshConditions.small_update
#check @Boffa.InternalFreshConditions.freshExtension
#check @Boffa.InternalFreshConditions.exists_successorClosed_bound
#check @Boffa.InternalGenericFunction.unionRel_total
#check @Boffa.InternalGenericFunction.unionRel_iff_value
#check @Boffa.InternalGenericFunction.exists_bound_generic_function
#check @Boffa.InternalTripleForcing.mem_coordinates
#check @Boffa.InternalTripleForcing.coordinateEquiv
#check @Boffa.InternalTripleForcing.exists_generic_bit_function
#check @Boffa.InternalBitNames.code_injective
#check @Boffa.InternalBitNames.realize_nameFormula
#check @Boffa.InternalBitNames.realize_memberFormula
#check @Boffa.InternalBitForcing.assigned_stable
#check @Boffa.InternalBitForcing.atomic
#check @Boffa.InternalBitRepresentation.representation
#check @Boffa.InternalBitRepresentation.realize_forcing
#check @Boffa.InternalBitRepresentation.truth
#check @Boffa.InternalBitRepresentation.exists_bound_generic_with_truth
#check @Boffa.InternalBitScope.not_extensional
#check @Boffa.InternalBitScope.not_ZFModel

-- v10: actual internal Choice, ordinal minima, and union conditions.
#check @Boffa.InternalChoice.Choice
#check @Boffa.InternalChoice.realize_choiceSentence
#check @Boffa.InternalChoice.exists_choice_on_subsets
#check @Boffa.InternalChoiceSelection.bounded_selection
#check @Boffa.InternalChoiceSelection.choice_iff_relationalChoice
#check @Boffa.InternalRelationOperations.exists_graph
#check @Boffa.InternalRelationOperations.graph_function_of_unique
#check @Boffa.InternalRelationOperations.mem_range_typed
#check @Boffa.InternalRelationOperations.injection_compose
#check @Boffa.InternalOrdinals.least_in_subset
#check @Boffa.InternalOrdinals.definable_min
#check @Boffa.InternalOrdinals.realize_ordinalFormula
#check @Boffa.InternalOrdinals.exists_unique_minimumFormula
#check @Boffa.InternalOrdinals.ordinal_trichotomy
#check @Boffa.InternalOrdinals.isOrdinal_union
#check @Boffa.InternalOrdinals.exists_ordinal_strict_bound
#check @Boffa.InternalFunctionFamilies.rel_familyUnion
#check @Boffa.InternalFunctionFamilies.mem_familyUnion_domain
#check @Boffa.InternalFunctionFamilies.familyUnion_partialFunction_of_increasing
#check @Boffa.InternalFamilyChoice.exists_injector_family
#check @Boffa.InternalFamilyChoice.exists_injector_family_of_zfc
#check @Boffa.InternalFamilyInjection.familyInjection_injection
#check @Boffa.InternalFamilyInjection.exists_familyUnion_domain_injection
#check @Boffa.InternalProductInjections.productMap_injection
#check @Boffa.InternalProductInjections.product_into_common
#check @Boffa.InternalFamilyClosure.familyUnion_small_of_bounds
#check @Boffa.InternalFamilyClosure.chain_union_small_of_cardinal_witnesses
#check @Boffa.InternalFamilyClosure.exists_chain_lowerBound_of_cardinal_witnesses
#check @Boffa.InternalBinaryClosure.booleans_ordinal
#check @Boffa.InternalBinaryClosure.twoConditionFamily_function
#check @Boffa.InternalBinaryClosure.binaryUnion_small_of_cardinal_witnesses
#check @Boffa.InternalBinaryClosure.exists_binaryUnion_condition
#check @Boffa.InternalBinaryClosure.agree_iff_common_extension

#check @Boffa.InternalNameAssignments.exists_unique_value
#check @Boffa.InternalNameAssignments.inverse_action
#check @Boffa.InternalNameAssignments.act_compose
#check @Boffa.InternalNameAssignments.transport_witness
#check @Boffa.InternalNameAssignments.eqv_iff
#check @Boffa.InternalNameAssignments.member_iff
#check @Boffa.InternalManuscriptAction.map_graph
#check @Boffa.InternalManuscriptAction.map_evaluated
#check @Boffa.InternalSupportCondition.one_condition
#check @Boffa.InternalDisplacement.displace
#check @Boffa.InternalSupportComparison.invariant
#check @Boffa.LemmaTwo.ground_pullback_finite_support
#print axioms Boffa.LemmaTwo.ground_pullback_finite_support
#check @Boffa.MembershipUltraproduct.los
#check @Boffa.MembershipUltraproduct.extend_same
#check @Boffa.BackAndForth.extension
#check @Boffa.ZFSentences.models
#check @Boffa.ZFSentences.transfer
#check @Boffa.SequenceCompactness.compact
#check @Boffa.SequenceCompactness.sequence_of_finite
#check @Boffa.ScottCardinals.exists_scott
#check @Boffa.ScottCardinals.unique
#check @Boffa.ScottCardinals.power_equip
#check @Boffa.ScottCardinals.shift
#print axioms Boffa.SequenceCompactness.sequence_of_finite
#print axioms Boffa.ScottCardinals.shift

#check @Boffa.RelationalLogic.Derives.sound
#check @Boffa.RelationalLogic.countable_model
#check @Boffa.BoffaTheory.models
#check Boffa.BoffaTheory.conZF_iff
#check Boffa.BoffaTheory.conZFC_iff
#check Boffa.BoffaTheory.conBoffa_iff
#check Boffa.BoffaTheory.conZF_of_conBoffa
#check Boffa.BoffaTheory.forward_iff
#print axioms Boffa.BoffaTheory.conBoffa_iff
#print axioms Boffa.BoffaTheory.conZF_of_conBoffa

#check @Boffa.InternalWeakHomogeneity.move_to_compatible
#check @Boffa.InternalGenericInvariance.top_forces_graph
#check @Boffa.InternalGenericInvariance.top_forces_hierarchy
#check @Boffa.InternalGenericInvariance.ground_definable
#check @Boffa.InternalGenericInvariance.recipe_spec
#check @Boffa.InternalGenericInvariance.transfers_type
#check @Boffa.InternalTupleCollection.collect_tuple_witnesses
#check @Boffa.InternalReflection.exists_reflecting_stage
#check @Boffa.InternalHierarchyZF.zfModel
#check @Boffa.ManuscriptAssembly.relative_target_from_codes
#print axioms Boffa.InternalReflection.exists_reflecting_stage
#print axioms Boffa.InternalHierarchyZF.zfModel
#print axioms Boffa.InternalGenericInvariance.transfers_type
#print axioms Boffa.ManuscriptAssembly.relative_target_from_codes

#check @Boffa.InternalSequenceOrder.neighbor_index_iff
#check @Boffa.InternalColorBounds.cut_limit
#check @Boffa.InternalColorBounds.color_mem_reservoir
#check @Boffa.InternalColors.colorSet_spec
#check @Boffa.InternalColors.exists_unique_color_set
#print axioms Boffa.InternalSequenceOrder.neighbor_index_iff
#print axioms Boffa.InternalColors.exists_unique_color_set

#check @Boffa.InternalColors.rel_compatibility
#check @Boffa.InternalVertexStage.exists_unique_stage
#check @Boffa.InternalVertexStage.exists_staged_vertices
#check @Boffa.InternalVertexStage.all_stages_in_reservoir
#print axioms Boffa.InternalVertexStage.exists_staged_vertices
#print axioms Boffa.InternalVertexStage.all_stages_in_reservoir

#check @Boffa.InternalVertexStage.colorGraph_function
#check @Boffa.InternalVertexStage.edge_irrefl
#check @Boffa.InternalVertexStage.vertex_pattern
#check @Boffa.InternalVertexStage.graphDefinition_spec
#check @Boffa.InternalVertexStage.uniform_ground_graph
#print axioms Boffa.InternalVertexStage.uniform_ground_graph

-- v40: ground homogeneity, both copied coding maps, and ultrafilter tree forcing.
#check @Boffa.InternalSetNameChoice.zfcModel
#check @Boffa.InternalStageMatching.graphData_homogeneous
#check @Boffa.InternalGraphNeighborhoods.distinguishes_in_domain
#check @Boffa.InternalCopiedNeighborhoodCode.exists_inner_injection
#check @Boffa.InternalSupportedRecords.supported_codes
#check @Boffa.InternalCopiedRecordDecoder.exists_inner_surjection
#check @Boffa.ManuscriptAssembly.shift_from_same_type_tail
#check @Boffa.ManuscriptAssembly.conBoffa_of_finite_tail_agreement
#check @Boffa.InternalFreeUltrafilter.exists_free_ultrafilter
#check @Boffa.InternalUltrafilterTrees.exists_treePoset
#check @Boffa.InternalTreePureDecision.pure_decision
#check @Boffa.InternalTreeNameForcing.zfcModel
#check @Boffa.InternalTreeNameForcing.pure_forces
#print axioms Boffa.InternalStageMatching.graphData_homogeneous
#print axioms Boffa.InternalCopiedNeighborhoodCode.exists_inner_injection
#print axioms Boffa.InternalCopiedRecordDecoder.exists_inner_surjection
#print axioms Boffa.ManuscriptAssembly.conBoffa_of_finite_tail_agreement
#print axioms Boffa.InternalTreeNameForcing.pure_forces
#check @Boffa.InternalTreeBranch.exists_branchName
#check @Boffa.InternalTreeBranch.branch_value_dense
#print axioms Boffa.InternalTreeBranch.exists_branchName

-- v41: actual branch and tail, empty-seed constructible Choice, and the exact target.
#check @Boffa.InternalTreeBranch.generic_branch_increasing
#check @Boffa.InternalTreeTailCones.exists_tail_cone_iso
#check @Boffa.InternalConeNameTransport.forces_transport
#check @Boffa.InternalTreeBranch.mapped_branch_tail
#check @Boffa.InternalTreeBranch.finite_agreement
#check @Boffa.BoffaTheory.conBoffa_of_conZFC
#check @Boffa.InternalFiniteSequenceWellOrder.wellOrder
#check @Boffa.InternalHierarchyZF.inner_empty_constructible
#check @Boffa.InternalConstructibleChoice.inner_choice
#check @Boffa.BoffaTheory.conZFC_of_conZF
#check @Boffa.BoffaTheory.conBoffa_of_conZF
#check @Boffa.BoffaTheory.countableShift_of_countableZF
#check @Boffa.BoffaTheory.diagonal_separation_fails
#check @Boffa.BoffaTheory.model_diagonal_separation_fails
#check @Boffa.BoffaTheory.diagonalSeparation_spec
#check @Boffa.BoffaTheory.diagonalSeparation_contradiction
#check @Boffa.BoffaTheory.provable_not_diagonalSeparation
#check @Boffa.BoffaTheory.exists_graph_undefinability_domain
#check @Boffa.BoffaTheory.exists_unrepresented_graph_restriction
#check @Boffa.ScottCardinals.not_equip_power
#check @Boffa.ScottCardinals.strictlySmaller_power
#check @Boffa.ScottCardinals.exists_strict_scott_orbit
#check @Boffa.BoffaTheory.countable_scott_orbit_of_conZF
#check @Boffa.ScottCardinals.exists_bi_infinite_scott_orbit
#check @Boffa.BoffaTheory.countable_bi_infinite_scott_orbit_of_conZF
