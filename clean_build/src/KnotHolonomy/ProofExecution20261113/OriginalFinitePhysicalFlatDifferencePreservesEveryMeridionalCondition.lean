import KnotHolonomy.ProofExecution20261113.OriginalFullSU2MeridianClassIsDeterminedByItsComplexTrace
import KnotHolonomy.ProofExecution20261113.OriginalL2FlatDifferencesHaveTheSameFullMeridianTrace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open KnotHolonomy.Family.KnotComplement
open SingularAnalysis SU2HilbertTrace SU2OneForm GaugeGeometry FixedConeBridge
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
attribute [local instance] nativeSU2Module
set_option maxHeartbeats 11500000
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Unknotting.DiagramEquivalence
open OriginalPhysicalL2DifferencesHaveTheSameSmallNativeMeridians
open OriginalPhysicalMeridianMatrixIntegralIsControlledByItsAngularEnergy
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
open private suForm su_read from
  KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12500000
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofExecution20261020
open OriginalFlatComplementTransportHasTheActualL1Bound
open OriginalTrueConnectionDifferenceIsArbitrarilySmallOnPositiveMeridians
open OriginalPositiveMeridianHasTheSameConjugacyClassOnEveryActualSlice
open private positive_circle_velocity from
  KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialPeriod
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 15500000
open OriginalL2FlatDifferencesHaveTheSameFullMeridianTrace
open OriginalFullSU2MeridianClassIsDeterminedByItsComplexTrace

namespace KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalFlatDifferencePreservesEveryMeridionalCondition

theorem a_finite_physical_difference_of_flat_connections_preserves_the_true_su2_meridian_class :
  ∀ (K : Representative) (ν : ℕ) (A D : FlatConnection K), 0 < (ν : ℝ) →
    MemLp (fun p => formRows ν A.val p - formRows ν D.val p) 2 (patchedConeMeasure K (ν : ℝ)) →
    ∀ (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x),
      let μ := collarBasedPositiveMeridian K b p
      (∃ u : SU2, holonomy A b μ = u * holonomy D b μ * u⁻¹) ∧
      ∀ g : SU2, (∃ u : SU2, holonomy A b μ = u * g * u⁻¹) ↔
        ∃ u : SU2, holonomy D b μ = u * g * u⁻¹ := by
  intro K ν A D hν hL b p μ
  have htrace : Matrix.trace (holonomy A b μ : Matrix2) = Matrix.trace (holonomy D b μ : Matrix2) :=
    the_original_flat_meridian_traces_are_equal_under_the_unmodified_physical_l2_hypothesis
      K ν A D hν hL b p
  refine ⟨(two_actual_su2_matrices_have_the_same_trace_exactly_when_conjugate
    (holonomy A b μ) (holonomy D b μ)).mp htrace, ?_⟩
  intro g
  have hA := two_actual_su2_matrices_have_the_same_trace_exactly_when_conjugate (holonomy A b μ) g
  have hD := two_actual_su2_matrices_have_the_same_trace_exactly_when_conjugate (holonomy D b μ) g
  exact ⟨fun ha => hD.mp (htrace.symm.trans (hA.mpr ha)),
    fun hd => hA.mp (htrace.trans (hD.mpr hd))⟩

end KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalFlatDifferencePreservesEveryMeridionalCondition
