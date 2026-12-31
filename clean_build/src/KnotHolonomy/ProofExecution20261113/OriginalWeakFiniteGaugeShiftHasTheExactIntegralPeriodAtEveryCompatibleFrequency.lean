import KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatChangeIsRepresentedByOneEntireChargedPhysicalJacobian
import KnotHolonomy.ProofExecution20261113.OriginalChargedTwoComponentPhysicalJacobianIntegratesToFourPiSquaredTimesAnInteger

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
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood


open GaugeGeometry
open OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
set_option maxHeartbeats 17100000
set_option maxRecDepth 12300
open OriginalSimultaneousSmoothGaugePreservesThePhysicalNormAndRelativeCubic
open OriginalFlatPhysicalCubicsTransferAcrossAnyBoundedChangeOfAnchor
open HolonomyPerturbation ReferenceConnection
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261113
open OriginalWeakGaugeShiftIsIndependentOfTheFlatAnchorAtOneFrequency
open OriginalAnyKnotHasADiagonalComparisonAndAUnitCorrectionAtEachIntegralCover
open OriginalSmoothGaugeOverADiagonalAnchorReadsTheSameTwoChargedComplexRows
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
set_option maxHeartbeats 25200000
set_option maxRecDepth 18500
set_option synthInstance.maxHeartbeats 1080000
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteFlatChangeIsRepresentedByOneEntireChargedPhysicalJacobian
open OriginalChargedTwoComponentPhysicalJacobianIntegratesToFourPiSquaredTimesAnInteger

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency

theorem the_original_weak_finite_gauge_shift_between_two_actual_anchors_has_the_integral_four_pi_squared_over_nu_period :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let a := fun (A B : SmoothConnection K) p => formRows ν A p - formRows ν B p
    let L := fun (A B : SmoothConnection K) =>
      MemLp (a A B) 2 μ ∧ MemLp (quadraticRows ν A B) 2 μ
    let D := fun (A B : SmoothConnection K) =>
      -(1/3 : ℝ) * ∫ p, inner ℝ (a A B p) (quadraticRows ν A B p) ∂μ
    let R := fun (freq : ℝ) (A : SmoothConnection K) =>
      ∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
        NativeCollarNormalForm K A.val freq β r
    ∀ (ell : ℕ) (freq : ℝ), (ν : ℝ) * freq = (ell : ℝ) →
    ∀ (B J C : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
      R freq B.val → R freq J.val → L C.val B.val → act g J.val = C.val →
      ∃ z : ℤ, D C.val B.val = D J.val B.val + 2 * Real.pi ^ 2 * (2 * (z : ℝ) / (ν : ℝ)) := by
  intro K ν hν μ a L D R ell freq hcompat B J C g hB hJ hCB hg
  obtain ⟨a₀, b, h, s, w, r, Q, hdata, hdiff⟩ :=
    the_flat_action_difference_at_one_frequency_times_the_cover_order_is_the_integral_of_the_actual_charged_determinant_with_all_square_bounds
      K ν hν ell freq hcompat B J C g hB hJ hCB hg
  obtain ⟨z, hz⟩ :=
    the_actual_integrable_charged_three_row_jacobian_with_square_integrable_minor_control_has_total_integral_four_pi_squared_times_an_integer
      K ν hν a₀ b h s w r Q hdata
  have he : (ν : ℝ) * (D C.val B.val - D J.val B.val) = (z : ℝ) * (4 * Real.pi ^ 2) :=
    hdiff.trans hz
  refine ⟨z, ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add, ← mul_div_assoc]
  apply (eq_div_iff hν.ne').mpr
  rw [mul_comm _ (ν : ℝ), he]
  ring

end KnotHolonomy.ProofExecution20261113.OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
