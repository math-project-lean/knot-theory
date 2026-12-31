import KnotHolonomy.ProofExecution20261113.OriginalEqualAngularRatesGiveTheExactBoundedPhysicalDifference
import KnotHolonomy.ProofExecution20261113.OriginalActualRelativeChargesIntegrateToTheTrueFlatCubic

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

open SingularAnalysis SU2HilbertTrace SU2OneForm GaugeGeometry FixedConeBridge
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
attribute [local instance] nativeSU2Module
open HolonomyPerturbation ReferenceConnection
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
open OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate
open OriginalLongitudeAverageIsExactlyTheActualOrientedPeriod
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
set_option maxHeartbeats 19600000
set_option maxRecDepth 14500
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open OriginalEqualAngularRatesGiveTheExactBoundedPhysicalDifference
open OriginalActualRelativeChargesIntegrateToTheTrueFlatCubic
set_option maxHeartbeats 21100000

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatPhysicalCubicsTransferAcrossAnyBoundedChangeOfAnchor

theorem the_same_flat_physical_cubic_and_both_square_integrability_conditions_transfer_to_every_bounded_anchor_including_the_equal_frequency_case :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let a := fun (A B : SmoothConnection K) p => formRows ν A p - formRows ν B p
    let L := fun (A B : SmoothConnection K) =>
      MemLp (a A B) 2 μ ∧ MemLp (quadraticRows ν A B) 2 μ
    let M := fun (A B : SmoothConnection K) =>
      MemLp (a A B) 2 μ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖a A B p‖ ≤ C
    let D := fun (A B : SmoothConnection K) =>
      -(1/3 : ℝ) * ∫ p, inner ℝ (a A B p) (quadraticRows ν A B p) ∂μ
    let flat := fun (A : SmoothConnection K) => ∀ p, spatialRows ν A p = 0
    (∀ A B, (L A B → L B A) ∧ D A B = -D B A) ∧
    (∀ A B C, flat A → flat B → flat C → M A B → L C A →
      L C B ∧ D C A = D C B + D B A) ∧
    ∀ (A B : SmoothConnection K) (freq : ℝ) (α β : CircleForm) (r : ℝ),
      0 < r → r ≤ innerRadius K → BetaSmooth α → BetaSmooth β →
      NativeCollarNormalForm K A.val freq α r →
      NativeCollarNormalForm K B.val freq β r → M A B := by
  intro K ν hν μ a L M D flat
  have hreverse (A B : SmoothConnection K) : a B A = -a A B := by
    funext p
    exact (neg_sub (formRows ν A p) (formRows ν B p)).symm
  have hquad (A B : SmoothConnection K) :
      quadraticRows ν B A = quadraticRows ν A B := by
    funext p
    let e := patchedConeFrame K (ν : ℝ) 1 p
    have he (i : Fin 3) : B.val p (e i) - A.val p (e i) =
        -(A.val p (e i) - B.val p (e i)) := (neg_sub _ _).symm
    unfold e at he
    unfold quadraticRows
    apply congrArg traceRows
    funext i
    dsimp only
    rw [he (coneHodgeFirst i), he (coneHodgeSecond i), neg_mul_neg, neg_mul_neg]
  have hsymm (A B : SmoothConnection K) : (L A B → L B A) ∧ D A B = -D B A := by
    constructor
    · intro h
      unfold L
      rw [hreverse A B, hquad A B]
      exact ⟨h.1.neg, h.2⟩
    · unfold D
      rw [hreverse A B, hquad A B]
      simp only [Pi.neg_apply, inner_neg_left, integral_neg, mul_neg, neg_neg]
  refine ⟨hsymm, ?_, ?_⟩
  · intro A B C hA hB hC hM hCA
    obtain ⟨ha, N, hN, hb⟩ := hM
    obtain ⟨hd, hq⟩ := (hsymm C A).1 hCA
    have hF : MemLp (spatialRows ν A) 2 μ := by
      rw [show spatialRows ν A = 0 from funext hA]
      exact MemLp.zero
    obtain ⟨hCB, hqCB, _, _, _, _, hdiff, hcubic⟩ :=
      the_actual_relative_charge_difference_is_the_integral_of_the_same_flat_cubic
        K ν A B C hν hB hC hF ha hd hq N hN (Eventually.of_forall hb)
    refine ⟨⟨hCB, hqCB⟩, ?_⟩
    let U := fun (X Y : SmoothConnection K) =>
      ∫ p, inner ℝ (a X Y p) (spatialRows ν X p - (1/3 : ℝ) • quadraticRows ν X Y p) ∂μ
    have hU (Y : SmoothConnection K) : U A Y = D A Y := by
      unfold U D
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      dsimp only
      rw [hA p, zero_sub, inner_neg_right, real_inner_smul_right, neg_mul]
    have he : U A B - U A C = D C B := hdiff.trans hcubic
    rw [hU B, hU C] at he
    rw [(hsymm C A).2, (hsymm B A).2, ← he]
    ring
  · intro A B freq α β r hr hri hα hβ hA hB
    obtain ⟨_, N, hN, hb, ha, _⟩ :=
      (the_genuine_tube_frame_reads_the_physical_norm_and_equal_meridian_frequencies_leave_only_a_bounded_longitude
        K ν hν A B).2 freq α β r hr hri hα hβ hA hB
    exact ⟨ha, N, hN, hb⟩

end KnotHolonomy.ProofExecution20261113.OriginalFlatPhysicalCubicsTransferAcrossAnyBoundedChangeOfAnchor
