import KnotHolonomy.ProofExecution20261113.OriginalPhysicalMeridianMatrixIntegralIsControlledByItsAngularEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalL2DifferencesHaveTheSameSmallNativeMeridians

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTrueConnectionDifferenceIsArbitrarilySmallOnPositiveMeridians

theorem the_actual_matrix_l1_distance_is_arbitrarily_small_on_full_positive_meridians_on_one_longitude :
  ∀ (K : Representative) (ν : ℕ) (A D : SmoothConnection K), 0 < (ν : ℝ) →
    MemLp (fun p => formRows ν A p - formRows ν D p) 2 (patchedConeMeasure K (ν : ℝ)) →
    ∀ R : ℝ, 0 < R → R ≤ collarBaseRadius K →
    ∃ s : Circle, ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℝ) (hr : 0 < r) (hle : r ≤ collarBaseRadius K), r < R ∧
        let Φ := radialMeridianCircleMap K r hr (hle.trans_lt (collarBaseRadius_lt_tube K)) s
        let v := fun t : unitInterval => (2 * Real.pi) •
          mfderiv (𝓡 1) (𝓡 3) Φ (positiveLoop t)
            (DiagramReparametrization.angularDirection (positiveLoop t))
        let f := fun t : unitInterval => ‖A.val (Φ (positiveLoop t)) (v t) - D.val (Φ (positiveLoop t)) (v t)‖
        Continuous f ∧ (∫ t, f t ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ))) < ε := by
  intro K ν A D hν hL R hR hRc
  obtain ⟨B,hB,_,hsmall⟩ :=
    the_actual_l2_matrix_difference_has_the_full_native_field_and_arbitrarily_small_scaled_averages
      K ν A D hν hL
  obtain ⟨C,hC,hbound⟩ :=
    the_matrix_l1_norm_on_the_actual_positive_meridian_is_controlled_by_its_scaled_cone_energy
      K (ν : ℝ) 1 B hν
  obtain ⟨s,hs⟩ := hsmall R hR hRc
  refine ⟨s,?_⟩
  intro ε hε
  obtain ⟨r,hr,hle,hrR,he⟩ := hs (ε^2 / C) (div_pos (pow_pos hε _) hC)
  refine ⟨r,hr,hle,hrR,?_⟩
  intro Φ v f
  let g := fun t : unitInterval => ‖(B (Φ (positiveLoop t)) (v t) : Matrix2)‖
  have hfg : f = g := by
    funext t
    exact congrArg norm (hB (Φ (positiveLoop t)) (v t)).symm
  rw [hfg]
  obtain ⟨hg,hg2⟩ := hbound s r hr hle
  refine ⟨hg,?_⟩
  have hm := (lt_div_iff₀ hC).mp he
  rw [mul_comm _ C] at hm
  have hlt := hg2.trans_lt hm
  apply lt_of_not_ge
  intro hge
  exact (not_le_of_gt hlt) ((sq_le_sq₀ hε.le (hε.le.trans hge)).mpr hge)

end KnotHolonomy.ProofExecution20261113.OriginalTrueConnectionDifferenceIsArbitrarilySmallOnPositiveMeridians
