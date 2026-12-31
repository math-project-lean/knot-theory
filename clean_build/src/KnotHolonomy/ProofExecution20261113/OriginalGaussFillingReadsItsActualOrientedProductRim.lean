import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualLocalIntersectionDegrees
import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
set_option maxHeartbeats 24200000

open KnotHolonomy.ProofExecution20261113
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open MeasureTheory OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261020
open scoped ENNReal NNReal InnerProductSpace
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 26700000
set_option synthInstance.maxHeartbeats 1240000
open KnotHolonomy.ProofExecution20261113
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
set_option maxHeartbeats 34700000
set_option maxRecDepth 19000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
set_option maxHeartbeats 28400000

open Bundle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalSameTwoEndBoundaryRetainsItsExactRealOutputRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass
open DoubleTwistCanonicalPeripheral DoubleTwistCutMeridians KnotFramingCorrection
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveClass)
open scoped unitInterval

open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriodIndependent
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)

open KnotHolonomy.ProofExecution20261113.OriginalDiskBoundaryReadsItsActualChosenNormalCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffRealizesItsActualSignedTubeSlope
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.Family.KnotLongitudeKernel (integerMap_corrected_longitude)
open KnotHolonomy.Family.KnotExteriorPeripheralLoops (complementMeridian)
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveClass)
open KnotHolonomy.Unknotting.KnotType (S3)
open KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffReadsItsActualSignedRealPeriod
open KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffFillsItsActualSignedBoundary

open KnotHolonomy.Geometry.ImmersedDiskFiniteness (closedDiskMap closedPairCoe)
open KnotHolonomy.Topology.CompactDoublePoints (orderedDoublePairs)
open KnotHolonomy.ProofExecution20261113.OriginalDiskProperFillingUsesItsActualGaussBoundary
open KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffLocalizesAtItsActualCrossings

open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingLocalizesAtItsActualCrossings
open KnotHolonomy.ProofExecution20261113.OriginalDiskCrossSheetRootsPersist

open scoped BigOperators
open Classical
open KnotHolonomy.Dots.Development.ImmersedCobordism (negativeDoublePointCount)
open KnotHolonomy.Unknotting.KnotType (Representative)
open KnotHolonomy.Geometry.ImmersedDiskFiniteness (distinct_coincident_closed_points_interior)
open DifferentialGeometry.Topology
  (integralRelativeHomologyMap neighborhoodPointComplement_mapsTo singularSubspaceInclusion)
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualSignedCrossSheetRoots
open KnotHolonomy.ProofExecution20261113.OriginalDiskOrderedSignsReadItsSignedDoubleImages

open DifferentialGeometry.Topology
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualLocalIntersectionDegrees
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualOrientedProductRim

theorem the_original_gauss_filling_reads_its_actual_oriented_product_rim_degree :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
      (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∀ d : ImmersedDisk K,
      let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
      let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
      ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ),
        (∀ z, Bijective (Q z) ∧ ∀ u : E2,
          F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
        ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
          let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
          (B true).val.val = (referenceB m hm x.val).form ∧
          ASDReference.BoundaryNormalForm ν ell bd ∧
          ∃ (k g ε η : ℝ) (G : ℝ → E2 → E4),
            k ≠ 0 ∧ g ≠ 0 ∧ 0 < ε ∧ ε ≤ tubeRadius K ∧ ε ≤ r0 m hm ∧
            0 < η ∧ η ≤ ε ∧ G 0 = d.map ∧
            ∀ t : ℝ, 0 < t → t < η →
              ∃ a : ℝ, ∃ (P : C(Circle,Complement K)) (wP : Path b (P 1)),
                outwardClockRadius K a = t ∧
                (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (G t) y ∧ ‖G t y‖ ≤ 1 ∧
                  (‖G t y‖ = 1 ↔ ‖y‖ = 1)) ∧
                (∀ y ∈ interiorD2, G t y ≠ d.map y) ∧
                (∀ y ∈ closedD2, ∀ z ∈ closedD2, (‖y‖ = 1 ∨ ‖z‖ = 1) →
                  d.map y - G t z ≠ 0) ∧
                ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (P z : S3)) ∧
                (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
                (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
                (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm
                  (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
                (let Gp := orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3))
                 Gp = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
                 outwardRealPeriod K j a (bd true).val = (-(x.val*(2*Real.pi))/k)*Gp ∧
                 (outwardRealPeriod K j a (bd true).val = 0 ↔ -j = correctionInteger m)) ∧
                PhysicalGlobalDegree d (G t)
                  (2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    the_original_gauss_filling_has_its_actual_local_intersection_degrees
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    hFinite,⟨e,he⟩,hSum,_hLocal⟩ := hEvery t ht htη
  have hReg (q : PhysicalRoots d (G t)) : RealDifferenceDeterminant d (G t) q ≠ 0 := by
    let i := e.symm q
    have hi : (e i).1 = q.1 := congrArg Subtype.val (e.apply_symm_apply q)
    have hPos := he i
    rw [hi] at hPos
    intro hz
    change 0 < RealDifferenceDeterminant d (G t) q *
      doublePointDeterminant d.map i.1.1 i.1.2 at hPos
    rw [hz,zero_mul] at hPos
    exact lt_irrefl _ hPos
  have h := the_actual_immersed_disk_difference_reads_its_signed_roots_on_one_class
    d (G t) (fun y hy => (hProper y hy).1) hRim hFinite hReg
  obtain ⟨L,hL,hRoot,hOut,hd,r,R,hr,hR,hFactor,hDegree⟩ := h
  have eq_r : r = outerRim := by
    apply ContinuousMap.ext
    intro y
    exact Subtype.ext (hr y)
  subst r
  change (∑ᶠ q : PhysicalRoots d (G t),
    if 0 < RealDifferenceDeterminant d (G t) q then (1 : ℤ) else -1) = _ at hSum
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,?_,R,hR,hFactor,?_⟩
  · exact hd.trans (congrArg (fun n : ℤ => n • targetGenerator) hSum)
  · exact hDegree.trans (congrArg (fun n : ℤ =>
      n • integralRelativeConnecting 3 puncturedE4 targetGenerator) hSum)

end KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualOrientedProductRim
