import KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
import KnotHolonomy.ProofExecution20261113.OriginalOrderedRimPinchPreservesItsPrimitiveClass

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

open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualOrientedProductRim
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualRadialRim

open Topology ContinuousMap
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting

open KnotHolonomy.ProofExecution20261113.OriginalGaussSuspensionReadsItsActualOrderedTorus

open CategoryTheory

open KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary

open KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
open KnotHolonomy.ProofExecution20261113.OriginalOrderedRimPinchPreservesItsPrimitiveClass

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaussMapHasItsExactIntegerDegree

private theorem map_on_two_normalized_bases
    {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (e : ℤ ≃ₗ[ℤ] A) (g : A →ₗ[ℤ] B) (f : ℤ ≃ₗ[ℤ] B)
    (a : A) (n : ℤ) (he : e 1 = a) (hg : g a = n • f 1) (k : ℤ) :
    g (e k) = f (k * n) := by
  have hk : e k = k • a := by
    calc
      e k = e (k • (1 : ℤ)) := by simp
      _ = k • e 1 := map_zsmul e.toAddEquiv.toAddMonoidHom k 1
      _ = k • a := congrArg (fun y => k • y) he
  calc
    g (e k) = g (k • a) := congrArg g hk
    _ = k • g a := map_zsmul g.toAddMonoidHom k a
    _ = k • (n • f 1) := congrArg (fun y => k • y) hg
    _ = (k * n) • f 1 := (mul_zsmul (f 1) k n).symm
    _ = f ((k * n) • (1 : ℤ)) := (map_zsmul f.toAddEquiv.toAddMonoidHom (k * n) 1).symm
    _ = f (k * n) := by simp

/-- On the actual physical orbit, the full integral map is multiplication
by the disk's signed difference count in the indicated bases. The source
basis is calibrated to the primitive ordered-rim image; the target is
B4415's original pole-dependent signed basis. This is not an identification
with a separately ordered triangulation or with the real Gauss integral. -/
theorem the_same_physical_gauss_map_multiplies_on_the_primitive_torus_basis :
    ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
      (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∀ d : ImmersedDisk K,
      let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
      let n : ℤ := 2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))
      let eTarget : ℤ ≃ₗ[ℤ] integralSingularHomology 2 (Metric.sphere (0 : SphereChart.E3) 1) :=
        ((integralEuclideanLocalTopZeroEquiv E4 2 (by simp [E4])).symm.trans
          (integralRelativeConnectingEquivOfContractible 3 (by decide) puncturedE4)).trans
            (signedGaussBoundary (b : S3))
      ∃ (η : ℝ) (p : C(Circle,Circle)), 0 < η ∧ η ≤ r0 m hm ∧
        ∀ t : ℝ, 0 < t → t < η →
          ∃ (P : C(Circle,Complement K)) (J : C(JoinClock,ProductDiskRim))
            (pin : C(ProductDiskRim,ActualSusp))
            (Γ : C(ExactTorus,Metric.sphere (0 : SphereChart.E3) 1)),
            (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
            IsQuotientMap J ∧ IsQuotientMap pin ∧
            (∀ q : JoinClock, (J q : ProductDiskSpace) =
              ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
                (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) ∧
            (∀ q : JoinClock, pin (J q) = suspend q) ∧
            (∀ q : ExactTorus, (Γ q : SphereChart.E3) =
              ‖SphereChart.euclideanCoordinates
                (rotatedChartInverse (b : S3) (K q.1) -
                  rotatedChartInverse (b : S3) (P q.2 : S3))‖⁻¹ •
                SphereChart.euclideanCoordinates
                  (rotatedChartInverse (b : S3) (K q.1) -
                    rotatedChartInverse (b : S3) (P q.2 : S3))) ∧
            ∃ e : ℤ ≃ₗ[ℤ] integralSingularHomology 2 ExactTorus,
              e 1 = lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass) ∧
              ∀ k : ℤ, integralSingularHomologyMap 2 Γ (e k) = eTarget (k * n) := by
  intro m hm x hx ν ell hν hνx K d b n eTarget
  obtain ⟨ηM,_,hηM,hEveryM⟩ :=
    the_same_physical_rim_quotient_has_its_primitive_torus_class m hm x hx ν ell hν hνx d
  obtain ⟨_,p,_,_,_,_,_,_,_,εN,ηN,_,_,_,_,_,hεNR0,hηN,hηNε,_,hEveryN⟩ :=
    the_actual_ordered_gauss_map_reads_the_same_disk_degree_on_the_torus
      m hm x hx ν ell hν hνx d
  refine ⟨min ηM ηN,p,lt_min hηM hηN,(min_le_right ηM ηN).trans (hηNε.trans hεNR0),?_⟩
  intro t ht htη
  obtain ⟨_,JM,pinM,_,_,_,hJMread,_,_,_,hUnique,e,he⟩ :=
    hEveryM t ht (htη.trans_le (min_le_left _ _))
  obtain ⟨_,P,_,_,_,_,_,_,hTubeMap,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,
    J,hJ,hJread,_,_,_,_,_,_,_,_,_,_,_,_,_,
    pin,hPinQ,hPinRead,_,_,_,_,_,_,Γ,hΓ,hDegree⟩ := hEveryN t ht (htη.trans_le (min_le_right _ _))
  have hPin : ∀ q : JoinClock, pin (J q) = suspend q :=
    fun q => Subtype.ext (hPinRead q)
  have htau := hUnique J pin (fun q => (hJread q).trans (hJMread q).symm)
    (fun q => congrArg Subtype.val (hPin q))
  have he' : e 1 =
      lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass) :=
    he.trans htau.symm
  refine ⟨P,J,pin,Γ,hTubeMap,hJ,hPinQ,hJread,hPin,hΓ,e,he',?_⟩
  intro k
  exact map_on_two_normalized_bases e (integralSingularHomologyMap 2 Γ) eTarget
    (lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass))
    n he' hDegree k

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaussMapHasItsExactIntegerDegree
