import KnotHolonomy.ProofExecution20261113.OriginalDiskClockHasItsActualSignedSlope
import KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod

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
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open MeasureTheory OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261020
open scoped ENNReal NNReal InnerProductSpace
attribute [local instance] complement_locallyPathConnected
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open Bundle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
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
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualSignedCrossSheetRoots
open KnotHolonomy.ProofExecution20261113.OriginalDiskOrderedSignsReadItsSignedDoubleImages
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
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree (targetGenerator)
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle (torus2ClassZ)
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass (homotopyEquivHnZLinearEquiv)
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussPrimitiveClass
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaussMapHasItsExactIntegerDegree
open KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussMapRetainsItsExactOutwardClass
open KnotHolonomy.ProofExecution20261113.OriginalNorthGaussReadsItsActualSpatialClock
open KnotHolonomy.Family.DoubleTwistComplementCover (coverBasePoint)
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.Family.DoubleTwistComplementPushout (positiveBoundaryGroupEquiv)
open KnotHolonomy.Family.DoubleTwistCutMeridians (planeSpatialMap planeSpatialMap_base)
open KnotHolonomy.Topology.FourPuncturedPlane (meridianLoop)
open KnotHolonomy.Family.DoubleTwistCurve (circleCurve)
set_option maxHeartbeats 55000000
set_option synthInstance.maxHeartbeats 1240000
set_option maxRecDepth 19000

open KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameNorthGaussMap
open KnotHolonomy.ProofExecution20261113.OriginalDiskClockHasItsActualSignedSlope
open KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskClockHasItsActualCorrectedAngularPeriod

theorem the_same_disk_clock_has_its_actual_corrected_angular_period :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
      (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∀ d : ImmersedDisk K,
      let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
      let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
      let n : ℤ := 2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))
      ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ) (θ : C(unitInterval,ℝ)),
        let v := Q 1 (circlePoint 1)
        ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q ∧
        (∀ z : Circle, Bijective (Q z) ∧
          ∀ u : E2, F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
        v ≠ 0 ∧ p 1 = 1 ∧ θ 0 = 0 ∧ θ 1 = j • (2 * Real.pi) ∧
        (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) ∧
        (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) ∧
        ∃ (η g : ℝ) (G : ℝ → E2 → E4),
        0 < η ∧ η ≤ r0 m hm ∧ g ≠ 0 ∧ G 0 = d.map ∧
        correctionInteger m + j = n ∧
        (∀ w : E2, w ≠ 0 →
          (∫ a in (0 : ℝ)..(2 * Real.pi), angularRate
            (fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse w)) a) =
              2 * Real.pi * (j : ℝ)) ∧
        ((∫ a in (0 : ℝ)..(2 * Real.pi), angularRate
            (fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))) a) =
              2 * Real.pi * ((n : ℝ) - (correctionInteger m : ℝ))) ∧
        ∀ t : ℝ, 0 < t → t < η →
          ∃ (P : C(Circle,Complement K)) (wP : Path b (P 1))
            (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
            (Γnorth : C(ExactTorus,Metric.sphere (0 : SphereChart.E3) 1)),
            (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
            (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
            (∀ z, (P z : S3) ≠ SphereChart.northPole) ∧
            (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
            orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3)) = g * (n : ℝ) ∧
            IsQuotientMap J ∧ IsQuotientMap pin ∧
            (∀ q : JoinClock, (J q : ProductDiskSpace) =
              ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
                (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) ∧
            (∀ q : JoinClock, pin (J q) = suspend q) ∧
            (∀ q : ExactTorus, (Γnorth q : SphereChart.E3) =
              ‖SphereChart.euclideanCoordinates
                (rotatedChartInverse SphereChart.northPole (K q.1) -
                  rotatedChartInverse SphereChart.northPole (P q.2 : S3))‖⁻¹ •
              SphereChart.euclideanCoordinates
                (rotatedChartInverse SphereChart.northPole (K q.1) -
                  rotatedChartInverse SphereChart.northPole (P q.2 : S3))) ∧
            sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γnorth
              (lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass))) =
                n * fixedOutwardTargetCoordinates targetGenerator := by
  intro m hm x hx ν ell hν hνx K d F b n
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,η,g,G,hη,hR,hg,hG,hSlope,hRest⟩ :=
    the_same_disk_clock_has_its_actual_signed_slope m hm x hx ν ell hν hνx d
  have periods := the_same_inverse_directions_have_their_actual_angular_period
    Q (Q 1 (circlePoint 1)) p j θ hQS (fun z => (hQ z).1) hv hp hθ0 hθ1 hθ hphase
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,η,g,G,hη,hR,hg,hG,hSlope,periods,?_,hRest⟩
  have h0 : basis2 (0 : Fin 2) ≠ 0 := by
    intro h
    have bad := congrArg (fun v : E2 => v 0) h
    simp [basis2] at bad
  have hj : (j : ℝ) = (n : ℝ) - (correctionInteger m : ℝ) := by
    have hi : j = n - correctionInteger m := eq_sub_of_add_eq' hSlope
    exact_mod_cast hi
  exact (periods (basis2 0) h0).trans (congrArg (fun r : ℝ => 2 * Real.pi * r) hj)

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
      (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∀ d : ImmersedDisk K,
      let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
      let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
      let n : ℤ := 2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))
      ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ) (θ : C(unitInterval,ℝ)),
        let v := Q 1 (circlePoint 1)
        ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q ∧
        (∀ z : Circle, Bijective (Q z) ∧
          ∀ u : E2, F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
        v ≠ 0 ∧ p 1 = 1 ∧ θ 0 = 0 ∧ θ 1 = j • (2 * Real.pi) ∧
        (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) ∧
        (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) ∧
        ∃ (η g : ℝ) (G : ℝ → E2 → E4),
        0 < η ∧ η ≤ r0 m hm ∧ g ≠ 0 ∧ G 0 = d.map ∧
        correctionInteger m + j = n ∧
        (∀ w : E2, w ≠ 0 →
          (∫ a in (0 : ℝ)..(2 * Real.pi), angularRate
            (fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse w)) a) =
              2 * Real.pi * (j : ℝ)) ∧
        ((∫ a in (0 : ℝ)..(2 * Real.pi), angularRate
            (fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))) a) =
              2 * Real.pi * ((n : ℝ) - (correctionInteger m : ℝ))) ∧
        ∀ t : ℝ, 0 < t → t < η →
          ∃ (P : C(Circle,Complement K)) (wP : Path b (P 1))
            (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
            (Γnorth : C(ExactTorus,Metric.sphere (0 : SphereChart.E3) 1)),
            (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
            (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
            (∀ z, (P z : S3) ≠ SphereChart.northPole) ∧
            (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
            orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3)) = g * (n : ℝ) ∧
            IsQuotientMap J ∧ IsQuotientMap pin ∧
            (∀ q : JoinClock, (J q : ProductDiskSpace) =
              ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
                (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) ∧
            (∀ q : JoinClock, pin (J q) = suspend q) ∧
            (∀ q : ExactTorus, (Γnorth q : SphereChart.E3) =
              ‖SphereChart.euclideanCoordinates
                (rotatedChartInverse SphereChart.northPole (K q.1) -
                  rotatedChartInverse SphereChart.northPole (P q.2 : S3))‖⁻¹ •
              SphereChart.euclideanCoordinates
                (rotatedChartInverse SphereChart.northPole (K q.1) -
                  rotatedChartInverse SphereChart.northPole (P q.2 : S3))) ∧
            sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γnorth
              (lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass))) =
                n * fixedOutwardTargetCoordinates targetGenerator := the_same_disk_clock_has_its_actual_corrected_angular_period

end KnotHolonomy.ProofExecution20261113.OriginalDiskClockHasItsActualCorrectedAngularPeriod
