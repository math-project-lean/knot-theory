import KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameNorthGaussMap
import KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSignedCalibration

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
open private the_actual_character_scale original_cycle_coordinate_is_unit actual_character_reads_loop from
  KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussReadsItsActualMeridianCharacter
open private actual_meridian_has_exact_positive_product_rim_degree literalAxis
  literalAxis_eq_actual_joinAxis W exact_suspension_read_descends_through_original_pin
  exact_positive_suspension_degree_calibrates_the_ordered_torus exact_ratio_fixes_actual_signed_slope from
  KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianSignedCalibration
open private joinAxis from
  KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
local notation "tr" => FundamentalGroup.fundamentalGroupMulEquivOfPath

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskClockHasItsActualSignedSlope

theorem the_same_disk_clock_has_its_actual_signed_slope :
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
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,_B,_hRef,_hBNF,_k,g,_ε,η,G,_hk,hg,
    _hε,_hTube,hR0,hη,hηε,hG0,γ,ρ,hρ,hCore,hEvery⟩ :=
    the_same_disk_clock_persists_to_its_north_gauss_map m hm x hx ν ell hν hνx d
  obtain ⟨ε,_p₀,hε,_hεR,hOther⟩ :=
    the_same_physical_gauss_map_multiplies_on_the_primitive_torus_basis m hm x hx ν ell hν hνx d
  let L := actualComplementGaussCharacter m
  let sig : ℤ := SignType.sign (LinearMap.det
    OrientedSphereChart.euclideanCoordinateCorrection.toContinuousLinearEquiv.toLinearMap)
  obtain ⟨hmu,hScale⟩ := the_actual_character_scale m
  let H := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  let C := H.prodCongr H
  let c : C(Torus,ExactTorus) := ⟨C,C.continuous⟩
  let mu := ((actualComplementGaussCharacter m) (complementMeridian K)).toAdd
  obtain ⟨Γref,Rref,hCharacter,hRRead,hRClass⟩ := actual_meridian_has_exact_positive_product_rim_degree m
  have htAll :
      ∀ t : ℝ, 0 < t → t < min η ε →
        ∃ (P : C(Circle,Complement K)) (wP : Path b (P 1))
          (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
          (Γnorth : C(ExactTorus,Metric.sphere (0 : SphereChart.E3) 1)),
          (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
          (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
          (∀ z, (P z : S3) ≠ SphereChart.northPole) ∧
          (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
          orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3)) = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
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
              n * fixedOutwardTargetCoordinates targetGenerator ∧ correctionInteger m + j = n := by
    intro t ht htt
    obtain ⟨_aP,P,wP,_haP,_hProper,_hDiag,_hRim,_hSmooth,hTubeMap,hPath,hNorth,hG,hLong,hReal,
      _L,_hLRead,_hLRoot,_hOut,_hGlobal,_R,_hRRead,_hRBound,_hRClass,_C,_H,_hHRead,_hCRead,_hCClass,
      J,hJQuot,hJRead,_hJRel,_hJClock,_hCJRead,_hKb,_hPb,_hDisb,_D,_HD,_hDRead,_hDClass,_hPoleDet,
      _hFrameK,_hFrameP,pin,hpiQuot,hpiRead,_S,_hDS,_hS0,_hS1,_hSRead,hTau,
      Γ,hΓ,_hΓClass,hΓInt,_hUnit,_hAreaBase⟩ := hEvery t ht (htt.trans_le (min_le_left _ _))
    obtain ⟨Γnorth,_hKn,_hPn,_hRightK,_hRightP,hΓnorth,_hFrameKn,_hFramePn,_hAreaNorth⟩ := hNorth
    let gn : Path (b : S3) SphereChart.northPole := γ.map continuous_subtype_val
    have hkγ (u : unitInterval) (z : Circle) : K z ≠ gn u := by
      intro eq
      have h := hCore u z
      change K z = (γ u : S3) at eq
      rw [eq,dist_self] at h
      exact (not_le_of_gt hρ) h
    have hpγ (u : unitInterval) (w : Circle) : (P w : S3) ≠ gn u := by
      intro eq
      have h := hPath u w
      change (P w : S3) = (γ u : S3) at eq
      rw [eq,dist_self] at h
      exact (not_le_of_gt hρ) h
    obtain ⟨Γn,hHom,hΓn,_hBK,_hBP,_hNK,_hNP⟩ :=
      OriginalDiskGaussMapTransportsAlongItsActualCommonPolePath.the_same_original_gauss_map_moves_along_its_actual_common_pole_path
        K P (b : S3) gn hkγ hpγ Γ hΓ
    have heq : Γn = Γnorth := by
      apply ContinuousMap.ext
      intro q
      exact Subtype.ext ((hΓn q).trans (hΓnorth q).symm)
    have hHomNorth : Nonempty (Γ.Homotopy Γnorth) := heq ▸ hHom
    have hClass : integralSingularHomologyMap 2 Γnorth = integralSingularHomologyMap 2 Γ :=
      (integralSingularHomologyMap_homotopic 2 hHomNorth).symm
    let τ := lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass)
    have hInt : sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γnorth τ) =
        n * fixedOutwardTargetCoordinates targetGenerator := by
      rw [hClass]
      exact hΓInt
    have hPin (q : JoinClock) : pin (J q) = suspend q := Subtype.ext (hpiRead q)
    obtain ⟨_P',J',pin',_Γ',_hP',_hJ',_hpin',hJRead',hPinRead',_hΓ',e,he,_hMap⟩ :=
      hOther t ht (htt.trans_le (min_le_right _ _))
    have heτ : e 1 = τ := he.trans (hTau J' pin' (fun q => (hJRead' q).trans (hJRead q).symm)
      (fun q => congrArg Subtype.val (hPinRead' q)))
    have hPnorth (z : Circle) : (P z : S3) ≠ SphereChart.northPole := by
      have hb := hPath 1 z
      rw [Path.target] at hb
      change ρ ≤ dist SphereChart.northPole (P z : S3) at hb
      intro hz
      rw [hz,dist_self] at hb
      exact (not_le_of_gt hρ) hb
    obtain ⟨γ',Fmap,hF,hFval,hAccess⟩ :=
      the_north_push_off_reads_the_original_based_spatial_gauss m P hPnorth Γnorth hΓnorth
    have hFeq : Fmap = orderedGauss m γ' := by
      apply ContinuousMap.ext
      intro q
      apply Subtype.ext
      exact hF q
    let a := e.symm (integralSingularHomologyMap 2 c torus2ClassZ)
    obtain ⟨_ha,hSource⟩ := original_cycle_coordinate_is_unit m e
    have hSource' : integralSingularHomologyMap 2 c torus2ClassZ = a • τ := by
      change integralSingularHomologyMap 2 c torus2ClassZ = a • e 1 at hSource
      rw [heτ] at hSource
      exact hSource
    have hχ := (hAccess L wP).symm.trans (actual_character_reads_loop m γ')
    have hRead : (L ((tr wP).symm (FundamentalGroup.map P 1 positiveClass))).toAdd =
        -sig * (a * (n * fixedOutwardTargetCoordinates targetGenerator)) := by
      have hInt' := congrArg Multiplicative.toAdd hχ
      change (L ((tr wP).symm (FundamentalGroup.map P 1 positiveClass))).toAdd =
        gaussCoordinate (orderedGauss m γ') at hInt'
      rw [hInt', ← hFeq, hFval, hSource', map_zsmul, map_zsmul, Int.zsmul_eq_mul, hInt]
    have hSlope : (actualIntegerMap m ((tr wP).symm (FundamentalGroup.map P 1 positiveClass))).toAdd =
        correctionInteger m + j := by
      rw [hLong, integerMap_corrected_longitude K (actualIntegerMap m) (actualIntegerMap_meridian m)]
      change -(-j) + correctionInteger m = _
      rw [neg_neg, add_comm]
    have hSigned : mu * (correctionInteger m + j) =
        -sig * (a * (n * fixedOutwardTargetCoordinates targetGenerator)) := by
      rw [← hSlope, ← hScale]
      exact hRead
    have hrForm (q : JoinClock) : (Rref (J q) : E4) = joinAxis
        (4 * (2 * (q.1 : ℝ) - 1), W q.1 • SphereChart.euclideanCoordinates.symm (Γref q.2 : SphereChart.E3)) := by
      rw [hRRead J hJRead q]
      change literalAxis (4 * (2 * (q.1 : ℝ) - 1), W q.1 • (Γref q.2 : SphereChart.E3)) = _
      rw [literalAxis_eq_actual_joinAxis,map_smul]
    obtain ⟨S,hS,Rread⟩ := exact_suspension_read_descends_through_original_pin Γref J pin hJQuot hpiQuot hPin Rref hrForm
    have homega := exact_positive_suspension_degree_calibrates_the_ordered_torus Γref S pin Rread
      (by rw [hS]; exact hRClass)
    let targetCoeff := fixedOutwardTargetCoordinates targetGenerator
    have hCal : mu = -sig * (a*targetCoeff) := by
      change ((actualComplementGaussCharacter m) (complementMeridian (positiveRepresentative m))).toAdd = _
      rw [hCharacter,hSource',map_zsmul,map_zsmul,Int.zsmul_eq_mul]
      with_unfolding_all
        exact congrArg (fun z : ℤ => -sig * (a * z)) homega
    have hh := exact_ratio_fixes_actual_signed_slope mu sig a n targetCoeff (correctionInteger m + j) hmu hCal hSigned
    exact ⟨P,wP,J,pin,Γnorth,hTubeMap,hG,hPnorth,hLong,hReal.1,hJQuot,hpiQuot,
      hJRead,hPin,hΓnorth,hInt,hh⟩
  have hmin := lt_min hη hε
  let t₀ := min η ε / 2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hSlope⟩ :=
    htAll t₀ (by dsimp [t₀]; linarith) (by dsimp [t₀]; linarith)
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,min η ε,g,G,hmin,
    (min_le_left _ _).trans (hηε.trans hR0),hg,hG0,hSlope,?_⟩
  intro t ht htt
  obtain ⟨P,wP,J,pin,Γnorth,hP,hG,hNorth,hLong,hGauss,hJQ,hPinQ,hJ,hPin,hΓ,hDisk,hSlope'⟩ :=
    htAll t ht htt
  rw [hSlope'] at hGauss
  exact ⟨P,wP,J,pin,Γnorth,hP,hG,hNorth,hLong,hGauss,hJQ,hPinQ,hJ,hPin,hΓ,hDisk⟩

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
                n * fixedOutwardTargetCoordinates targetGenerator := the_same_disk_clock_has_its_actual_signed_slope

end KnotHolonomy.ProofExecution20261113.OriginalDiskClockHasItsActualSignedSlope
