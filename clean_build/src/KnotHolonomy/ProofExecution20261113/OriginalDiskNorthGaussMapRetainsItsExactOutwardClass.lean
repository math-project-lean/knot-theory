import KnotHolonomy.ProofExecution20261113.OriginalDiskGaussMapTransportsAlongItsActualCommonPolePath
import KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffReadsItsActualNorthGaussMap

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
private theorem OriginalDiskNorthGaussMapRetainsItsExactOutwardClass_locally_path_connected (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
attribute [local instance] OriginalDiskNorthGaussMapRetainsItsExactOutwardClass_locally_path_connected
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
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree (targetGenerator)
open DifferentialGeometry.Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussMapRetainsItsExactOutwardClass
private abbrev E3 := SphereChart.E3
private abbrev StandardS2 := Metric.sphere (0 : E3) 1

private def areaRowDet (r u v : E3) : ℝ :=
  (Matrix.of (fun i j : Fin 3 => ![r j, u j, v j] i)).det

private def orderedOutwardArea (Γ : C(ExactTorus,StandardS2)) : ℝ :=
  let W := fun s t : ℝ => (Γ (Circle.exp s,Circle.exp t) : E3)
  (4 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ in Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
    areaRowDet (W q.1 q.2) (deriv (fun s => W s q.2) q.1) (deriv (W q.1) q.2)

private def orderedGaussRead (K : Representative) (P : C(Circle,Complement K))
    (q : ExactTorus) (b : S3) : E3 :=
  let D := SphereChart.euclideanCoordinates
    (rotatedChartInverse b (K q.1) - rotatedChartInverse b (P q.2 : S3))
  ‖D‖⁻¹ • D

end KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussMapRetainsItsExactOutwardClass

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussMapRetainsItsExactOutwardClass

/-- The actual north Gauss map of the same original push-off carries exactly the
original lower-first torus class. The two area formulas remain separate. -/
theorem the_same_original_disk_push_off_transfers_its_exact_gauss_class_to_north :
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
            ∃ (γ : Path b (DoubleTwistComplementInfinity.positiveInfinityPoint m)) (ρ : ℝ),
              0 < ρ ∧
              (∀ (u : unitInterval) (z : Circle), ρ ≤ dist (γ u : S3) (K z)) ∧
              ∀ t : ℝ, 0 < t → t < η →
                ∃ a : ℝ, ∃ (P : C(Circle,Complement K)) (wP : Path b (P 1)),
                  outwardClockRadius K a = t ∧
                  ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (P z : S3)) ∧
                  (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
                  (∀ (u : unitInterval) (z : Circle), ρ ≤ dist (γ u : S3) (P z : S3)) ∧
                  (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
                  (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm
                    (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
                  (let Gp := orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3))
                   Gp = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
                   outwardRealPeriod K j a (bd true).val = (-(x.val*(2*Real.pi))/k)*Gp ∧
                   (outwardRealPeriod K j a (bd true).val = 0 ↔ -j = correctionInteger m)) ∧
                  let n : ℤ :=
                    2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))
                  ∃ J : C(unitInterval × (Circle × Circle),ProductDiskRim),
                    IsQuotientMap J ∧
                    (∀ (q : unitInterval × (Circle × Circle)),
                      (J q : ProductDiskSpace) =
                        ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
                          (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) ∧
                    let suspCoords := fun q : unitInterval × (Circle × Circle) =>
                      (q.1, ((q.1 : ℝ) * (1 - (q.1 : ℝ))) • circlePoint q.2.1,
                        ((q.1 : ℝ) * (1 - (q.1 : ℝ))) • circlePoint q.2.2)
                    ∃ pi : C(ProductDiskRim, Set.range suspCoords), IsQuotientMap pi ∧
                      (∀ q, (pi (J q)).val = suspCoords q) ∧
                      let τ := lowerFirstTorusBoundary
                        (integralSingularHomologyMap 3 pi orderedProductRimClass)
                      (∀ (J' : C(JoinClock,ProductDiskRim)) (pi' : C(ProductDiskRim,ActualSusp)),
                        (∀ q, (J' q : ProductDiskSpace) = (J q : ProductDiskSpace)) →
                        (∀ q, (pi' (J' q)).val = (suspend q).val) →
                        lowerFirstTorusBoundary
                          (integralSingularHomologyMap 3 pi' orderedProductRimClass) = τ) ∧
                      ∃ Γ Γnorth : C(ExactTorus,StandardS2),
                        (∀ q : ExactTorus, (Γ q : E3) = orderedGaussRead K P q (b : S3)) ∧
                        (∀ q : ExactTorus, (Γnorth q : E3) =
                          orderedGaussRead K P q SphereChart.northPole) ∧
                        Nonempty (Γ.Homotopy Γnorth) ∧
                        integralSingularHomologyMap 2 Γnorth = integralSingularHomologyMap 2 Γ ∧
                        integralSingularHomologyMap 2 Γnorth τ =
                          n • signedGaussBoundary (b : S3)
                            (integralRelativeConnecting 3 puncturedE4 targetGenerator) ∧
                        sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γnorth τ) =
                          n * fixedOutwardTargetCoordinates targetGenerator ∧
                        (fixedOutwardTargetCoordinates targetGenerator).natAbs = 1 ∧
                        orderedOutwardArea Γ = -(g * ((correctionInteger m + j : ℤ) : ℝ)) ∧
                        orderedOutwardArea Γnorth =
                          -orderedPoleGaussIntegral K SphereChart.northPole (fun w => (P w : S3)) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,
      γ,ρ,hρ,hCore,hEvery⟩ :=
    OriginalDiskPushOffReadsItsActualNorthGaussMap.the_same_original_disk_push_off_has_its_actual_north_gauss_map
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,γ,ρ,hρ,hCore,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,_hProper,_hDiag,_hRim,hSmooth,hTubeMap,hPath,hNorth,hBoundary,hLong,hPeriod,
    L,_hLRead,_hLRoot,hOut,_hGlobal,R,_hRRead,_hRBound,_hRClass,C,H,_hHRead,_hCRead,_hCClass,
    J,hJQuot,hJRead,_hJRel,_hJClock,_hCJRead,_hKb,_hPb,_hDisb,D,H',_hDRead,_hDClass,_hPoleDet,
    _hFrameK,_hFrameP,pi,hpiQuot,hpiRead,S,_hDS,_hS0,_hS1,_hSRead,hTau,
    Γ,hΓ,hΓClass,hΓInt,hUnit,hAreaBase⟩ := hEvery t ht htη
  obtain ⟨Γnorth,_hKn,_hPn,_hRightK,_hRightP,hΓnorth,_hFrameKn,_hFramePn,hAreaNorth⟩ := hNorth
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
  refine ⟨a,P,wP,ha,hSmooth,hTubeMap,hPath,hBoundary,hLong,hPeriod,
    J,hJQuot,hJRead,pi,hpiQuot,hpiRead,hTau,Γ,Γnorth,hΓ,hΓnorth,hHomNorth,hClass,?_,?_,
    hUnit,hAreaBase,hAreaNorth⟩
  · rw [hClass]
    exact hΓClass
  · rw [hClass]
    exact hΓInt

end KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussMapRetainsItsExactOutwardClass